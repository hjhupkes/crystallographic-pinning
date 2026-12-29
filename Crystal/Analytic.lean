import Crystal.Operator

/-! Local analytic coordinates for the polynomial on the Banach space of bounded sequences. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

section Invert
variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

theorem local_chart {F : E → E} {x : E} (ha : AnalyticAt 𝕜 F x)
    (hi : (fderiv 𝕜 F x).IsInvertible) :
    ∃ G : E → E, AnalyticAt 𝕜 G (F x) ∧ G (F x) = x ∧
      (∀ᶠ y in 𝓝 (F x), F (G y) = y) ∧ ∀ᶠ y in 𝓝 x, G (F y) = y := by
  obtain ⟨e,he⟩ := hi
  have hd : HasStrictFDerivAt F e.toContinuousLinearMap x := he.symm ▸ ha.hasStrictFDerivAt
  let R := hd.toOpenPartialHomeomorph F
  have hx : x ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
  exact ⟨_,R.analyticAt_symm' hx ha he.symm,hd.localInverse_apply_image,
    hd.eventually_right_inverse,hd.eventually_left_inverse⟩

end Invert

def constSeq (𝕜 : Type) [NontriviallyNormedField 𝕜] : 𝕜 →L[𝕜] Space 𝕜 :=
  (ContinuousLinearMap.id 𝕜 𝕜).smulRight 1

@[simp] theorem constSeq_apply (a : 𝕜) (n : ℤ) : constSeq 𝕜 a n = a := by
  change a * (1:𝕜) = a
  exact mul_one a

def lap (M : Frame) (d : 𝕜) : Space 𝕜 →L[𝕜] Space 𝕜 :=
  d • (neighbours M 𝕜 - (4:𝕜) • (1 : Space 𝕜 →L[𝕜] Space 𝕜))

def reactionDeriv (a : 𝕜) (u : Space 𝕜) : Space 𝕜 :=
  u*(1-u) + (1-u-u)*(u-constSeq 𝕜 a)

def equation (M : Frame) (d : 𝕜) (u : Space 𝕜) (a : 𝕜) : Space 𝕜 :=
  lap M d u + u*(1-u)*(u-constSeq 𝕜 a)

theorem equation_apply (M : Frame) (a d : ℝ) (u : Space ℝ) (i : ℤ) :
    equation M d u a i = normal M.p M.q a d u i := by
  unfold normal Crystal.f
  change d * (u (i+M.p) + u (i+ -M.p) + u (i+M.q) + u (i+ -M.q) - 4*u i) +
    u i*(1-u i)*(u i-constSeq ℝ a i) = _
  rw [constSeq_apply,sub_eq_add_neg i M.p,sub_eq_add_neg i M.q]

theorem reactionDeriv_real (a : ℝ) (u : Space ℝ) (i : ℤ) :
    reactionDeriv a u i = Crystal.f' a (u i) := by
  change u i*(1-u i) + (1-u i-u i)*(u i - constSeq ℝ a i) = _
  rw [constSeq_apply]
  unfold Crystal.f'
  ring

theorem equation_analytic (M : Frame) (d : 𝕜) (p : Space 𝕜 × 𝕜) :
    AnalyticAt 𝕜 (fun z : Space 𝕜 × 𝕜 => equation M d z.1 z.2) p := by
  have hu := (ContinuousLinearMap.fst 𝕜 (Space 𝕜) 𝕜).analyticAt p
  have ha := (ContinuousLinearMap.snd 𝕜 (Space 𝕜) 𝕜).analyticAt p
  exact (((lap M d).analyticAt _).comp hu).add ((hu.mul
    ((analyticAt_const (v := (1:Space 𝕜))).sub hu)).mul
    (hu.sub (((constSeq 𝕜).analyticAt _).comp ha)))

theorem equation_deriv (M : Frame) (d : 𝕜) (p w : Space 𝕜 × 𝕜) :
    fderiv 𝕜 (fun z : Space 𝕜 × 𝕜 => equation M d z.1 z.2) p w =
      lin M d (reactionDeriv p.2 p.1) w.1 - w.2 • (p.1*(1-p.1)) := by
  let P := ContinuousLinearMap.fst 𝕜 (Space 𝕜) 𝕜
  let Q := ContinuousLinearMap.snd 𝕜 (Space 𝕜) 𝕜
  have hu := P.hasFDerivAt (x := p)
  have ha := Q.hasFDerivAt (x := p)
  have hc := hasFDerivAt_const (𝕜 := 𝕜) (1:Space 𝕜) p
  have h := ((lap M d).hasFDerivAt.comp p hu).add
    ((hu.mul (hc.sub hu)).mul (hu.sub ((constSeq 𝕜).hasFDerivAt.comp p ha)))
  have he := DFunLike.congr_fun h.fderiv w
  refine he.trans ?_
  change lap M d w.1 + (p.1 * (1-p.1) * (w.1 - constSeq 𝕜 w.2) +
    (p.1-constSeq 𝕜 p.2)*(p.1 * (0-w.1)+(1-p.1)*w.1)) =
      (lap M d w.1 + reactionDeriv p.2 p.1 * w.1) - w.2 • (p.1*(1-p.1))
  have hs : w.2 • (p.1*(1-p.1)) = constSeq 𝕜 w.2 * (p.1*(1-p.1)) := by
    apply BoundedContinuousFunction.ext
    intro i
    change w.2 * _ = constSeq 𝕜 w.2 i * _
    rw [constSeq_apply]
    rfl
  rw [hs]
  unfold reactionDeriv
  ring

section Parameter
variable [CompleteSpace 𝕜]

/-- The parameterized inverse in Lemma 4.4. -/
theorem continue_parameter {M : Frame} {a d : 𝕜} {u : Space 𝕜}
    (hu : equation M d u a = 0) (hi : (lin M d (reactionDeriv a u)).IsInvertible) :
    ∃ V : 𝕜 → Space 𝕜, V a = u ∧ AnalyticAt 𝕜 V a ∧
      ∀ᶠ b in 𝓝 a, equation M d (V b) b = 0 := by
  let T (p : Space 𝕜 × 𝕜) := (equation M d p.1 p.2,p.2)
  let p := (u,a)
  have he : T p = (0,a) := Prod.ext hu rfl
  have ha : AnalyticAt 𝕜 T p := (equation_analytic M d p).prod
    ((ContinuousLinearMap.snd 𝕜 (Space 𝕜) 𝕜).analyticAt p)
  let L := lin M d (reactionDeriv a u)
  have hD (z : Space 𝕜 × 𝕜) :
      fderiv 𝕜 T p z = (L z.1 - z.2 • (u*(1-u)),z.2) := by
    have hh := DFunLike.congr_fun (((equation_analytic M d p).differentiableAt.hasFDerivAt.prodMk
      (ContinuousLinearMap.snd 𝕜 (Space 𝕜) 𝕜).hasFDerivAt).fderiv) z
    refine hh.trans ?_
    exact Prod.ext (equation_deriv M d p z) rfl
  have hInv : (fderiv 𝕜 T p).IsInvertible := by
    apply equiv_of_bijective
    constructor
    · rintro ⟨x,b⟩ ⟨y,c⟩ h
      rw [hD,hD] at h
      obtain rfl : b = c := congrArg Prod.snd h
      exact Prod.ext (hi.injective (sub_left_inj.mp (congrArg Prod.fst h))) rfl
    · rintro ⟨y,c⟩
      obtain ⟨x,hx⟩ := hi.surjective (y+c • (u*(1-u)))
      refine ⟨(x,c),?_⟩
      rw [hD]
      exact Prod.ext ((congrArg (fun w => w - c • (u*(1-u))) hx).trans (add_sub_cancel_right _ _)) rfl
  obtain ⟨G,hG,hg,hr,_⟩ := local_chart ha hInv
  rw [he] at hG hg hr
  have h₀ : Tendsto (fun b => ((0 : Space 𝕜),b)) (𝓝 a) (𝓝 (0,a)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨fun b => (G (0,b)).1, congrArg Prod.fst hg, ?_, ?_⟩
  · have hIn : AnalyticAt 𝕜 (fun b : 𝕜 => ((0 : Space 𝕜),b)) a :=
      analyticAt_const.prod analyticAt_id
    exact ((ContinuousLinearMap.fst 𝕜 (Space 𝕜) 𝕜).analyticAt _).comp (hG.comp hIn)
  · filter_upwards [h₀.eventually hr] with b hb
    have h₁ : equation M d (G (0,b)).1 (G (0,b)).2 = 0 := congrArg Prod.fst hb
    have h₂ : (G (0,b)).2 = b := congrArg Prod.snd hb
    rwa [h₂] at h₁
end Parameter

end Crystal
