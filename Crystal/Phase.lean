import Crystal.Simple

/-! Local phase coordinates with the scalar defect supported at the origin. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

def source (𝕜 : Type) [NontriviallyNormedField 𝕜] : Space 𝕜 := spike 0 1

@[simp] theorem source_apply (n : ℤ) : source 𝕜 n = if 0 = n then 1 else 0 := rfl

def pin (𝕜 : Type) [NontriviallyNormedField 𝕜] : Space 𝕜 →L[𝕜] Space 𝕜 :=
  (evalCLM 𝕜 0).smulRight (source 𝕜)

theorem pin_finite : (pin 𝕜).toLinearMap.HasFiniteRange := by
  let T := ContinuousLinearMap.toSpanSingleton 𝕜 (source 𝕜)
  have ht : T.toLinearMap.HasFiniteRange := .of_finite_dom
  exact ht.comp_right (evalCLM 𝕜 0 : Space 𝕜 →L[𝕜] 𝕜).toLinearMap

def gauge (M : Frame) (a d : 𝕜) (v : Space 𝕜) : Space 𝕜 :=
  equation M d v a - pin 𝕜 v

theorem gauge_analytic (M : Frame) (a d : 𝕜) (u : Space 𝕜) :
    AnalyticAt 𝕜 (gauge M a d) u :=
  by
    have hu : AnalyticAt 𝕜 (fun x : Space 𝕜 => (x,a)) u :=
      analyticAt_id.prod (analyticAt_const (v := a))
    have hh := (equation_analytic M d _).comp hu
    exact hh.sub ((pin 𝕜).analyticAt u)

theorem gauge_deriv (M : Frame) (a d : 𝕜) (u : Space 𝕜) :
    fderiv 𝕜 (gauge M a d) u = lin M d (reactionDeriv a u) - pin 𝕜 := by
  have hh := (equation_analytic M d (u,a)).differentiableAt.hasFDerivAt.comp u
    ((hasFDerivAt_id (𝕜 := 𝕜) (x := u)).prodMk (hasFDerivAt_const (𝕜 := 𝕜) a u))
  have hg := (hh.sub (pin 𝕜).hasFDerivAt).fderiv
  refine hg.trans ?_
  ext1 w
  change fderiv 𝕜 (fun z : Space 𝕜 × 𝕜 => equation M d z.1 z.2) (u,a) (w,0) - pin 𝕜 w = _
  rw [equation_deriv]
  simp

variable {M : Frame} {a d : ℝ} {u : ℤ → ℝ}

theorem Front.gauge_inverse (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) :
    (fderiv ℝ (gauge M a d) h.bundle).IsInvertible := by
  rw [gauge_deriv]
  obtain ⟨S,hS,hK⟩ := h.split hd ha
  let L := lin M d (reactionDeriv a h.bundle)
  have hz (v : Space ℝ) (hv : (L - pin ℝ) v = 0) : v = 0 := by
    have hh : L v = v 0 • source ℝ := sub_eq_zero.mp hv
    have aux (w : Space ℝ) (hw : L w = w 0 • source ℝ) (hp : 0 ≤ w 0) : w 0 = 0 := by
      have hi (n : ℤ) : 0 ≤ L w n := by
        rw [hw]
        change 0 ≤ w 0 * source ℝ n
        simp only [source_apply]
        split <;> simp [hp]
      have hzero : L w = 0 := h.image_zero hm hd ha he hi
      have eq : w 0 * source ℝ 0 = 0 := DFunLike.congr_fun (hw.symm.trans hzero) 0
      simpa using eq
    have h0 : v 0 = 0 := by
      rcases le_total 0 (v 0) with hp|hp
      · exact aux v hh hp
      · simpa using aux (-v) (by rw [map_neg,hh,neg_apply,neg_smul]) (neg_nonneg.mpr hp)
    rw [h0,zero_smul] at hh
    exact h.simple_kernel hm hd ha he hh h0
  apply finite_inverse hS
  · rw [sub_right_comm]
    exact hK.sub pin_finite
  intro x y heq
  exact sub_eq_zero.mp (hz _ (by rw [map_sub]; exact sub_eq_zero.mpr heq))


section Scalar
variable [CompleteSpace 𝕜]

structure Phase (M : Frame) (a d : 𝕜) (U : Space 𝕜) where
  V : 𝕜 → Space 𝕜
  origin : V 0 = U
  reg : AnalyticAt 𝕜 V 0
  identity : ∀ᶠ t in 𝓝 0, gauge M a d (V t) = gauge M a d U - t • source 𝕜
  unique : ∀ᶠ y in 𝓝 U, equation M d y a = 0 → V (y 0 - U 0) = y

theorem phase_exists {A D : 𝕜} {U : Space 𝕜}
    (hu : equation M D U A = 0) (hi : (fderiv 𝕜 (gauge M A D) U).IsInvertible) :
    Nonempty (Phase M A D U) := by
  obtain ⟨G,hG,hg,hr,hl⟩ := local_chart (gauge_analytic M A D U) hi
  let H := fun t : 𝕜 => gauge M A D U - t • source 𝕜
  have ha : AnalyticAt 𝕜 H 0 :=
    analyticAt_const.sub (analyticAt_id.smul (analyticAt_const (v := source 𝕜)))
  have he : H 0 = gauge M A D U := by simp [H]
  refine ⟨⟨G ∘ H,by rw [Function.comp_apply,he,hg],?_,?_,?_⟩⟩
  · exact (show AnalyticAt 𝕜 G (H 0) by rw [he]; exact hG).comp ha
  · exact (show Tendsto H (𝓝 0) (𝓝 (gauge M A D U)) by rw [← he]; exact ha.continuousAt.tendsto).eventually hr
  · filter_upwards [hl] with y hy hy'
    have hh : H (y 0 - U 0) = gauge M A D y := by
      unfold H gauge
      rw [hu,hy',sub_smul]
      change 0 - U 0 • source 𝕜 - (y 0 • source 𝕜 - U 0 • source 𝕜) = 0 - y 0 • source 𝕜
      abel
    rw [Function.comp_apply,hh,hy]


namespace Phase
variable {A D : 𝕜} {U : Space 𝕜} (P : Phase M A D U)

def defect (t : 𝕜) := P.V t 0 - U 0 - t

omit [CompleteSpace 𝕜] in
theorem defect_reg : AnalyticAt 𝕜 P.defect 0 :=
  ((((evalCLM 𝕜 0 : Space 𝕜 →L[𝕜] 𝕜).analyticAt _).comp P.reg).sub
    (analyticAt_const (v := U 0))).sub analyticAt_id

omit [CompleteSpace 𝕜] in
theorem defect_eq (hu : equation M D U A = 0) :
    ∀ᶠ t in 𝓝 0, equation M D (P.V t) A = P.defect t • source 𝕜 := by
  filter_upwards [P.identity] with t ht
  unfold gauge at ht
  rw [hu] at ht
  unfold defect
  rw [sub_smul,sub_smul]
  change equation M D (P.V t) A - P.V t 0 • source 𝕜 = 0 - U 0 • source 𝕜 - t • source 𝕜 at ht
  rw [sub_eq_iff_eq_add.mp ht]
  abel

theorem linear_identity :
    ∀ᶠ t in 𝓝 0, (lin M D (reactionDeriv A (P.V t)) - pin 𝕜) (deriv P.V t) = -source 𝕜 := by
  have hh : (fun t => gauge M A D (P.V t)) =ᶠ[𝓝 0]
      (fun t => gauge M A D U - t • source 𝕜) := P.identity
  filter_upwards [P.reg.eventually_analyticAt,hh.eventuallyEq_nhds] with t ht he
  have hf := (gauge_analytic M A D (P.V t)).differentiableAt.hasFDerivAt.comp_hasDerivAt
    t ht.differentiableAt.hasDerivAt
  have hg := ((hasDerivAt_id' t).smul_const (source 𝕜)).const_sub (gauge M A D U)
  rw [gauge_deriv] at hf
  simpa only [one_smul] using hf.unique (hg.congr_of_eventuallyEq he)

end Phase

end Scalar


theorem Front.phase (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) :
    Nonempty (Phase M a d h.bundle) :=
  phase_exists h.as_zero (h.gauge_inverse hm hd ha he)

theorem Front.phase_tangent (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) (P : Phase M a d h.bundle) :
    (∀ i, 0 < deriv P.V 0 i) ∧ deriv P.V 0 0 = 1 ∧
      lin M d (reactionDeriv a h.bundle) (deriv P.V 0) = 0 := by
  obtain ⟨z,hz,hz'⟩ := h.positive_kernel hm hd ha he
  let w := (z 0)⁻¹ • z
  have hw : w 0 = 1 := inv_mul_cancel₀ (hz 0).ne'
  have hw' : lin M d (reactionDeriv a h.bundle) w = 0 := by
    unfold w
    rw [map_smul,hz',smul_zero]
  have hi := h.gauge_inverse hm hd ha he
  rw [gauge_deriv] at hi
  have heq : deriv P.V 0 = w := by
    apply hi.injective
    have hh := P.linear_identity.self_of_nhds
    rw [P.origin] at hh
    rw [hh]
    change -source ℝ = lin M d (reactionDeriv a h.bundle) w - pin ℝ w
    rw [hw',zero_sub]
    change -source ℝ = -(w 0 • source ℝ)
    rw [hw,one_smul]
  rw [heq]
  exact ⟨fun i => mul_pos (inv_pos.mpr (hz 0)) (hz i),hw,hw'⟩

end Crystal
