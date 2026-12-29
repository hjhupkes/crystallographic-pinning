import Crystal.Flow

/-! A uniform strict residual on the compact transverse interval. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology

theorem tube {K : Set ℝ} (hk : IsCompact K) {P : ℝ → ℝ → Prop}
    (h : ∀ x ∈ K, ∀ᶠ p in 𝓝 (x,(0:ℝ)), P p.1 p.2) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ K, P x t := by
  let S := {p : ℝ × ℝ | P p.1 p.2}
  have hs : K ×ˢ {(0:ℝ)} ⊆ interior S := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    obtain rfl : t = 0 := ht
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨A,B,_,hb,ha,h₀,he⟩ := generalized_tube_lemma hk isCompact_singleton isOpen_interior hs
  exact Filter.mem_of_superset (hb.mem_nhds (h₀ rfl)) fun t ht x hx =>
    interior_subset (he (show (x,t) ∈ A ×ˢ B from ⟨ha hx,ht⟩))

theorem tube_segment {x : ℝ} {P : ℝ → ℝ → Prop}
    (h : ∀ᶠ p in 𝓝 (x,(0:ℝ)), P p.1 p.2) :
    ∀ᶠ p in 𝓝 (x,(0:ℝ)), ∀ s ∈ Set.Icc 0 p.2, P p.1 s := by
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (x,(0:ℝ)) hδ] with p hp s hs
  apply hh (y := (p.1,s))
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hp
  rw [Prod.dist_eq,max_lt_iff]
  refine ⟨hp.1,?_⟩
  simp only [Real.dist_eq,sub_zero] at hp ⊢
  exact (abs_of_nonneg hs.1).trans_lt (hs.2.trans_lt ((le_abs_self _).trans_lt hp.2))

abbrev Resid := ℝ × ℝ → Space ℝ

def partialT (R : Resid) : Resid := fun p => fderiv ℝ R p (0,1)

theorem partial_reg {R : Resid} {p : ℝ × ℝ} (h : AnalyticAt ℝ R p) :
    AnalyticAt ℝ (partialT R) p :=
  (h.fderiv.contDiffAt.clm_apply contDiffAt_const).analyticAt

theorem partial_deriv {R : Resid} {x t : ℝ} (h : AnalyticAt ℝ R (x,t)) :
    HasDerivAt (fun s => R (x,s)) (partialT R (x,t)) t := by
  have hh := ((hasDerivAt_id' t).smul_const ((0,1) : ℝ × ℝ)).const_add (x,(0:ℝ))
  have hd : HasDerivAt (fun s => (x,s)) (0,1) t := by
    simpa [Prod.smul_mk,Prod.mk_add_mk] using hh
  exact h.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd

theorem derivative_order {f g : ℝ → ℝ} {t : ℝ}
    (hf : ∀ s ∈ Set.Icc 0 t, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Set.Icc 0 t, g s ≤ 0) : AntitoneOn f (Set.Icc 0 t) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
  · exact fun s hs => (hf s hs).continuousAt.continuousWithinAt
  · exact fun s hs => (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [(hf s (interior_subset hs)).deriv]
    exact hg s (interior_subset hs)

theorem curvature_estimate {m : ℝ} {R : Resid} {x t : ℝ} (ht : 0 ≤ t) (i : ℤ)
    (h₀ : R (x,0) i ≤ 0) (h₁ : partialT R (x,0) = 0)
    (ha : ∀ s ∈ Set.Icc 0 t, AnalyticAt ℝ R (x,s))
    (h₂ : ∀ s ∈ Set.Icc 0 t, partialT (partialT R) (x,s) i ≤ -2*m) :
    R (x,t) i ≤ -m*t^2 := by
  let f := fun s : ℝ => R (x,s) i + m*s^2
  let g := fun s : ℝ => partialT R (x,s) i + 2*m*s
  let ev := (evalCLM ℝ i : Space ℝ →L[ℝ] ℝ)
  have hg (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      HasDerivAt g (partialT (partialT R) (x,s) i + 2*m) s := by
    have hh := (ev.hasFDerivAt.comp_hasDerivAt s (partial_deriv (partial_reg (ha s hs)))).add
      ((hasDerivAt_id' s).const_mul (2*m))
    rw [mul_one] at hh
    exact hh
  have hf (s : ℝ) (hs : s ∈ Set.Icc 0 t) : HasDerivAt f (g s) s := by
    have hh := (ev.hasFDerivAt.comp_hasDerivAt s (partial_deriv (ha s hs))).add
      (((hasDerivAt_id' s).pow 2).const_mul m)
    norm_num at hh
    rw [← mul_assoc,mul_comm m] at hh
    exact hh
  have hh := derivative_order hg (by intro s hs; linarith [h₂ s hs])
  have hg' (s : ℝ) (hs : s ∈ Set.Icc 0 t) : g s ≤ 0 := by
    have e : g 0 = 0 := by simp [g,h₁]
    exact (hh (Set.left_mem_Icc.mpr ht) hs hs.1).trans_eq e
  have h := derivative_order hf hg' (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  unfold f at h
  linarith


theorem strict_uniform {R : Resid} {m : ℝ} (hm : 0 < m)
    (ha : ∀ x ∈ band, AnalyticAt ℝ R (x,0))
    (h₀ : ∀ x ∈ band, ∀ i, R (x,0) i ≤ 0)
    (h₁ : ∀ x ∈ band, partialT R (x,0) = 0)
    (h₂ : ∀ x ∈ band, ∀ i, partialT (partialT R) (x,0) i ≤ -4*m ∨
      (i = 0 ∧ R (x,0) 0 < 0)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ band, ∀ i, R (x,t) i ≤ -m*t^2 := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ band, x ∈ band → 0 ≤ t → ∀ i, R (x,t) i ≤ -m*t^2 := by
    apply tube isCompact_Icc
    intro x hx
    let A := partialT (partialT R)
    have hnear : ∀ᶠ p in 𝓝 (x,(0:ℝ)), ∀ i, A (x,0) i ≤ -4*m → A p i ≤ -2*m := by
      have hh : ContinuousAt A (x,0) := (partial_reg (partial_reg (ha x hx))).continuousAt
      filter_upwards [hh.eventually (Metric.ball_mem_nhds _ hm)]
        with p hp i hi
      have hi' := (dist_coe_le_dist (f := A p) (g := A (x,0)) i).trans_lt (Metric.mem_ball.mp hp)
      rw [Real.dist_eq,abs_lt] at hi'
      linarith
    have hstrict : ∀ᶠ p in 𝓝 (x,(0:ℝ)), R (x,0) 0 < 0 → R p 0 ≤ -m*p.2^2 := by
      by_cases hh : R (x,0) 0 < 0
      · have hc : ContinuousAt (fun p => R p 0) (x,0) :=
          (evalCLM ℝ 0 : Space ℝ →L[ℝ] ℝ).continuous.continuousAt.comp (ha x hx).continuousAt
        have hd : ContinuousAt (fun p : ℝ × ℝ => -m*p.2^2) (x,0) := by fun_prop
        exact (hc.eventually_lt hd (by simpa using hh)).mono fun _ h _ => h.le
      exact Eventually.of_forall fun _ h => (hh h).elim
    have hg : ∀ᶠ p in 𝓝 (x,(0:ℝ)), p.1 ∈ band →
        0 ≤ p.2 → ∀ i, R p i ≤ -m*p.2^2 := by
      filter_upwards [tube_segment (P := fun y s => AnalyticAt ℝ R (y,s))
        (ha x hx).eventually_analyticAt,tube_segment (P := fun y s => ∀ i, A (x,0) i ≤ -4*m →
          A (y,s) i ≤ -2*m) hnear,hstrict] with p ha' hnear' hstrict' hp ht i
      by_cases h : A (x,0) i ≤ -4*m
      · exact curvature_estimate ht i (h₀ _ hp i) (h₁ _ hp) ha' (fun s hs => hnear' s hs i h)
      obtain ⟨rfl,hneg⟩ := (h₂ x hx i).resolve_left h
      exact hstrict' hneg
    exact hg
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with t ht ht' x hx
  exact ht x hx hx (le_of_lt ht')

end Crystal
