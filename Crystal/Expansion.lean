import Crystal.Shape

/-! Uniform bounds for the compact phase parametrization in Section 7.2. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology

private theorem segment_bound {t C : ℝ} {f g : Curve} (hc : 0 ≤ C)
    (hf : ∀ s ∈ Set.Icc 0 t, HasDerivAt f (g s) s)
    (hb : ∀ s ∈ Set.Icc 0 t, ‖g s‖ ≤ C) :
    ∀ x ∈ Set.Icc 0 t, ‖f x - f 0‖ ≤ C*t := by
  intro x hx
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hf s hs).hasDerivWithinAt)
    (fun s hs => hb s (Set.Ico_subset_Icc_self hs)) x hx
  rw [sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hx.2 hc)

/-- Integrate a uniform third derivative bound three times on [0,t]. -/
theorem cubic_remainder {R : Resid} {x t C : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ C)
    (ha : ∀ s ∈ Set.Icc 0 t, AnalyticAt ℝ R (x,s))
    (hb : ∀ s ∈ Set.Icc 0 t, ‖partialT (partialT (partialT R)) (x,s)‖ ≤ C) :
    ‖R (x,t) - R (x,0) - t • partialT R (x,0) -
      (t^2/2) • partialT (partialT R) (x,0)‖ ≤ C*t^3 := by
  let A := partialT R (x,0)
  let B := partialT (partialT R) (x,0)
  have h₂ := segment_bound hc
    (fun s hs => partial_deriv (partial_reg (partial_reg (ha s hs)))) hb
  let g : Curve := fun s => partialT R (x,s) - A - s • B
  have hg (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      HasDerivAt g (partialT (partialT R) (x,s) - B) s := by
    have hh := ((partial_deriv (partial_reg (ha s hs))).sub_const A).sub
      ((hasDerivAt_id' s).smul_const B)
    rw [one_smul] at hh
    exact hh
  have h₁ := segment_bound (mul_nonneg hc ht) hg h₂
  have h₀ : g 0 = 0 := by simp [g,A]
  let f : Curve := fun s => R (x,s) - R (x,0) - s • A - (s^2/2) • B
  have hf (s : ℝ) (hs : s ∈ Set.Icc 0 t) : HasDerivAt f (g s) s := by
    have he : HasDerivAt (fun z : ℝ => z^2/2) s s := by
      convert ((hasDerivAt_id' s).pow 2).div_const 2 using 1
      norm_num
    have hh := (((partial_deriv (ha s hs)).sub_const (R (x,0))).sub
      ((hasDerivAt_id' s).smul_const A)).sub (he.smul_const B)
    rw [one_smul] at hh
    exact hh
  have hh := segment_bound (mul_nonneg (mul_nonneg hc ht) ht) hf
    (fun s hs => by simpa only [h₀,sub_zero] using h₁ s hs) t (Set.right_mem_Icc.mpr ht)
  rw [show f 0 = 0 by simp [f],sub_zero,show C*t*t*t=C*t^3 by ring] at hh
  exact hh

/-- Lemma 7.8. The constant works for every x in the compact phase band,
hence simultaneously for every transverse site and translation. -/
theorem uniform_expansion {R : Resid} (h : ∀ x ∈ band, AnalyticAt ℝ R (x,0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ band,
      ‖R (x,t) - R (x,0) - t • partialT R (x,0) -
        (t^2/2) • partialT (partialT R) (x,0)‖ ≤ C*t^3 := by
  let T := partialT (partialT (partialT R))
  have hc : ContinuousOn (fun x => T (x,0)) band := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hh : Tendsto (fun u : ℝ => (u,(0:ℝ))) (𝓝 x) (𝓝 (x,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact (partial_reg (partial_reg (partial_reg (h x hx)))).continuousAt.tendsto.comp hh
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let C := |B|+1
  have hp : 0 < C := by unfold C; positivity
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ band, ∀ s ∈ Set.Icc 0 t,
      AnalyticAt ℝ R (x,s) ∧ ‖T (x,s)‖ ≤ C := by
    apply tube isCompact_Icc
    intro x hx
    apply tube_segment (P := fun x s => AnalyticAt ℝ R (x,s) ∧ ‖T (x,s)‖ ≤ C)
    have ht : ContinuousAt T (x,0) :=
      (partial_reg (partial_reg (partial_reg (h x hx)))).continuousAt
    have hlt : ‖T (x,0)‖ < C := (hB x hx).trans_lt
      ((le_abs_self B).trans_lt (lt_add_one _))
    exact (h x hx).eventually_analyticAt.and
      ((ht.norm.eventually (gt_mem_nhds hlt)).mono fun _ hz => le_of_lt hz)
  refine ⟨C,hp,?_⟩
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with t ht ht' x hx
  exact cubic_remainder (le_of_lt ht') hp.le (fun s hs => (ht x hx s hs).1)
    (fun s hs => (ht x hx s hs).2)

/-- Lemma 7.11. The derivative along the phase is speed times the
derivative in the compact coordinate. All its iterates are bounded. -/
theorem along_bounded {X : Curve} (h : ∀ x ∈ band, AnalyticAt ℝ X x) (j : ℕ) :
    ∃ C : ℝ, ∀ y : ℝ, ‖(along^[j] X) (coord y)‖ ≤ C := by
  have ha (x) (hx : x ∈ band) : AnalyticAt ℝ (along^[j] X) x := by
    induction j with
    | zero => exact h x hx
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact along_reg ih
  obtain ⟨C,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := along^[j] X) (fun x hx => (ha x hx).continuousAt.continuousWithinAt)
  exact ⟨C,fun y => hc _ (coord_mem y)⟩

theorem phase_derivative {X : Curve} (h : ∀ x ∈ band, AnalyticAt ℝ X x) :
    deriv (X ∘ coord) = along X ∘ coord := by
  funext y
  have hh := ((h _ (coord_mem y)).differentiableAt.hasDerivAt.scomp y (coord_deriv y)).deriv
  exact hh

theorem phase_derivatives_bounded {X : Curve} (h : ∀ x ∈ band, AnalyticAt ℝ X x)
    (j : ℕ) : ∃ C : ℝ, ∀ y, ‖(deriv^[j] (X ∘ coord)) y‖ ≤ C := by
  have he : deriv^[j] (X ∘ coord) = (along^[j] X) ∘ coord := by
    induction j generalizing X with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,phase_derivative h]
      exact ih (fun x hx => along_reg (h x hx))
  rw [he]
  exact along_bounded h j

end Crystal
