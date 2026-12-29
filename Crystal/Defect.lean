import Crystal.Sign

/-! Strict negativity of the scalar residual from ordered isolation. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology
variable {M : Frame} {a d c : ℝ} {u : ℤ → ℝ} {v V : Space ℝ}

theorem kernel_comparison (hd : 0 < d) (hc : 0 < c)
    (he : lin M d V v = 0) (hn : ∀ i, 0 < v i → V i ≤ -c) :
    ∀ i, v i ≤ 0 := by
  let b := ⨆ j, v j
  have hB : BddAbove (Set.range v) := ⟨‖v‖,by rintro _ ⟨j,rfl⟩; exact v.apply_le_norm j⟩
  have hh (k : ℤ) : v k ≤ b := le_ciSup hB _
  intro i
  by_contra! hi
  have hb := hi.trans_le (hh i)
  have hγ : 0 < 4*d+c := by positivity
  have hmax : b ≤ 4*d*b/(4*d+c) := by
    apply ciSup_le
    intro k
    rcases le_or_gt (v k) 0 with hk|hk
    · exact hk.trans (by positivity)
    have h₀ : lin M d V v k = 0 := by rw [he]; rfl
    rw [lin_apply] at h₀
    apply (le_div_iff₀ hγ).mpr
    linarith only [h₀,mul_le_mul_of_nonneg_right (hn k hk) hk.le,mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (hh (k+M.p)) (hh (k-M.p)))
        (add_le_add (hh (k+M.q)) (hh (k-M.q)))) hd.le]
  linarith only [(le_div_iff₀ hγ).mp hmax,mul_pos hb hc]

theorem Front.phase_left (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) (P : Phase M a d h.bundle)
    (i : ℤ) : ∀ᶠ t in 𝓝[<] (0:ℝ), P.V t i < u i := by
  have hp := (h.phase_tangent hm hd ha he P).1 i
  have hs := P.reg.differentiableAt.hasDerivAt.tendsto_slope_zero_left
  simp only [zero_add,P.origin] at hs
  have hh := ((evalCLM ℝ i : Space ℝ →L[ℝ] ℝ).continuous.tendsto _).comp hs
  filter_upwards [eventually_mem_nhdsWithin,hh.eventually (lt_mem_nhds hp)] with t ht ht'
  change 0 < t⁻¹ * (P.V t i - u i) at ht'
  exact sub_neg.mp (neg_of_mul_pos_right ht' (inv_nonpos.mpr (le_of_lt ht)))

/-- Lemma 3.9. Only sites where the difference is positive need a tail bound. -/
theorem order_from_finite {x y : Space ℝ} (hm : M.unimodular) (hd : 0 < d)
    (hx : ∀ i, normal M.p M.q a d x i = 0) (hy : ∀ i, normal M.p M.q a d y i = 0) (hc : 0 < c)
    {F : Finset ℤ} (hf : F.Nonempty) (ht : ∀ i ∉ F, chord a x y i ≤ -c)
    (ho : ∀ i ∈ F, x i < y i) : ∀ i, x i < y i := by
  have he := chord_lin M a d x y
  have ex : equation M d x a = 0 := by
    ext i
    rw [equation_apply,hx]
    rfl
  have ey : equation M d y a = 0 := by
    ext i
    rw [equation_apply,hy]
    rfl
  rw [ex,ey,sub_zero] at he
  have hw := kernel_comparison hd hc he (fun i hi => ht i fun hmem =>
    (ho i hmem).not_ge (sub_pos.mp hi).le)
  have hle : ∀ i, x i ≤ y i := fun i => sub_nonpos.mp (hw i)
  intro i
  obtain ⟨j,hj⟩ := hf
  exact lt_of_le_of_ne (hle i) fun h =>
    (ho j hj).ne (congrFun (ordered_touch hm hd hx hy hle h) j)

/-- Lemma 4.10. A negative zero gives a strictly lower discrete profile. -/
theorem Front.negative_zero (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) (P : Phase M a d h.bundle) :
    ∀ᶠ t in 𝓝[<] (0:ℝ), P.defect t = 0 →
      Front M a d (P.V t) ∧ ∀ i, P.V t i < u i := by
  have ht : Tendsto P.V (𝓝 0) (𝓝 h.bundle) := by
    simpa [P.origin] using P.reg.continuousAt.tendsto
  obtain ⟨c,hc,F,hF⟩ := h.tail_chord ha
  have hl : ∀ᶠ t in 𝓝[<] (0:ℝ), ∀ i ∈ insert 0 F, P.V t i < u i := by
    rw [eventually_all_finset]
    exact fun i _ => h.phase_left hm hd ha he P i
  have hf := h.nearby hm hd ha tendsto_const_nhds ht
  filter_upwards [hl,((P.defect_eq h.as_zero).and (hf.and (ht.eventually hF))).filter_mono
    nhdsWithin_le_nhds] with t hl' hh hz
  have heq := hh.1
  rw [hz,zero_smul] at heq
  have hp := hh.2.1 heq
  exact ⟨hp,order_from_finite (y := h.bundle) hm hd hp.eq h.eq hc (Finset.insert_nonempty 0 F)
    (fun i hi => hh.2.2 i fun h' => hi (Finset.mem_insert_of_mem h')) hl'⟩

theorem Front.defect_strict (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) (P : Phase M a d h.bundle)
    (hi : OrderedIsolation M a d) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), P.defect t < 0 := by
  have ht : Tendsto P.V (𝓝 0) (𝓝 h.bundle) := by
    simpa [P.origin] using P.reg.continuousAt.tendsto
  rcases P.defect_reg.eventually_eq_zero_or_eventually_ne_zero with hz|hz
  · obtain ⟨δ,hδ,hi'⟩ := hi _ h
    obtain ⟨t,hn,hz',hdist⟩ := ((h.negative_zero hm hd ha he P).and
      ((hz.and (Metric.tendsto_nhds.mp ht δ hδ)).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨hf,hl⟩ := hn hz'
    have hEq := hi' (P.V t) hf (fun i => (hl i).le) (fun i => by
      have hh := (dist_coe_le_dist (f := P.V t) (g := h.bundle) i).trans_lt hdist
      rwa [Real.dist_eq] at hh)
    exact False.elim ((hl 0).ne (congrFun hEq 0))
  · filter_upwards [hz,(h.defect_nonpos hm hd ha he P).filter_mono nhdsWithin_le_nhds]
      with t ht' hle
    exact lt_of_le_of_ne hle ht'

end Crystal
