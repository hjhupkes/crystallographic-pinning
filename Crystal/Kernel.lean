import Crystal.Nearby

set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology
variable {M : Frame} {a d : ℝ} {u : ℤ → ℝ}

theorem Front.split (h : Front M a d u) (hd : 0 < d) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    ∃ S : Space ℝ →L[ℝ] Space ℝ, S.IsInvertible ∧
      (lin M d (reactionDeriv a h.bundle) - S).toLinearMap.HasFiniteRange := by
  let c := min a (1-a)/2
  have hc : 0 < c := div_pos (lt_min ha.1 (sub_pos.mpr ha.2)) (by norm_num)
  have hc₁ : c < a := by unfold c; linarith [min_le_left a (1-a),ha.1]
  have hc₂ : a < 1-c := by unfold c; linarith [min_le_right a (1-a),ha.2]
  apply lin_split M d (4*d+1) _ (b := 1-c) (by linarith)
  · rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_pos hd,abs_of_pos (by linarith)]
    linarith
  have hcont : Continuous fun x => |f' a x + (4*d+1) - 4*d| := by unfold f'; fun_prop
  have h₀ : |f' a 0 + (4*d+1) - 4*d| < 1-c := by
    unfold f'
    rw [abs_lt]
    constructor <;> linarith [ha.1,ha.2]
  have h₁ : |f' a 1 + (4*d+1) - 4*d| < 1-c := by
    unfold f'
    rw [abs_lt]
    constructor <;> linarith [ha.1,ha.2]
  simp only [reactionDeriv_real,Real.norm_eq_abs]
  rw [Int.cofinite_eq,eventually_sup]
  constructor
  · exact (((hcont.tendsto 0).comp h.left).eventually (gt_mem_nhds h₀)).mono fun _ e => e.le
  · exact (((hcont.tendsto 1).comp h.right).eventually (gt_mem_nhds h₁)).mono fun _ e => e.le

theorem Front.as_zero (h : Front M a d u) : equation M d h.bundle a = 0 := by
  apply BoundedContinuousFunction.ext
  intro i
  rw [equation_apply]
  exact h.eq i

/-- Lemma 4.4. The solution curve is continuous throughout a single
interval. The same interval works for the discrete profile condition. -/
theorem continuation_interval {U : Space ℝ} (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hu : equation M d U a = 0)
    (hi : (lin M d (reactionDeriv a U)).IsInvertible) :
    ∃ r : ℝ, 0 < r ∧ ∃ V : ℝ → Space ℝ, V a = U ∧ ContinuousOn V (Metric.ball a r) ∧
      ∀ b ∈ Metric.ball a r, equation M d (V b) b = 0 ∧
        (Front M a d U → Front M b d (V b)) := by
  obtain ⟨V,h₀,hreg,hZ⟩ := continue_parameter hu hi
  have hf : ∀ᶠ b in 𝓝 a, Front M a d U → Front M b d (V b) := by
    by_cases h : Front M a d U
    · have hV : Tendsto V (𝓝 a) (𝓝 h.bundle) := by
        have ht := hreg.continuousAt.tendsto
        rw [h₀] at ht
        exact ht
      filter_upwards [h.nearby hm hd ha (A := id) tendsto_id hV,hZ] with b hb hz _
      exact hb hz
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨r,hr,ht⟩ := Metric.eventually_nhds_iff.mp
    (hreg.eventually_analyticAt.and (hZ.and hf))
  exact ⟨r,hr,V,h₀,fun b hb => (ht hb).1.continuousAt.continuousWithinAt,fun b hb => (ht hb).2⟩

theorem Front.edge_kernel (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) :
    ∃ v : Space ℝ, v ≠ 0 ∧ lin M d (reactionDeriv a h.bundle) v = 0 := by
  obtain ⟨S,hS,hK⟩ := h.split hd ha
  by_contra! hn
  have hi : Function.Injective (lin M d (reactionDeriv a h.bundle)) := by
    intro x y heq
    by_contra hne
    exact hn (x-y) (sub_ne_zero.mpr hne) (by rw [map_sub,heq,sub_self])
  obtain ⟨r,hr,V,_,_,hv⟩ := continuation_interval hm hd ha h.as_zero (finite_inverse hS hK hi)
  have hc : ∀ᶠ b in 𝓝 a, b ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhds ha.1 ha.2
  obtain ⟨b,hb,hb',hz⟩ := ((eventually_mem_nhdsWithin (a := a) (s := Set.Ioi a)).and
    ((hc.and (Metric.ball_mem_nhds a hr)).filter_mono nhdsWithin_le_nhds)).exists
  have hh : b ≤ edge M d := ((hv b hz).2 h).le_edge ⟨hb'.1.le,hb'.2.le⟩
  exact (show a < b from hb).not_ge (he.symm ▸ hh)

end Crystal
