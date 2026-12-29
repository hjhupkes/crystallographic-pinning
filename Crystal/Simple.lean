import Crystal.Strict

/-! Simplicity and strict positivity at the upper endpoint. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology
variable {M : Frame} {a d : ℝ} {u : ℤ → ℝ} {v V : Space ℝ}

theorem spread_image (hm : M.unimodular) (hd : 0 < d)
    (h : ∀ i, 0 ≤ lin M d V v i) {n : ℤ} (hn : 0 < lin M d V v n) (F : Finset ℤ) :
    ∃ y : Space ℝ, (∀ i, 0 ≤ lin M d V y i) ∧ ∀ i ∈ F, 0 < lin M d V y i := by
  let L := lin M d V
  let P := fun i : ℤ => ∃ y : Space ℝ, (∀ k, 0 ≤ L y k) ∧ 0 < L y i
  have step (i : ℤ) (hi : P i) : P (i+M.p) ∧ P (i-M.p) ∧ P (i+M.q) ∧ P (i-M.q) := by
    obtain ⟨y,hy,hyi⟩ := hi
    let z := L y + (4*d+‖V‖) • y
    let S := fun k : ℤ => L y (k+M.p) + L y (k-M.p) + L y (k+M.q) + L y (k-M.q)
    have aux (k : ℤ) : d*S k ≤ L z k := by
      unfold z
      rw [map_add,map_smul]
      change _ ≤ lin M d V (L y) k + (4*d+‖V‖)*L y k
      rw [lin_apply]
      have hV : 0 ≤ V k + ‖V‖ := by have h₁ := V.norm_coe_le_norm k; rw [Real.norm_eq_abs] at h₁; linarith [(abs_le.mp h₁).1]
      unfold S
      linarith only [mul_nonneg hV (hy k)]
    have hz (k : ℤ) : 0 ≤ L z k :=
      le_trans (mul_nonneg hd.le (add_nonneg (add_nonneg (add_nonneg (hy _) (hy _))
        (hy _)) (hy _))) (aux k)
    have hp (k : ℤ) (hk : 0 < S k) : P k := ⟨z,hz,(mul_pos hd hk).trans_le (aux k)⟩
    refine ⟨hp _ ?_,hp _ ?_,hp _ ?_,hp _ ?_⟩
    · unfold S
      rw [add_sub_cancel_right]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (hy _) hyi) (hy _)) (hy _)
    · unfold S
      rw [sub_add_cancel]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg hyi (hy _)) (hy _)) (hy _)
    · unfold S
      rw [add_sub_cancel_right]
      exact add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg (hy _) (hy _)) (hy _)) hyi
    · unfold S
      rw [sub_add_cancel]
      exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
        (add_nonneg (hy _) (hy _)) hyi) (hy _)
  have hall := propagate hm step (n := n) ⟨v,h,hn⟩
  induction F using Finset.induction_on with
  | empty => exact ⟨v,h,by simp⟩
  | @insert i F _ ih =>
    obtain ⟨x,hx,hx'⟩ := ih
    obtain ⟨y,hy,hy'⟩ := hall i
    refine ⟨x+y,fun k => ?_,fun k hk => ?_⟩
    · rw [map_add]
      exact add_nonneg (hx k) (hy k)
    · rw [map_add]
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact add_pos_of_nonneg_of_pos (hx _) hy'
      · exact add_pos_of_pos_of_nonneg (hx' k hk) (hy k)

theorem Front.image_zero (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d)
    (hv : ∀ i, 0 ≤ lin M d (reactionDeriv a h.bundle) v i) :
    lin M d (reactionDeriv a h.bundle) v = 0 := by
  let V := reactionDeriv a h.bundle
  let L := lin M d V
  apply BoundedContinuousFunction.ext
  intro n
  apply le_antisymm _ (hv n)
  by_contra! hn
  obtain ⟨c,hc,hV⟩ := h.tail_potential ha
  let F := (eventually_cofinite.mp hV).toFinset
  obtain ⟨y,hy,hy'⟩ := spread_image hm hd hv (n := n) hn F
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ∀ k ∈ F, t*(V k+c) < L y k := by
    rw [eventually_all_finset]
    intro k hk
    have hh : Continuous fun t : ℝ => t*(V k+c) := by fun_prop
    exact (hh.tendsto 0).eventually (gt_mem_nhds (by rw [zero_mul]; exact hy' k hk))
  obtain ⟨t,ht',ht₁⟩ := ((eventually_mem_nhdsWithin (a := 0) (s := Set.Ioi (0:ℝ))).and
    (ht.filter_mono nhdsWithin_le_nhds)).exists
  have hp : 0 < t := ht'
  apply h.no_strict hm hd ha he (v := y-t • (1 : Space ℝ)) (mul_pos hp hc)
  intro k
  rw [map_sub,map_smul]
  change _ ≤ L y k - t * lin M d V 1 k
  rw [lin_apply]
  change _ ≤ L y k - t * (d*(1+1+1+1-4*1)+V k*1)
  by_cases hk : k ∈ F
  · linarith only [ht₁ k hk]
  · have hh : V k ≤ -c := by simpa [F,V] using hk
    have hk' : 0 ≤ L y k := hy k
    linarith only [hk',mul_le_mul_of_nonneg_left hh hp.le]


def modulus (w : Space ℝ) : Space ℝ :=
  ofNormedAddCommGroup (fun i => |w i|) continuous_of_discreteTopology ‖w‖
    (fun i => by simpa [Real.norm_eq_abs] using w.norm_coe_le_norm i)

theorem modulus_nonneg (hd : 0 < d) (hv : lin M d V v = 0) :
    ∀ i, 0 ≤ lin M d V (modulus v) i := by
  intro i
  have hh : lin M d V v i = 0 := by rw [hv]; rfl
  rw [lin_apply] at hh ⊢
  change 0 ≤ d*(|v (i+M.p)| + |v (i-M.p)| + |v (i+M.q)| + |v (i-M.q)| - 4*|v i|) + V i*|v i|
  rcases le_total 0 (v i) with hi|hi
  · rw [abs_of_nonneg hi]
    linarith only [hh,mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_abs_self (v (i+M.p)))
      (le_abs_self (v (i-M.p)))) (add_le_add (le_abs_self (v (i+M.q)))
      (le_abs_self (v (i-M.q))))) hd.le]
  · rw [abs_of_nonpos hi]
    linarith only [hh,mul_le_mul_of_nonneg_left (add_le_add (add_le_add (neg_le_abs (v (i+M.p)))
      (neg_le_abs (v (i-M.p)))) (add_le_add (neg_le_abs (v (i+M.q)))
      (neg_le_abs (v (i-M.q))))) hd.le]

theorem kernel_touch (hm : M.unimodular) (hd : 0 < d)
    (hv : lin M d V v = 0) (hn : ∀ i, 0 ≤ v i) {n : ℤ} (hz : v n = 0) : v = 0 := by
  have step (i : ℤ) (hi : v i = 0) :
      v (i+M.p) = 0 ∧ v (i-M.p) = 0 ∧ v (i+M.q) = 0 ∧ v (i-M.q) = 0 := by
    have hh : lin M d V v i = 0 := by rw [hv]; rfl
    rw [lin_apply,hi,mul_zero,mul_zero,sub_zero,add_zero] at hh
    have hh' := (mul_eq_zero.mp hh).resolve_left hd.ne'
    have h₁ := hn (i+M.p)
    have h₂ := hn (i-M.p)
    have h₃ := hn (i+M.q)
    have h₄ := hn (i-M.q)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact BoundedContinuousFunction.ext (propagate (P := fun i => v i = 0) hm step hz)

theorem Front.positive_kernel (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) :
    ∃ z : Space ℝ, (∀ i, 0 < z i) ∧ lin M d (reactionDeriv a h.bundle) z = 0 := by
  obtain ⟨w,hw,hw'⟩ := h.edge_kernel hm hd ha he
  have hh := h.image_zero hm hd ha he (modulus_nonneg hd hw')
  have hp (i : ℤ) : 0 ≤ modulus w i := abs_nonneg _
  refine ⟨modulus w,fun i => (hp i).lt_of_ne fun e => hw ?_,hh⟩
  have hh' := kernel_touch hm hd hh hp e.symm
  apply BoundedContinuousFunction.ext
  intro k
  apply abs_eq_zero.mp
  change modulus w k = 0
  rw [hh']
  rfl

theorem Front.simple_kernel (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d)
    (hv : lin M d (reactionDeriv a h.bundle) v = 0) (hz : v 0 = 0) : v = 0 := by
  have hh := h.image_zero hm hd ha he (modulus_nonneg hd hv)
  have heq := kernel_touch hm hd hh (fun i => abs_nonneg (v i))
    (n := 0) (show |v 0| = 0 by rw [hz,abs_zero])
  apply BoundedContinuousFunction.ext
  intro i
  apply abs_eq_zero.mp
  change modulus v i = 0
  rw [heq]
  rfl

end Crystal
