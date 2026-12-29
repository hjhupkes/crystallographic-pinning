import Crystal.Direction

/-! A bound on the central portion of a balanced minimizing front. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology
variable {M : Frame} {u : ℤ → ℝ} {d : ℝ}

theorem Minimum.total (h : Minimum M d u) (hd : 0 < d) :
    (∑' i, cost M d u i) ≤ (2*(|(M.p:ℝ)|+|(M.q:ℝ)|)+1)*d := by
  have hl : Tendsto balancedStep atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0:ℤ)] with i hi
    simp [balancedStep,hi]
  have hr : Tendsto balancedStep atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℤ)] with i hi
    simp [balancedStep,hi.not_ge]
  apply le_trans (h.minimal _ balanced_step_crossing.1 balanced_step_crossing.2.1
    hl hr (cost_step M d))
  let k := |M.p| + |M.q|
  have hk : 0 ≤ k := by unfold k; positivity
  rw [tsum_eq_sum (s := Finset.Icc (-k) k)]
  · refine (Finset.sum_le_sum (g := fun _ => d) ?_).trans ?_
    · intro i _
      unfold cost balancedWell bond balancedStep
      split_ifs <;> linarith
    have he : ((Finset.Icc (-k) k).card:ℝ) = (k:ℝ)+1-(-k:ℝ) := by
      exact_mod_cast Int.card_Icc_of_le (a := -k) (b := k) (by omega)
    rw [Finset.sum_const,nsmul_eq_mul,he]
    unfold k
    push_cast
    exact le_of_eq (by ring)
  intro n hn
  simp only [Finset.mem_Icc,k] at hn
  have h1 := le_abs_self M.p
  have h2 := le_abs_self M.q
  have h3 := neg_le_abs M.p
  have h4 := neg_le_abs M.q
  rcases le_or_gt n 0 with h|h
  · simp [cost,bond,balancedStep,h,show n+M.p ≤ 0 by omega,show n+M.q ≤ 0 by omega,balancedWell]
  · simp [cost,bond,balancedStep,not_le.mpr h,show ¬ n+M.p ≤ 0 by omega,
      show ¬ n+M.q ≤ 0 by omega,balancedWell]

theorem Minimum.central (h : Minimum M d u) (hd : 0 < d) {i j : ℤ}
    (hi : 1/4 ≤ u i) (hj : u j ≤ 3/4) :
    ((j:ℝ) - i)/1024 ≤ (2*(|(M.p:ℝ)|+|(M.q:ℝ)|)+1)*d := by
  have hh (n : ℤ) (hn : n ∈ Finset.Icc i j) : 1/1024 ≤ cost M d u n := by
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hn
    have h₁ : 1/4 ≤ u n := hi.trans (h.mono hl)
    have h₂ : u n ≤ 3/4 := (h.mono hr).trans hj
    have h₃ : 1/16 ≤ (u n)^2 := by nlinarith
    have h₄ : 1/16 ≤ (1-u n)^2 := by nlinarith
    unfold cost bond balancedWell
    linarith only [mul_le_mul h₃ h₄ (by norm_num) (sq_nonneg _),
      mul_nonneg (half_pos hd).le (sq_nonneg (u (n+M.p)-u n)),
      mul_nonneg (half_pos hd).le (sq_nonneg (u (n+M.q)-u n))]
  refine le_trans ?_ ((Finset.sum_le_sum hh).trans
    ((h.finite.sum_le_tsum _ (fun n _ => cost_nonneg hd.le M u n)).trans (h.total hd)))
  rw [Finset.sum_const,nsmul_eq_mul,Int.card_Icc]
  have he : (j:ℝ) - i ≤ ((j+1-i).toNat:ℝ) := by exact_mod_cast (show j-i ≤ ((j+1-i).toNat:ℤ) by omega)
  linarith


def approx (x : ℝ) (n : ℕ) := (⌊((n:ℝ)+1)*x⌋:ℝ)/((n:ℝ)+1)

theorem approx_lim (x : ℝ) : Tendsto (approx x) atTop (𝓝 x) := by
  have hh := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n : ℕ => x - 1/((n:ℝ)+1)) (h := fun _ => x)
    (by simpa using (tendsto_const_nhds (x := x)).sub hh) tendsto_const_nhds
  · intro n
    unfold approx
    rw [le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
    linarith [Int.lt_floor_add_one (((n:ℝ)+1)*x)]
  intro n
  unfold approx
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact Int.floor_le _

theorem floor_bound {N : ℝ} (hn : 1 ≤ N) (x : ℝ) :
    |(⌊N*x⌋:ℝ)| ≤ N*(|x|+1) := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (N*x), Int.lt_floor_add_one (N*x),
    mul_le_mul_of_nonneg_left (le_abs_self x) (show 0 ≤ N by linarith),
    mul_le_mul_of_nonneg_left (neg_le_abs x) (show 0 ≤ N by linarith)]

theorem approximants (x y : ℝ) (hd : 0 < d) :
    ∃ T : ℝ, ∀ n : ℕ, ∃ φ, Wave (approx x n) (approx y n) (1/2) d φ ∧
      φ (-T) ≤ 1/4 ∧ 3/4 ≤ φ T := by
  let B := (2*(|x|+1+(|y|+1))+1)*d
  let T := 1024*B + 3
  refine ⟨T,fun n => ?_⟩
  let N := (n:ℝ)+1
  have hn : 1 ≤ N := by unfold N; simp
  have hp : 0 < N := by linarith
  let M : Frame := ⟨⌊N*x⌋,⌊N*y⌋,0,0⟩
  obtain ⟨u,h⟩ := exists_minimum M hd.le
  obtain ⟨k,hk⟩ := eventually_atBot.mp (h.left.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  obtain ⟨l,hl⟩ := (h.right.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1))).exists
  obtain ⟨j,hj,hmin⟩ := Int.exists_least_of_bdd (P := fun i => 1/2 ≤ u i)
    ⟨k,fun i hi => le_of_not_ge fun h' => (hk i h').not_ge hi⟩ ⟨l,hl.le⟩
  have hj' : u (j-1) < 1/2 := lt_of_not_ge fun h' => by have := hmin _ h'; omega
  have hf : Front M (1/2) d u := ⟨⟨h.range,h.mono,h.stationary hd.le⟩,h.left,h.right⟩
  have hw : Wave M.p M.q (1/2) d (fun t => u ⌊t⌋) := by
    refine ⟨fun _ => hf.range _,h.mono.comp Int.floor_mono,h.left.comp ?_,h.right.comp ?_,?_⟩
    · apply tendsto_atBot.mpr
      intro i
      filter_upwards [eventually_le_atBot (i:ℝ)] with t ht
      simpa using Int.floor_mono ht
    · exact tendsto_atTop.mpr fun i => (eventually_ge_atTop (i:ℝ)).mono fun _ ht => Int.le_floor.mpr ht
    · intro t
      simp only [Int.floor_add_intCast,Int.floor_sub_intCast]
      exact hf.eq ⌊t⌋
  have hwt : Wave M.p M.q (1/2) d (fun t => u ⌊(j:ℝ)+t⌋) := by
    refine ⟨fun _ => hf.range _,fun _ _ h' => h.mono (Int.floor_mono (by linarith)),
      hw.left.comp (tendsto_atBot_add_const_left _ _ tendsto_id),
      hw.right.comp (tendsto_atTop_add_const_left _ _ tendsto_id),?_⟩
    intro t
    simpa only [add_assoc,add_sub_assoc] using hw.eq (j+t)
  have he : (2*(|(M.p:ℝ)|+|(M.q:ℝ)|)+1)*d ≤ N*B := by
    unfold B M
    dsimp only
    rw [← mul_assoc N]
    apply mul_le_mul_of_nonneg_right _ hd.le
    linarith [floor_bound hn x,floor_bound hn y]
  refine ⟨fun t => u ⌊(j:ℝ)+N*t⌋,?_,?_,?_⟩
  · simpa only [approx,div_eq_inv_mul,M,N,inv_inv] using hwt.scale (inv_pos.mpr hp)
  · by_contra! h'
    have hh := (h.central hd h'.le (show u (j-1) ≤ 3/4 by linarith)).trans he
    push_cast at hh
    have hh' := Int.floor_le ((j:ℝ)+N*(-T))
    unfold T at hh hh'
    linarith
  · by_contra! h'
    have hh := (h.central hd (show 1/4 ≤ u j by linarith) h'.le).trans he
    have hh' := Int.lt_floor_add_one ((j:ℝ)+N*T)
    unfold T at hh hh'
    linarith

end Crystal
