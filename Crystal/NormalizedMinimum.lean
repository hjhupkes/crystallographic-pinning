import Crystal.WidthBound

/-! The normalized minimum and the size of its central region in Lemma A.3. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology
variable {d : ℝ} {M : Frame} {u : ℤ → ℝ}

theorem Minimum.shift (h : Minimum M d u) (j : ℤ) :
    Minimum M d (fun i => u (i+j)) := by
  have he : cost M d (fun i => u (i+j)) = fun i => cost M d u (i+j) := by
    funext i
    simp only [cost,bond,show i+M.p+j=i+j+M.p by omega,show i+M.q+j=i+j+M.q by omega]
  refine ⟨fun _ => h.range _, fun _ _ e => h.mono (add_le_add_left e _),
    h.left.comp (tendsto_atBot_add_const_right atBot j tendsto_id),
    h.right.comp (tendsto_atTop_add_const_right atTop j tendsto_id),?_,?_⟩
  · rw [he]
    exact (Equiv.addRight j).summable_iff.mpr h.finite
  · rw [he]
    exact fun v hr hm hl hh hf => ((Equiv.addRight j).tsum_eq (cost M d u)).trans_le
      (h.minimal v hr hm hl hh hf)

theorem normalized_minimum (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : Frame, ∃ u J, Minimum M d u ∧ u 0 ≤ 1/2 ∧ 1/2 ≤ u 1 ∧
      (∀ i, i ∈ (J : Finset ℤ) ↔ 1/4 ≤ u i ∧ u i ≤ 3/4) ∧
      (J.card:ℝ) ≤ C * (1+|(M.p:ℝ)|+|(M.q:ℝ)|) := by
  refine ⟨2048*d,by positivity,?_⟩
  intro M
  obtain ⟨v,hv⟩ := exists_minimum M hd.le
  obtain ⟨j,hj,hj'⟩ := balanced_connection_crossing hv.left hv.right
  let u := fun i => v (i+j)
  have hu : Minimum M d u := hv.shift j
  obtain ⟨l,hl⟩ := (hu.left.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))).exists
  obtain ⟨r,hr⟩ := (hu.right.eventually (lt_mem_nhds (show (3:ℝ)/4<1 by norm_num))).exists
  let J := (Finset.Icc l r).filter (fun i => 1/4 ≤ u i ∧ u i ≤ 3/4)
  have hJ (i) : i ∈ J ↔ 1/4 ≤ u i ∧ u i ≤ 3/4 := by
    rw [Finset.mem_filter]
    refine ⟨And.right,fun h => ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,h⟩⟩
    · exact le_of_not_gt fun e => hl.not_ge (h.1.trans (hu.mono e.le))
    · exact le_of_not_gt fun e => hr.not_ge ((hu.mono e.le).trans h.2)
  refine ⟨u,J,hu,by simpa [u] using hj.le,by simpa [u,add_comm] using hj',hJ,?_⟩
  have hh (n : ℤ) (hn : n ∈ J) : 1/1024 ≤ cost M d u n := by
    obtain ⟨h₁,h₂⟩ := (hJ n).mp hn
    have h₃ : 1/16 ≤ (u n)^2 := by nlinarith
    have h₄ : 1/16 ≤ (1-u n)^2 := by nlinarith
    unfold cost bond balancedWell
    linarith only [mul_le_mul h₃ h₄ (by norm_num) (sq_nonneg _),
      mul_nonneg (half_pos hd).le (sq_nonneg (u (n+M.p)-u n)),
      mul_nonneg (half_pos hd).le (sq_nonneg (u (n+M.q)-u n))]
  have hB := (Finset.sum_le_sum hh).trans
    ((hu.finite.sum_le_tsum _ (fun n _ => cost_nonneg hd.le M u n)).trans (hu.total hd))
  rw [Finset.sum_const,nsmul_eq_mul] at hB
  linarith

end Crystal
