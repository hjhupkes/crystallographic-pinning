import Crystal.Minimum

set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology
variable {M : Frame} {u : ℤ → ℝ} {d : ℝ}

theorem bond_change (p : ℤ) (d : ℝ) (u : ℤ → ℝ) (k : ℤ) (t : ℝ) :
    HasSum (fun n => bond p d (Function.update u k t) n - bond p d u n)
      (bondAt p d u k t - bondAt p d u k (u k)) := by
  by_cases hp : p = 0
  · subst p
    simp [bond,bondAt]
  have hs (j : ℤ) (he : j ∉ ({k-p,k} : Finset ℤ)) :
      bond p d (Function.update u k t) j - bond p d u j = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [bond, Function.update_of_ne (show j+p ≠ k by omega),
      Function.update_of_ne (show j ≠ k by omega), sub_self]
  convert hasSum_sum_of_ne_finset_zero hs using 1
  case convert_2 => infer_instance
  rw [Finset.sum_pair (show k-p ≠ k by omega)]
  simp only [bondAt, ite_eq_right hp, bond, sub_add_cancel, Function.update_self,
    Function.update_of_ne (show k-p ≠ k by omega), Function.update_of_ne (show k+p ≠ k by omega)]
  ring

theorem cost_change (M : Frame) (d : ℝ) (u : ℤ → ℝ) (k : ℤ) (t : ℝ) :
    HasSum (fun n => cost M d (Function.update u k t) n - cost M d u n)
      (localCost M d u k t - localCost M d u k (u k)) := by
  have hw : HasSum (fun n => balancedWell (Function.update u k t n) - balancedWell (u n))
      (balancedWell t - balancedWell (u k)) := by
    convert hasSum_single k (f := fun n => balancedWell (Function.update u k t n) - balancedWell (u n))
      (fun j hj => by simp [Function.update_of_ne hj]) using 1
    simp
  convert ((bond_change M.p d u k t).add (bond_change M.q d u k t)).add hw using 1
  · funext n
    unfold cost
    ring
  · simp only [localCost,balanced_well_potential_identity]
    ring

theorem Minimum.single (h : Minimum M d u) (k : ℤ) :
    IsMinOn (localCost M d u k) (Set.Icc (u (k-1)) (u (k+1))) (u k) := by
  intro t ht
  change u (k-1) ≤ t ∧ t ≤ u (k+1) at ht
  let v := Function.update u k t
  have hm : Monotone v := by
    apply monotone_int_of_le_succ
    intro i
    by_cases hi : i = k
    · subst i
      simpa only [v, Function.update_self,Function.update_of_ne (show k+1 ≠ k by omega)]
        using ht.2
    by_cases hi' : i+1 = k
    · rw [show i = k-1 by omega]
      simpa only [v, sub_add_cancel, Function.update_self,
        Function.update_of_ne (show k-1 ≠ k by omega)] using ht.1
    simp only [v,Function.update_of_ne hi,Function.update_of_ne hi']
    exact h.mono (by omega)
  have hr (i : ℤ) : 0 ≤ v i ∧ v i ≤ 1 := by
    by_cases he : i=k
    · simpa [he,v] using And.intro ((h.range (k-1)).1.trans ht.1)
        (ht.2.trans (h.range (k+1)).2)
    simpa [v,he] using h.range i
  have hl : Tendsto v atBot (𝓝 0) := h.left.congr'
    (eventually_atBot.mpr ⟨k-1,fun i hi => by simp [v,show i ≠ k by omega]⟩)
  have ht' : Tendsto v atTop (𝓝 1) := h.right.congr'
    (eventually_atTop.mpr ⟨k+1,fun i hi => by simp [v,show i ≠ k by omega]⟩)
  have he : HasSum (cost M d v)
      (localCost M d u k t - localCost M d u k (u k) + ∑' i, cost M d u i) := by
    simpa only [sub_add_cancel] using (cost_change M d u k t).add h.finite.hasSum
  have hm' := h.minimal v hr hm hl ht' he.summable
  rw [he.tsum_eq] at hm'
  change localCost M d u k (u k) ≤ localCost M d u k t
  linarith only [hm']

theorem Minimum.direction (h : Minimum M d u) (k : ℤ)
    {t : ℝ} (ht : t ∈ Set.Icc (u (k-1)) (u (k+1))) :
    0 ≤ (t-u k) * (-normal M.p M.q (1/2) d u k) := by
  have hh : u k ∈ Set.Icc (u (k-1)) (u (k+1)) :=
    ⟨h.mono (by omega),h.mono (by omega)⟩
  have hseg : segment ℝ (u k) (u k + (t-u k)) ⊆ Set.Icc (u (k-1)) (u (k+1)) := by
    rw [add_sub_cancel]
    exact (convex_Icc _ _).segment_subset hh ht
  exact (h.single k).isLocalMinOn.hasFDerivWithinAt_nonneg
    (localCost_deriv M d u k).hasFDerivAt.hasFDerivWithinAt
    (mem_posTangentConeAt_of_segment_subset hseg)

/-- Along a plateau of a monotone sequence the residual is nondecreasing. -/
theorem plateau (M : Frame) (hd : 0 ≤ d) (hu : Monotone u) {i j : ℤ}
    (hij : i ≤ j) (he : u i = u j) :
    normal M.p M.q (1/2) d u i ≤ normal M.p M.q (1/2) d u j := by
  unfold normal
  rw [he]
  gcongr <;> apply hu <;> omega

theorem Minimum.stationary (h : Minimum M d u) (hd : 0 ≤ d) (k : ℤ) :
    normal M.p M.q (1/2) d u k = 0 := by
  apply le_antisymm
  · rcases (h.range k).2.eq_or_lt with he|hl
    · unfold normal
      rw [he]
      have hs : u (k+M.p) + u (k-M.p) + u (k+M.q) + u (k-M.q) - 4*1 ≤ 0 := by
        linarith only [(h.range (k+M.p)).2,(h.range (k-M.p)).2,
          (h.range (k+M.q)).2,(h.range (k-M.q)).2]
      simpa [f] using mul_nonpos_of_nonneg_of_nonpos hd hs
    obtain ⟨b,hb⟩ := eventually_atTop.mp (h.right.eventually (lt_mem_nhds hl))
    obtain ⟨j,hj,hmax⟩ := Int.exists_greatest_of_bdd (P := fun i => u i = u k)
      ⟨b,fun i hi => le_of_not_ge fun hbi => (hb i hbi).ne hi.symm⟩ ⟨k,rfl⟩
    have hg : u j < u (j+1) := by
      refine lt_of_le_of_ne (h.mono (by omega)) fun he => ?_
      have := hmax (j+1) (he.symm.trans hj)
      omega
    have hdir := h.direction j (t := u (j+1)) ⟨h.mono (by omega),le_rfl⟩
    exact (plateau M hd h.mono (hmax k rfl) hj.symm).trans
      (neg_nonneg.mp (nonneg_of_mul_nonneg_right hdir (sub_pos.mpr hg)))
  · rcases (h.range k).1.eq_or_lt with he|hl
    · unfold normal
      rw [← he]
      have hs : 0 ≤ u (k+M.p) + u (k-M.p) + u (k+M.q) + u (k-M.q) - 4*0 := by
        linarith only [(h.range (k+M.p)).1,(h.range (k-M.p)).1,
          (h.range (k+M.q)).1,(h.range (k-M.q)).1]
      simpa [f] using mul_nonneg hd hs
    obtain ⟨b,hb⟩ := eventually_atBot.mp (h.left.eventually (gt_mem_nhds hl))
    obtain ⟨j,hj,hmin⟩ := Int.exists_least_of_bdd (P := fun i => u i = u k)
      ⟨b,fun i hi => le_of_not_ge fun hbi => (hb i hbi).ne hi⟩ ⟨k,rfl⟩
    have hg : u (j-1) < u j := by
      refine lt_of_le_of_ne (h.mono (by omega)) fun he => ?_
      have := hmin (j-1) (he.trans hj)
      omega
    have hdir := h.direction j (t := u (j-1)) ⟨le_rfl,h.mono (by omega)⟩
    rw [mul_neg, ← neg_mul, neg_sub] at hdir
    exact (nonneg_of_mul_nonneg_right hdir (sub_pos.mpr hg)).trans
      (plateau M hd h.mono (hmin k rfl) hj)

/-- Every pair of integer jumps has a stationary balanced front. -/
theorem balanced_front (M : Frame) (hd : 0 < d) :
    ∃ u, Front M (1/2) d u := by
  obtain ⟨u,h⟩ := exists_minimum M hd.le
  exact ⟨u,⟨h.range,h.mono,h.stationary hd.le⟩,h.left,h.right⟩

end Crystal
