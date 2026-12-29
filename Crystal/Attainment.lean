import Crystal.Endpoints

/-! Compactness at a fixed direction, with the phase chosen at level 1/4.
Subharmonicity rules out convergence to a front ending at the middle root. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter Function
open scoped Topology
variable {x y a d : ℝ} {u : ℝ → ℝ}

theorem Wave.quarter (h : Wave x y a d u) : ∃ t, u t ≤ 1/4 ∧ 1/4 ≤ u (t+1) := by
  let S := {t | u t ≤ 1/4}
  obtain ⟨l,hl⟩ := (h.left.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))).exists
  obtain ⟨r,hr⟩ := (h.right.eventually (lt_mem_nhds (show (1:ℝ)/4 < 1 by norm_num))).exists
  have hb : BddAbove S := ⟨r,fun t ht => le_of_not_gt fun hrt =>
    hr.not_ge ((h.mono hrt.le).trans ht)⟩
  obtain ⟨t,ht,ht'⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨l,hl.le⟩)
    (show sSup S - 1 < sSup S by linarith)
  refine ⟨t,ht,le_of_not_gt fun hgt => ?_⟩
  linarith [le_csSup hb (show t+1 ∈ S from hgt.le)]

theorem wave_of_quarter (hd : 0 < d) (hn : 0 < x^2+y^2) (ha : 1/2 ≤ a)
    (hr : ∀ t, u t ∈ Set.Icc (0:ℝ) 1) (hm : Monotone u)
    (he : ∀ t, d*(u (t+x)+u (t-x)+u (t+y)+u (t-y)-4*u t) + f a (u t) = 0)
    (hl : u 0 ≤ 1/4) (hh : 1/4 ≤ u 1) : Wave x y a d u := by
  have hb : BddBelow (Set.range u) := ⟨0,by rintro _ ⟨t,rfl⟩; exact (hr t).1⟩
  have ht : BddAbove (Set.range u) := ⟨1,by rintro _ ⟨t,rfl⟩; exact (hr t).2⟩
  have h₀ := tendsto_atBot_ciInf hm hb
  have h₁ := tendsto_atTop_ciSup hm ht
  have hleft := pass_residual (A := fun _ => a) tendsto_const_nhds
    (h₀.comp (tendsto_atBot_add_const_right atBot x tendsto_id))
    (h₀.comp (tendsto_atBot_add_const_right atBot (-x) tendsto_id))
    (h₀.comp (tendsto_atBot_add_const_right atBot y tendsto_id))
    (h₀.comp (tendsto_atBot_add_const_right atBot (-y) tendsto_id)) h₀
    (d := d) (by simpa only [Function.comp_def,id_eq,← sub_eq_add_neg] using he)
  have hright := pass_residual (A := fun _ => a) tendsto_const_nhds
    (h₁.comp (tendsto_atTop_add_const_right atTop x tendsto_id))
    (h₁.comp (tendsto_atTop_add_const_right atTop (-x) tendsto_id))
    (h₁.comp (tendsto_atTop_add_const_right atTop y tendsto_id))
    (h₁.comp (tendsto_atTop_add_const_right atTop (-y) tendsto_id)) h₁
    (d := d) (by simpa only [Function.comp_def,id_eq,← sub_eq_add_neg] using he)
  have hlo := (ciInf_le hb 0).trans hl
  let R := ⨆ t, u t
  have hp : 0 < R := lt_of_lt_of_le (by linarith : 0 < u 1) (le_ciSup ht 1)
  have hL : f a (⨅ t, u t) = 0 := by linarith only [hleft]
  have hR : f a R = 0 := by unfold R; linarith only [hright]
  simp only [f,mul_eq_zero] at hL hR
  have h₀' : (⨅ t, u t) = 0 := by rcases hL with (h|h)|h <;> linarith
  have h₁' : (⨆ t, u t) = 1 := by
    change R = 1
    rcases hR with (h|h)|h
    · linarith
    · linarith
    exfalso
    apply no_subharmonic_wave (φ := fun t => u t/R) hn
    · exact fun t => ⟨div_nonneg (hr t).1 hp.le,(div_le_one hp).mpr (le_ciSup ht t)⟩
    · exact fun _ _ hle => div_le_div_of_nonneg_right (hm hle) hp.le
    · simpa only [h₀',zero_div] using h₀.div_const R
    · simpa only [show (⨆ t, u t) = R from rfl,div_self hp.ne'] using h₁.div_const R
    · intro t
      have hf : f a (u t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (hr t).1 (sub_nonneg.mpr (hr t).2))
        (sub_nonpos.mpr ((show u t ≤ R from le_ciSup ht t).trans (by linarith)))
      have hu := nonneg_of_mul_nonneg_right
        (show 0 ≤ d*(u (t+x)+u (t-x)+u (t+y)+u (t-y)-4*u t) by
          linarith only [hf,he t]) hd
      simp only [← mul_div_assoc,← add_div,← sub_div]
      exact div_nonneg hu hp.le
  exact ⟨hr,hm,h₀' ▸ h₀,h₁' ▸ h₁,he⟩

theorem upper_mem (hd : 0 < d) (hn : 0 < x^2+y^2) : upper x y d ∈ pinSet x y d := by
  have hb : 1/2 ∈ pinSet x y d := ⟨by constructor <;> norm_num,balanced_wave _ _ hd⟩
  have ha : 1/2 ≤ upper x y d := le_csSup (pinSet_bounded _ _ _) hb
  obtain ⟨A,_,hA,hpin⟩ := exists_seq_tendsto_sSup
    (show (pinSet x y d).Nonempty from ⟨_,hb⟩) (pinSet_bounded _ _ _)
  choose φ hφ using fun n => (hpin n).2
  choose s hs hs' using fun n => (hφ n).quarter
  obtain ⟨k,g,hk,hg⟩ := common_subsequence (fun n (_ : Unit) (t : ℝ) => φ n (s n+t))
    (fun n _ _ _ h => (hφ n).mono (by linarith)) (fun n _ _ => (hφ n).range _)
  let V := g ()
  have hv := hg ()
  have hV (t : ℝ) := isClosed_Icc.mem_of_tendsto (hv t)
    (Eventually.of_forall fun j => (hφ (k j)).range _)
  refine ⟨isClosed_Icc.mem_of_tendsto hA (Eventually.of_forall fun n => (hpin n).1),
    V,wave_of_quarter hd hn ha hV ?_ ?_ ?_ ?_⟩
  · intro t r h
    exact le_of_tendsto_of_tendsto (hv t) (hv r) (Eventually.of_forall fun n =>
      (hφ (k n)).mono (by linarith))
  · intro t
    apply pass_residual (hA.comp hk.tendsto_atTop) (hv _) (hv _) (hv _) (hv _) (hv _)
    intro n
    simpa only [Function.comp_apply,← add_assoc,← add_sub_assoc] using (hφ (k n)).eq (s (k n)+t)
  · exact le_of_tendsto (hv 0) (Eventually.of_forall fun n => by simpa using hs (k n))
  · exact ge_of_tendsto (hv 1) (Eventually.of_forall fun n => hs' (k n))

theorem lower_mem (hd : 0 < d) (hn : 0 < x^2+y^2) : lower x y d ∈ pinSet x y d := by
  rw [lower_eq _ _ hd]
  exact reflected (upper_mem hd hn)

end Crystal
