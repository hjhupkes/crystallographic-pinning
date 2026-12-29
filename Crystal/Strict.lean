import Crystal.Perron
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The maximal detuning admits no uniformly positive image of the linearization. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology
variable {M : Frame} {a d ε : ℝ} {u : ℤ → ℝ} {v V : Space ℝ}

theorem Front.tail_potential (h : Front M a d u) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in cofinite, reactionDeriv a h.bundle n ≤ -c := by
  let c := min a (1-a)/2
  have hc : 0 < c := div_pos (lt_min ha.1 (sub_pos.mpr ha.2)) (by norm_num)
  refine ⟨c,hc,?_⟩
  have hcont : Continuous (f' a) := by unfold f'; fun_prop
  have he : f' a 0 < -c := by unfold f' c; linarith [min_le_left a (1-a),ha.1]
  have he' : f' a 1 < -c := by unfold f' c; linarith [min_le_right a (1-a),ha.2]
  simp only [reactionDeriv_real]
  rw [Int.cofinite_eq,eventually_sup]
  exact ⟨(((hcont.tendsto 0).comp h.left).eventually (gt_mem_nhds he)).mono fun _ e => e.le,
    (((hcont.tendsto 1).comp h.right).eventually (gt_mem_nhds he')).mono fun _ e => e.le⟩

theorem strict_tail (hd : 0 < d) (hV : ∀ᶠ i in cofinite, V i ≤ 0)
    (hε : 0 < ε) (hs : ∀ i, ε ≤ lin M d V v i) :
    ∀ᶠ i in cofinite, v i ≤ 0 := by
  let r := ε/(4*d)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r*(4*d) = ε := div_mul_cancel₀ _ (by positivity)
  have bound (k : ℕ) : ∀ᶠ i in cofinite, v i ≤ max 0 (‖v‖ - k*r) := by
    induction k with
    | zero =>
      filter_upwards with i
      simpa using (v.apply_le_norm i).trans (le_max_right 0 ‖v‖)
    | succ k ih =>
      have shiftBound (p : ℤ) := (Equiv.addRight p).injective.tendsto_cofinite.eventually ih
      filter_upwards [hV, shiftBound M.p, shiftBound (-M.p), shiftBound M.q, shiftBound (-M.q)]
        with i hVi hp hn hq hm
      simp only [Equiv.coe_addRight, ← sub_eq_add_neg] at hp hn hq hm
      by_cases hi : v i ≤ 0
      · exact hi.trans (le_max_left ..)
      have hh := hs i
      rw [lin_apply] at hh
      have hh' := mul_nonpos_of_nonpos_of_nonneg hVi (le_of_not_ge hi)
      have hh₁ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hp hn) (add_le_add hq hm)) hd.le
      rcases max_choice (0:ℝ) (‖v‖ - k*r) with e|e <;> rw [e] at hh₁
      · exfalso
        linarith only [hh,hh',hh₁,hε,mul_pos hd (lt_of_not_ge hi)]
      · apply le_trans _ (le_max_right ..)
        push_cast
        apply le_of_mul_le_mul_left _ hd
        linarith only [hh,hh',hh₁,hr']
  obtain ⟨k,hk⟩ := exists_nat_gt (‖v‖ / r)
  simpa only [max_eq_left (sub_nonpos.mpr ((div_lt_iff₀ hr).mp hk).le)] using bound k

theorem Front.no_margin (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) (hε : 0 < ε)
    (hs : ∀ i, ε ≤ equation M d v a i)
    (hbelow : ∀ᶠ i in cofinite, v i ≤ u i) (h1 : ∀ i, v i < 1)
    (h0 : 0 < v 0) : False := by
  let t := min ε (1-a)
  have ht : 0 < t := lt_min hε (sub_pos.mpr ha.2)
  have hb : a+t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith [ha.1],by unfold t; linarith [min_le_right ε (1-a)]⟩
  apply h.no_subsolution hm hd he hb (by linarith) _ hbelow h1 h0
  intro i
  have hh := hs i
  rw [equation_apply] at hh
  unfold normal f at hh ⊢
  have hle : v i*(1-v i) ≤ 1 := by nlinarith [sq_nonneg (v i-1/2)]
  have he' : t ≤ ε := min_le_left ..
  linarith only [hh,he',mul_le_mul_of_nonneg_right hle ht.le]


theorem Front.no_strict (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) (hε : 0 < ε)
    (hs : ∀ i, ε ≤ lin M d (reactionDeriv a h.bundle) v i) : False := by
  let L := lin M d (reactionDeriv a h.bundle)
  let w := fun t : ℝ => h.bundle + t • v
  obtain ⟨c,hc,hV⟩ := h.tail_potential ha
  have ht := strict_tail hd (hV.mono fun _ hi => hi.trans (by linarith)) hε hs
  let F := (eventually_cofinite.mp ht).toFinset
  have lim (i : ℤ) : Tendsto (fun t => w t i) (𝓝[>] 0) (𝓝 (u i)) := by
    change Tendsto (fun t : ℝ => u i + t * v i) _ _
    have hh : Continuous (fun t : ℝ => u i + t * v i) := by fun_prop
    simpa using (hh.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have h1 : ∀ᶠ t in 𝓝[>] 0, ∀ i ∈ F, w t i < 1 := by
    rw [eventually_all_finset]
    exact fun i _ => (lim i).eventually (gt_mem_nhds (h.interior hm hd i).2)
  have h0 := (lim 0).eventually (lt_mem_nhds (h.interior hm hd 0).1)
  have hlin : HasDerivAt (fun t => equation M d (w t) a) (L v) 0 := by
    have hh := ((hasDerivAt_id' (0:ℝ)).smul_const (v,(0:ℝ))).const_add (h.bundle,a)
    have hcomp := (equation_analytic M d _).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hh
    simp only [zero_smul,add_zero,one_smul,equation_deriv,Prod.snd_add,Prod.smul_snd,
      smul_zero,sub_zero,Function.comp_def,Prod.fst_add,Prod.smul_fst] at hcomp
    exact hcomp
  have hsl := hlin.tendsto_slope_zero_right
  simp only [zero_add,show w 0 = h.bundle by simp [w],h.as_zero,sub_zero] at hsl
  obtain ⟨t,ht',ht₁,ht₀,hdist⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)).and
    (h1.and (h0.and (hsl.eventually (Metric.ball_mem_nhds _ (half_pos hε)))))).exists
  have hpos : 0 < t := ht'
  have hb (i : ℤ) (hi : v i ≤ 0) : w t i ≤ u i :=
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hpos.le hi)
  apply h.no_margin hm hd ha he (mul_pos hpos (half_pos hε)) _ (ht.mono hb) _ ht₀
  · intro i
    have hcl := (BoundedContinuousFunction.dist_coe_le_dist (f := t⁻¹ • equation M d (w t) a)
      (g := L v) i).trans_lt (Metric.mem_ball.mp hdist)
    rw [Real.dist_eq,abs_lt] at hcl
    change -(ε/2) < t⁻¹ * equation M d (w t) a i - L v i ∧ _ at hcl
    rw [← le_inv_mul_iff₀ hpos]
    have hh : ε ≤ L v i := hs i
    linarith only [hh,hcl.1]
  · intro i
    by_cases hi : i ∈ F
    · exact ht₁ i hi
    · exact (hb i (by simpa [F] using hi)).trans_lt (h.interior hm hd i).2

end Crystal
