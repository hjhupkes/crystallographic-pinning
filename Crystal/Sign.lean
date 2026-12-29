import Crystal.Phase
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The sign of the point defect and the order on a stationary branch. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology
variable {M : Frame} {a d ε : ℝ} {u : ℤ → ℝ} {v : Space ℝ}

def chord (a : ℝ) (x y : Space ℝ) : Space ℝ :=
  -(x*x) - x*y - y*y + (1+a) • (x+y) - constSeq ℝ a

theorem chord_same (a : ℝ) (x : Space ℝ) : chord a x x = reactionDeriv a x := by
  apply BoundedContinuousFunction.ext
  intro i
  rw [reactionDeriv_real]
  change -(x i*x i)-x i*x i-x i*x i+(1+a)*(x i+x i)-constSeq ℝ a i = _
  rw [constSeq_apply]
  unfold f'
  ring

theorem chord_lin (M : Frame) (a d : ℝ) (x y : Space ℝ) :
    lin M d (chord a x y) (x-y) = equation M d x a - equation M d y a := by
  apply BoundedContinuousFunction.ext
  intro i
  simp only [lin_apply,sub_apply,equation_apply]
  have hc : chord a x y i = -(x i*x i)-x i*y i-y i*y i+(1+a)*(x i+y i)-a := by
    conv => rhs; arg 2; rw [← constSeq_apply a i]
    rfl
  simp only [hc,normal,f]
  ring

theorem Front.tail_chord (h : Front M a d u) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ F : Finset ℤ, ∀ᶠ v in 𝓝 h.bundle,
      ∀ i ∉ F, chord a v h.bundle i ≤ -c := by
  obtain ⟨c,hc,ht⟩ := h.tail_potential ha
  let F := (eventually_cofinite.mp ht).toFinset
  have hh : Continuous (fun x => chord a x h.bundle) := by unfold chord; fun_prop
  refine ⟨c/2,half_pos hc,F,?_⟩
  filter_upwards [(hh.tendsto h.bundle).eventually (Metric.ball_mem_nhds _ (half_pos hc))]
    with v hv i hi
  have hh' := (dist_coe_le_dist (f := chord a v h.bundle)
    (g := chord a h.bundle h.bundle) i).trans_lt (Metric.mem_ball.mp hv)
  rw [chord_same,Real.dist_eq,abs_lt] at hh'
  have he : reactionDeriv a h.bundle i ≤ -c := by simpa [F] using hi
  linarith

theorem margin_below_one (hd : 0 < d) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hε : 0 < ε) (hs : ∀ i, ε ≤ equation M d v a i) (i : ℤ) : v i < 1 := by
  let b := ⨆ j, v j
  have hB : BddAbove (Set.range v) := ⟨‖v‖,by rintro _ ⟨j,rfl⟩; exact v.apply_le_norm j⟩
  have hh (k : ℤ) : v k ≤ b := le_ciSup hB _
  have aux (k : ℤ) (hk : 1 ≤ v k) : ε ≤ 4*d*(b-v k) := by
    have h₁ := hs k
    rw [equation_apply] at h₁
    unfold normal f at h₁
    have h₂ := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ v k by linarith) (sub_nonpos.mpr hk))
      (show 0 ≤ v k-a by linarith [ha.2])
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (hh (k+M.p)) (hh (k-M.p))) (add_le_add (hh (k+M.q)) (hh (k-M.q)))) hd.le]
  by_contra! hi
  have hb : b ≤ b-ε/(4*d) := by
    apply ciSup_le
    intro k
    rw [le_sub_comm,div_le_iff₀ (by positivity),mul_comm]
    rcases le_total 1 (v k) with hk|hk
    · exact aux k hk
    · exact (aux i hi).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  linarith [show 0 < ε/(4*d) by positivity]

theorem Front.no_margin_near (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) :
    ∀ᶠ v in 𝓝 h.bundle, ∀ ε : ℝ, 0 < ε → (∀ i, ε ≤ equation M d v a i) → False := by
  obtain ⟨c,hc,F,hF⟩ := h.tail_chord ha
  have hh : ∀ᶠ v in 𝓝 h.bundle, 0 < v 0 :=
    ((evalCLM ℝ 0 : Space ℝ →L[ℝ] ℝ).continuous.tendsto h.bundle).eventually
      (lt_mem_nhds (h.interior hm hd 0).1)
  filter_upwards [hF,hh] with v hv hv0 ε hε hs
  have ht : ∀ᶠ i in cofinite, chord a v h.bundle i ≤ 0 := by
    apply eventually_cofinite.mpr
    exact F.finite_toSet.subset fun i hi => by
      by_contra hn
      exact hi ((hv i hn).trans (by linarith))
  have hl (i : ℤ) : ε ≤ lin M d (chord a v h.bundle) (v-h.bundle) i := by
    rw [chord_lin,h.as_zero,sub_zero]
    exact hs i
  exact h.no_margin hm hd ha he hε hs ((strict_tail hd ht hε hl).mono
    fun _ hi => sub_nonpos.mp hi) (margin_below_one hd ha hε hs) hv0


theorem Front.defect_nonpos (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) (P : Phase M a d h.bundle) :
    ∀ᶠ t in 𝓝 0, P.defect t ≤ 0 := by
  let H := gauge M a d
  obtain ⟨G,hG,hg,hr,hl⟩ := local_chart (gauge_analytic M a d h.bundle)
    (h.gauge_inverse hm hd ha he)
  have ht : Tendsto P.V (𝓝 0) (𝓝 h.bundle) := by
    simpa [P.origin] using P.reg.continuousAt.tendsto
  have hc : Tendsto (H ∘ P.V) (𝓝 0) (𝓝 (H h.bundle)) :=
    (gauge_analytic M a d h.bundle).continuousAt.tendsto.comp ht
  filter_upwards [ht.eventually hl, hc.eventually hr.eventually_nhds,
      ht.eventually (h.no_margin_near hm hd ha he).eventually_nhds,
      hc.eventually hG.eventually_analyticAt,P.defect_eq h.as_zero] with t hl' hr' hn ha' ht'
  by_contra! hpos
  let J := fun ε : ℝ => H (P.V t) + ε • (1 : Space ℝ)
  have hj : Tendsto J (𝓝 0) (𝓝 (H (P.V t))) := by
    have hh : Continuous J := by unfold J; fun_prop
    simpa [J] using hh.tendsto 0
  have hw : Tendsto (G ∘ J) (𝓝 0) (𝓝 (P.V t)) := by
    have hh : Tendsto (G ∘ J) (𝓝 0) (𝓝 (G (gauge M a d (P.V t)))) :=
      ha'.continuousAt.tendsto.comp hj
    rwa [hl'] at hh
  have hw0 : ∀ᶠ ε in 𝓝 (0:ℝ), P.V t 0 - P.defect t < G (J ε) 0 :=
    (((evalCLM ℝ 0 : Space ℝ →L[ℝ] ℝ).continuous.tendsto (P.V t)).comp hw).eventually
      (lt_mem_nhds (sub_lt_self _ hpos))
  obtain ⟨ε,hε,h₀,h₁,h₂⟩ := ((eventually_mem_nhdsWithin (a := 0) (s := Set.Ioi (0:ℝ))).and
    ((hw0.and ((hj.eventually hr').and (hw.eventually hn))).filter_mono nhdsWithin_le_nhds)).exists
  apply h₂ ε hε
  intro i
  change equation M d (G (J ε)) a - G (J ε) 0 • source ℝ =
    equation M d (P.V t) a - P.V t 0 • source ℝ + ε • (1 : Space ℝ) at h₁
  rw [ht'] at h₁
  change ε ≤ equation M d (G (J ε)) a i
  rw [sub_eq_iff_eq_add.mp h₁]
  change ε ≤ P.defect t * source ℝ i - P.V t 0 * source ℝ i + ε * 1 + G (J ε) 0 * source ℝ i
  rw [source_apply]
  split <;> linarith

end Crystal
