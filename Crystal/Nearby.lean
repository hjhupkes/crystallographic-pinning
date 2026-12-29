import Crystal.Analytic
import Crystal.Direction

/-! Continuation past the threshold would give a genuine nearby front.
The maximum principle is quantitative even without any assumed limits for the perturbation. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology
variable {M : Frame} {a d b c : ℝ} {u : ℤ → ℝ} {v : Space ℝ}

theorem left_secant (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : 0 < c) (hbc : 2*c ≤ b)
    {x y : ℝ} (h : x < y) (hy : y ≤ c/4) : f b y - f b x ≤ -c*(y-x) := by
  have hh : (1+b)*(x+y) ≤ c := by
    calc
      _ ≤ (1+b)*(c/2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith [hb.1])
      _ ≤ c := by nlinarith [hb.2]
  have hq : -y*y - x*y - x*x + (1+b)*(x+y) - b ≤ -c := by
    nlinarith only [hh,hbc,sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr h.le))
  unfold f
  exact le_of_eq (by ring)

theorem right_secant (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : 0 < c) (hbc : 2*c ≤ 1-b)
    {x y : ℝ} (h : x < y) (hx : 1-c/4 ≤ x) : f b y - f b x ≤ -c*(y-x) := by
  have hh := left_secant (b := 1-b) ⟨by linarith [hb.2],by linarith [hb.1]⟩ hc hbc
    (show 1-y < 1-x by linarith) (by linarith)
  rw [reflection,reflection,sub_sub_cancel] at hh
  linarith only [hh]

theorem monotone_of_secant (hd : 0 < d) (hc : 0 < c)
    (he : ∀ i, normal M.p M.q b d v i = 0)
    (hs : ∀ i, v (i+1) < v i → f b (v i) - f b (v (i+1)) ≤ -c*(v i-v (i+1))) :
    Monotone v := by
  let w (i : ℤ) := v i - v (i+1)
  let m := ⨆ i, w i
  have hb : BddAbove (Set.range w) := by
    refine ⟨‖v‖ + ‖v‖,?_⟩
    rintro _ ⟨i,rfl⟩
    unfold w
    linarith only [v.apply_le_norm i, v.neg_norm_le_apply (i+1)]
  have hw (i : ℤ) : w i ≤ m := le_ciSup hb _
  apply monotone_int_of_le_succ
  intro i
  by_contra! hi
  have hm := (sub_pos.mpr hi).trans_le (hw i)
  have hγ : 0 < 4*d+c := by positivity
  have hmax : m ≤ 4*d*m/(4*d+c) := by
    apply ciSup_le
    intro k
    by_cases hk : v (k+1) < v k
    · have h₀ := he k
      have h₁ := he (k+1)
      unfold normal at h₀ h₁
      rw [show k+1+M.p=k+M.p+1 by omega,show k+1-M.p=k-M.p+1 by omega,
          show k+1+M.q=k+M.q+1 by omega,show k+1-M.q=k-M.q+1 by omega] at h₁
      have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (hw (k+M.p)) (hw (k-M.p))) (add_le_add (hw (k+M.q)) (hw (k-M.q)))) hd.le
      apply (le_div_iff₀ hγ).mpr
      unfold w at hh ⊢
      linarith only [hs k hk,hh,h₀,h₁]
    · exact le_trans (sub_nonpos.mpr (le_of_not_gt hk)) (by positivity)
  linarith only [(le_div_iff₀ hγ).mp hmax,mul_pos hc hm]

/-- End states are forced by the local equation and smallness on both tails. -/
theorem front_of_crossing (he : ∀ i, normal M.p M.q b d v i = 0)
    (hm : Monotone v) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hl : ∃ i, v i < b) (hr : ∃ i, b < v i) : Front M b d v := by
  have hL : BddBelow (Set.range v) := ⟨-‖v‖,by rintro _ ⟨k,rfl⟩; exact v.neg_norm_le_apply k⟩
  have hR : BddAbove (Set.range v) := ⟨‖v‖,by rintro _ ⟨k,rfl⟩; exact v.apply_le_norm k⟩
  have hroot {t : ℝ} {F : Filter ℤ} [F.NeBot]
      (ht : ∀ p : ℤ, Tendsto (fun n => v (n+p)) F (𝓝 t)) : f b t = 0 := by
    have hs : Tendsto v F (𝓝 t) := by simpa using ht 0
    have ht' (p : ℤ) : Tendsto (fun n => v (n-p)) F (𝓝 t) := by
      simpa only [sub_eq_add_neg] using ht (-p)
    have h := pass_residual (d := d) (a := b) tendsto_const_nhds
      (ht M.p) (ht' M.p) (ht M.q) (ht' M.q) hs he
    linarith only [h]
  have hbot := tendsto_atBot_ciInf hm hL
  have htop := tendsto_atTop_ciSup hm hR
  have e := hroot (F := atBot) fun p =>
    hbot.comp (tendsto_atBot_add_const_right atBot p tendsto_id)
  have e' := hroot (F := atTop) fun p =>
    htop.comp (tendsto_atTop_add_const_right atTop p tendsto_id)
  obtain ⟨i,hi⟩ := hl
  obtain ⟨j,hj⟩ := hr
  have h₁ := (ciInf_le hL i).trans_lt hi
  have h₂ := hj.trans_le (le_ciSup hR j)
  simp only [f,mul_eq_zero] at e e'
  have el : (⨅ n, v n) = 0 := by rcases e with (h|h)|h <;> linarith [hb.2]
  have er : (⨆ n, v n) = 1 := by rcases e' with (h|h)|h <;> linarith [hb.1]
  exact ⟨⟨fun n => ⟨el ▸ ciInf_le hL n, er ▸ le_ciSup hR n⟩,hm,he⟩,el ▸ hbot,er ▸ htop⟩

def Front.bundle (h : Front M a d u) : Space ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup u continuous_of_discreteTopology 1
    (fun i => by rw [Real.norm_eq_abs,abs_of_nonneg (h.range i).1]; exact (h.range i).2)

theorem Front.strict (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d) :
    StrictMono u := by
  obtain ⟨i,hi⟩ := (h.left.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
  obtain ⟨j,hj⟩ := (h.right.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))).exists
  exact h.toProfile.strict hm hd ⟨i,j,hi.trans hj⟩

theorem Front.interior (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (n : ℤ) : 0 < u n ∧ u n < 1 :=
  ⟨(h.range (n-1)).1.trans_lt (h.strict hm hd (by omega)),
   (h.strict hm hd (show n < n+1 by omega)).trans_le (h.range (n+1)).2⟩

theorem Front.nearby (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) {ι : Type} {F : Filter ι}
    {A : ι → ℝ} {V : ι → Space ℝ} (hA : Tendsto A F (𝓝 a))
    (hv : Tendsto V F (𝓝 h.bundle)) :
    ∀ᶠ i in F, equation M d (V i) (A i) = 0 → Front M (A i) d (V i) := by
  let c := min a (1-a)/4
  have hc : 0 < c := div_pos (lt_min ha.1 (sub_pos.mpr ha.2)) (by norm_num)
  have hc₁ : 2*c < a := by unfold c; linarith [min_le_left a (1-a),ha.1]
  have hc₂ : a < 1-2*c := by unfold c; linarith [min_le_right a (1-a),ha.2]
  obtain ⟨l,hl⟩ := eventually_atBot.mp
    (h.left.eventually (gt_mem_nhds (show 0 < c/8 by positivity)))
  obtain ⟨r,hr⟩ := eventually_atTop.mp
    (h.right.eventually (lt_mem_nhds (show 1-c/8 < 1 by linarith)))
  have he (n : ℤ) : Tendsto (fun i => V i n) F (𝓝 (u n)) :=
    ((BoundedContinuousFunction.evalCLM ℝ n : Space ℝ →L[ℝ] ℝ).continuous.tendsto _).comp hv
  have hf : ∀ᶠ i in F, ∀ n ∈ Finset.Icc l r, V i n < V i (n+1) := by
    rw [eventually_all_finset]
    intro n _
    exact (he n).eventually_lt (he (n+1)) (h.strict hm hd (by omega))
  filter_upwards [hf,hA.eventually (lt_mem_nhds hc₁),hA.eventually (gt_mem_nhds hc₂),
    Metric.tendsto_nhds.mp hv (c/8) (by positivity)] with i hi hA₁ hA₂ hdist hzero
  have hb : A i ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith
  have heq (n : ℤ) : normal M.p M.q (A i) d (V i) n = 0 := by
    rw [← equation_apply,hzero]
    rfl
  have hclose (n : ℤ) : |V i n-u n| < c/8 := by
    rw [dist_eq_norm] at hdist
    rw [← Real.norm_eq_abs]
    exact lt_of_le_of_lt ((V i-h.bundle).norm_coe_le_norm n) hdist
  apply front_of_crossing heq _ hb
  · exact ⟨l,by linarith only [hl l le_rfl,(abs_lt.mp (hclose l)).2,hA₁,hc]⟩
  · exact ⟨r,by linarith only [hr r le_rfl,(abs_lt.mp (hclose r)).1,hA₂,hc]⟩
  · apply monotone_of_secant hd hc heq
    intro n hn
    by_cases h₁ : n ≤ l
    · exact left_secant hb hc hA₁.le hn (by linarith only [hl n h₁,(abs_lt.mp (hclose n)).2])
    by_cases h₂ : r ≤ n
    · exact right_secant hb hc (by linarith) hn
        (by linarith only [hr (n+1) (by omega),(abs_lt.mp (hclose (n+1))).1])
    exact False.elim ((hi n (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)).not_ge hn.le)

end Crystal
