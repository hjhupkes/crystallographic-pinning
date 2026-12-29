import Crystal.Box
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Order

/-! Strict holomorphic peaks on compact sets with separating coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter Complex
open scoped Topology
variable {S : Set CS} {p q : CS} {F : Finset ℤ}

def Separates (F : Finset ℤ) (S : Set CS) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, (∀ i ∈ F, p i = q i) → p = q

def Peak (S : Set CS) (p : CS) : Prop :=
  p ∈ S ∧ ∃ f : CS → ℂ, AnalyticAt ℂ f p ∧
    ∀ᶠ q in 𝓝 p, q ∈ S → q ≠ p → ‖f q‖ < ‖f p‖

def size (F : Finset ℤ) (p : CS) := ∑ i ∈ F, ‖p i‖^2

def support (F : Finset ℤ) (p q : CS) := ∑ i ∈ F, 2 * star (p i) * q i

theorem size_cont (F : Finset ℤ) : Continuous (size F) := by
  unfold size
  exact continuous_finsetSum _ fun i _ =>
    (BoundedContinuousFunction.evalCLM ℂ i : CS →L[ℂ] ℂ).continuous.norm.pow 2

theorem support_reg (F : Finset ℤ) (p q : CS) : AnalyticAt ℂ (support F p) q := by
  induction F using Finset.induction_on with
  | empty => unfold support; simp only [Finset.sum_empty]; exact analyticAt_const
  | @insert i F hi ih =>
    have he : support (insert i F) p = fun z => 2 * star (p i) * z i + support F p z :=
      funext fun _ => Finset.sum_insert hi
    rw [he]
    exact ((analyticAt_const (v := 2 * star (p i))).mul
      ((BoundedContinuousFunction.evalCLM ℂ i : CS →L[ℂ] ℂ).analyticAt q)).add ih

theorem support_id (F : Finset ℤ) (p q : CS) :
    size F q - size F p - ((support F p q).re - (support F p p).re) =
      ∑ i ∈ F, ‖q i - p i‖^2 := by
  simp only [size,support,Complex.re_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.sq_norm,Complex.normSq_apply,mul_re,mul_im]
  ring

theorem Separates.strict (h : Separates F S) (hp : p ∈ S) (hq : q ∈ S) (hne : q ≠ p) :
    (support F p q).re - (support F p p).re < size F q - size F p := by
  by_contra! hh
  have he := support_id F p q
  apply hne
  apply h _ hq _ hp
  intro i hi
  by_contra hn
  have hpos : 0 < ∑ j ∈ F, ‖q j - p j‖^2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,hi,sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))⟩
  linarith

theorem peak_of_linear {H : CS → ℂ} {b : ℝ} (hb : 0 < b) (hs : Separates F S)
    (hp : p ∈ S) (ha : AnalyticAt ℂ H p)
    (hm : ∀ᶠ q in 𝓝 p, q ∈ S → (H q).re + b*size F q ≤ (H p).re + b*size F p) :
    Peak S p := by
  refine ⟨hp,fun z => Complex.exp (H z + (b:ℂ)*support F p z),?_,?_⟩
  · exact (ha.add ((analyticAt_const (v := (b:ℂ))).mul (support_reg F p p))).cexp
  filter_upwards [hm] with q hq hq' hn
  simp only [Complex.norm_exp,Real.exp_lt_exp,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  linarith only [hq hq',mul_lt_mul_of_pos_left (hs.strict hp hq' hn) hb]

theorem peak_of_norm {H : CS → ℂ} {b : ℝ} (hb : 0 < b) (hs : Separates F S)
    (hp : p ∈ S) (ha : AnalyticAt ℂ H p)
    (hm : ∀ᶠ q in 𝓝 p, q ∈ S → ‖H q‖^2 + b*size F q ≤ ‖H p‖^2 + b*size F p) :
    Peak S p := by
  apply peak_of_linear (H := fun z => 2 * star (H p) * H z) hb hs hp
    ((analyticAt_const (v := 2 * star (H p))).mul ha)
  filter_upwards [hm] with q hq hq'
  have he : (2 * star (H p) * H q).re - (2 * star (H p) * H p).re =
      ‖H q‖^2 - ‖H p‖^2 - ‖H q-H p‖^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply,mul_re,mul_im]
    ring
  linarith only [he,hq hq',sq_nonneg ‖H q-H p‖]


theorem tilt_max {G : CS → ℝ} {a : ℝ} (hs : IsCompact S) (hg : ContinuousOn G S)
    (F : Finset ℤ) (hp : p ∈ S) (ha : a < G p) :
    ∃ b : ℝ, 0 < b ∧ ∃ q ∈ S, a < G q ∧
      ∀ z ∈ S, G z + b*size F z ≤ G q + b*size F q := by
  obtain ⟨z,hz,hmax⟩ := hs.exists_isMaxOn ⟨p,hp⟩ (size_cont F).continuousOn
  have hh : Continuous fun b : ℝ => G p + b*size F p - (a+b*size F z) := by fun_prop
  have he := (hh.tendsto 0).eventually (lt_mem_nhds (show 0 < G p + 0*size F p - (a+0*size F z)
    by simpa using sub_pos.mpr ha))
  obtain ⟨b,hb,hb'⟩ := ((eventually_mem_nhdsWithin (a := 0) (s := Set.Ioi (0:ℝ))).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨q,hq,hq'⟩ := hs.exists_isMaxOn ⟨p,hp⟩ (hg.add (continuousOn_const.mul
    (size_cont F).continuousOn) : ContinuousOn (fun x => G x + b*size F x) S)
  refine ⟨b,hb,q,hq,?_,fun _ h => hq' h⟩
  have hh' : G p + b*size F p ≤ G q + b*size F q := hq' hp
  have hle : size F q ≤ size F z := hmax hq
  linarith only [hb',hh',mul_le_mul_of_nonneg_left hle (le_of_lt hb)]

theorem Peak.relocate {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T] [CompleteSpace T] (h : Peak S p) (hs : IsCompact S) (hf : Separates F S)
    {g : CS → T} (hg : AnalyticAt ℂ g p)
    (hne : ∃ᶠ q in 𝓝 p, q ∈ S ∧ g q ≠ 0) :
    ∃ᶠ q in 𝓝 p, Peak S q ∧ g q ≠ 0 := by
  rw [frequently_iff_forall_eventually_exists_and]
  intro P hP
  by_cases gp : g p ≠ 0
  · exact ⟨p,⟨h,gp⟩,hP.self_of_nhds⟩
  obtain ⟨hp,f,ha,hm⟩ := h
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (hP.and (ha.eventually_analyticAt.and (hg.eventually_analyticAt.and hm)))
  let K := S ∩ Metric.closedBall p (r/2)
  have hk : IsCompact K := hs.inter_right Metric.isClosed_closedBall
  have hk' (z : CS) (hz : z ∈ K) : P z ∧ AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z ∧
      (z ∈ S → z ≠ p → ‖f z‖ < ‖f p‖) := hr' ((Metric.mem_closedBall.mp hz.2).trans_lt
        (half_lt_self hr))
  have hc : ContinuousOn f K := fun z hz => (hk' z hz).2.1.continuousAt.continuousWithinAt
  have hc' : ContinuousOn g K := fun z hz => (hk' z hz).2.2.1.continuousAt.continuousWithinAt
  have he : ∃ m : ℝ, 0 ≤ m ∧ m < ‖f p‖ ∧
      ∀ z ∈ K, r/2 ≤ dist z p → ‖f z‖ ≤ m := by
    let B := K ∩ {z | r/2 ≤ dist z p}
    have hb : IsCompact B := hk.inter_right (isClosed_le continuous_const (by fun_prop))
    by_cases hB : B.Nonempty
    · obtain ⟨z,hz,hz'⟩ := hb.exists_isMaxOn hB (hc.norm.mono Set.inter_subset_left)
      have hd : r/2 ≤ dist z p := hz.2
      have hn := ne_of_apply_ne (fun z => dist z p) (show dist z p ≠ dist p p by
        rw [dist_self]; linarith)
      exact ⟨_,norm_nonneg _,(hk' z hz.1).2.2.2 hz.1.1 hn,fun y hy hh => hz' ⟨hy,hh⟩⟩
    · have hgp : g p = 0 ∨ g p ≠ 0 := eq_or_ne _ _
      rcases hgp with e|e
      · obtain ⟨z,⟨hz,hz'⟩,hh⟩ := (hne.and_eventually hm).exists
        have hn : z ≠ p := fun he => hz' (he.symm ▸ e)
        exact ⟨0,le_rfl,(norm_nonneg _).trans_lt (hh hz hn),
          fun y hy hh => (hB ⟨y,hy,hh⟩).elim⟩
      · exact False.elim (gp e)

  obtain ⟨m,hm₀,hm',hmB⟩ := he
  obtain ⟨x,⟨hx,hx'⟩,hx₁,hx₂⟩ := (hne.and_eventually
    ((ha.continuousAt.norm.tendsto.eventually (lt_mem_nhds hm')).and
      (Metric.ball_mem_nhds p (half_pos hr) : ∀ᶠ z in 𝓝 p, z ∈ Metric.ball p (r/2)))).exists
  have hxK : x ∈ K := ⟨hx,Metric.ball_subset_closedBall hx₂⟩
  have hxpos : 0 < ‖f x‖ := hm₀.trans_lt hx₁
  obtain ⟨y,hy,hym⟩ := hk.exists_isMaxOn ⟨x,hxK⟩ hc'.norm
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hm₀ hxpos.le)
    ((div_lt_one hxpos).mpr hx₁)).mul_const ‖g y‖
  rw [zero_mul] at hlim
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds (norm_pos_iff.mpr hx'))).exists
  rw [div_pow,div_mul_eq_mul_div,div_lt_iff₀ (pow_pos hxpos n),mul_comm ‖g x‖] at hn
  obtain ⟨l,hl,hlx⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hx')
  change l (g x) = (‖g x‖ : ℂ) at hlx
  let H := fun z => f z ^ n * l (g z)
  have hh : ContinuousOn (fun z => ‖H z‖^2) K := ((hc.pow n).mul (l.continuous.comp_continuousOn hc')).norm.pow 2
  have h₀ : (m^n*‖g y‖)^2 < ‖H x‖^2 := by
    unfold H
    rw [norm_mul,norm_pow,hlx,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact pow_lt_pow_left₀ hn (by positivity) (by decide)
  obtain ⟨b,hb,q,hq,hq',hmax⟩ := tilt_max hk hh F hxK h₀
  have hq₁ : m^n*‖g y‖ < ‖H q‖ := by
    by_contra! hle
    exact hq'.not_ge (pow_le_pow_left₀ (norm_nonneg _) hle _)
  have hq₂ : dist q p < r/2 := by
    by_contra! hle
    apply hq₁.not_ge
    unfold H
    rw [norm_mul,norm_pow]
    have hlq : ‖l (g q)‖ ≤ ‖g q‖ := by simpa [hl] using l.le_opNorm (g q)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hmB q hq hle) _) (hlq.trans (hym hq))
      (norm_nonneg _) (by positivity)
  have hq₃ : g q ≠ 0 := by
    intro heq
    have hh' : 0 < ‖H q‖ := lt_of_le_of_lt (by positivity) hq₁
    simp [H,heq] at hh'
  refine ⟨q,⟨peak_of_norm (H := H) hb hf hq.1 (((hk' q hq).2.1.pow n).mul
    ((l.analyticAt _).comp (hk' q hq).2.2.1)) ?_,hq₃⟩,(hk' q hq).1⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hq₂)] with z hz hz'
  exact hmax z ⟨hz',Metric.ball_subset_closedBall hz⟩

end Crystal
