import Crystal.Pair
import Crystal.Defect
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! The inverse of the pinned operator supplies exact first-order correctors. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology
variable {M : Frame} {a d : ℝ} {u : ℤ → ℝ} {U : Space ℝ}

abbrev Op := Space ℝ →L[ℝ] Space ℝ

theorem unit_of_inverse {T : Op} (h : T.IsInvertible) : IsUnit T :=
  ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨h.injective,h.surjective⟩

namespace Phase
variable (P : Phase M a d U)

def operator (t : ℝ) : Op := lin M d (reactionDeriv a (P.V t)) - pin ℝ
def solve (t : ℝ) : Op := Ring.inverse (P.operator t)
def W (t : ℝ) := P.solve t (-B M d (deriv P.V t))

theorem operator_reg : AnalyticAt ℝ P.operator 0 := by
  have hh := (gauge_analytic M a d (P.V 0)).fderiv.comp P.reg
  simp only [Function.comp_def,gauge_deriv] at hh
  exact hh

theorem solve_reg (hi : (P.operator 0).IsInvertible) : AnalyticAt ℝ P.solve 0 := by
  have hh : AnalyticAt ℝ Ring.inverse (P.operator 0) :=
    analyticAt_inverse (𝕜 := ℝ) (A := Op) (unit_of_inverse hi).unit
  exact hh.comp P.operator_reg

theorem solve_eq (hi : (P.operator 0).IsInvertible) :
    ∀ᶠ t in 𝓝 0, ∀ w : Space ℝ, P.operator t (P.solve t w) = w := by
  filter_upwards [P.operator_reg.continuousAt.tendsto.eventually hi.eventually_nhds] with t ht w
  exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (unit_of_inverse ht)) w

theorem W_reg (hi : (P.operator 0).IsInvertible) : AnalyticAt ℝ P.W 0 := by
  have hh : AnalyticAt ℝ (fun t => -B M d (deriv P.V t)) 0 :=
    (((B M d).analyticAt _).comp P.reg.deriv).neg
  exact ((P.solve_reg hi).contDiffAt.clm_apply hh.contDiffAt).analyticAt

end Phase

variable (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d)

include hm hd ha he in
theorem Front.operator_inverse (P : Phase M a d h.bundle) :
    (P.operator 0).IsInvertible := by
  rw [Phase.operator,P.origin,← gauge_deriv]
  exact h.gauge_inverse hm hd ha he

include ha in
theorem Front.phase_potential (P : Phase M a d h.bundle) :
    ∀ᶠ t in 𝓝 0, ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in cofinite, reactionDeriv a (P.V t) i ≤ -c := by
  obtain ⟨c,hc,ht⟩ := h.tail_potential ha
  have hr : Continuous (reactionDeriv a) := by unfold reactionDeriv; fun_prop
  have hh := (hr.tendsto _).comp P.reg.continuousAt.tendsto
  rw [P.origin] at hh
  filter_upwards [Metric.tendsto_nhds.mp hh (c/2) (half_pos hc)] with t hdist
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [ht] with i hi
  have he' := (dist_coe_le_dist (f := reactionDeriv a (P.V t))
    (g := reactionDeriv a h.bundle) i).trans_lt hdist
  rw [Real.dist_eq,abs_lt] at he'
  linarith

theorem summable_of_pinned {V v : Space ℝ} {c : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hV : ∀ᶠ i in cofinite, V i ≤ -c)
    (he : (lin M d V - pin ℝ) v = -source ℝ) : Summable v := by
  apply lin_summable (M := M) hd hc hV
  apply summable_of_ne_finset_zero (s := {0})
  intro i hi
  change lin M d V v - v 0 • source ℝ = -source ℝ at he
  rw [sub_eq_iff_eq_add.mp he]
  change -source ℝ i + v 0 * source ℝ i = 0
  simp only [Finset.mem_singleton] at hi
  simp [Ne.symm hi]

include hm hd ha he in
theorem Front.corrector (P : Phase M a d h.bundle) :
    ∀ᶠ t in 𝓝 0, Summable ⇑(deriv P.V t) ∧ Summable (P.W t) ∧ P.W t 0 = 0 ∧
      lin M d (reactionDeriv a (P.V t)) (P.W t) = -B M d (deriv P.V t) := by
  have hi := h.operator_inverse hm hd ha he P
  filter_upwards [P.linear_identity,P.solve_eq hi,h.phase_potential ha P] with t ht hs ht'
  obtain ⟨c,hc,hV⟩ := ht'
  have hv := summable_of_pinned hd hc hV ht
  have hw : P.operator t (P.W t) = -B M d (deriv P.V t) := hs _
  obtain ⟨hz,hw'⟩ := drift_corrector hv ht hw
  refine ⟨hv,lin_summable (M := M) hd hc hV ?_,hz,hw'⟩
  rw [hw']
  exact (B_summable M d hv).neg


include hm hd ha he in
theorem Front.melnikov_pairing (P : Phase M a d h.bundle) :
    let v := deriv P.V 0
    let m := melnikov M d v (P.W 0)
    P.solve 0 (C M d v + B M d (P.W 0)) 0 = -(m/2) * (∑' i, v i ^ 2) ∧ 0 < m := by
  let v := deriv P.V 0
  let w := P.W 0
  let V := reactionDeriv a h.bundle
  let D := C M d v + B M d w
  let z := P.solve 0 D
  obtain ⟨hp,_,h₀⟩ := h.phase_tangent hm hd ha he P
  obtain ⟨hv,hw,_,h₁⟩ := (h.corrector hm hd ha he P).self_of_nhds
  rw [P.origin] at h₁
  have hh (i : ℤ) : -‖V‖ ≤ V i := V.neg_norm_le_apply _
  have hlin (i : ℤ) : linearized M d V v i = 0 := by
    have hi : lin M d V v i = 0 := by rw [show lin M d V v = 0 from h₀]; rfl
    rwa [lin_apply] at hi
  have hlin' (i : ℤ) : linearized M d V w i + drift M d v i = 0 := by
    have hi : lin M d V w i = -B M d v i := DFunLike.congr_fun h₁ i
    rw [lin_apply,B_apply] at hi
    exact eq_neg_iff_add_eq_zero.mp hi
  have hpos := (melnikov_squares hm hd hp (square_of_sum hv) (square_of_sum hw) hh hlin hlin').2
  have hpin : (lin M d V - pin ℝ) v = -source ℝ := by
    have h' := P.linear_identity.self_of_nhds
    rwa [P.origin] at h'
  have hz : (lin M d V - pin ℝ) z = D := by
    have h' := (P.solve_eq (h.operator_inverse hm hd ha he P)).self_of_nhds D
    unfold Phase.operator at h'
    rwa [P.origin] at h'
  have hs := pin_pair M d V hv z
  rw [hpin,hz] at hs
  have hs' := source_sum 1 z
  simp only [one_smul,mul_one] at hs'
  have hsum : HasSum (numerator M d v w) (0-z 0) := by
    convert hs.sub hs' using 1
    funext i
    change numerator M d v w i = v i * (C M d v i + B M d w i) - z i * (-source ℝ i) -
      z i * source ℝ i
    rw [C_apply,B_apply]
    unfold numerator
    ring
  refine ⟨?_,hpos⟩
  change z 0 = -(melnikov M d v w / 2) * (∑' i, v i ^ 2)
  unfold melnikov
  rw [hsum.tsum_eq]
  have hn : (∑' i, v i ^ 2) ≠ 0 := ((square_of_sum hv).mass_pos hp).ne'
  field_simp
  <;> ring

end Crystal
