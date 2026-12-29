import Crystal.Shape
import Crystal.Angular

set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology
variable {M : Frame} {a d x r : ℝ} {u : ℤ → ℝ} {U : Space ℝ}

structure Good (P : Phase M a d U) (t : ℝ) : Prop where
  reg : AnalyticAt ℝ P.V t
  corr : AnalyticAt ℝ P.W t
  inv : AnalyticAt ℝ P.solve t
  eq : equation M d (P.V t) a = P.defect t • source ℝ
  le : P.defect t ≤ 0
  lt : t ≠ 0 → P.defect t < 0
  drift : lin M d (reactionDeriv a (P.V t)) (P.W t) = -B M d (deriv P.V t)
  solve : ∀ w, P.operator t (P.solve t w) = w

theorem Front.good (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) (P : Phase M a d h.bundle)
    (hi : ∀ᶠ t in 𝓝[≠] (0:ℝ), P.defect t < 0) : ∀ᶠ t in 𝓝 0, Good P t := by
  have hh := h.operator_inverse hm hd ha he P
  have hs : ∀ᶠ t in 𝓝 0, t ≠ 0 → P.defect t < 0 :=
    eventually_nhdsWithin_iff.mp hi
  filter_upwards [P.reg.eventually_analyticAt,(P.W_reg hh).eventually_analyticAt,
    (P.solve_reg hh).eventually_analyticAt,P.defect_eq h.as_zero,h.defect_nonpos hm hd ha he P,
    hs,h.corrector hm hd ha he P,P.solve_eq hh] with t ht hw hi' he' hl hs' hc hz
  exact ⟨ht,hw,hi',he',hl,hs',hc.2.2.2,hz⟩

theorem small_shape {P : ℝ → Prop} (hp : ∀ᶠ t in 𝓝 (0:ℝ), P t) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ x ∈ band, P (shape r x) := by
  apply tube isCompact_Icc
  intro x _
  have hh : Continuous (fun p : ℝ × ℝ => shape p.2 p.1) := by unfold shape; fun_prop
  have hl := hh.tendsto (x,0)
  simp only [shape,zero_mul] at hl
  exact hl.eventually hp

namespace Phase
variable (P : Phase M a d U)

def R (r : ℝ) := bent M a d (lift r P.V) (weighted r P.W) (P.Z r)

theorem R_reg (hx : x ∈ band) (g : Good P (shape r x)) :
    AnalyticAt ℝ (P.R r) (x,0) :=
  bent_reg M a d hx (lift_reg g.reg) (weighted_reg g.corr) (P.Z_reg g.reg g.corr g.inv)

theorem R_values (hx : x ∈ band) (g : Good P (shape r x)) :
    P.R r (x,0) = P.defect (shape r x) • source ℝ ∧
    partialT (P.R r) (x,0) = 0 ∧
    partialT (partialT (P.R r)) (x,0) =
      (2:ℝ) • ((-2*r^2) • (1:Space ℝ) + P.Z r x 0 • source ℝ) := by
  obtain ⟨h0,h1,h2⟩ := (bent_jet M a d hx (lift_reg g.reg)
    (weighted_reg g.corr) (P.Z_reg g.reg g.corr g.inv)).partials (P.R_reg hx g)
  refine ⟨h0.trans g.eq,h1.trans ?_,h2.trans ?_⟩
  · rw [along_lift g.reg]
    unfold lift weighted
    rw [map_smul,map_smul,g.drift,smul_neg,neg_add_cancel]
  · let Q := quadratic M a d (lift r P.V) (weighted r P.W) x
    have hh := g.solve ((-2*r^2) • (1:Space ℝ) - Q)
    change lin M d (reactionDeriv a (lift r P.V x)) (P.Z r x) - P.Z r x 0 • source ℝ =
      (-2*r^2) • (1:Space ℝ) - Q at hh
    rw [sub_eq_iff_eq_add.mp hh]
    unfold Q
    congr 1
    abel

theorem R_strict (hr : 0 < r) (hz : P.Z r 0 0 < 0)
    (hg : ∀ x ∈ band, Good P (shape r x)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ band, ∀ i, P.R r (x,t) i ≤ -(r^2)*t^2 := by
  have hh (x : ℝ) (hx : x ∈ band) := P.R_values hx (hg x hx)
  apply strict_uniform (sq_pos_of_pos hr) (fun x hx => P.R_reg hx (hg x hx)) _
    (fun x hx => (hh x hx).2.1)
  · intro x hx i
    rw [(hh x hx).2.2,(hh x hx).1]
    change 2 * (-2*r^2*1 + P.Z r x 0 * source ℝ i) ≤ _ ∨
      (i = 0 ∧ P.defect (shape r x) * source ℝ 0 < 0)
    by_cases hi : i = 0
    · subst i
      by_cases h : x = 0
      · subst x
        left
        simp only [source_apply,ite_true]
        linarith
      right
      have hn : shape r x ≠ 0 := by
        rcases lt_or_gt_of_ne h with h'|h'
        · exact (shape_neg hr h').ne
        · exact (shape_pos hr hx h').ne'
      exact ⟨rfl,by simpa using (hg x hx).lt hn⟩
    · left
      simp only [source_apply,ite_eq_right (Ne.symm hi)]
      linarith
  · intro x hx i
    rw [(hh x hx).1]
    change P.defect (shape r x) * source ℝ i ≤ 0
    exact mul_nonpos_of_nonpos_of_nonneg (hg x hx).le (by rw [source_apply]; split <;> simp)

end Phase
end Crystal
