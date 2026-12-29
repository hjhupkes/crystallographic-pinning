import Crystal.NagumoEquation
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Semicontinuity.Basic

/-! Compactness and the two end states for the normalized crossing in Appendix A. -/
set_option autoImplicit false
noncomputable section
namespace Crystal

def balancedWell (u : ℝ) : ℝ := u^2*(1-u)^2/4

def OrderedBalancedCrossing (u : ℤ → ℝ) : Prop :=
  (∀ k, 0 ≤ u k ∧ u k ≤ 1) ∧ Monotone u ∧ u 0 ≤ 1/2 ∧ 1/2 ≤ u 1

def balancedStep (k : ℤ) : ℝ := if k ≤ 0 then 0 else 1

theorem balanced_well_potential_identity (u : ℝ) :
    balancedWell u = -potential (1/2) u := by
  dsimp [balancedWell,potential]
  ring

theorem balanced_well_nonneg (u : ℝ) : 0 ≤ balancedWell u :=
  div_nonneg (mul_nonneg (sq_nonneg u) (sq_nonneg (1-u))) (by norm_num)

theorem balanced_well_lower_half {u : ℝ} (_hu : 0 ≤ u) (hh : u ≤ 1/2) :
    u^2/16 ≤ balancedWell u := by
  have hs : 1/4 ≤ (1-u)^2 := by nlinarith
  have h := mul_le_mul_of_nonneg_left hs (sq_nonneg u)
  dsimp [balancedWell]
  nlinarith

theorem balanced_well_upper_half {u : ℝ} (hh : 1/2 ≤ u) (_hu : u ≤ 1) :
    (1-u)^2/16 ≤ balancedWell u := by
  have hs : 1/4 ≤ u^2 := by nlinarith
  have h := mul_le_mul_of_nonneg_right hs (sq_nonneg (1-u))
  dsimp [balancedWell]
  nlinarith

theorem balanced_step_crossing : OrderedBalancedCrossing balancedStep := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k; by_cases hk : k ≤ 0 <;> simp [balancedStep,hk]
  · intro k l hkl
    by_cases hl : l ≤ 0
    · have hk : k ≤ 0 := hkl.trans hl
      simp [balancedStep,hk,hl]
    · simp only [balancedStep,ite_eq_right hl]
      split_ifs <;> norm_num
  · norm_num [balancedStep]
  · norm_num [balancedStep]

theorem ordered_balanced_crossings_compact :
    IsCompact {u : ℤ → ℝ | OrderedBalancedCrossing u} := by
  have hbox : IsCompact {u : ℤ → ℝ | ∀ k, u k ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hm : IsClosed {u : ℤ → ℝ | Monotone u} := by
    simp only [Monotone,Set.ofPred_forall]
    exact isClosed_iInter (fun k => isClosed_iInter
      (fun l => isClosed_iInter (fun _ : k ≤ l =>
        isClosed_le (continuous_apply k) (continuous_apply l))))
  have h0 : IsClosed {u : ℤ → ℝ | u 0 ≤ (1:ℝ)/2} :=
    isClosed_le (continuous_apply 0) continuous_const
  have h1 : IsClosed {u : ℤ → ℝ | (1:ℝ)/2 ≤ u 1} :=
    isClosed_le continuous_const (continuous_apply 1)
  exact hbox.inter_right (hm.inter (h0.inter h1))

theorem crossing_end_states {u : ℤ → ℝ} (hu : OrderedBalancedCrossing u)
    (henergy : Summable (fun k => balancedWell (u k))) :
    Filter.Tendsto u Filter.atBot (nhds 0) ∧ Filter.Tendsto u Filter.atTop (nhds 1) := by
  have hbot : Filter.Tendsto (fun k => balancedWell (u k)) Filter.atBot (nhds 0) :=
    henergy.tendsto_cofinite_zero.mono_left Filter.atBot_le_cofinite
  have htop : Filter.Tendsto (fun k => balancedWell (u k)) Filter.atTop (nhds 0) :=
    henergy.tendsto_cofinite_zero.mono_left Filter.atTop_le_cofinite
  constructor
  · apply tendsto_order.2
    constructor
    · intro r hr
      exact Filter.Eventually.of_forall (fun k => hr.trans_le (hu.1 k).1)
    · intro r hr
      have heps : 0 < r^2/16 := div_pos (sq_pos_of_pos hr) (by norm_num)
      filter_upwards [hbot.eventually (eventually_lt_nhds heps),
        Filter.eventually_le_atBot (0:ℤ)] with k hk hk0
      have hh : u k ≤ 1/2 := (hu.2.1 hk0).trans hu.2.2.1
      have hb := (balanced_well_lower_half (hu.1 k).1 hh)
      by_contra hn
      have hsq : r^2 ≤ (u k)^2 := by nlinarith [hu.1 k]
      linarith
  · apply tendsto_order.2
    constructor
    · intro r hr
      have heps : 0 < (1-r)^2/16 := div_pos (sq_pos_of_pos (by linarith)) (by norm_num)
      filter_upwards [htop.eventually (eventually_lt_nhds heps),
        Filter.eventually_ge_atTop (1:ℤ)] with k hk hk1
      have hh : 1/2 ≤ u k := hu.2.2.2.trans (hu.2.1 hk1)
      have hb := (balanced_well_upper_half hh (hu.1 k).2)
      by_contra hn
      have hsq : (1-r)^2 ≤ (1-u k)^2 := by nlinarith [hu.1 k]
      linarith
    · intro r hr
      exact Filter.Eventually.of_forall (fun k => (hu.1 k).2.trans_lt hr)

theorem balanced_connection_crossing {u : ℤ → ℝ}
    (hl : Filter.Tendsto u Filter.atBot (nhds 0))
    (hr : Filter.Tendsto u Filter.atTop (nhds 1)) :
    ∃ j : ℤ, u j < 1/2 ∧ 1/2 ≤ u (j+1) := by
  obtain ⟨L,hL⟩ := Filter.eventually_atBot.mp
    (hl.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp
    (hr.eventually (eventually_gt_nhds (by norm_num : (1:ℝ)/2 < 1)))
  obtain ⟨j,hj,hmax⟩ := Int.exists_greatest_of_bdd
    (P:=fun k => u k < 1/2)
    ⟨J,by
      intro k hk
      by_contra hn
      have hh := hJ k (by omega)
      linarith⟩ ⟨L,hL L le_rfl⟩
  refine ⟨j,hj,?_⟩
  by_contra hn
  have h := hmax (j+1) (lt_of_not_ge hn)
  omega

end Crystal
