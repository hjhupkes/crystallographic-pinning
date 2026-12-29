import Crystal.Front
import Crystal.Crossing

/-! A direct variational construction for two integer jumps of arbitrary size.
Only the ordered minimum is needed. A finite plateau can be varied at its ends. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology

def bond (p : ℤ) (d : ℝ) (u : ℤ → ℝ) (n : ℤ) := d/2 * (u (n+p)-u n)^2

def cost (M : Frame) (d : ℝ) (u : ℤ → ℝ) (n : ℤ) :=
  bond M.p d u n + bond M.q d u n + balancedWell (u n)

def action (M : Frame) (d : ℝ) (u : ℤ → ℝ) : ENNReal :=
  ∑' n, ENNReal.ofReal (cost M d u n)

variable {M : Frame} {u : ℤ → ℝ} {d : ℝ}

theorem cost_nonneg (hd : 0 ≤ d) (M : Frame) (u : ℤ → ℝ) (n : ℤ) :
    0 ≤ cost M d u n := by
  apply add_nonneg _ (balanced_well_nonneg _)
  unfold bond
  positivity

theorem action_real (hd : 0 ≤ d) (M : Frame) (u : ℤ → ℝ) :
    (action M d u).toReal = ∑' n, cost M d u n := by
  unfold action
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (cost_nonneg hd M u _)]

theorem cost_step (M : Frame) (d : ℝ) : Summable (cost M d balancedStep) := by
  let k := |M.p| + |M.q|
  apply summable_of_ne_finset_zero (s := Finset.Icc (-k) k)
  intro n hn
  simp only [Finset.mem_Icc,k] at hn
  have h1 := le_abs_self M.p
  have h2 := le_abs_self M.q
  have h3 := neg_le_abs M.p
  have h4 := neg_le_abs M.q
  rcases le_or_gt n 0 with h|h
  · simp [cost,bond,balancedStep,h,show n+M.p ≤ 0 by omega,show n+M.q ≤ 0 by omega,balancedWell]
  · simp [cost,bond,balancedStep,not_le.mpr h,show ¬ n+M.p ≤ 0 by omega,
      show ¬ n+M.q ≤ 0 by omega,balancedWell]

theorem action_translate (M : Frame) (d : ℝ) (v : ℤ → ℝ) (j : ℤ) :
    action M d (fun i => v (i+j)) = action M d v := by
  have he (n : ℤ) : cost M d (fun i => v (i+j)) n = cost M d v (n+j) := by
    simp only [cost,bond,show n+M.p+j=n+j+M.p by omega,show n+M.q+j=n+j+M.q by omega]
  unfold action
  simp_rw [he]
  exact (Equiv.addRight j).tsum_eq (fun k => ENNReal.ofReal (cost M d v k))

structure Minimum (M : Frame) (d : ℝ) (u : ℤ → ℝ) : Prop where
  range : ∀ i, 0 ≤ u i ∧ u i ≤ 1
  mono : Monotone u
  left : Tendsto u atBot (𝓝 0)
  right : Tendsto u atTop (𝓝 1)
  finite : Summable (cost M d u)
  minimal : ∀ v, (∀ i, 0 ≤ v i ∧ v i ≤ 1) → Monotone v →
    Tendsto v atBot (𝓝 0) → Tendsto v atTop (𝓝 1) → Summable (cost M d v) →
    (∑' i, cost M d u i) ≤ ∑' i, cost M d v i

theorem exists_minimum (M : Frame) (hd : 0 ≤ d) : ∃ u, Minimum M d u := by
  have hlsc : LowerSemicontinuous (action M d) := by
    apply lowerSemicontinuous_tsum
    intro k
    apply Continuous.lowerSemicontinuous
    apply ENNReal.continuous_ofReal.comp
    unfold cost bond balancedWell
    fun_prop
  obtain ⟨s,h,hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    (s := {u : ℤ → ℝ | OrderedBalancedCrossing u})
    ⟨balancedStep,balanced_step_crossing⟩ ordered_balanced_crossings_compact
    (hlsc.lowerSemicontinuousOn _)
  change OrderedBalancedCrossing s at h
  have hf : action M d s ≠ ⊤ :=
    ne_top_of_le_ne_top (cost_step M d).tsum_ofReal_ne_top (hmin balanced_step_crossing)
  have hs : Summable (cost M d s) := by
    have hh := ENNReal.summable_toReal hf
    simpa only [ENNReal.toReal_ofReal (cost_nonneg hd M s _)] using hh
  have hwell : Summable (fun k => balancedWell (s k)) := by
    apply Summable.of_nonneg_of_le (fun n => balanced_well_nonneg (s n)) _ hs
    intro n
    unfold cost
    apply le_add_of_nonneg_left
    unfold bond
    positivity
  obtain ⟨hl,hr⟩ := crossing_end_states h hwell
  refine ⟨s,h.1,h.2.1,hl,hr,hs,?_⟩
  intro v hv hmono hleft hright hsum
  obtain ⟨j,hj,hj'⟩ := balanced_connection_crossing hleft hright
  have hc : OrderedBalancedCrossing (fun n => v (n+j)) :=
    ⟨fun _ => hv _, fun _ _ he => hmono (add_le_add_left he _), by simpa using hj.le,
      by simpa [add_comm] using hj'⟩
  have he : action M d s ≤ action M d v := by
    rw [← action_translate M d v j]
    exact hmin hc
  rw [← action_real hd, ← action_real hd]
  exact ENNReal.toReal_mono hsum.tsum_ofReal_ne_top he

def bondAt (p : ℤ) (d : ℝ) (u : ℤ → ℝ) (k : ℤ) (x : ℝ) :=
  if p = 0 then 0 else d/2*((x-u (k-p))^2+(u (k+p)-x)^2)

def localCost (M : Frame) (d : ℝ) (u : ℤ → ℝ) (k : ℤ) (x : ℝ) :=
  bondAt M.p d u k x + bondAt M.q d u k x - potential (1/2) x

theorem bondAt_deriv (p : ℤ) (d : ℝ) (u : ℤ → ℝ) (k : ℤ) :
    HasDerivAt (bondAt p d u k) (d*(2*u k - u (k+p) - u (k-p))) (u k) := by
  by_cases hp : p = 0
  · subst p
    have h : d*(2*u k - u (k+0) - u (k-0)) = 0 := by simp only [add_zero,sub_zero]; ring
    rw [h]
    unfold bondAt
    simpa using hasDerivAt_const (u k) (0:ℝ)
  · have hh := (((((hasDerivAt_id (u k)).sub_const (u (k-p))).pow 2).add
      (((hasDerivAt_const (u k) (u (k+p))).sub (hasDerivAt_id (u k))).pow 2)).const_mul (d/2))
    unfold bondAt
    simp only [ite_eq_right hp]
    convert hh using 1 <;> (try rfl)
    simp only [id_eq,Pi.sub_apply]
    ring

theorem localCost_deriv (M : Frame) (d : ℝ) (u : ℤ → ℝ) (k : ℤ) :
    HasDerivAt (localCost M d u k) (-normal M.p M.q (1/2) d u k) (u k) := by
  convert ((bondAt_deriv M.p d u k).add (bondAt_deriv M.q d u k)).sub
    (derivative_potential (1/2) (u k)) using 1
  · rfl
  unfold normal
  ring

end Crystal
