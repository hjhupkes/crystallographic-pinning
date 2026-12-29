import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cubic reaction, its primitive and the axial recurrence. -/
set_option autoImplicit false
noncomputable section
namespace Crystal

def f (a u : ℝ) : ℝ := u * (1 - u) * (u - a)

def weight (u : ℝ) : ℝ := u * (1 - u)

def potential (a u : ℝ) : ℝ := -u ^ 4 / 4 + (1 + a) * u ^ 3 / 3 - a * u ^ 2 / 2

def f' (a u : ℝ) : ℝ := -3 * u ^ 2 + 2 * (1 + a) * u - a

def stationaryResidual (a d left u right : ℝ) : ℝ := d * (left - 2 * u + right) + f a u

theorem reflection (a u : ℝ) : f a (1 - u) = -f (1 - a) u := by
  unfold f
  ring

theorem weight_pos {u : ℝ} (h₀ : 0 < u) (h₁ : u < 1) : 0 < weight u :=
  mul_pos h₀ (sub_pos.mpr h₁)

theorem derivative_potential (a u : ℝ) : HasDerivAt (potential a) (f a u) u := by
  convert ((((hasDerivAt_id u).pow 4).neg.div_const 4).add
    (((hasDerivAt_id u).pow 3).const_mul (1+a) |>.div_const 3)).sub
    (((hasDerivAt_id u).pow 2).const_mul a |>.div_const 2) using 1 <;>
    (try funext x) <;> (try dsimp [potential, f, id]) <;> ring

def lineResidual (a d : ℝ) (U : ℤ → ℝ) (k : ℤ) : ℝ :=
  stationaryResidual a d (U (k-1)) (U k) (U (k+1))

end Crystal
