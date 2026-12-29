import Crystal.Correct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Compact transverse coordinate and differentiation along its translation flow. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter Real
open scoped Topology

abbrev band := Set.Icc (-1:ℝ) 1

def flow (x s : ℝ) :=
  ((1+x)*exp (2*s) - (1-x)) / ((1+x)*exp (2*s) + (1-x))

def coord (s : ℝ) := flow 0 s

def speed (x : ℝ) := 1-x^2

theorem denom_pos {x : ℝ} (hx : x ∈ band) (s : ℝ) :
    0 < (1+x)*exp (2*s) + (1-x) := by
  rcases eq_or_lt_of_le hx.2 with he|he
  · rw [he]; simp; positivity
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hx.1]) (exp_pos _).le) (by linarith)

theorem flow_mem {x : ℝ} (hx : x ∈ band) (s : ℝ) : flow x s ∈ band := by
  unfold flow
  have hh : 0 ≤ (1+x)*exp (2*s) := mul_nonneg (by linarith [hx.1]) (exp_pos _).le
  exact ⟨(le_div_iff₀ (denom_pos hx s)).mpr (by linarith),
    (div_le_iff₀ (denom_pos hx s)).mpr (by linarith [hx.2])⟩

theorem coord_mem (s : ℝ) : coord s ∈ band :=
  flow_mem (by constructor <;> norm_num) s

@[simp] theorem flow_zero (x : ℝ) : flow x 0 = x := by
  simp only [flow,mul_zero,exp_zero,mul_one]
  rw [show (1+x)+(1-x) = 2 by ring]
  ring

theorem coord_shift (s t : ℝ) : coord (s+t) = flow (coord s) t := by
  have hn := (denom_pos (coord_mem s) t).ne'
  rw [flow,eq_div_iff hn]
  unfold coord flow
  simp only [add_zero,sub_zero,one_mul,mul_add,exp_add]
  have hp : exp (2*s)+1 ≠ 0 := by positivity
  have hq : exp (2*s)*exp (2*t)+1 ≠ 0 := by positivity
  field_simp
  ring

theorem flow_reg {x : ℝ} (hx : x ∈ band) (r s : ℝ) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => flow p.1 (p.2*r)) (x,s) := by
  have hx' := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (x,s)
  have ht := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (x,s)
  have hb : AnalyticAt ℝ (fun p : ℝ × ℝ => (1+p.1)*exp (2*(p.2*r))) (x,s) :=
    (analyticAt_const.add hx').mul (analyticAt_const.mul (ht.mul analyticAt_const)).rexp'
  have hc : AnalyticAt ℝ (fun p : ℝ × ℝ => 1-p.1) (x,s) := analyticAt_const.sub hx'
  exact (hb.sub hc).div (hb.add hc) (denom_pos hx _).ne'

theorem flow_deriv {x : ℝ} (hx : x ∈ band) (r t : ℝ) :
    HasDerivAt (fun s => flow x (s*r)) (r * speed (flow x (t*r))) t := by
  have h := ((((hasDerivAt_id' t).mul_const r).const_mul 2).exp).const_mul (1+x)
  have hh := (h.sub_const (1-x)).div (h.add_const (1-x)) (denom_pos hx _).ne'
  convert hh using 1
  · rfl
  unfold speed flow
  have hn := (denom_pos hx (t*r)).ne'
  rw [div_pow,one_sub_div (pow_ne_zero 2 hn),← mul_div_assoc]
  congr 1
  ring

theorem coord_deriv (s : ℝ) : HasDerivAt coord (speed (coord s)) s := by
  have hh := flow_deriv (x := 0) (by constructor <;> norm_num) 1 s
  simp only [mul_one,one_mul] at hh
  exact hh

theorem coord_uniform : UniformContinuous coord := by
  apply LipschitzWith.uniformContinuous (K := 1)
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (coord_deriv x).differentiableAt)
  intro x
  rw [(coord_deriv x).deriv]
  change ‖speed (coord x)‖ ≤ (1:ℝ)
  rw [Real.norm_eq_abs,abs_le]
  unfold speed
  have hx := coord_mem x
  constructor <;> nlinarith [hx.1,hx.2]

theorem coord_left : coord (-1) < 0 := by
  apply div_neg_of_neg_of_pos _ (denom_pos (x := 0) (by constructor <;> norm_num) _)
  simp

theorem coord_right {s : ℝ} (hs : 1 ≤ s) : coord 1 ≤ coord s := by
  unfold coord flow
  have h0 : (0:ℝ) ∈ band := by constructor <;> norm_num
  rw [div_le_div_iff₀ (denom_pos h0 _) (denom_pos h0 _)]
  linarith [exp_le_exp.mpr (show 2*1 ≤ 2*s by linarith)]

theorem coord_pos : 0 < coord 1 := by
  apply div_pos _ (denom_pos (x := 0) (by constructor <;> norm_num) _)
  simp

end Crystal
