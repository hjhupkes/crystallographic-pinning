import Crystal.Disk
import Crystal.Defect

/-! Uniform bounds and strict contraction on the two tails. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction Complex
open scoped Topology
variable {M : Frame} {a d : ℝ} {v w : CS}

def cap (d : ℝ) := 2*(16*d + 2)

theorem Zeros.bound (hv : Zeros M a d v) (hd : 0 < d) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    ‖v‖ ≤ cap d := by
  by_contra! h
  have hp : 0 < ‖v‖ := lt_trans (by unfold cap; positivity) h
  obtain ⟨i,hi⟩ : ∃ i, ‖v‖/2 < ‖v i‖ := by
    by_contra! hn
    exact (half_lt_self hp).not_ge ((BoundedContinuousFunction.norm_le (half_pos hp).le).mpr hn)
  have he : equation M (d:ℂ) v a i = 0 := by unfold Zeros at hv; rw [hv]; rfl
  rw [complex_eq] at he
  have h₁ := congrArg norm (eq_neg_of_add_eq_zero_right he)
  rw [norm_neg,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd] at h₁
  have hh (x y : ℂ) (hx : ‖x‖ ≤ ‖v‖) (hy : ‖y‖ ≤ ‖v‖) : ‖x+y‖ ≤ ‖v‖+‖v‖ :=
    (norm_add_le ..).trans (add_le_add hx hy)
  have hb : ‖v i‖ * ‖1-v i‖ * ‖v i-(a:ℂ)‖ ≤ d*(8*‖v‖) := by
    rw [h₁]
    apply mul_le_mul_of_nonneg_left _ hd.le
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num]
    rw [add_assoc (v (i+M.p)+v (i-M.p))]
    refine (add_le_add (norm_add_le ..) le_rfl).trans ?_
    linarith only [hh _ _ (v.norm_coe_le_norm (i+M.p)) (v.norm_coe_le_norm (i-M.p)),
      hh _ _ (v.norm_coe_le_norm (i+M.q)) (v.norm_coe_le_norm (i-M.q)),v.norm_coe_le_norm i]
  unfold cap at h
  have h₂ : 16*d < ‖1-v i‖ := by
    have hh := norm_sub_norm_le (v i) (1:ℂ)
    rw [norm_one,norm_sub_rev] at hh
    linarith
  have h₃ : 1 < ‖v i-(a:ℂ)‖ := by
    have hh := norm_sub_norm_le (v i) (a:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha.1] at hh
    linarith [ha.2]
  have h₄ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₂ (lt_trans (half_pos hp) hi))
    (lt_trans zero_lt_one h₃)
  have h₅ := mul_lt_mul_of_pos_left h₃ (show 0 < ‖v i‖ * (16*d) by
    have := lt_trans (half_pos hp) hi; positivity)
  linarith only [h₄,h₅,hb,mul_lt_mul_of_pos_right hi hd]

def slopeC (a : ℝ) (z w : ℂ) : ℂ :=
  -z*z-z*w-w*w+(1+(a:ℂ))*(z+w)-a

def imPotential (a : ℝ) (z : ℂ) := (slopeC a z (star z)).re

theorem Zeros.imag (hv : Zeros M a d v) (i : ℤ) :
    d*((v (i+M.p)).im + (v (i-M.p)).im + (v (i+M.q)).im +
      (v (i-M.q)).im - 4*(v i).im) + imPotential a (v i) * (v i).im = 0 := by
  have he : equation M (d:ℂ) v a i = 0 := by unfold Zeros at hv; rw [hv]; rfl
  rw [complex_eq] at he
  have hh := congrArg Complex.im he
  simp [imPotential,slopeC,mul_im,mul_re] at hh ⊢
  linear_combination hh

theorem Zeros.diff (hv : Zeros M a d v) (hw : Zeros M a d w) (i : ℤ) :
    (4*(d:ℂ)-slopeC a (v i) (w i))*(v-w) i = (d:ℂ)*
      ((v-w) (i+M.p)+(v-w) (i-M.p)+(v-w) (i+M.q)+(v-w) (i-M.q)) := by
  have he : equation M (d:ℂ) v a i = equation M (d:ℂ) w a i := by
    unfold Zeros at hv hw
    rw [hv,hw]
  rw [complex_eq,complex_eq] at he
  simp only [slopeC,sub_apply]
  linear_combination -he

end Crystal
