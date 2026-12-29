import Crystal.Phase
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Complexification of the real inverse at the critical profile. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction Complex
open scoped Topology

abbrev CS := Space ℂ
def embed := Complex.ofRealCLM.compLeftContinuousBounded ℤ
def realPart := Complex.reCLM.compLeftContinuousBounded ℤ
def imagPart := Complex.imCLM.compLeftContinuousBounded ℤ

@[simp] theorem embed_apply (v : Space ℝ) (i : ℤ) : embed v i = (v i : ℂ) := rfl
@[simp] theorem realPart_apply (v : CS) (i : ℤ) : realPart v i = (v i).re := rfl
@[simp] theorem imagPart_apply (v : CS) (i : ℤ) : imagPart v i = (v i).im := rfl

theorem decompose (v : CS) : embed (realPart v) + I • embed (imagPart v) = v := by
  apply BoundedContinuousFunction.ext
  intro i
  change (v i).re + I * (v i).im = v i
  rw [mul_comm,Complex.re_add_im]

theorem embed_injective : Function.Injective embed := by
  intro v w h
  exact BoundedContinuousFunction.ext fun i => Complex.ofReal_injective (DFunLike.congr_fun h i)

theorem complex_inverse {T : Space ℝ →L[ℝ] Space ℝ} {S : CS →L[ℂ] CS}
    (hi : T.IsInvertible) (h : ∀ v, S (embed v) = embed (T v)) : S.IsInvertible := by
  apply equiv_of_bijective
  have hc (z : CS) : S z = embed (T (realPart z)) + I • embed (T (imagPart z)) := by
    rw [← congrArg S (decompose z)]
    rw [map_add,map_smul,h,h]
  constructor
  · intro x y he
    rw [hc,hc] at he
    have hh (i : ℤ) := DFunLike.congr_fun he i
    have hr : realPart x = realPart y := by
      apply hi.injective
      apply BoundedContinuousFunction.ext
      intro i
      simpa only [add_apply,smul_apply,smul_eq_mul,embed_apply,add_re,ofReal_re,mul_re,I_re,
        I_im,ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] using congrArg Complex.re (hh i)
    have hm : imagPart x = imagPart y := by
      apply hi.injective
      apply BoundedContinuousFunction.ext
      intro i
      simpa only [add_apply,smul_apply,smul_eq_mul,embed_apply,add_im,ofReal_re,mul_im,I_re,
        I_im,ofReal_im,zero_mul,one_mul,zero_add] using congrArg Complex.im (hh i)
    exact (decompose x).symm.trans (by rw [hr,hm,decompose])
  · intro y
    obtain ⟨x,hx⟩ := hi.surjective (realPart y)
    obtain ⟨z,hz⟩ := hi.surjective (imagPart y)
    exact ⟨embed x + I • embed z,by rw [map_add,map_smul,h,h,hx,hz,decompose]⟩

theorem complex_eq (M : Frame) (a d : ℂ) (v : CS) (i : ℤ) :
    equation M d v a i =
      d*(v (i+M.p)+v (i-M.p)+v (i+M.q)+v (i-M.q)-4*v i)+v i*(1-v i)*(v i-a) := by
  change d*(v (i+M.p)+v (i+ -M.p)+v (i+M.q)+v (i+ -M.q)-4*v i)+
    v i*(1-v i)*(v i-constSeq ℂ a i) = _
  rw [constSeq_apply,sub_eq_add_neg i M.p,sub_eq_add_neg i M.q]

theorem embed_eq (M : Frame) (a d : ℝ) (v : Space ℝ) :
    equation M (d:ℂ) (embed v) a = embed (equation M d v a) := by
  apply BoundedContinuousFunction.ext
  intro i
  simp only [embed_apply,complex_eq,equation_apply,normal,Crystal.f]
  push_cast
  rfl

theorem embed_lin (M : Frame) (a d : ℝ) (u v : Space ℝ) :
    (lin M (d:ℂ) (reactionDeriv (a:ℂ) (embed u)) - pin ℂ) (embed v) =
    embed ((lin M d (reactionDeriv a u) - pin ℝ) v) := by
  apply BoundedContinuousFunction.ext
  intro i
  change lin M (d:ℂ) (reactionDeriv (a:ℂ) (embed u)) (embed v) i - embed v 0 * source ℂ i =
    ((lin M d (reactionDeriv a u) v i - v 0 * source ℝ i : ℝ) : ℂ)
  have hc (b : ℂ) (w : CS) : reactionDeriv b w i =
      w i*(1-w i)+(1-w i-w i)*(w i-b) := by
    change w i*(1-w i)+(1-w i-w i)*(w i-constSeq ℂ b i) = _
    rw [constSeq_apply]
  simp only [lin_apply,hc,embed_apply,source_apply,reactionDeriv_real,Crystal.f']
  split <;> push_cast <;> ring

variable {M : Frame} {a d : ℝ} {u : ℤ → ℝ}

theorem Front.complex_inverse (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) :
    (fderiv ℂ (gauge M (a:ℂ) (d:ℂ)) (embed h.bundle)).IsInvertible := by
  have hi := h.gauge_inverse hm hd ha he
  rw [gauge_deriv] at hi ⊢
  exact Crystal.complex_inverse hi (embed_lin M a d h.bundle)

end Crystal
