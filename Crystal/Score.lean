import Crystal.Interior
import Crystal.Mass

/-! A holomorphic functional that rules out a maximum on the outer strip. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction Complex
open scoped Topology
variable {M : Frame} {a d c δ : ℝ} {U v : CS} {F : Finset ℤ}

def loss (δ : ℝ) (z : ℂ) := z*z - I * (2*(δ:ℂ)) * z

def price (d δ : ℝ) := (cap d + 1)/δ^2

def score (M : Frame) (d δ : ℝ) (U : CS) (F : Finset ℤ) (z : CS) :=
  -I * (z 0 - U 0) - (price d δ : ℂ) * ∑ i ∈ strip M F, loss δ (z i - U i)

theorem loss_bound {z : ℂ} (h : 0 ≤ z.im) (hz : ‖z‖ ≤ δ) : ‖z‖^2 ≤ (loss δ z).re := by
  have hh := Complex.im_le_norm z
  simp [loss,mul_re,mul_im,Complex.sq_norm,Complex.normSq_apply]
  nlinarith [mul_le_mul_of_nonneg_right (hh.trans hz) h]

theorem price_pos (hd : 0 < d) (hδ : 0 < δ) : 0 < price d δ := by
  unfold price cap
  positivity

theorem score_reg (M : Frame) (d δ : ℝ) (U : CS) (F : Finset ℤ) (z : CS) :
    AnalyticAt ℂ (score M d δ U F) z := by
  have ht (i : ℤ) : AnalyticAt ℂ (fun w : CS => w i - U i) z :=
    ((evalCLM ℂ i : CS →L[ℂ] ℂ).analyticAt z).sub analyticAt_const
  have hs (B : Finset ℤ) : AnalyticAt ℂ (fun w : CS => ∑ i ∈ B, loss δ (w i-U i)) z := by
    induction B using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact analyticAt_const
    | @insert i B hi ih =>
      simp only [Finset.sum_insert hi]
      exact (((ht i).mul (ht i)).sub
        ((analyticAt_const (v := I * (2*(δ:ℂ)))).mul (ht i))).add ih
  exact ((analyticAt_const (v := -I)).mul (ht 0)).sub
    ((analyticAt_const (v := (price d δ:ℂ))).mul (hs _))

theorem Control.score_pos (h : Control a c δ U F) (hd : 0 < d) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hv : v ∈ box M a d δ U F) (hs : 0 < (score M d δ U F v).re) :
    0 < (v 0).im ∧ ∀ i ∈ strip M F, ‖v i-U i‖ < δ := by
  have hl (i : ℤ) (hi : i ∈ strip M F) :
      ‖v i-U i‖^2 ≤ (loss δ (v i-U i)).re :=
    loss_bound (by rw [sub_im,h.real,sub_zero]; exact hv.2.2 i) (hv.2.1 i (strip_out hi))
  have hn (i : ℤ) (hi : i ∈ strip M F) := (sq_nonneg _).trans (hl i hi)
  have hp := price_pos hd h.rad
  simp only [score,sub_re,mul_re,neg_re,neg_im,I_re,I_im,ofReal_re,ofReal_im,sub_im,
    h.real,Complex.re_sum] at hs
  constructor
  · linarith only [hs,mul_nonneg hp.le (Finset.sum_nonneg hn)]
  intro i hi
  by_contra! hne
  have hh := Finset.single_le_sum hn hi
  have he : price d δ * δ^2 = cap d + 1 := div_mul_cancel₀ _ (pow_ne_zero _ h.rad.ne')
  have hb := (Complex.im_le_norm (v 0)).trans
    ((v.norm_coe_le_norm 0).trans (hv.1.bound hd ha))
  linarith only [hs,hb,he,mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ h.rad.le hne 2).trans ((hl i hi).trans hh)) hp.le]

theorem Control.no_score (h : Control a c δ U F) (hu : Zeros M a d U)
    (hm : M.unimodular) (hd : 0 < d) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hv : v ∈ heart (box M a d δ U F)) (hs : 0 < (score M d δ U F v).re) : False := by
  let G := fun z : CS => equation M (d:ℂ) z a
  have hb (q) (hq : q ∈ relativeBoundary G (box M a d δ U F)) :
      (score M d δ U F q).re ≤ 0 := by
    by_contra! hpos
    obtain ⟨h₀,h₁⟩ := h.score_pos hd ha hq.1 hpos
    exact hq.2 (h.inside hd (h.interior hu hd hq.1 h₁)
      (fun i _ => hq.1.1.positive hm hd hq.1.2.2 h₀ i))
  exact hs.not_ge (maximum_on_kernel (h.box_compact M hd ha) (h.separates M hd)
    (reg_fixed M a d) (fun _ hz => hz.1) (fun _ hq => stationary_chart h hd hq)
    (score_reg M d δ U F) hb hv)

end Crystal
