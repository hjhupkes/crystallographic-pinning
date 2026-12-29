import Crystal.Energy

/-! Infinite summation in Lemma 7.14. All series below are shown summable.
No bound on w/v is imposed. -/
set_option autoImplicit false
noncomputable section
namespace Crystal

def SquareSummable (u : Seq) : Prop := Summable (fun n => (u n)^2)

variable {v w : Seq} {M : Frame} {d : ℝ}

theorem SquareSummable.shift (hv : SquareSummable v) (p : ℤ) :
    SquareSummable (fun n => v (n+p)) :=
  (Equiv.addRight p).summable_iff.mpr hv

theorem SquareSummable.product (hv : SquareSummable v) (hw : SquareSummable w) :
    Summable (fun n => v n * w n) := by
  unfold SquareSummable at hv hw
  apply Summable.of_norm_bounded (hv.add hw)
  intro n
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (v n + w n), sq_nonneg (v n - w n),
    sq_nonneg (v n), sq_nonneg (w n)]

theorem numerator_summable (hv : SquareSummable v) (hw : SquareSummable w)
    (M : Frame) (d : ℝ) : Summable (numerator M d v w) := by
  have ha (p : ℤ) : Summable (fun n => v n * v (n+p) + v n * v (n-p)) := by
    simpa only [sub_eq_add_neg] using
      (hv.product (hv.shift p)).add (hv.product (hv.shift (-p)))
  have hb (p : ℤ) : Summable (fun n => v n * w (n+p) - v n * w (n-p)) := by
    simpa only [sub_eq_add_neg] using
      (hv.product (hw.shift p)).sub (hv.product (hw.shift (-p)))
  have a := (((ha M.p).mul_left ((M.r : ℝ)^2)).add
    ((ha M.q).mul_left ((M.s : ℝ)^2))).mul_left (d/2)
  have b := (((hb M.p).mul_left (M.r : ℝ)).add ((hb M.q).mul_left (M.s : ℝ))).mul_left d
  apply (a.add b).congr
  intro n
  unfold numerator diffusion drift
  ring

theorem correction_summable (hv : SquareSummable v) (hw : SquareSummable w)
    (hp : ∀ n, 0 < v n) (p r : ℤ) {K : ℝ} (hK : ∀ n, v n ≤ K * v (n+p)) :
    Summable (correction v w (fun n => w n / v n) p r) := by
  have hb : Summable (fun n => v n * v (n+p) * (w (n+p) / v (n+p))^2) := by
    have hs : Summable (fun n => (w (n+p))^2) := hw.shift p
    apply Summable.of_nonneg_of_le _ _ (hs.mul_left K)
    · intro n
      exact mul_nonneg (mul_pos (hp _) (hp _)).le (sq_nonneg _)
    · intro n
      calc
        _ ≤ K * v (n+p) * v (n+p) * (w (n+p) / v (n+p))^2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hK n) (hp _).le) (sq_nonneg _)
        _ = _ := by
          have h := (hp (n+p)).ne'
          field_simp
  have h₁ := (hv.product (hv.shift p)).mul_left ((r : ℝ)^2/2)
  have h₂ := (hw.product (hv.shift p)).mul_left (r : ℝ)
  have h₃ := (hv.product (hw.shift p)).mul_left (r : ℝ)
  exact ((((h₁.sub h₂).add h₃).add hb).sub (hw.product (hw.shift p)))

theorem backwardDiff_sum {g : Seq} (hg : Summable g) (p : ℤ) :
    Summable (backwardDiff g p) ∧ (∑' n, backwardDiff g p n) = 0 := by
  have hs : Summable (fun n => g (n-p)) := by
    simp only [sub_eq_add_neg]
    exact (Equiv.addRight (-p)).summable_iff.mpr hg
  refine ⟨hg.sub hs, ?_⟩
  unfold backwardDiff
  rw [hg.tsum_sub hs, sub_eq_zero]
  simpa only [sub_eq_add_neg, Equiv.coe_addRight] using
    ((Equiv.addRight (-p)).tsum_eq g).symm

/-- The two neighbour bounds used for the correction series follow from Lv = 0. -/
theorem neighbour_bounds {V : Seq} {K : ℝ} (hd : 0 < d)
    (hp : ∀ n, 0 < v n) (hV : ∀ n, -K ≤ V n) (h0 : ∀ n, linearized M d V v n = 0) :
    (∀ n, v n ≤ ((4*d+K)/d)*v (n+M.p)) ∧ (∀ n, v n ≤ ((4*d+K)/d)*v (n+M.q)) := by
  have h (n : ℤ) : v (n+M.p) + v (n-M.p) + v (n+M.q) + v (n-M.q) ≤
      ((4*d+K)/d) * v n := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hd).mpr
    have hl := h0 n
    unfold linearized at hl
    linarith only [hl, mul_le_mul_of_nonneg_right (hV n) (hp n).le]
  constructor
  · intro n
    have hs := h (n+M.p)
    rw [add_sub_cancel_right] at hs
    linarith only [hs, hp (n+M.p+M.p), hp (n+M.p+M.q), hp (n+M.p-M.q)]
  · intro n
    have hs := h (n+M.q)
    rw [add_sub_cancel_right] at hs
    linarith only [hs, hp (n+M.q+M.p), hp (n+M.q-M.p), hp (n+M.q+M.q)]

/- Lemma 7.13, summing once over each of the two forward edges.
The coefficient V is bounded, as it is for every bounded discrete profile. -/
set_option maxHeartbeats 800000 in
theorem weighted_squares {V : Seq} {K : ℝ} (hd : 0 < d)
    (hp : ∀ n, 0 < v n) (hv : SquareSummable v) (hw : SquareSummable w)
    (hV : ∀ n, |V n| ≤ K) (h0 : ∀ n, linearized M d V v n = 0) :
    let η := fun n => w n / v n;
    -(∑' n, w n * linearized M d V w n) =
      d * ∑' n, (square v η M.p 0 n + square v η M.q 0 n) := by
  let η := fun n => w n / v n
  have he (n : ℤ) : w n = v n * η n := mul_div_cancel₀ _ (hp n).ne' |>.symm
  obtain ⟨hP,hQ⟩ := neighbour_bounds hd hp (fun i => (abs_le.mp (hV i)).1) h0
  obtain ⟨sp,zp⟩ := backwardDiff_sum (correction_summable hv hw hp M.p 0 hP) M.p
  obtain ⟨sq,zq⟩ := backwardDiff_sum (correction_summable hv hw hp M.q 0 hQ) M.q
  have hl : Summable (fun n => w n * linearized M d V w n) := by
    have hu : Summable (fun n => V n * w n ^ 2) := by
      apply Summable.of_norm_bounded ((show Summable (fun i => w i ^ 2) from hw).mul_left K)
      intro i
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (w i))]
      exact mul_le_mul_of_nonneg_right (hV i) (sq_nonneg _)
    have hs (r : ℤ) := (hw.product (hw.shift r)).add (hw.product (hw.shift (-r)))
    apply ((((hs M.p).add (hs M.q)).sub
      ((show Summable (fun i => w i ^ 2) from hw).mul_left 4)).mul_left d |>.add hu).congr
    intro n
    simp only [linearized,sub_eq_add_neg]
    ring
  have hi : (fun n => d * (square v η M.p 0 n + square v η M.q 0 n)) =
      (fun n => -(w n * linearized M d V w n) +
        d * (backwardDiff (correction v w η M.p 0) M.p n +
             backwardDiff (correction v w η M.q 0) M.q n)) := by
    funext n
    have hh := h0 n
    unfold linearized at hh ⊢
    unfold square backwardDiff correction
    simp only [Int.cast_zero,sub_add_cancel,he]
    linear_combination (v n * η n ^ 2) * hh
  change _ = d * ∑' n, (square v η M.p 0 n + square v η M.q 0 n)
  rw [← tsum_mul_left,hi,hl.neg.tsum_add ((sp.add sq).mul_left d),tsum_neg,tsum_mul_left,
    sp.tsum_add sq,zp,zq]
  ring

/-- Equation (7.16). -/
def melnikov (M : Frame) (d : ℝ) (v w : Seq) : ℝ :=
  2 * (∑' n, numerator M d v w n) / (∑' n, v n ^ 2)

theorem SquareSummable.mass_pos (hv : SquareSummable v) (hp : ∀ n, 0 < v n) :
    0 < ∑' n, v n ^ 2 :=
  (show Summable (fun n => v n ^ 2) from hv).tsum_pos (fun _ => sq_nonneg _) 0
    (sq_pos_of_pos (hp 0))

/-- Lemma 7.14. Both orientations of an edge give the same total. -/
theorem melnikov_squares {V : Seq} {K : ℝ} (hm : M.unimodular) (hd : 0 < d)
    (hp : ∀ n, 0 < v n) (hv : SquareSummable v)
    (hw : SquareSummable w) (hV : ∀ n, -K ≤ V n)
    (h0 : ∀ n, linearized M d V v n = 0)
    (h1 : ∀ n, linearized M d V w n + drift M d v n = 0) :
    melnikov M d v w = 2*d * (∑' n, energy M v (fun j => w j / v j) n) /
      (∑' n, v n ^ 2) ∧ 0 < melnikov M d v w := by
  let χ : Seq := fun n => w n / v n
  have hχ (n : ℤ) : w n = v n * χ n := by
    unfold χ
    rw [mul_div_cancel₀ _ (hp n).ne']
  obtain ⟨hP,hQ⟩ := neighbour_bounds hd hp hV h0
  obtain ⟨sp,zp⟩ := backwardDiff_sum (correction_summable hv hw hp M.p M.r hP) M.p
  obtain ⟨sq,zq⟩ := backwardDiff_sum (correction_summable hv hw hp M.q M.s hQ) M.q
  have sn := numerator_summable hv hw M d
  have hi : (fun n => d * energy M v χ n) = (fun n => numerator M d v w n +
      d * (backwardDiff (correction v w χ M.p M.r) M.p n +
           backwardDiff (correction v w χ M.q M.s) M.q n)) :=
    funext fun n => energy_local hχ n (h0 n) (h1 n)
  have se : Summable (energy M v χ) := by
    have h := sn.add ((sp.add sq).mul_left d)
    have ht : Summable (fun n => d * energy M v χ n) := hi.symm ▸ h
    exact (ht.mul_left d⁻¹).congr fun n => inv_mul_cancel_left₀ hd.ne' _
  have heq : d * (∑' n, energy M v χ n) = ∑' n, numerator M d v w n := by
    rw [← tsum_mul_left, hi]
    unfold χ
    rw [sn.tsum_add ((sp.add sq).mul_left d), tsum_mul_left, sp.tsum_add sq, zp, zq]
    ring
  unfold melnikov
  rw [← heq,← mul_assoc]
  exact ⟨rfl,div_pos (mul_pos (by positivity) (energy_pos hm hp χ se)) (hv.mass_pos hp)⟩

end Crystal
