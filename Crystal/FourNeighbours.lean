import Crystal.Transverse

/-! The symmetric sums in Lemmas 7.13 and 7.14. Both neighbours in each
coordinate direction are retained, including when a projected shift is zero. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
variable {v w V : Seq} {M : Frame} {d K : ℝ}

def fourSquares (M : Frame) (v χ : Seq) (r s n : ℤ) :=
  square v χ M.p r n + square v χ (-M.p) (-r) n +
  (square v χ M.q s n + square v χ (-M.q) (-s) n)

private theorem paired_sum {χ : Seq} {p r : ℤ} (hs : Summable (square v χ p r)) :
    let S := fun n => square v χ p r n + square v χ (-p) (-r) n
    Summable S ∧ (∑' n, S n) = 2 * ∑' n, square v χ p r n := by
  have he : square v χ (-p) (-r) = fun n => square v χ p r (n+ -p) := by
    funext n
    simp only [square,Int.cast_neg,neg_add_cancel_right]
    ring
  have hm : Summable (square v χ (-p) (-r)) := by
    rw [he]
    exact (Equiv.addRight (-p)).summable_iff.mpr hs
  refine ⟨hs.add hm,?_⟩
  dsimp only
  rw [hs.tsum_add hm,he,two_mul]
  exact congrArg (_ + ·) ((Equiv.addRight (-p)).tsum_eq _)

private theorem square_summable (hv : SquareSummable v) (hw : SquareSummable w)
    (hp : ∀ n, 0 < v n) (p r : ℤ) {C : ℝ} (hl : ∀ n, v n ≤ C * v (n+p))
    (hr : ∀ n, v (n+p) ≤ C * v n) :
    Summable (square v (fun j => w j / v j) p r) := by
  let χ := fun j => w j / v j
  have he (j) : v j * χ j = w j := mul_div_cancel₀ _ (hp j).ne'
  have h₀ : Summable (fun n => (r:ℝ)^2 * (v n * v (n+p))) :=
    (hv.product (hv.shift p)).mul_left _
  have h₁ : Summable (fun n => C * w (n+p)^2) := (show Summable (fun n => w (n+p)^2)
    from hw.shift p).mul_left _
  have h₂ : Summable (fun n => C * w n^2) := (show Summable (fun n => w n^2) from hw).mul_left _
  apply Summable.of_nonneg_of_le _ _ (((h₀.add h₁).add h₂).mul_left 3)
  · intro n
    exact mul_nonneg (mul_pos (hp _) (hp _)).le (sq_nonneg _)
  · intro n
    have ha := mul_le_mul_of_nonneg_right (hl n) (mul_nonneg (hp (n+p)).le (sq_nonneg (χ (n+p))))
    have hb := mul_le_mul_of_nonneg_right (hr n) (mul_nonneg (hp n).le (sq_nonneg (χ n)))
    have hh : ((r:ℝ) + χ (n+p) - χ n)^2 ≤ 3*((r:ℝ)^2+χ (n+p)^2+χ n^2) := by
      linarith [sq_nonneg ((r:ℝ)-χ (n+p)),sq_nonneg ((r:ℝ)+χ n),sq_nonneg (χ (n+p)+χ n)]
    change square v χ p r n ≤ 3*((r:ℝ)^2*(v n*v (n+p))+C*w (n+p)^2+C*w n^2)
    unfold square
    rw [← he (n+p),← he n]
    linarith only [ha,hb,mul_le_mul_of_nonneg_left hh (mul_pos (hp n) (hp (n+p))).le]

theorem four_squares_sum (hd : 0 < d) (hp : ∀ n, 0 < v n) (hv : SquareSummable v)
    (hw : SquareSummable w) (hV : ∀ n, -K ≤ V n)
    (h0 : ∀ n, linearized M d V v n = 0) (r s : ℤ) :
    let χ := fun j => w j / v j
    Summable (fourSquares M v χ r s) ∧ (∑' n, fourSquares M v χ r s n) =
      2 * ∑' n, (square v χ M.p r n + square v χ M.q s n) := by
  obtain ⟨hl,hr⟩ := neighbour_bounds hd hp hV h0
  have hb (n : ℤ) : v (n+M.p) + v (n+M.q) ≤ ((4*d+K)/d) * v n := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hd).mpr
    have hh := h0 n
    unfold linearized at hh
    linarith only [hh,mul_le_mul_of_nonneg_right (hV n) (hp n).le,
      mul_pos hd (hp (n-M.p)),mul_pos hd (hp (n-M.q))]
  have sp := square_summable hv hw hp M.p r hl (fun n => by linarith [hb n,hp (n+M.q)])
  have sq := square_summable hv hw hp M.q s hr (fun n => by linarith [hb n,hp (n+M.p)])
  obtain ⟨sp',hp'⟩ := paired_sum sp
  obtain ⟨sq',hq'⟩ := paired_sum sq
  refine ⟨sp'.add sq',?_⟩
  dsimp only [fourSquares]
  rw [sp'.tsum_add sq',hp',hq',sp.tsum_add sq,mul_add]

theorem weighted_identity (hd : 0 < d) (hp : ∀ n, 0 < v n) (hv : SquareSummable v)
    (hw : SquareSummable w) (hV : ∀ n, |V n| ≤ K) (h0 : ∀ n, linearized M d V v n = 0) :
    -(∑' n, w n * linearized M d V w n) =
      d/2 * ∑' n, fourSquares M v (fun j => w j / v j) 0 0 n := by
  rw [(four_squares_sum hd hp hv hw (fun i => (abs_le.mp (hV i)).1) h0 0 0).2,
    weighted_squares hd hp hv hw hV h0]
  ring

theorem melnikov_identity (hm : M.unimodular) (hd : 0 < d) (hp : ∀ n, 0 < v n)
    (hv : SquareSummable v) (hw : SquareSummable w) (hV : ∀ n, -K ≤ V n)
    (h0 : ∀ n, linearized M d V v n = 0)
    (h1 : ∀ n, linearized M d V w n + drift M d v n = 0) :
    melnikov M d v w = d / (∑' n, v n ^ 2) *
      (∑' n, fourSquares M v (fun j => w j / v j) M.r M.s n) ∧ 0 < melnikov M d v w := by
  obtain ⟨he,hpos⟩ := melnikov_squares hm hd hp hv hw hV h0 h1
  refine ⟨?_,hpos⟩
  rw [he,(four_squares_sum hd hp hv hw hV h0 M.r M.s).2]
  unfold energy
  ring

end Crystal
