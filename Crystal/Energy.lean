import Crystal.Grid

/-! Lemmas 7.13 and 7.14. Count each undirected edge once, with steps (p,r),(q,s).
The obstruction to a vanishing square is the integer relation q*p - p*q = 0. -/
set_option autoImplicit false
noncomputable section
namespace Crystal

abbrev Seq := ℤ → ℝ

theorem affine_steps (χ : Seq) (p r : ℤ)
    (h : ∀ n, (r : ℝ) + χ (n+p) - χ n = 0) (k : ℤ) :
    χ (k*p) = χ 0 - (k : ℝ)*r := by
  refine Int.inductionOn' (motive := fun i => χ (i*p) = χ 0 - (i : ℝ)*r) k 0 ?_ ?_ ?_
  · simp
  · intro k _ ih
    rw [add_mul, one_mul, Int.cast_add, Int.cast_one]
    linarith only [h (k*p), ih]
  · intro k _ ih
    rw [sub_mul, one_mul, Int.cast_sub, Int.cast_one]
    have he := h (k*p-p)
    rw [sub_add_cancel] at he
    linarith only [he, ih]

theorem transverse_obstruction {M : Frame} (hm : M.unimodular) (χ : Seq) :
    ∃ n, (M.r : ℝ) + χ (n+M.p) - χ n ≠ 0 ∨
      (M.s : ℝ) + χ (n+M.q) - χ n ≠ 0 := by
  by_contra! h
  have hp := affine_steps χ M.p M.r (fun n => (h n).1) M.q
  have hq := affine_steps χ M.q M.s (fun n => (h n).2) M.p
  rw [mul_comm M.q M.p] at hp
  have hd : (M.p : ℝ)*M.s - M.q*M.r = 0 := by linarith only [hp, hq]
  have hzero : M.det = 0 := by unfold Frame.det; exact_mod_cast hd
  rcases hm with he | he <;> omega

def square (v χ : Seq) (p r n : ℤ) : ℝ :=
  v n * v (n+p) * ((r : ℝ) + χ (n+p) - χ n)^2

def energy (M : Frame) (v χ : Seq) (n : ℤ) : ℝ :=
  square v χ M.p M.r n + square v χ M.q M.s n

theorem energy_pos {M : Frame} (hm : M.unimodular) {v : Seq} (hv : ∀ n, 0 < v n)
    (χ : Seq) (hs : Summable (energy M v χ)) : 0 < ∑' n, energy M v χ n := by
  have hn (p r n : ℤ) : 0 ≤ square v χ p r n :=
    mul_nonneg (mul_pos (hv _) (hv _)).le (sq_nonneg _)
  obtain ⟨n,h⟩ := transverse_obstruction hm χ
  apply hs.tsum_pos (fun i => add_nonneg (hn _ _ i) (hn _ _ i)) n
  rcases h with hp | hq
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos (hv _) (hv _)) (sq_pos_of_ne_zero hp)) (hn _ _ _)
  · exact add_pos_of_nonneg_of_pos (hn _ _ _)
      (mul_pos (mul_pos (hv _) (hv _)) (sq_pos_of_ne_zero hq))

/-- The operators L, B and C of Section 7.2, with V the diagonal potential. -/
def linearized (M : Frame) (d : ℝ) (V u : Seq) (n : ℤ) : ℝ :=
  d * (u (n+M.p) + u (n-M.p) + u (n+M.q) + u (n-M.q) - 4*u n) + V n * u n

def drift (M : Frame) (d : ℝ) (u : Seq) (n : ℤ) : ℝ :=
  d * (M.r * (u (n+M.p) - u (n-M.p)) + M.s * (u (n+M.q) - u (n-M.q)))

def diffusion (M : Frame) (d : ℝ) (u : Seq) (n : ℤ) : ℝ :=
  d/2 * ((M.r : ℝ)^2 * (u (n+M.p) + u (n-M.p)) +
    (M.s : ℝ)^2 * (u (n+M.q) + u (n-M.q)))

def numerator (M : Frame) (d : ℝ) (v w : Seq) (n : ℤ) : ℝ :=
  v n * (diffusion M d v n + drift M d w n)

def correction (v w χ : Seq) (p r n : ℤ) : ℝ :=
  (r : ℝ)^2/2 * (v n * v (n+p)) - r * (w n * v (n+p)) +
  r * (v n * w (n+p)) + v n * v (n+p) * χ (n+p)^2 - w n * w (n+p)

def backwardDiff (g : Seq) (p n : ℤ) : ℝ := g n - g (n-p)

/- A local summation-by-parts identity. The potential cancels, including at a zero step. -/
set_option maxHeartbeats 800000 in
theorem energy_local {M : Frame} {d : ℝ} {V v w χ : Seq}
    (hw : ∀ n, w n = v n * χ n) (n : ℤ)
    (h0 : linearized M d V v n = 0)
    (h1 : linearized M d V w n + drift M d v n = 0) :
    d * energy M v χ n = numerator M d v w n +
      d * (backwardDiff (correction v w χ M.p M.r) M.p n +
           backwardDiff (correction v w χ M.q M.s) M.q n) := by
  unfold linearized at h0 h1
  unfold drift at h1
  unfold energy square numerator diffusion drift backwardDiff correction
  simp only [sub_add_cancel, hw] at h1 ⊢
  linear_combination (v n * χ n ^ 2) * h0 - (v n * χ n) * h1

end Crystal
