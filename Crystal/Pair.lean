import Crystal.Mass

/-! Discrete integration by parts on the normal line. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology
variable {M : Frame} {d : ℝ} {v w V : Space ℝ}

def B (M : Frame) (d : ℝ) : Space ℝ →L[ℝ] Space ℝ :=
  d • ((M.r : ℝ) • (shift ℝ M.p - shift ℝ (-M.p)) +
    (M.s : ℝ) • (shift ℝ M.q - shift ℝ (-M.q)))

def C (M : Frame) (d : ℝ) : Space ℝ →L[ℝ] Space ℝ :=
  (d/2) • (((M.r : ℝ)^2) • (shift ℝ M.p + shift ℝ (-M.p)) +
    ((M.s : ℝ)^2) • (shift ℝ M.q + shift ℝ (-M.q)))

theorem B_apply (M : Frame) (d : ℝ) (v : Space ℝ) (i : ℤ) :
    B M d v i = drift M d v i := by
  unfold drift
  rw [sub_eq_add_neg i M.p,sub_eq_add_neg i M.q]
  rfl

theorem C_apply (M : Frame) (d : ℝ) (v : Space ℝ) (i : ℤ) :
    C M d v i = diffusion M d v i := by
  unfold diffusion
  rw [sub_eq_add_neg i M.p,sub_eq_add_neg i M.q]
  rfl

theorem B_summable (M : Frame) (d : ℝ) (hv : Summable v) : Summable (B M d v) := by
  have hh (p : ℤ) : Summable (shift ℝ p v) := (Equiv.addRight p).summable_iff.mpr hv
  exact ((((hh M.p).sub (hh (-M.p))).mul_left (M.r : ℝ)).add
    (((hh M.q).sub (hh (-M.q))).mul_left (M.s : ℝ))).mul_left d

theorem prod_summable (hv : Summable v) (w : Space ℝ) :
    Summable fun i => v i * w i := by
  apply Summable.of_norm_bounded (hv.abs.mul_right ‖w‖)
  intro i
  rw [norm_mul, Real.norm_eq_abs (v i)]
  exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm i) (abs_nonneg _)

theorem square_of_sum (hv : Summable v) : SquareSummable v := by
  simpa only [SquareSummable,sq] using prod_summable hv v

theorem source_sum (b : ℝ) (v : Space ℝ) :
    HasSum (fun i => v i * (b • source ℝ : Space ℝ) i) (v 0*b) := by
  convert hasSum_ite_eq (0:ℤ) (v 0*b) using 1
  funext i
  change v i * (b * source ℝ i) = _
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi,Ne.symm hi]

theorem flux_zero {g : Seq} (hg : Summable g) (p : ℤ) :
    HasSum (backwardDiff g p) 0 :=
  (backwardDiff_sum hg p).2 ▸ (backwardDiff_sum hg p).1.hasSum

theorem drift_zero (M : Frame) (d : ℝ) (hv : Summable v) :
    HasSum (fun i => v i * B M d v i) 0 := by
  have hh (p : ℤ) := flux_zero (prod_summable hv (shift ℝ p v)) p
  have hs := (((hh M.p).mul_left (M.r : ℝ)).add ((hh M.q).mul_left (M.s : ℝ))).mul_left d
  simp only [mul_zero,add_zero] at hs
  convert hs using 1
  funext i
  rw [B_apply]
  have hs' (p i : ℤ) : shift ℝ p v i = v (i+p) := rfl
  simp only [drift,backwardDiff,hs',sub_add_cancel]
  ring

theorem symmetric_zero (M : Frame) (d : ℝ) (V : Space ℝ) (hv : Summable v) (w : Space ℝ) :
    HasSum (fun i => v i * lin M d V w i - w i * lin M d V v i) 0 := by
  have hh (p : ℤ) := flux_zero
    ((prod_summable hv (shift ℝ p w)).sub
      (prod_summable (v := shift ℝ p v) ((Equiv.addRight p).summable_iff.mpr hv) w)) p
  have hs := ((hh M.p).add (hh M.q)).mul_left d
  simp only [mul_zero,add_zero] at hs
  convert hs using 1
  funext i
  have hs' (p i : ℤ) (x : Space ℝ) : shift ℝ p x i = x (i+p) := rfl
  simp only [lin_apply,backwardDiff,hs',sub_add_cancel]
  ring

theorem pin_pair (M : Frame) (d : ℝ) (V : Space ℝ) (hv : Summable v) (w : Space ℝ) :
    HasSum (fun i => v i * ((lin M d V - pin ℝ) w) i -
      w i * ((lin M d V - pin ℝ) v) i) 0 := by
  convert symmetric_zero M d V hv w using 1
  funext i
  change v i * (lin M d V w i - w 0 * source ℝ i) -
    w i * (lin M d V v i - v 0 * source ℝ i) = _
  rw [source_apply]
  split
  · subst i; ring
  · ring

theorem drift_corrector (hv : Summable v)
    (ht : (lin M d V - pin ℝ) v = -source ℝ)
    (hw : (lin M d V - pin ℝ) w = -B M d v) :
    w 0 = 0 ∧ lin M d V w = -B M d v := by
  have hh := (pin_pair M d V hv w).add (drift_zero M d hv)
  rw [ht,hw,add_zero] at hh
  have hz : HasSum (fun i => w i * source ℝ i) 0 := by
    convert hh using 1
    funext i
    simp only [neg_apply]
    ring
  have h₀ : w 0 = 0 := by
    have hs := source_sum 1 w
    simp only [one_smul,mul_one] at hs
    exact hs.unique hz
  change lin M d V w - w 0 • source ℝ = _ at hw
  rw [h₀,zero_smul,sub_zero] at hw
  exact ⟨h₀,hw⟩

end Crystal
