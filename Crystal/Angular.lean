import Crystal.Jump

/-! Combine the two chart estimates and use arbitrarily close rational normals
to deduce strict positive width. The isolation and barrier inputs are explicit. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology
variable {M : Frame} {d : ℝ}

def Frame.flip (M : Frame) : Frame := ⟨M.p,M.q,-M.r,-M.s⟩

theorem flip_unimodular (hm : M.unimodular) : M.flip.unimodular := by
  have he : M.flip.det = -M.det := by unfold Frame.det Frame.flip; ring
  unfold Frame.unimodular
  rw [he]
  rcases hm with h|h <;> omega

theorem upper_scale (x y d : ℝ) {c : ℝ} (hc : 0 < c) :
    upper (c*x) (c*y) d = upper x y d := by
  unfold upper
  rw [pinSet_scale x y d hc]

theorem OneSidedJump.positive (h : OneSidedJump M d) (hd : 0 < d) : 1/2 < edge M d := by
  obtain ⟨δ,hδ,hu⟩ := h
  obtain ⟨k,hk⟩ := exists_nat_gt (1/δ)
  have hk0 : 0 < (k:ℝ) := (by positivity : 0 < 1/δ).trans hk
  have hk' : 1/(k:ℝ) < δ := (div_lt_iff₀ hk0).mpr
    (by simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hk)
  have hb := hu (1/k) (by positivity) hk'
  rw [← upper_scale _ _ _ hk0] at hb
  let N : Frame := ⟨k*M.p+M.r,k*M.q+M.s,0,0⟩
  have he : 1/2 ≤ upper ((k:ℝ)*(M.p+1/k*M.r)) ((k:ℝ)*(M.q+1/k*M.s)) d := by
    have H := edge_ge N hd
    unfold edge at H
    dsimp only [N] at H
    push_cast at H
    have hmul (x y : ℝ) : (k : ℝ)*(x+1/k*y) = k*x+y := by field_simp
    rwa [hmul,hmul]
  linarith

/-- A uniform strict upper bound in a neighbourhood of every positive representative.
The determinant condition removes precisely the parallel directions nearby. -/
def AngularJump (M : Frame) (d : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ c : ℝ, 0 < c →
    ∀ᶠ z : ℝ × ℝ in 𝓝 (c*M.p,c*M.q),
      M.p*z.2 ≠ M.q*z.1 → upper z.1 z.2 d ≤ edge M d - η

def radial (M : Frame) (z : ℝ × ℝ) : ℝ := M.det * (M.s*z.1 - M.r*z.2)
def side (M : Frame) (z : ℝ × ℝ) : ℝ := M.det * (M.p*z.2 - M.q*z.1)

theorem det_square (hm : M.unimodular) : (M.det : ℝ) * (M.p*M.s - M.q*M.r : ℝ) = 1 := by
  have he : M.p*M.s - M.q*M.r = M.det := rfl
  have he' : (M.p*M.s - M.q*M.r : ℝ) = (M.det:ℝ) := by exact_mod_cast he
  rw [he']
  rcases hm with h|h <;> rw [h] <;> norm_num

theorem normal_expansion (hm : M.unimodular) (z : ℝ × ℝ) (hr : 0 < radial M z) :
    upper z.1 z.2 d =
      upper (M.p + side M z / radial M z * M.r) (M.q + side M z / radial M z * M.s) d := by
  rw [← upper_scale (M.p + _) (M.q + _) d hr]
  congr 1
  · rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hr.ne']
    unfold radial side
    linear_combination -z.1 * det_square hm
  · rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hr.ne']
    unfold radial side
    linear_combination -z.2 * det_square hm

theorem combine_sides (hm : M.unimodular) (h : OneSidedJump M d)
    (h' : OneSidedJump M.flip d) : AngularJump M d := by
  obtain ⟨a,ha,hu⟩ := h
  obtain ⟨b,hb,hv⟩ := h'
  let η := min a b
  have hp : 0 < η := lt_min ha hb
  refine ⟨η,hp,?_⟩
  intro c hc
  let z₀ : ℝ × ℝ := (c*M.p,c*M.q)
  have hr : radial M z₀ = c := by
    unfold radial
    dsimp only [z₀]
    linear_combination c * det_square hm
  have hs : side M z₀ = 0 := by unfold side; dsimp only [z₀]; ring
  have cr : Continuous (radial M) := by unfold radial; fun_prop
  have cs : Continuous (side M) := by unfold side; fun_prop
  have he : ∀ᶠ z in 𝓝 z₀, |side M z| < η * radial M z :=
    ((cs.abs.sub (continuous_const.mul cr)).tendsto z₀).eventually
      (gt_mem_nhds (show |side M z₀| - η * radial M z₀ < 0 by
        rw [hr,hs,abs_zero]; linarith [mul_pos hp hc])) |>.mono fun _ hz => sub_neg.mp hz
  filter_upwards [he,(cr.tendsto z₀).eventually (lt_mem_nhds (hr.symm ▸ hc :
    0 < radial M z₀))] with z hz hpos hn
  have hs' : side M z ≠ 0 := by
    have hd : (M.det : ℝ) ≠ 0 := by rcases hm with e|e <;> rw [e] <;> norm_num
    exact mul_ne_zero hd (sub_ne_zero.mpr hn)
  have hsmall : |side M z / radial M z| < η := by
    rw [abs_div,abs_of_pos hpos]
    exact (div_lt_iff₀ hpos).mpr hz
  rw [normal_expansion hm z hpos]
  rcases lt_or_gt_of_ne (div_ne_zero hs' hpos.ne') with hneg|hpos'
  · have hh := hv (-(side M z / radial M z)) (neg_pos.mpr hneg)
      ((neg_le_abs _).trans_lt (hsmall.trans_le (min_le_right _ _)))
    simp only [Frame.flip,Int.cast_neg,neg_mul_neg] at hh
    exact hh.trans (sub_le_sub_left (min_le_right a b) _)
  · exact (hu _ hpos' ((le_abs_self _).trans_lt (hsmall.trans_le (min_le_left _ _)))).trans
      (sub_le_sub_left (min_le_left a b) _)

/-- The remaining hypotheses are stated in terms of normal profiles and comparison
families only. There are no wave-speed continuity or uniqueness hypotheses. -/
theorem jump_of_isolation_and_barriers (hm : M.unimodular) (hd : 0 < d)
    (hi : OrderedIsolation M (edge M d) d)
    (hb : HasBarriers M (edge M d) d)
    (hb' : HasBarriers M.flip (edge M d) d) :
    AngularJump M d ∧ 1/2 < edge M d := by
  have h := one_sided_jump hm hd hi hb
  have turn (u : ℤ → ℝ) (hu : Front M.flip (edge M.flip d) d u) :
      Front M (edge M d) d u := ⟨⟨hu.range,hu.mono,hu.eq⟩,hu.left,hu.right⟩
  have hi' : OrderedIsolation M.flip (edge M.flip d) d := by
    intro u hu
    obtain ⟨δ,hδ,his⟩ := hi _ (turn u hu)
    exact ⟨δ,hδ,fun v hv => his _ (turn v hv)⟩
  exact ⟨combine_sides hm h (one_sided_jump (flip_unimodular hm) hd hi' hb'), h.positive hd⟩

end Crystal
