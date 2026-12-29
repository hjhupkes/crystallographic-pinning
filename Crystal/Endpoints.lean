import Crystal.Theorem

/-! The auxiliary closed parameter bounds agree with the open bistable range
at every nonzero direction. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology
variable {x y d : ℝ} {φ : ℝ → ℝ}

theorem no_subharmonic_wave (hn : 0 < x^2 + y^2)
    (hrange : ∀ t, φ t ∈ Set.Icc (0:ℝ) 1) (hmono : Monotone φ)
    (hleft : Tendsto φ atBot (𝓝 0)) (hright : Tendsto φ atTop (𝓝 1))
    (hsub : ∀ t, 0 ≤ φ (t+x)+φ (t-x)+φ (t+y)+φ (t-y)-4*φ t) : False := by
  let R := |x|+|y|
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨l,hl⟩ := (hleft.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))).exists
  let b := l-R
  obtain ⟨s,hs,hs'⟩ := ((hright.eventually (lt_mem_nhds (show (3:ℝ)/4 < 1 by norm_num))).and
    (eventually_gt_atTop l)).exists
  let t := s-b
  have ht : R < t := by unfold t b; linarith
  let L := 8*t
  have hL : 0 < L := by unfold L; linarith
  let w := fun r => L^2*(φ (b+r)-1/4) - (2*L*r-r^2)
  let A := Set.Icc (0:ℝ) L
  have hp : 0 < w t := by
    have hh := mul_pos (sq_pos_of_pos hL) (sub_pos.mpr hs)
    unfold w
    rw [show b+t=s by unfold t; ring]
    unfold L at hh ⊢
    linarith [sq_nonneg t]
  have hA : BddAbove (w '' A) := by
    refine ⟨L^2,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    have hh := mul_le_mul_of_nonneg_left (hrange (b+r)).2 (sq_nonneg L)
    have h₁ := mul_le_mul_of_nonneg_right hr.2 hr.1
    unfold w
    linarith [mul_nonneg hL.le hr.1,sq_nonneg L]
  let m := sSup (w '' A)
  have hm : 0 < m := hp.trans_le (le_csSup hA ⟨t,⟨by linarith,by unfold L; linarith⟩,rfl⟩)
  obtain ⟨_,⟨r,hr,rfl⟩,hmax⟩ := exists_lt_of_lt_csSup (show (w '' A).Nonempty from
    ⟨_,0,⟨le_rfl,hL.le⟩,rfl⟩) (show max 0 (m-(x^2+y^2)/4) < m by
      exact max_lt hm (sub_lt_self _ (by positivity)))
  have hr' := (le_max_left ..).trans_lt hmax
  have h₀ : R < r := by
    by_contra! hle
    have hh := (hmono (show b+r ≤ l by unfold b; linarith)).trans hl.le
    unfold w at hr'
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg L) (sub_nonpos.mpr hh),
      mul_le_mul_of_nonneg_right hr.2 hr.1,mul_nonneg hL.le hr.1]
  have h₁ : r < L/2 := by
    by_contra! hle
    unfold w at hr'
    linarith [mul_le_mul_of_nonneg_left (hrange (b+r)).2 (sq_nonneg L),
      sq_le_sq₀ (show 0 ≤ L-r by linarith [hr.2]) (show 0 ≤ L/2 by positivity) |>.mpr
        (by linarith)]
  have he (z : ℝ) (hz : |z| ≤ R) : w (r+z) ≤ m ∧ w (r-z) ≤ m := by
    have hh := abs_le.mp hz
    have hh' : 2*R ≤ L := by unfold L; linarith
    exact ⟨le_csSup hA ⟨_,⟨by linarith,by linarith⟩,rfl⟩,
      le_csSup hA ⟨_,⟨by linarith,by linarith⟩,rfl⟩⟩
  have hx := he x (le_add_of_nonneg_right (abs_nonneg _))
  have hy := he y (le_add_of_nonneg_left (abs_nonneg _))
  have hu := hsub (b+r)
  have hmax' := (le_max_right ..).trans_lt hmax
  unfold w at hx hy hmax'
  rw [← add_assoc,← add_sub_assoc] at hx hy
  linarith only [hx.1,hx.2,hy.1,hy.2,hmax',hn,mul_nonneg (sq_nonneg L) hu]

theorem Wave.not_one (h : Wave x y 1 d φ) (hd : 0 < d) (hn : 0 < x^2 + y^2) : False := by
  apply no_subharmonic_wave hn h.range h.mono h.left h.right
  intro t
  have hf : f 1 (φ t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (h.range _).1 (sub_nonneg.mpr (h.range _).2)) (sub_nonpos.mpr (h.range _).2)
  exact nonneg_of_mul_nonneg_right
    (show 0 ≤ d*(φ (t+x)+φ (t-x)+φ (t+y)+φ (t-y)-4*φ t) by
      linarith only [hf,h.eq t]) hd

theorem pinSet_open_range (hd : 0 < d) (hn : 0 < x^2+y^2) :
    pinSet x y d = {a | a ∈ Set.Ioo (0:ℝ) 1 ∧ ∃ φ, Wave x y a d φ} := by
  ext a
  constructor
  · rintro ⟨⟨ha,hb⟩,φ,hφ⟩
    refine ⟨⟨ha.lt_of_ne ?_,hb.lt_of_ne ?_⟩,φ,hφ⟩
    · rintro rfl
      have hh := hφ.reflect
      rw [sub_zero] at hh
      exact hh.not_one hd hn
    · rintro rfl
      exact hφ.not_one hd hn
  · rintro ⟨⟨ha,hb⟩,h⟩
    exact ⟨⟨ha.le,hb.le⟩,h⟩

end Crystal
