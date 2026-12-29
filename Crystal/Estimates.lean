import Crystal.Interior
import Crystal.Mass

/-! Estimates from Sections 3 and 5, in the integer index of the grid
n = h_* k. Both copies of a repeated neighbour enter each sum. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology
variable {M : Frame} {a d c δ : ℝ} {F : Finset ℤ}

theorem Profile.end_states {u : ℤ → ℝ} (h : Profile M a d u)
    (hm : M.unimodular) (hd : 0 < d) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hn : ∃ i j, u i < u j) :
    a < 1 ∧ StrictMono u ∧ Front M a d u := by
  obtain ⟨j,hj⟩ := (h.both_signs hm hd hn).2
  exact ⟨hj.trans_le (h.range j).2,h.strict hm hd hn,h.front hm hd ha hn⟩

/-- Lemma 3.3, with a varying real detuning. -/
theorem Front.tail_secants {u : ℤ → ℝ} (h : Front M a d u) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    ∃ μ δ : ℝ, 0 < μ ∧ 0 < δ ∧ ∀ᶠ i in cofinite, ∀ b : ℝ, ∀ x y : ℂ,
      |b-a| ≤ δ → ‖x-u i‖ ≤ δ → ‖y-u i‖ ≤ δ → ‖1+slopeC b x y‖ ≤ 1-μ := by
  obtain ⟨c,r,F,hc⟩ := h.control ha
  have hp := hc.pos
  have hr := hc.rad
  let δ := min (min r 1) (c/10)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨c/2,δ,half_pos hp,hδ,?_⟩
  have hout : ∀ᶠ i in cofinite, i ∉ F := by rw [eventually_cofinite]; simp
  filter_upwards [hout] with i hi b x y hb hx hy
  have hdr : δ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hd1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hu : ‖(u i:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.range i).1]
    exact (h.range i).2
  have hl := hc.sec i hi x y (hx.trans hdr) (hy.trans hdr)
  have hxy : ‖x+y-1‖ ≤ 5 := by
    have hu' (z : ℂ) (hz : ‖z-u i‖ ≤ δ) : ‖z‖ ≤ 2 := by
      have hh := norm_add_le (z-(u i:ℂ)) (u i:ℂ)
      rw [sub_add_cancel] at hh
      linarith
    linarith [norm_sub_le (x+y) (1:ℂ),norm_one (α := ℂ),norm_add_le x y,hu' x hx,hu' y hy]
  have he : 1 + slopeC b x y = slopeC a x y + 1 + ((b-a:ℝ):ℂ)*(x+y-1) := by
    unfold slopeC
    push_cast
    ring
  rw [he]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hh := mul_le_mul hb hxy (norm_nonneg _) hδ.le
  linarith [show δ ≤ c/10 from min_le_right _ _]

theorem diffusion_bounds (M : Frame) (hd : 0 < d) (z : Space ℝ) (i : ℤ) :
    4*d*((⨅ j, z j)-z i) ≤ lap M d z i ∧ lap M d z i ≤ 4*d*((⨆ j, z j)-z i) := by
  have h₀ : BddBelow (Set.range z) := ⟨-‖z‖,by rintro _ ⟨j,rfl⟩; exact z.neg_norm_le_apply _⟩
  have h₁ : BddAbove (Set.range z) := ⟨‖z‖,by rintro _ ⟨j,rfl⟩; exact z.apply_le_norm _⟩
  change _ ≤ d*(z (i+M.p)+z (i+ -M.p)+z (i+M.q)+z (i+ -M.q)-4*z i) ∧
    d*(z (i+M.p)+z (i+ -M.p)+z (i+M.q)+z (i+ -M.q)-4*z i) ≤ _
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (ciInf_le h₀ (i+M.p)) (ciInf_le h₀ (i+ -M.p)))
      (add_le_add (ciInf_le h₀ (i+M.q)) (ciInf_le h₀ (i+ -M.q)))) hd.le]
  · linarith only [mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (le_ciSup h₁ (i+M.p)) (le_ciSup h₁ (i+ -M.p)))
      (add_le_add (le_ciSup h₁ (i+M.q)) (le_ciSup h₁ (i+ -M.q)))) hd.le]

theorem diffusion_limits (M : Frame) (hd : 0 < d) (z : Space ℝ) {j k : ℕ → ℤ}
    (hj : Tendsto (fun n => z (j n)) atTop (𝓝 (⨅ i, z i)))
    (hk : Tendsto (fun n => z (k n)) atTop (𝓝 (⨆ i, z i))) :
    0 ≤ liminf (fun n => lap M d z (j n)) atTop ∧
    limsup (fun n => lap M d z (k n)) atTop ≤ 0 := by
  have hu (l : ℕ → ℤ) : IsBoundedUnder (· ≤ ·) atTop (fun n => lap M d z (l n)) :=
    ⟨‖lap M d z‖,eventually_map.mpr (Eventually.of_forall fun _ => (lap M d z).apply_le_norm _)⟩
  have hl (l : ℕ → ℤ) : IsBoundedUnder (· ≥ ·) atTop (fun n => lap M d z (l n)) :=
    ⟨-‖lap M d z‖,eventually_map.mpr (Eventually.of_forall fun _ => (lap M d z).neg_norm_le_apply _)⟩
  have hm := (hj.const_sub (⨅ i, z i)).const_mul (4*d)
  have hM := (hk.const_sub (⨆ i, z i)).const_mul (4*d)
  rw [sub_self,mul_zero] at hm hM
  constructor
  · rw [← hm.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => (diffusion_bounds M hd z (j n)).1)
      hm.isBoundedUnder_ge (hu j).isCoboundedUnder_ge
  · rw [← hM.limsup_eq]
    exact limsup_le_limsup (Eventually.of_forall fun n => (diffusion_bounds M hd z (k n)).2)
      (hl k).isCoboundedUnder_le hM.isBoundedUnder_le

theorem comparison (hd : 0 < d) (hc : 0 < c) (V z : Space ℝ)
    (ht : ∀ i ∉ F, V i ≤ -c) (hz : ∀ i ∈ F, z i ≤ 0)
    (hb : ∀ i ∉ F, 0 ≤ lin M d V z i) : ∀ i, z i ≤ 0 := by
  let b := ⨆ j, z j
  have hB : BddAbove (Set.range z) := ⟨‖z‖,by rintro _ ⟨j,rfl⟩; exact z.apply_le_norm _⟩
  intro i
  by_contra! hi
  have hpos : 0 < b := hi.trans_le (le_ciSup hB i)
  have hγ : 0 < 4*d+c := by positivity
  have hmax : b ≤ 4*d*b/(4*d+c) := by
    apply ciSup_le
    intro k
    rcases le_or_gt (z k) 0 with hk|hk
    · exact hk.trans (by positivity)
    have hout : k ∉ F := fun h => hk.not_ge (hz k h)
    have he := hb k hout
    change 0 ≤ lap M d z k + V k * z k at he
    apply (le_div_iff₀ hγ).mpr
    unfold b
    linarith only [he,(diffusion_bounds M hd z k).2,mul_le_mul_of_nonneg_right (ht k hout) hk.le]
  linarith only [(le_div_iff₀ hγ).mp hmax,mul_pos hpos hc]

theorem Control.contraction {U v w : CS} (h : Control a c δ U F) (hd : 0 < d)
    (hv : Zeros M a d v) (hw : Zeros M a d w) (tv : WithinTail δ U F v)
    (tw : WithinTail δ U F w) {i : ℤ} (hi : i ∉ F) :
    (4*d+c)*‖(v-w) i‖ ≤ d*(‖(v-w) (i+M.p)‖ + ‖(v-w) (i-M.p)‖ +
      ‖(v-w) (i+M.q)‖ + ‖(v-w) (i-M.q)‖) := by
  have hh := h.sec i hi _ _ (tv i hi) (tw i hi)
  have he : 4*d+c ≤ ‖4*(d:ℂ)-slopeC a (v i) (w i)‖ := by
    have hr := (Complex.re_le_norm _).trans hh
    simp only [Complex.add_re,Complex.one_re] at hr
    apply le_trans _ (Complex.re_le_norm _)
    norm_num
    linarith
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
  rw [← norm_mul,hv.diff hw,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  apply mul_le_mul_of_nonneg_left _ hd.le
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add (norm_add_le ..) le_rfl)) le_rfl)
end Crystal
