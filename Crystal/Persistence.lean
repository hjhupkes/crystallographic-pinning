import Crystal.Build

/-! Lemma 7.7. The order persists for arbitrary bounded corrections. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology
variable {M : Frame} {a d δ : ℝ} {u : ℤ → ℝ} {F : Finset ℤ}

def corrected (V Y Z : Curve) (r ε y : ℝ) :=
  V (shape r (coord y)) + ε • Y y + ε^2 • Z y

theorem Front.persistence (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) (P : Phase M a d h.bundle)
    (hs : ∀ᶠ t in 𝓝[≠] (0:ℝ), P.defect t < 0)
    (hδ : 0 < δ) (hF : 0 ∈ F) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ Y Z : Curve, ∀ C : ℝ, (∀ y, ‖Y y‖ ≤ C ∧ ‖Z y‖ ≤ C) →
      ∀ᶠ ε in 𝓝[>] (0:ℝ), let H := corrected P.V Y Z r ε
        (⨆ y, ‖H y-h.bundle‖) < δ ∧ (∀ i ∈ F, ∀ y : ℝ, 1 ≤ y → u i < H y i) ∧
        H (-1) 0 < u 0 := by
  have hf := small_shape (h.fit hm hd ha he P hs (half_pos hδ) F)
  filter_upwards [eventually_mem_nhdsWithin,hf.filter_mono nhdsWithin_le_nhds] with r hr hfit
  have hr' : 0 < r := hr
  let X := fun y => P.V (shape r (coord y))
  have hl : X (-1) 0 < u 0 :=
    (hfit _ (coord_mem (-1))).left (shape_neg hr' coord_left) 0 hF
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ Set.Icc (coord 1) 1, ∀ i ∈ F,
      u i + t < P.V (shape r x) i := by
    apply tube isCompact_Icc
    intro x hx
    have hx' : x ∈ band := ⟨(coord_mem 1).1.trans hx.1,hx.2⟩
    rw [eventually_all_finset]
    intro i hi
    have hxv := (P.family_cont (t := 0) (hfit x hx').good).tendsto
    have hm' : Tendsto (fun p : ℝ × ℝ => (p.1,(0:ℝ))) (𝓝 (x,0)) (𝓝 (x,0)) :=
      (continuous_fst.tendsto _).prodMk_nhds tendsto_const_nhds
    have hv := ((evalCLM ℝ i : Space ℝ →L[ℝ] ℝ).continuous.tendsto _).comp (hxv.comp hm')
    have hup := (hfit x hx').right (shape_pos hr' hx' (coord_pos.trans_le hx.1)) i hi
    simp only [Function.comp_def,Phase.family_zero] at hv
    exact (tendsto_const_nhds.add (continuous_snd.tendsto (x,(0:ℝ)))).eventually_lt hv
      (by simp only [add_zero]; exact hup)
  intro Y Z C hC
  let b := fun ε : ℝ => |ε| * C + ε^2*C
  have hb : Tendsto b (𝓝 0) (𝓝 0) := by
    have hc : Continuous b := by unfold b; fun_prop
    simpa [b] using hc.tendsto 0
  have hb' := hb.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  filter_upwards [hb'.eventually ht,hb'.eventually (gt_mem_nhds (half_pos hδ)),
    hb'.eventually (gt_mem_nhds (sub_pos.mpr hl))] with ε hu hc hleft
  let H := corrected P.V Y Z r ε
  have hnorm (y : ℝ) : ‖H y-X y‖ ≤ b ε := by
    have heq : H y-X y = ε • Y y + ε^2 • Z y := by unfold H corrected X; abel
    rw [heq]
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ε)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hC y).1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hC y).2 (sq_nonneg _))
  have hv (y : ℝ) (i : ℤ) : |H y i-X y i| ≤ b ε := by
    simpa [Real.norm_eq_abs] using ((H y-X y).norm_coe_le_norm i).trans (hnorm y)
  refine ⟨lt_of_le_of_lt (ciSup_le (c := b ε + δ/2) ?_) (by linarith),?_,?_⟩
  · intro y
    have hh : ‖X y-h.bundle‖ < δ/2 := by rw [← dist_eq_norm_sub]; exact (hfit _ (coord_mem y)).close
    exact (norm_sub_le_norm_sub_add_norm_sub (H y) (X y) h.bundle).trans (add_le_add (hnorm y) hh.le)
  · intro i hi y hy
    have hh : u i + b ε < X y i := hu _ ⟨coord_right hy,(coord_mem y).2⟩ i hi
    change u i < H y i
    linarith [(abs_le.mp (hv y i)).1]
  · change H (-1) 0 < u 0
    linarith [(abs_le.mp (hv (-1) 0)).2]
end Crystal
