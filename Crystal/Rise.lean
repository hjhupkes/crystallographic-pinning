import Crystal.Score

set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction Complex
open scoped Topology
variable {M : Frame} {a d c δ : ℝ} {U : CS} {F : Finset ℤ}

def ray (t : ℝ) : ℂ := t * I

theorem ray_lim : Tendsto ray (𝓝[>] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hh : Continuous ray := by unfold ray; fun_prop
    simpa [ray] using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)) I_ne_zero

theorem increase {f : ℂ → ℂ} {b : ℂ} (h : HasDerivAt f b 0) (hp : 0 < b.re) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (f 0).im < (f (ray t)).im := by
  have hh := (continuous_re.tendsto b).comp
    ((hasDerivAt_iff_tendsto_slope_zero.mp h).comp ray_lim)
  filter_upwards [eventually_mem_nhdsWithin,hh.eventually (lt_mem_nhds hp)] with t ht he
  change 0 < ((ray t)⁻¹ * (f (0+ray t) - f 0)).re at he
  rw [zero_add,show (ray t)⁻¹ = -(t⁻¹:ℝ) * (I:ℂ) by
    unfold ray; rw [mul_inv,Complex.inv_I]; push_cast; ring] at he
  simp [mul_re,mul_im] at he
  exact sub_pos.mp (pos_of_mul_pos_right he (inv_nonneg.mpr (le_of_lt ht)))

theorem score_deriv (M : Frame) (d δ : ℝ) (F : Finset ℤ) {V : ℂ → CS} {w : CS}
    (hv : HasDerivAt V w 0) (h0 : V 0 = U) :
    HasDerivAt (fun z => I * score M d δ U F (V z))
      (w 0 - (price d δ : ℂ) * (2*(δ:ℂ)) * ∑ i ∈ strip M F, w i) 0 := by
  have he (i : ℤ) : HasDerivAt (fun z => V z i - U i) (w i) 0 :=
    ((evalCLM ℂ i : CS →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hv).sub_const _
  have hl (i : ℤ) : HasDerivAt (fun z => loss δ (V z i - U i)) (-(I*(2*(δ:ℂ))) * w i) 0 := by
    have hh := ((he i).mul (he i)).sub ((he i).const_mul (I*(2*(δ:ℂ))))
    simp only [h0,sub_self,mul_zero,zero_mul,add_zero,zero_sub,← neg_mul] at hh
    rw [← neg_mul]
    exact hh
  have hs := HasDerivAt.fun_sum (u := strip M F) fun i _ => hl i
  have hh := (((he 0).const_mul (-I)).sub (hs.const_mul (price d δ:ℂ))).const_mul I
  convert hh using 1
  · rfl
  · rw [← Finset.mul_sum]
    linear_combination (w 0 - (price d δ : ℂ) * (2*(δ:ℂ)) * (∑ i ∈ strip M F, w i)) *
      Complex.I_sq

theorem price_strip (M : Frame) (hd : 0 < d) (hδ : 0 < δ)
    {w : CS} (hw : Summable (fun i => (w i).re)) (hp : ∀ i, 0 < (w i).re)
    (F : Finset ℤ) :
    ∃ G : Finset ℤ, F ⊆ G ∧
      0 < (w 0 - (price d δ : ℂ) * (2*(δ:ℂ)) * ∑ i ∈ strip M G, w i).re := by
  let L := price d δ * (2*δ)
  have hl : 0 < L := mul_pos (price_pos hd hδ) (by positivity)
  have he := hw.hasSum.eventually (lt_mem_nhds (show
    (∑' i, (w i).re) - (w 0).re/L < ∑' i, (w i).re from sub_lt_self _ (div_pos (hp _) hl)))
  obtain ⟨G,hG,hg⟩ := (he.and (eventually_ge_atTop F)).exists
  have hn : Disjoint G (strip M G) := Finset.disjoint_left.mpr fun _ hi hj => strip_out hj hi
  have hh := hw.sum_le_tsum (G ∪ strip M G) (fun i _ => (hp i).le)
  rw [Finset.sum_union hn] at hh
  have hb : (∑ i ∈ strip M G, (w i).re) < (w 0).re/L := by linarith
  refine ⟨G,hg,?_⟩
  have hh' := (lt_div_iff₀ hl).mp hb
  unfold L at hh'
  norm_num [mul_re,mul_im,Complex.re_sum]
  linarith

end Crystal
