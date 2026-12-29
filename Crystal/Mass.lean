import Crystal.Phase
import Crystal.Transverse
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A summability estimate by taking the supremum over translates of any finite set. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology
variable {M : Frame} {d c : ℝ} {w V : Space ℝ}

theorem mass_bound {f g : Seq} (hd : 0 < d) (hc : 0 < c)
    (hf : ∀ i, 0 ≤ f i) {C : ℝ} (hb : ∀ i, f i ≤ C) (hg : Summable g)
    (he : ∀ᶠ i in cofinite, (4*d+c)*f i ≤
      d*(f (i+M.p)+f (i-M.p)+f (i+M.q)+f (i-M.q)) + g i) : Summable f := by
  let G := fun i => max 0 ((4*d+c)*f i - d*(f (i+M.p)+f (i-M.p)+f (i+M.q)+f (i-M.q)) - g i)
  have hG : Summable G := by
    let F := (eventually_cofinite.mp he).toFinset
    apply summable_of_ne_finset_zero (s := F)
    intro i hi
    have hh : (4*d+c)*f i ≤ d*(f (i+M.p)+f (i-M.p)+f (i+M.q)+f (i-M.q)) + g i :=
      by simpa [F] using hi
    exact max_eq_left (by linarith)
  let H := fun i => G i + |g i|
  have hH : Summable H := hG.add hg.abs
  have hp (i : ℤ) : 0 ≤ H i := add_nonneg (le_max_left ..) (abs_nonneg _)
  have hi (i : ℤ) : (4*d+c)*f i ≤ d*(f (i+M.p)+f (i-M.p)+f (i+M.q)+f (i-M.q)) + H i := by
    have hh : (4*d+c)*f i - d*(f (i+M.p)+f (i-M.p)+f (i+M.q)+f (i-M.q)) - g i ≤ G i :=
      le_max_right ..
    unfold H
    linarith only [hh,le_abs_self (g i)]
  apply summable_of_sum_le (c := (∑' i, H i)/c) hf
  intro F
  let A := fun k : ℤ => ∑ i ∈ F, f (i+k)
  let b := ⨆ k, A k
  have hb' : BddAbove (Set.range A) := by
    refine ⟨∑ _i ∈ F, C,?_⟩
    rintro _ ⟨k,rfl⟩
    exact Finset.sum_le_sum fun i _ => hb _
  have hA (k : ℤ) : A k ≤ b := le_ciSup hb' k
  have hγ : 0 < 4*d+c := by positivity
  have hh : b ≤ (4*d*b + ∑' i, H i)/(4*d+c) := by
    apply ciSup_le
    intro k
    apply (le_div_iff₀ hγ).mpr
    have h₁ := Finset.sum_le_sum (s := F) (fun i _ => hi (i+k))
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,add_assoc,add_sub_assoc] at h₁
    have h₂ : (∑ i ∈ F, H (i+k)) ≤ ∑' i, H i := by
      have hs : Summable (fun i => H (i+k)) := (Equiv.addRight k).summable_iff.mpr hH
      exact (hs.sum_le_tsum F (fun i _ => hp _)).trans_eq ((Equiv.addRight k).tsum_eq H)
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hA (k+M.p)) (hA (k-M.p)))
      (add_le_add (hA (k+M.q)) (hA (k-M.q)))) hd.le
    unfold A at h₃ ⊢
    linarith only [h₁,h₂,h₃]
  have hfinal : b ≤ (∑' i, H i)/c := by
    apply (le_div_iff₀ hc).mpr
    linarith only [(le_div_iff₀ hγ).mp hh]
  simpa [A] using (hA 0).trans hfinal

theorem lin_summable (hd : 0 < d) (hc : 0 < c) (hV : ∀ᶠ i in cofinite, V i ≤ -c)
    (he : Summable (lin M d V w)) : Summable w := by
  apply Summable.of_abs
  apply mass_bound (M := M) hd hc (fun i => abs_nonneg _) (C := ‖w‖)
    (fun i => by simpa [Real.norm_eq_abs] using w.norm_coe_le_norm i) he.abs
  filter_upwards [hV] with i hi
  simp only [lin_apply]
  rcases le_total 0 (w i) with h|h
  · rw [abs_of_nonneg h]
    apply le_trans _ (add_le_add le_rfl (neg_le_abs _))
    linarith only [mul_le_mul_of_nonneg_right hi h,mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (le_abs_self (w (i+M.p))) (le_abs_self (w (i-M.p))))
        (add_le_add (le_abs_self (w (i+M.q))) (le_abs_self (w (i-M.q))))) hd.le]
  · rw [abs_of_nonpos h]
    apply le_trans _ (add_le_add le_rfl (le_abs_self _))
    linarith only [mul_le_mul_of_nonpos_right hi h,mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (neg_le_abs (w (i+M.p))) (neg_le_abs (w (i-M.p))))
        (add_le_add (neg_le_abs (w (i+M.q))) (neg_le_abs (w (i-M.q))))) hd.le]

end Crystal
