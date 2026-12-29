import Crystal.Estimates
import Crystal.Defect

/-! The quantitative conclusions of Lemmas 3.5, 3.7 and 3.10. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology
variable {M : Frame} {a d ε : ℝ} {u : ℤ → ℝ} {v : Space ℝ}

theorem finiteDiag_rank {𝕜 : Type} [NontriviallyNormedField 𝕜]
    (V : Space 𝕜) (s : Finset ℤ) :
    Module.finrank 𝕜 (LinearMap.range (finiteDiag V s).toLinearMap) ≤ s.card := by
  let R := LinearMap.range (finiteDiag V s).toLinearMap
  let E : R →ₗ[𝕜] (s → 𝕜) :=
    { toFun := fun x i => x.val i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective E := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ h
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro i
    by_cases hi : i ∈ s
    · exact congrFun h ⟨i,hi⟩
    · change finiteDiag V s x i = finiteDiag V s y i
      simp [finiteDiag_apply,hi]
  simpa [R] using LinearMap.finrank_le_finrank_of_injective hi

theorem strict_sup (hd : 0 < d) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hε : 0 < ε) (hs : ∀ i, ε ≤ equation M d v a i) : (⨆ i, v i) < 1 := by
  let b := ⨆ j, v j
  have hB : BddAbove (Set.range v) := ⟨‖v‖,by rintro _ ⟨j,rfl⟩; exact v.apply_le_norm j⟩
  obtain ⟨x,_,hx,hr⟩ := exists_seq_tendsto_sSup (Set.range_nonempty v) hB
  change Tendsto x atTop (𝓝 b) at hx
  have hf : Continuous (fun t => 4*d*(b-t) + f a t) := by unfold f; fun_prop
  have he : ε ≤ 4*d*(b-b) + f a b := by
    apply ge_of_tendsto ((hf.tendsto b).comp hx)
    filter_upwards with n
    obtain ⟨i,hi⟩ := hr n
    change ε ≤ 4*d*(b-x n) + f a (x n)
    rw [← hi]
    have hi' := hs i
    rw [equation_apply] at hi'
    unfold normal at hi'
    have hh := (diffusion_bounds M hd v i).2
    change d*(v (i+M.p)+v (i+ -M.p)+v (i+M.q)+v (i+ -M.q)-4*v i) ≤ 4*d*(b-v i) at hh
    simp only [← sub_eq_add_neg] at hh
    exact hi'.trans (add_le_add_left hh _)
  have hb : b ≤ 1 := ciSup_le fun i => (margin_below_one hd ha hε hs i).le
  apply lt_of_le_of_ne hb
  intro h
  change b = 1 at h
  rw [h] at he
  simp [f] at he
  exact hε.not_ge he

theorem Front.strict_bounds (h : Front M a d u) (hd : 0 < d) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ w in 𝓝 h.bundle, ∀ e : ℝ, 0 < e → (∀ i, e ≤ equation M d w a i) →
      (⨆ i, w i) < 1 ∧ ∀ᶠ i in cofinite, w i ≤ u i := by
  obtain ⟨c,hc,F,hF⟩ := h.tail_chord ha
  filter_upwards [hF] with w hw e hp hs
  have ht : ∀ᶠ i in cofinite, chord a w h.bundle i ≤ 0 := by
    filter_upwards [show ∀ᶠ i in cofinite, i ∉ F by rw [eventually_cofinite]; simp] with i hi
    exact (hw i hi).trans (neg_nonpos.mpr hc.le)
  have hl (i : ℤ) : e ≤ lin M d (chord a w h.bundle) (w-h.bundle) i := by
    rw [chord_lin,h.as_zero,sub_zero]
    exact hs i
  exact ⟨strict_sup hd ha hp hs,(strict_tail hd ht hp hl).mono fun _ hi => sub_nonpos.mp hi⟩

theorem Front.nearby_order (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ l r : ℤ, l ≤ 0 ∧ 0 ≤ r ∧ ∀ b : ℝ, ∀ w : Space ℝ,
      equation M d w b = 0 → max |b-a| ‖w-h.bundle‖ < δ →
      Front M b d w ∧ (b = a → (∀ i ∈ Finset.Icc l r, w i < u i) → ∀ i, w i < u i) := by
  obtain ⟨c,hc,F,hF⟩ := h.tail_chord ha
  let J := insert (0:ℤ) F
  have hj : J.Nonempty := Finset.insert_nonempty _ _
  have sub : J ⊆ Finset.Icc (J.min' hj) (J.max' hj) :=
    fun i hi => Finset.mem_Icc.mpr ⟨J.min'_le i hi,J.le_max' i hi⟩
  have hz := Finset.mem_Icc.mp (sub (Finset.mem_insert_self _ _))
  have h₁ := (continuous_fst.tendsto (a,h.bundle))
  have h₂ := (continuous_snd.tendsto (a,h.bundle))
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp
    ((h.nearby hm hd ha h₁ h₂).and (h₂.eventually hF))
  refine ⟨δ,hδ,_,_,hz.1,hz.2,?_⟩
  intro b w hw hdist
  have hw' := hh (y := (b,w)) (by simpa [Prod.dist_eq,dist_eq_norm_sub,Real.norm_eq_abs] using hdist)
  have hf := hw'.1 hw
  refine ⟨hf,?_⟩
  rintro rfl ho
  exact order_from_finite (x := w) (y := h.bundle) hm hd hf.eq h.eq hc hj
    (fun i hi => hw'.2 i fun hi' => hi (Finset.mem_insert_of_mem hi')) fun i hi => ho i (sub hi)
end Crystal
