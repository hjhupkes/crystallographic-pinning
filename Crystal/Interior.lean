import Crystal.Initial

set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction Complex
open scoped Topology
variable {M : Frame} {a d c δ : ℝ} {U v : CS} {F : Finset ℤ}

def strip (M : Frame) (F : Finset ℤ) :=
  ((F.image (fun i => i + M.p) ∪ F.image (fun i => i - M.p)) ∪
    (F.image (fun i => i + M.q) ∪ F.image (fun i => i - M.q))) \ F

theorem strip_out {i : ℤ} (hi : i ∈ strip M F) : i ∉ F := (Finset.mem_sdiff.mp hi).2

theorem Control.interior (h : Control a c δ U F) (hu : Zeros M a d U)
    (hd : 0 < d) (hv : v ∈ box M a d δ U F)
    (hs : ∀ i ∈ strip M F, ‖v i-U i‖ < δ) :
    ∀ᶠ z in 𝓝 v, WithinTail δ U F z := by
  have hc := h.pos
  have hδ := h.rad
  have hγ : 0 < 4*d+c := by positivity
  let m := 4*d*δ/(4*d+c)
  have hm : m < δ := (div_lt_iff₀ hγ).mpr (by linarith [mul_pos hδ hc])
  have he : ∀ᶠ z in 𝓝 v, ∀ i ∈ strip M F, ‖z i - U i‖ < δ := by
    rw [eventually_all_finset]
    intro i hi
    have hh := ((evalCLM ℂ i : CS →L[ℂ] ℂ).continuous.sub
      (continuous_const (y := U i))).norm
    exact (hh.tendsto v).eventually (gt_mem_nhds (hs i hi))
  filter_upwards [he,Metric.ball_mem_nhds v (sub_pos.mpr hm)] with z hz hz' i hi
  by_cases hb : i ∈ strip M F
  · exact (hz i hb).le
  have hout : i+M.p ∉ F ∧ i-M.p ∉ F ∧ i+M.q ∉ F ∧ i-M.q ∉ F := by
    unfold strip at hb
    have hh := fun hmem => hb (Finset.mem_sdiff.mpr ⟨hmem,hi⟩)
    simp only [Finset.mem_union,Finset.mem_image] at hh
    exact ⟨fun h' => hh (.inl (.inr ⟨_,h',by omega⟩)),fun h' => hh (.inl (.inl ⟨_,h',by omega⟩)),
      fun h' => hh (.inr (.inr ⟨_,h',by omega⟩)),fun h' => hh (.inr (.inl ⟨_,h',by omega⟩))⟩
  have hh : WithinTail δ U F U := fun _ _ => by simpa using hδ.le
  have hp : ‖v i - U i‖ ≤ m := by
    apply (le_div_iff₀ hγ).mpr
    rw [mul_comm]
    exact h.contract hd hv.1 hu hv.2.1 hh hi (hv.2.1 _ hout.1) (hv.2.1 _ hout.2.1)
      (hv.2.1 _ hout.2.2.1) (hv.2.1 _ hout.2.2.2)
  have hdist := (dist_coe_le_dist (f := z) (g := v) i).trans_lt (Metric.mem_ball.mp hz')
  rw [← dist_eq_norm] at hp ⊢
  linarith [dist_triangle (z i) (v i) (U i)]

theorem Zeros.positive (hv : Zeros M a d v) (hm : M.unimodular) (hd : 0 < d)
    (hn : ∀ i, 0 ≤ (v i).im) (h0 : 0 < (v 0).im) (i : ℤ) : 0 < (v i).im := by
  have step (k : ℤ) (hk : (v k).im = 0) : (v (k+M.p)).im = 0 ∧ (v (k-M.p)).im = 0 ∧
      (v (k+M.q)).im = 0 ∧ (v (k-M.q)).im = 0 := by
    have hh := hv.imag k
    rw [hk,mul_zero,mul_zero,sub_zero,add_zero] at hh
    have he := (mul_eq_zero.mp hh).resolve_left hd.ne'
    have h₁ := hn (k+M.p)
    have h₂ := hn (k-M.p)
    have h₃ := hn (k+M.q)
    have h₄ := hn (k-M.q)
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  exact (hn i).lt_of_ne fun e => h0.ne' (propagate (P := fun k => (v k).im = 0) hm step e.symm 0)

theorem Control.separates (h : Control a c δ U F) (M : Frame) (hd : 0 < d) :
    Separates F (heart (box M a d δ U F)) := by
  intro p hp q hq he
  have hv := heart_sub _ hp
  have hw := heart_sub _ hq
  exact dist_le_zero.mp (h.compare hd hv.1 hw.1 hv.2.1 hw.2.1 le_rfl
    (fun i hi => by rw [he i hi,dist_self]))

theorem Control.inside (h : Control a c δ U F) (hd : 0 < d) (ht : ∀ᶠ z in 𝓝 v, WithinTail δ U F z)
    (hp : ∀ i ∈ F, 0 < (v i).im) :
    ∀ᶠ z in 𝓝 v, Zeros M a d z → z ∈ box M a d δ U F := by
  have he : ∀ᶠ z in 𝓝 v, ∀ i ∈ F, 0 < (z i).im := by
    rw [eventually_all_finset]
    intro i hi
    exact ((continuous_im.comp (evalCLM ℂ i : CS →L[ℂ] ℂ).continuous).tendsto v).eventually
      (lt_mem_nhds (hp i hi))
  filter_upwards [ht,he] with z hz hh he'
  exact ⟨he',hz,h.sign hd he' hz (fun i hi => (hh i hi).le)⟩


theorem reg_fixed (M : Frame) (a d : ℂ) (v : CS) :
    AnalyticAt ℂ (fun z : CS => equation M d z a) v := by
  have hh : AnalyticAt ℂ (fun z : CS => (z,a)) v := analyticAt_id.prod analyticAt_const
  have he := (equation_analytic M d _).comp hh
  exact he

theorem Control.splitting (h : Control a c δ U F) (hd : 0 < d)
    (hp : v ∈ box M a d δ U F) :
    ∃ T : CS →L[ℂ] CS, T.IsInvertible ∧
      (lin M (d:ℂ) (reactionDeriv (a:ℂ) v) - T).toLinearMap.HasFiniteRange := by
  have ht := hp.2.1
  have hout : ∀ᶠ i in cofinite, i ∉ F := by
    apply eventually_cofinite.mpr
    simp
  have hw (i : ℤ) (hi : i ∉ F) := h.sec i hi _ _ (ht i hi) (ht i hi)
  obtain ⟨i,hi⟩ := hout.exists
  have hb : 0 ≤ 1-c := (norm_nonneg _).trans (hw i hi)
  have h₀ : 4*‖(d:ℂ)‖ + (1-c) < ‖4*(d:ℂ)+1‖ := by
    rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_add]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,abs_of_pos (by positivity : 0 < 4*d+1)]
    linarith [h.pos]
  have h₁ : ∀ᶠ i in cofinite, ‖reactionDeriv (a:ℂ) v i + (4*(d:ℂ)+1) - 4*(d:ℂ)‖ ≤ 1-c := by
    filter_upwards [hout] with k hk
    have hh : reactionDeriv (a:ℂ) v k = slopeC a (v k) (v k) := by
      change v k*(1-v k)+(1-v k-v k)*(v k-constSeq ℂ a k) = _
      rw [constSeq_apply]
      unfold slopeC
      ring
    rw [hh,← add_assoc,add_right_comm,add_sub_cancel_right]
    exact hw k hk
  exact lin_split M _ _ _ hb h₀ h₁

/-- Proposition 5.3(i) holds on the entire compact set. -/
theorem Control.finite_control (h : Control a c δ U F) (M : Frame) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    IsCompact (box M a d δ U F) ∧ Separates F (box M a d δ U F) ∧
    ∀ v ∈ box M a d δ U F, ∃ T : CS →L[ℂ] CS, T.IsInvertible ∧
      (lin M (d:ℂ) (reactionDeriv (a:ℂ) v) - T).toLinearMap.HasFiniteRange := by
  refine ⟨h.box_compact M hd ha,?_,?_⟩
  · intro p hv q hw he
    exact dist_le_zero.mp (h.compare hd hv.1 hw.1 hv.2.1 hw.2.1 le_rfl
      (fun i hi => by rw [he i hi,dist_self]))
  · intro v hv
    exact h.splitting hd hv

set_option maxHeartbeats 800000 in
theorem stationary_chart (h : Control a c δ U F) (hd : 0 < d)
    (hp : v ∈ heart (box M a d δ U F)) :
    ∃ n, ChartDim (heart (box M a d δ U F)) v n := by
  let G := fun z : CS => equation M (d:ℂ) z a
  have ha : AnalyticAt ℂ G v := reg_fixed M a d v
  have he : fderiv ℂ G v = lin M (d:ℂ) (reactionDeriv (a:ℂ) v) := by
    have hh := (equation_analytic M (d:ℂ) (v,(a:ℂ))).differentiableAt.hasFDerivAt.comp v
      ((hasFDerivAt_id (𝕜 := ℂ) (x := v)).prodMk (hasFDerivAt_const (𝕜 := ℂ) (a:ℂ) v))
    refine hh.fderiv.trans ?_
    ext1 w
    change fderiv ℂ (fun z : CS × ℂ => equation M (d:ℂ) z.1 z.2) (v,(a:ℂ)) (w,0) = _
    rw [equation_deriv]
    simp
  obtain ⟨T,hi',hk⟩ := h.splitting hd (heart_sub _ hp)
  exact finite_chart ha hp (fun _ hz => (heart_sub _ hz).1) hi' (by rwa [he])

theorem Control.exclude (h : Control a c δ U F) (hu : Zeros M a d U)
    (hm : M.unimodular) (hd : 0 < d) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : Peak (heart (box M a d δ U F)) v) (hv : 0 < (v 0).im)
    (hs : ∀ i ∈ strip M F, ‖v i-U i‖ < δ) : False := by
  have hb := heart_sub _ hp.1
  have hi := h.inside (M := M) hd (h.interior hu hd hb hs) (fun i _ => hb.1.positive hm hd hb.2.2 hv i)
  apply no_local_peak (G := fun z => equation M (d:ℂ) z a) (h.box_compact M hd ha)
    (h.separates M hd) hp _ (fun _ hz => hz.1) hi (stationary_chart h hd hp.1)
  exact reg_fixed M a d v

end Crystal
