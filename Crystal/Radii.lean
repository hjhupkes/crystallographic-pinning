import Crystal.LocalCurve

/-! The two radii in Propositions 4.1 and 4.2 can be chosen simultaneously. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology
variable {M : Frame} {a d : ℝ} {u : ℤ → ℝ} {U : CS}

/-- All of the scalar identities hold on the same disk. -/
theorem Phase.local_identities (P : Phase M (a:ℂ) (d:ℂ) U) (hu : Zeros M a d U) :
    ∀ᶠ t : ℂ in 𝓝 0, AnalyticAt ℂ P.V t ∧
      gauge M (a:ℂ) (d:ℂ) (P.V t) = gauge M (a:ℂ) (d:ℂ) U - t • source ℂ ∧
      equation M (d:ℂ) (P.V t) a = P.defect t • source ℂ ∧
      (¬ LocallyAlone M a d U → P.defect t = 0) := by
  have hf : ∀ᶠ t : ℂ in 𝓝 0, ¬ LocallyAlone M a d U → P.defect t = 0 := by
    by_cases h : LocallyAlone M a d U
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    filter_upwards [P.flat hu h] with t ht _
    rw [Phase.defect,ht.2]
    ring
  exact P.reg.eventually_analyticAt.and (P.identity.and ((P.defect_eq hu).and hf))

theorem Front.common_radii (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d)
    (P : Phase M (a:ℂ) (d:ℂ) (embed h.bundle)) (Q : Phase M a d h.bundle) :
    let U := embed h.bundle
    let G := gauge M (a:ℂ) (d:ℂ)
    ∃ (R r : ℝ) (J : CS → CS), 0 < r ∧ r < R ∧
      IsOpen (G '' Metric.ball U R) ∧ Metric.ball (G U) r ⊆ G '' Metric.ball U R ∧
      AnalyticOnNhd ℂ J (G '' Metric.ball U R) ∧
      Set.LeftInvOn J G (Metric.ball U R) ∧ Set.RightInvOn J G (G '' Metric.ball U R) ∧
      (∀ z ∈ Metric.ball U R, ∀ w : CS, Summable ⇑(fderiv ℂ G z w) → Summable w) ∧
      (∀ t : ℂ, ‖t‖ < r → AnalyticAt ℂ P.V t ∧ P.V t ∈ Metric.ball U R ∧
        (∀ z ∈ Metric.ball U R, G z = G U - t • source ℂ ↔ z = P.V t) ∧
        equation M (d:ℂ) (P.V t) a = P.defect t • source ℂ ∧
        (¬ LocallyAlone M a d U → P.defect t = 0)) ∧
      (∀ t : ℝ, |t| < r → P.V t = embed (Q.V t)) ∧
      ∀ z ∈ Metric.ball U r, Zeros M a d z →
        ‖z 0-U 0‖ < r ∧ P.V (z 0-U 0) = z ∧ P.defect (z 0-U 0) = 0 := by
  let U := embed h.bundle
  let G := gauge M (a:ℂ) (d:ℂ)
  have hu : Zeros M a d U := by unfold Zeros U; rw [embed_eq,h.as_zero,map_zero]
  let S := {z : CS | ∀ w : CS, Summable ⇑(fderiv ℂ G z w) → Summable w}
  have hs : S ∈ 𝓝 U := h.inverse_preserves_sums hd ha
  obtain ⟨R,r,J,hr,hrR,hsub,ho,hb,hj,hl,hright⟩ :=
    inverse_balls (gauge_analytic M (a:ℂ) (d:ℂ)) (h.complex_inverse hm hd ha he) hs
  have ht := P.reg.continuousAt.tendsto
  rw [P.origin] at ht
  obtain ⟨x,hx,hX⟩ := Metric.eventually_nhds_iff.mp
    ((P.local_identities hu).and (ht.eventually (Metric.ball_mem_nhds U (hr.trans hrR))))
  obtain ⟨y,hy,hY⟩ := Metric.eventually_nhds_iff.mp (h.phase_real hm hd ha he P Q)
  obtain ⟨z,hz,hZ⟩ := Metric.eventually_nhds_iff.mp (scalar_reduction P)
  let s := min (min r x) (min y z)
  have hs' : 0 < s := lt_min (lt_min hr hx) (lt_min hy hz)
  have h₁ : s ≤ min r x := min_le_left _ _
  have h₂ : s ≤ min y z := min_le_right _ _
  have hsr := h₁.trans (min_le_left r x)
  refine ⟨R,s,J,hs',hsr.trans_lt hrR,ho,(Metric.ball_subset_ball hsr).trans hb,
    hj,hl,hright,fun _ hz' => hsub hz',?_,?_,?_⟩
  · intro t hts
    have tx : dist t 0 < x := by rw [dist_zero_right]; exact hts.trans_le (h₁.trans (min_le_right _ _))
    obtain ⟨⟨ht',heq,hdef,hflat⟩,hv⟩ := hX tx
    refine ⟨ht',hv,fun w hw => ⟨fun hw' => hl.injOn hw hv (hw'.trans heq.symm),?_⟩,hdef,hflat⟩
    rintro rfl
    exact heq
  · intro t hts
    apply hY
    rw [Real.dist_eq,sub_zero]
    exact hts.trans_le (h₂.trans (min_le_left _ _))
  · intro w hw hw'
    have hdist : dist w U < s := hw
    refine ⟨?_,hZ (hdist.trans_le (h₂.trans (min_le_right _ _))) hw'⟩
    rw [← dist_eq_norm]
    exact (dist_coe_le_dist _).trans_lt hdist

end Crystal
