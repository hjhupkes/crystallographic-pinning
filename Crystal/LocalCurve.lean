import Crystal.Estimates
import Crystal.Correct

/-! The modified equation and the scalar reduction of Section 4. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology
variable {M : Frame} {a d c : ℝ} {u : ℤ → ℝ}

/-- The complex summability estimate in Lemma 3.5. -/
theorem complex_summable {V w : CS} (hd : 0 < d) (hc : 0 < c)
    (ht : ∀ᶠ i in cofinite, ‖1 + V i‖ ≤ 1-c)
    (hs : Summable ⇑(lin M (d:ℂ) V w)) : Summable w := by
  apply Summable.of_norm
  apply mass_bound (M := M) hd hc (fun i => norm_nonneg _) (C := ‖w‖)
    (fun i => w.norm_coe_le_norm _) hs.norm
  filter_upwards [ht] with i hi
  have he : 4*d+c ≤ ‖4*(d:ℂ)-V i‖ := by
    have hr := (Complex.re_le_norm _).trans hi
    simp only [Complex.add_re,Complex.one_re] at hr
    apply le_trans _ (Complex.re_le_norm _)
    norm_num
    linarith
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
  have h : (4*(d:ℂ)-V i)*w i = (d:ℂ)*(w (i+M.p)+w (i-M.p)+w (i+M.q)+w (i-M.q)) -
      lin M (d:ℂ) V w i := by rw [lin_apply]; ring
  rw [← norm_mul,h]
  refine (norm_sub_le ..).trans (add_le_add ?_ le_rfl)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  apply mul_le_mul_of_nonneg_left _ hd.le
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add (norm_add_le ..) le_rfl)) le_rfl)

/-- Near U, whenever the modified derivative sends a vector into ℓ¹,
the vector itself belongs to ℓ¹. -/
theorem Front.inverse_preserves_sums (h : Front M a d u) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ z in 𝓝 (embed h.bundle), ∀ w : CS,
      Summable ⇑(fderiv ℂ (gauge M (a:ℂ) (d:ℂ)) z w) → Summable w := by
  obtain ⟨μ,δ,hμ,hδ,ht⟩ := h.tail_secants ha
  filter_upwards [Metric.ball_mem_nhds (embed h.bundle) hδ] with z hz w hs
  rw [gauge_deriv] at hs
  have hp : Summable ⇑(pin ℂ w) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro i hi
    change w 0 * source ℂ i = 0
    simp only [Finset.mem_singleton] at hi
    simp [Ne.symm hi]
  apply complex_summable (M := M) (V := reactionDeriv (a:ℂ) z) hd hμ _ (by
    convert hs.add hp using 1
    funext i
    exact (sub_add_cancel _ _).symm)
  filter_upwards [ht] with i hi
  have hh : ‖z i - (u i:ℂ)‖ ≤ δ := by
    rw [← dist_eq_norm]
    exact (dist_coe_le_dist (f := z) (g := embed h.bundle) i).trans (Metric.mem_ball.mp hz).le
  have he : reactionDeriv (a:ℂ) z i = slopeC a (z i) (z i) := by
    change z i*(1-z i)+(1-z i-z i)*(z i-constSeq ℂ a i) = _
    rw [constSeq_apply]
    unfold slopeC
    ring
  rw [he]
  exact hi a _ _ (by simpa using hδ.le) hh hh

/-- A complex local phase agrees with the real local phase on the real axis. -/
theorem Front.phase_real (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d)
    (P : Phase M (a:ℂ) (d:ℂ) (embed h.bundle)) (Q : Phase M a d h.bundle) :
    ∀ᶠ t : ℝ in 𝓝 0, P.V t = embed (Q.V t) := by
  obtain ⟨G,_,_,_,hl⟩ := local_chart (gauge_analytic M (a:ℂ) (d:ℂ) (embed h.bundle))
    (h.complex_inverse hm hd ha he)
  have hc : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  have hp := P.reg.continuousAt.tendsto
  have hq := Q.reg.continuousAt.tendsto
  rw [P.origin] at hp
  rw [Q.origin] at hq
  have hem (z : Space ℝ) :
      gauge M (a:ℂ) (d:ℂ) (embed z) = embed (gauge M a d z) := by
    unfold gauge
    rw [embed_eq,map_sub]
    congr 1
    apply BoundedContinuousFunction.ext
    intro i
    change embed z 0 * source ℂ i = ((z 0 * source ℝ i : ℝ):ℂ)
    simp only [embed_apply,source_apply]
    split <;> simp
  filter_upwards [hc.eventually P.identity,Q.identity,(hp.comp hc).eventually hl,
    ((embed.continuous.tendsto _).comp hq).eventually hl] with t hp' hq' hp₁ hq₁
  have eq : gauge M (a:ℂ) (d:ℂ) (P.V t) = gauge M (a:ℂ) (d:ℂ) (embed (Q.V t)) := by
    rw [hp',hem,hem,hq',map_sub]
    congr 1
    apply BoundedContinuousFunction.ext
    intro i
    change (t:ℂ) * source ℂ i = ((t * source ℝ i : ℝ):ℂ)
    simp only [source_apply]
    split <;> simp
  exact hp₁.symm.trans ((congrArg G eq).trans hq₁)

/-- The normalized tangent spans the complex kernel as well. -/
theorem Front.complex_kernel (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d)
    (Q : Phase M a d h.bundle) (z : CS)
    (hz : lin M (d:ℂ) (reactionDeriv (a:ℂ) (embed h.bundle)) z = 0) :
    z = z 0 • embed (deriv Q.V 0) := by
  have hi := h.complex_inverse hm hd ha he
  rw [gauge_deriv] at hi
  apply hi.injective
  rw [map_smul,embed_lin]
  have hq := Q.linear_identity.self_of_nhds
  rw [Q.origin] at hq
  rw [hq,map_neg,smul_neg]
  change lin M (d:ℂ) (reactionDeriv (a:ℂ) (embed h.bundle)) z - z 0 • source ℂ =
    -(z 0 • embed (source ℝ))
  have hs : embed (source ℝ) = source ℂ := by
    ext i
    simp [source_apply]
    split <;> simp
  rw [hz,zero_sub,hs]

/-- Every solution near U is recovered by the value at site zero,
and the corresponding parameter is a zero of the defect. -/
theorem scalar_reduction {U : CS} (P : Phase M (a:ℂ) (d:ℂ) U) :
    ∀ᶠ z in 𝓝 U, Zeros M a d z →
      P.V (z 0-U 0) = z ∧ P.defect (z 0-U 0) = 0 := by
  filter_upwards [P.unique] with z hz he
  exact ⟨hz he,by rw [Phase.defect,hz he,sub_self]⟩

/-- Proposition 4.1. Choose nested balls and an analytic inverse on the
image of the larger one. -/
theorem inverse_balls {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {G : E → E} {U : E} (ha : ∀ x, AnalyticAt ℂ G x)
    (hi : (fderiv ℂ G U).IsInvertible) {S : Set E} (hs : S ∈ 𝓝 U) :
    ∃ (R r : ℝ) (J : E → E), 0 < r ∧ r < R ∧ Metric.ball U R ⊆ S ∧
      IsOpen (G '' Metric.ball U R) ∧ Metric.ball (G U) r ⊆ G '' Metric.ball U R ∧
      AnalyticOnNhd ℂ J (G '' Metric.ball U R) ∧
      Set.LeftInvOn J G (Metric.ball U R) ∧ Set.RightInvOn J G (G '' Metric.ball U R) := by
  obtain ⟨J,hJ,h0,hr,hl⟩ := local_chart (ha U) hi
  have hc : Continuous G := continuous_iff_continuousAt.mpr fun x => (ha x).continuousAt
  have ho : ∀ᶠ x in 𝓝 U, x ∈ S ∧ J (G x) = x ∧ AnalyticAt ℂ J (G x) ∧
      ∀ᶠ y in 𝓝 (G x), G (J y) = y :=
    (show ∀ᶠ x in 𝓝 U, x ∈ S from hs).and (hl.and ((hc.tendsto U).eventually
      (hJ.eventually_analyticAt.and hr.eventually_nhds)))
  obtain ⟨R,hR,hb⟩ := Metric.eventually_nhds_iff.mp ho
  have hopen : IsOpen (G '' Metric.ball U R) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨_,he,hj,hh⟩ := hb (Metric.mem_ball.mp hx)
    have ht := hj.continuousAt.tendsto
    rw [he] at ht
    filter_upwards [hh,ht.eventually (Metric.isOpen_ball.mem_nhds hx)] with y hy hy'
    exact ⟨J y,hy',hy⟩
  obtain ⟨r,hr',hh⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds
    (Set.mem_image_of_mem G (Metric.mem_ball_self hR)))
  refine ⟨R,min r (R/2),J,lt_min hr' (half_pos hR),
    (min_le_right _ _).trans_lt (half_lt_self hR),fun _ hx => (hb hx).1,hopen,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hh,?_,fun _ hx => (hb hx).2.1,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (hb hx).2.2.1
  · rintro _ ⟨x,hx,rfl⟩
    exact congrArg G (hb hx).2.1

end Crystal
