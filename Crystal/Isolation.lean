import Crystal.Rise
import Crystal.Build

/-! Ordered isolation and the strict angular gap for an arbitrary unimodular frame. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction Complex
open scoped Topology
variable {M : Frame} {a d c δ : ℝ} {U : CS} {F : Finset ℤ}

theorem eventually_small_strip (M : Frame) (hd : 0 < d) (hδ : 0 < δ)
    {w : CS} (hw : Summable (fun i => (w i).re)) (hp : ∀ i, 0 < (w i).re) :
    ∀ᶠ G : Finset ℤ in atTop,
      0 < (w 0 - (price d δ : ℂ) * (2*(δ:ℂ)) * ∑ i ∈ strip M G, w i).re := by
  let L := price d δ * (2*δ)
  have hl : 0 < L := mul_pos (price_pos hd hδ) (by positivity)
  have he := hw.hasSum.eventually (lt_mem_nhds (show
    (∑' i, (w i).re) - (w 0).re/L < ∑' i, (w i).re from sub_lt_self _ (div_pos (hp _) hl)))
  filter_upwards [he] with G hG
  have hn : Disjoint G (strip M G) := Finset.disjoint_left.mpr fun _ hi hj => strip_out hj hi
  have hh := hw.sum_le_tsum (G ∪ strip M G) (fun i _ => (hp i).le)
  rw [Finset.sum_union hn] at hh
  have hb : (∑ i ∈ strip M G, (w i).re) < (w 0).re/L := by linarith
  have hh' := (lt_div_iff₀ hl).mp hb
  unfold L at hh'
  norm_num [mul_re,mul_im,Complex.re_sum]
  linarith

/-- Proposition 5.3(ii). The score is a fixed polynomial on the whole
sequence space. The open disk lies strictly on its positive side. -/
theorem Control.interior_disk (h : Control a c δ U F) (hu : Zeros M a d U)
    (hd : 0 < d) (P : Phase M (a:ℂ) (d:ℂ) U)
    (hp : ∀ i, 0 < (deriv P.V 0 i).re)
    (hs : Summable (fun i => (deriv P.V 0 i).re))
    (hflat : ∀ᶠ t in 𝓝 (0:ℂ), P.defect t = 0) :
    ∀ᶠ G : Finset ℤ in atTop, ∃ z r, DiskIn (box M a d δ U G) P.V z r ∧
      ∀ t ∈ Metric.ball z r, 0 < (score M d δ U G (P.V t)).re := by
  filter_upwards [eventually_ge_atTop F,eventually_small_strip M hd h.rad hs hp] with G hG hg
  have H := h.mono hG
  have hr := P.reg.differentiableAt.hasDerivAt
  have hscore := increase (score_deriv M d δ G hr P.origin) hg
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ G, 0 < (P.V (ray t) i).im := by
    rw [eventually_all_finset]
    intro i _
    have hh : HasDerivAt (fun z => P.V z i) (deriv P.V 0 i) 0 :=
      (evalCLM ℂ i : CS →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hr
    simpa only [P.origin,h.real] using increase hh (hp i)
  have he : ∀ᶠ t in 𝓝 (0:ℂ), Zeros M a d (P.V t) ∧ P.V t 0 = U 0 + t := by
    filter_upwards [P.defect_eq hu,hflat] with t he ht
    refine ⟨by unfold Zeros; rw [he,ht,zero_smul],?_⟩
    unfold Phase.defect at ht
    linear_combination ht
  have ht := P.reg.continuousAt.tendsto
  rw [P.origin] at ht
  have hl := ray_lim.mono_right nhdsWithin_le_nhds
  obtain ⟨t,h₁,h₂,h₃,h₄,h₅⟩ := (hscore.and (hpos.and (hl.eventually
    (P.reg.eventually_analyticAt.and (he.eventually_nhds.and
      (Metric.tendsto_nhds.mp ht δ h.rad)))))).exists
  let z := ray t
  have htail : ∀ᶠ y in 𝓝 (P.V z), WithinTail δ U G y := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr h₅)] with y hy i _
    rw [← dist_eq_norm]
    exact (dist_coe_le_dist i).trans (Metric.mem_ball.mp hy).le
  have hbox := H.inside (M := M) hd htail h₂
  let S := {w : ℂ | Zeros M a d (P.V w) ∧ P.V w 0 = U 0 + w}
  have hi : Set.InjOn P.V S := by
    intro x hx y hy hxy
    exact add_left_cancel (hx.2.symm.trans ((DFunLike.congr_fun hxy 0).trans hy.2))
  have hk : ∀ᶠ w in 𝓝 z, P.V w ∈ box M a d δ U G := by
    filter_upwards [h₄,h₃.continuousAt.eventually hbox] with w hw hw'
    exact hw' hw.1
  have hzero : score M d δ U G (P.V 0) = 0 := by simp [P.origin,score,loss]
  have hval : 0 < (score M d δ U G (P.V z)).re := by
    simpa only [hzero,mul_zero,zero_im,Complex.I_mul_im] using h₁
  have hct := ((score_reg M d δ U G (P.V z)).comp h₃).continuousAt
  have hval' : ∀ᶠ w in 𝓝 z, 0 < (score M d δ U G (P.V w)).re :=
    (Complex.continuous_re.continuousAt.comp hct).eventually (lt_mem_nhds hval)
  obtain ⟨r,hr',hh⟩ := Metric.eventually_nhds_iff.mp
    (hk.and (h₃.eventually_analyticAt.and (h₄.and hval')))
  exact ⟨z,r,⟨hr',fun _ hw => (hh hw).2.1,hi.mono (fun _ hw => (hh hw).2.2.1),
    fun _ hw => (hh hw).1⟩,fun _ hw => (hh hw).2.2.2⟩

theorem Control.no_disk (h : Control a c δ U F) (hu : Zeros M a d U)
    (hm : M.unimodular) (hd : 0 < d) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (P : Phase M (a:ℂ) (d:ℂ) U) (hn : ¬ LocallyAlone M a d U)
    (hp : ∀ i, 0 < (deriv P.V 0 i).re)
    (hs : Summable (fun i => (deriv P.V 0 i).re)) : False := by
  have hf : ∀ᶠ t in 𝓝 (0:ℂ), P.defect t = 0 := by
    filter_upwards [P.flat hu hn] with t ht
    rw [Phase.defect,ht.2,add_sub_cancel_left,sub_self]
  obtain ⟨G,hG,z,r,hk,hs'⟩ := ((eventually_ge_atTop F).and
    (h.interior_disk hu hd P hp hs hf)).exists
  have hz : z ∈ Metric.ball z r := Metric.mem_ball_self hk.1
  have hb := Metric.isOpen_ball.mem_nhds hz
  have hh := (disk_mem (K := box M a d δ U G) (hk.2.1 z hz) (mem_of_superset hb (fun _ hx => hk.2.2.2 hx))
    hb hk.2.2.1).self_of_nhds
  exact (h.mono hG).no_score hu hm hd ha hh (hs' z hz)

theorem Front.isolated {u : ℤ → ℝ} (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) :
    LocallyAlone M a d (embed h.bundle) := by
  have hu : Zeros M a d (embed h.bundle) := by
    unfold Zeros
    rw [embed_eq,h.as_zero,map_zero]
  obtain ⟨P⟩ := phase_exists hu (h.complex_inverse hm hd ha he)
  obtain ⟨c,δ,F,hF⟩ := h.control ha
  by_contra hn
  apply hF.no_disk hu hm hd ha P hn (h.complex_tangent hm hd ha he P)
  obtain ⟨Q⟩ := h.phase hm hd ha he
  have hi := h.complex_inverse hm hd ha he
  rw [gauge_deriv] at hi
  have hz : deriv P.V 0 = embed (deriv Q.V 0) := by
    apply hi.injective
    have hh := P.linear_identity.self_of_nhds
    rw [P.origin] at hh
    rw [hh,embed_lin]
    have hh' := Q.linear_identity.self_of_nhds
    rw [Q.origin] at hh'
    rw [hh',map_neg]
    apply BoundedContinuousFunction.ext
    intro i
    simp [source_apply]; split <;> simp
  rw [hz]
  exact (h.corrector hm hd ha he Q).self_of_nhds.1

/-- Proposition 2.3, in the one-sided form used by both subsequent steps. -/
theorem endpoint_isolation (hm : M.unimodular) (hd : 0 < d) :
    OrderedIsolation M (edge M d) d := by
  apply ordered_of_alone
  intro u hu
  obtain ⟨j,hj⟩ := (hu.toProfile.both_signs hm hd
    ⟨0,1,hu.strict hm hd (by decide)⟩).2
  exact hu.isolated hm hd ⟨by linarith [edge_ge M hd],hj.trans_le (hu.range j).2⟩ rfl

/-- The three steps of Section 2 for one orientation of the transverse axis. -/
theorem endpoint_gap (hm : M.unimodular) (hd : 0 < d) : OneSidedJump M d := by
  have hi := endpoint_isolation hm hd
  by_contra hn
  obtain ⟨X,Q,U,ht⟩ := extract_transition hm hd hi hn
  exact exclude_transition hm hd hi ht

theorem crystallographic_pinning (hm : M.unimodular) (hd : 0 < d) :
    AngularJump M d ∧ 1/2 < edge M d := by
  have h := endpoint_gap hm hd
  exact ⟨combine_sides hm h (endpoint_gap (flip_unimodular hm) hd), h.positive hd⟩

end Crystal
