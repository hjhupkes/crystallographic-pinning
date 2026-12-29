import Crystal.Complexify

set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction Complex
open scoped Topology
variable {M : Frame} {a d : ℝ} {u : ℤ → ℝ} {U : CS}

def Zeros (M : Frame) (a d : ℝ) (z : CS) := equation M (d:ℂ) z a = 0

def LocallyAlone (M : Frame) (a d : ℝ) (U : CS) : Prop :=
  ∀ᶠ z in 𝓝 U, Zeros M a d z → z = U

theorem ordered_of_alone (h : ∀ (u : ℤ → ℝ) (hu : Front M a d u),
    LocallyAlone M a d (embed hu.bundle)) : OrderedIsolation M a d := by
  intro u hu
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (h u hu)
  refine ⟨ε/2,half_pos hε,fun v hv _ hclose => ?_⟩
  have hh : dist (embed hv.bundle) (embed hu.bundle) < ε := by
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr ?_)
      (half_lt_self hε)
    intro i
    rw [embed_apply,embed_apply,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (hclose i).le
  have hz : Zeros M a d (embed hv.bundle) := by
    unfold Zeros
    rw [embed_eq,hv.as_zero,map_zero]
  exact funext fun i => DFunLike.congr_fun (embed_injective (he hh hz)) i

theorem Phase.flat (P : Phase M (a:ℂ) (d:ℂ) U) (hu : Zeros M a d U)
    (hn : ¬ LocallyAlone M a d U) :
    ∀ᶠ t in 𝓝 (0:ℂ), Zeros M a d (P.V t) ∧ P.V t 0 = U 0 + t := by
  have hz : ∀ᶠ t in 𝓝 (0:ℂ), P.defect t = 0 := by
    rcases P.defect_reg.eventually_eq_zero_or_eventually_ne_zero with h|h
    · exact h
    exfalso
    apply hn
    have hh : Continuous (fun z : CS => z 0 - U 0) :=
      (evalCLM ℂ 0 : CS →L[ℂ] ℂ).continuous.sub continuous_const
    have ht := hh.tendsto U
    rw [sub_self] at ht
    filter_upwards [P.unique,ht.eventually (eventually_nhdsWithin_iff.mp h)] with z hz he heq
    have h₁ := hz heq
    by_cases h0 : z 0 - U 0 = 0
    · rw [h0,P.origin] at h₁
      exact h₁.symm
    apply False.elim
    apply he h0
    simp [Phase.defect,h₁]
  filter_upwards [hz,P.defect_eq hu] with t ht he
  refine ⟨by unfold Zeros; rw [he,ht,zero_smul],?_⟩
  unfold Phase.defect at ht
  linear_combination ht

theorem Front.complex_tangent (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d)
    (P : Phase M (a:ℂ) (d:ℂ) (embed h.bundle)) :
    ∀ i, 0 < (deriv P.V 0 i).re := by
  obtain ⟨Q⟩ := h.phase hm hd ha he
  obtain ⟨hp,hq,hl⟩ := h.phase_tangent hm hd ha he Q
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
  exact hp

end Crystal
