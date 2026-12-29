import Crystal.Build

/-! Propositions 7.1 and 7.2 in the supremum norm. The sliding argument
does not require the inequality at y = -1. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology
variable {M : Frame} {a d δ : ℝ} {u : ℤ → ℝ} {F : Finset ℤ}

/-- The two inequalities in (7.2). -/
def FitsOn (H : Curve) (U : Space ℝ) (J : Finset ℤ) (δ : ℝ) : Prop :=
  (∃ b < δ, ∀ y, ‖H y-U‖ ≤ b) ∧ ∀ i ∈ J, ∀ y : ℝ, 1 ≤ y → U i < H y i

/-- The uniform residual bound (7.3), for every transverse translation. -/
def StrictFamily (M : Frame) (a d ε κ : ℝ) (H : Curve) : Prop :=
  ∀ θ z, residual M a d (fun i => H (ε*i.2+θ) i.1) z ≤ -κ

theorem Transition.slide_curve (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Icc (1/2:ℝ) 1) {X : Field} {Q : ℤ → ℝ}
    (ht : Transition M a d X Q u) :
    ∃ (l r : ℤ) (δ : ℝ), 0 ∈ Finset.Icc l r ∧ 0 < δ ∧
      ∀ (H : Curve) (ε κ : ℝ), UniformContinuous H → 0 < ε → 0 < κ →
        FitsOn H ht.high.bundle (Finset.Icc l r) δ → StrictFamily M a d ε κ H →
        ∀ θ : ℝ, ∀ z, X z ≤ H (ε*z.2+θ) z.1 := by
  obtain ⟨l,r,ρ,h₀,hρ,_,hs⟩ := ht.sliding hm hd ha
  refine ⟨l,r,ρ,h₀,hρ,?_⟩
  rintro H ε κ hH hε hκ ⟨⟨b,hb,hc⟩,hr⟩ hstrict
  refine (hs ε κ (fun y i => H y i) ⟨hε,hκ,?_,hr,?_,hstrict⟩).2
  · intro y i
    exact ((H y-ht.high.bundle).norm_coe_le_norm i).trans_lt ((hc y).trans_lt hb)
  · intro η hη
    obtain ⟨γ,hγ,hh⟩ := Metric.uniformContinuous_iff.mp hH η hη
    refine ⟨γ,hγ,fun x y hxy i => ?_⟩
    rw [← Real.dist_eq] at hxy ⊢
    exact (dist_coe_le_dist i).trans_lt (hh hxy)

theorem Front.supersolution (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) (P : Phase M a d h.bundle)
    (hs : ∀ᶠ t in 𝓝[≠] (0:ℝ), P.defect t < 0) (hδ : 0 < δ) (hf : 0 ∈ F) :
    ∃ (H : Curve) (ε κ : ℝ), UniformContinuous H ∧ 0 < ε ∧ 0 < κ ∧
      FitsOn H h.bundle F δ ∧ StrictFamily M a d ε κ H ∧ H (-1) 0 < u 0 := by
  obtain ⟨B⟩ := h.construct hm hd ha he P hs (half_pos hδ) F
  have hb (y : ℝ) (i : ℤ) : ‖B.V y i‖ ≤ 1 + δ/2 := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(h.range i).1,(h.range i).2,abs_lt.mp (B.close y i)]
  let H : Curve := fun y => ofNormedAddCommGroup (B.V y) continuous_of_discreteTopology
    (1+δ/2) (hb y)
  refine ⟨H,B.ε,B.κ,?_,B.step,B.margin,⟨⟨δ/2,half_lt_self hδ,?_⟩,B.right⟩,B.strict,B.left 0 hf⟩
  · apply Metric.uniformContinuous_iff.mpr
    intro η hη
    obtain ⟨γ,hγ,hg⟩ := B.uniform _ (half_pos hη)
    refine ⟨γ,hγ,fun {x y} hxy => lt_of_le_of_lt ?_ (half_lt_self hη)⟩
    apply (BoundedContinuousFunction.dist_le (half_pos hη).le).mpr
    intro i
    rw [Real.dist_eq] at hxy ⊢
    exact (hg x y hxy i).le
  · intro y
    apply (BoundedContinuousFunction.norm_le (half_pos hδ).le).mpr
    intro i
    exact (B.close y i).le

end Crystal
