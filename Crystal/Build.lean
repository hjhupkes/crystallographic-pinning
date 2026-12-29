import Crystal.Residual

/-! Construction of a strict comparison family from ordered isolation. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology
variable {M : Frame} {a d r ρ : ℝ} {u : ℤ → ℝ} {U : Space ℝ} {F : Finset ℤ}

structure Fit (P : Phase M a d U) (F : Finset ℤ) (ρ t : ℝ) : Prop where
  good : Good P t
  close : dist (P.V t) U < ρ
  right : 0 < t → ∀ i ∈ F, U i < P.V t i
  left : t < 0 → ∀ i ∈ F, P.V t i < U i

theorem Front.fit (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) (P : Phase M a d h.bundle)
    (hi : ∀ᶠ t in 𝓝[≠] (0:ℝ), P.defect t < 0) (hρ : 0 < ρ) (F : Finset ℤ) :
    ∀ᶠ t in 𝓝 0, Fit P F ρ t := by
  have ht := P.reg.continuousAt.tendsto
  rw [P.origin] at ht
  have hl : ∀ᶠ t in 𝓝[<] (0:ℝ), ∀ i ∈ F, P.V t i < u i := by
    rw [eventually_all_finset]
    exact fun i _ => h.phase_left hm hd ha he P i
  have hr : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ F, u i < P.V t i := by
    rw [eventually_all_finset]
    intro i _
    have hp := (h.phase_tangent hm hd ha he P).1 i
    have hs := P.reg.differentiableAt.hasDerivAt.tendsto_slope_zero_right
    simp only [zero_add,P.origin] at hs
    have hh := ((evalCLM ℝ i : Space ℝ →L[ℝ] ℝ).continuous.tendsto _).comp hs
    filter_upwards [eventually_mem_nhdsWithin,hh.eventually (lt_mem_nhds hp)] with t ht' he'
    change 0 < t⁻¹ * (P.V t i - u i) at he'
    exact sub_pos.mp (pos_of_mul_pos_right he' (inv_nonneg.mpr (le_of_lt ht')))
  filter_upwards [h.good hm hd ha he P hi,Metric.tendsto_nhds.mp ht ρ hρ,
    eventually_nhdsWithin_iff.mp hr,eventually_nhdsWithin_iff.mp hl] with t g hc hr' hl'
  exact ⟨g,hc,hr',hl'⟩

namespace Phase
variable (P : Phase M a d U)

def family (r : ℝ) : Resid := fun z => row (lift r P.V) (weighted r P.W) (P.Z r) z.1 z.2

@[simp] theorem family_zero (r x : ℝ) : P.family r (x,0) = P.V (shape r x) := by
  simp [family,row,lift]

theorem family_cont {x t : ℝ} (g : Good P (shape r x)) :
    ContinuousAt (P.family r) (x,t) :=
  (row_reg (lift_reg g.reg) (weighted_reg g.corr) (P.Z_reg g.reg g.corr g.inv)).continuousAt

theorem family_uniform (t : ℝ) (hg : ∀ x ∈ band, Good P (shape r x)) :
    UniformContinuous (fun s => P.family r (coord s,t)) := by
  have hc : ContinuousOn (fun x => P.family r (x,t)) band := by
    intro x hx
    have h : ContinuousAt (fun y : ℝ => (y,t)) x := by fun_prop
    exact (((P.family_cont (t := t) (hg x hx)).tendsto.comp h.tendsto).mono_left nhdsWithin_le_nhds)
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  obtain ⟨η,hη,he⟩ := Metric.uniformContinuous_iff.mp coord_uniform δ hδ
  exact ⟨η,hη,fun {x y} h => hh _ (coord_mem x) _ (coord_mem y) (he h)⟩

theorem barrier (hr : 0 < r) (hz : P.Z r 0 0 < 0)
    (hf : ∀ x ∈ band, Fit P F ρ (shape r x)) :
    Nonempty (Barrier M a d U F ρ) := by
  have hg (x) (hx : x ∈ band) := (hf x hx).good
  have hc : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ band, dist (P.family r (x,t)) U < ρ := by
    apply tube isCompact_Icc
    intro x hx
    refine (P.family_cont (t := 0) (hg x hx)).tendsto.eventually (p := fun v => dist v U < ρ) ?_
    exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [family_zero]; exact (hf x hx).close))
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ Set.Icc (coord 1) 1, ∀ i ∈ F, U i < P.family r (x,t) i := by
    apply tube isCompact_Icc
    intro x hx
    have hx' : x ∈ band := ⟨(coord_mem 1).1.trans hx.1,hx.2⟩
    rw [eventually_all_finset]
    intro i hi
    have hh := ((evalCLM ℝ i : Space ℝ →L[ℝ] ℝ).continuous.tendsto _).comp
      (P.family_cont (t := 0) (hg x hx')).tendsto
    exact hh.eventually (lt_mem_nhds (show U i < P.family r (x,0) i by
      rw [family_zero]; exact (hf x hx').right (shape_pos hr hx' (coord_pos.trans_le hx.1)) i hi))
  have hl : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ F, P.family r (coord (-1),t) i < U i := by
    rw [eventually_all_finset]
    intro i hi
    have ht : Tendsto (fun t : ℝ => (coord (-1),t)) (𝓝 0) (𝓝 (coord (-1),0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hh := ((evalCLM ℝ i : Space ℝ →L[ℝ] ℝ).continuous.tendsto _).comp
      ((P.family_cont (hg _ (coord_mem (-1)))).tendsto.comp ht)
    exact hh.eventually (gt_mem_nhds (show P.family r (coord (-1),0) i < U i by
      rw [family_zero]; exact (hf _ (coord_mem (-1))).left (shape_neg hr coord_left) i hi))
  obtain ⟨t,ht,hs,htc,htb,htl⟩ := ((eventually_mem_nhdsWithin (a := 0) (s := Set.Ioi (0:ℝ))).and
    ((P.R_strict hr hz hg).and ((hc.and (hb.and hl)).filter_mono nhdsWithin_le_nhds))).exists
  have ht' : 0 < t := ht
  refine ⟨⟨fun s => P.family r (coord s,t),t,r^2*t^2,ht',by positivity,?_,?_,?_,?_,htl⟩⟩
  · intro s i
    have h := (dist_coe_le_dist (f := P.family r (coord s,t)) (g := U) i).trans_lt
      (htc _ (coord_mem s))
    rwa [Real.dist_eq] at h
  · intro δ hδ
    obtain ⟨η,hη,hh⟩ := Metric.uniformContinuous_iff.mp (P.family_uniform t hg) δ hδ
    refine ⟨η,hη,fun x y hxy i => ?_⟩
    rw [← Real.dist_eq] at hxy ⊢
    exact (dist_coe_le_dist i).trans_lt (hh hxy)
  · intro b z
    have h := hs _ (coord_mem (t*z.2+b)) z.1
    rw [neg_mul] at h
    exact (bent_eq M a d _ _ _ t b z).trans_le h
  · exact fun i hi s h => htb _ ⟨coord_right h,(coord_mem s).2⟩ i hi

end Phase

/-- Proposition 7.2. The construction uses only the sign of the defect
of the upper discrete profile. -/
theorem Front.construct (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) (P : Phase M a d h.bundle)
    (hs : ∀ᶠ t in 𝓝[≠] (0:ℝ), P.defect t < 0)
    (hρ : 0 < ρ) (F : Finset ℤ) : Nonempty (Barrier M a d u F ρ) := by
  have hf := small_shape (h.fit hm hd ha he P hs hρ F)
  obtain ⟨r,hr,hz,hfit⟩ := ((eventually_mem_nhdsWithin (a := 0) (s := Set.Ioi (0:ℝ))).and
    ((h.bend_sign hm hd ha he P).and (hf.filter_mono nhdsWithin_le_nhds))).exists
  exact P.barrier (r := r) hr hz hfit

theorem barriers_of_isolation (hm : M.unimodular) (hd : 0 < d)
    (hi : OrderedIsolation M (edge M d) d) : HasBarriers M (edge M d) d := by
  intro X Q U ht F _ ρ hρ
  have ha₀ : 0 < edge M d := by linarith [edge_ge M hd]
  obtain ⟨j,hj⟩ := (ht.high.toProfile.both_signs hm hd
    ⟨0,1,(ht.interlace 0).trans_lt (ht.gap 1)⟩).2
  have ha : edge M d ∈ Set.Ioo (0:ℝ) 1 := ⟨ha₀,hj.trans_le (ht.high.range j).2⟩
  obtain ⟨P⟩ := ht.high.phase hm hd ha rfl
  exact ht.high.construct hm hd ha rfl P (ht.high.defect_strict hm hd ha rfl P hi)
    hρ F

/-- Proposition 2.6. Exclusion uses the local phase, the correctors and sliding.
It does not use a failure of the angular gap. -/
theorem exclude_transition (hm : M.unimodular) (hd : 0 < d)
    (hi : OrderedIsolation M (edge M d) d) {X : Field} {Q U : ℤ → ℝ}
    (ht : Transition M (edge M d) d X Q U) : False :=
  exclude_layer hm hd (edge_range M hd) (barriers_of_isolation hm hd hi) ht

theorem jump_of_isolation (hm : M.unimodular) (hd : 0 < d)
    (hi : OrderedIsolation M (edge M d) d) : AngularJump M d ∧ 1/2 < edge M d := by
  have turn (u : ℤ → ℝ) (hu : Front M.flip (edge M.flip d) d u) :
      Front M (edge M d) d u := ⟨⟨hu.range,hu.mono,hu.eq⟩,hu.left,hu.right⟩
  have hi' : OrderedIsolation M.flip (edge M.flip d) d := by
    intro u hu
    obtain ⟨δ,hδ,his⟩ := hi _ (turn u hu)
    exact ⟨δ,hδ,fun v hv => his _ (turn v hv)⟩
  exact jump_of_isolation_and_barriers hm hd hi (barriers_of_isolation hm hd hi)
    (barriers_of_isolation (flip_unimodular hm) hd hi')

end Crystal
