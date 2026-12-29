import Crystal.Interval

/-! Definition 1.1, Proposition 1.2 and Theorem 1.3. The profile equation
holds at every real argument. Both endpoints use the open parameter range. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology
variable {d : ℝ} {w : ℝ × ℝ}

theorem UnitDirection.nonzero (hw : UnitDirection w) : 0 < w.1^2+w.2^2 := by
  rw [show w.1^2+w.2^2 = 1 from hw]
  norm_num

def Admissible {I : Type} [LinearOrder I] (u : I → ℝ) : Prop :=
  Monotone u ∧ Tendsto u atBot (𝓝 0) ∧ Tendsto u atTop (𝓝 1)

def PinnedProfile (d : ℝ) (σ : ℝ × ℝ) (a : ℝ) (φ : ℝ → ℝ) : Prop :=
  Admissible φ ∧ ∀ ξ, d * (φ (ξ+σ.1) + φ (ξ-σ.1) + φ (ξ+σ.2) + φ (ξ-σ.2) - 4*φ ξ)
    + φ ξ * (1-φ ξ) * (φ ξ-a) = 0

def pinning (d : ℝ) (σ : ℝ × ℝ) : Set ℝ :=
  {a | a ∈ Set.Ioo (0:ℝ) 1 ∧ ∃ φ, PinnedProfile d σ a φ}

theorem pinned_iff {a : ℝ} {φ : ℝ → ℝ} :
    PinnedProfile d w a φ ↔ Wave w.1 w.2 a d φ := by
  constructor
  · rintro ⟨⟨hm,hl,hr⟩,he⟩
    exact ⟨fun t => ⟨le_of_tendsto hl ((eventually_le_atBot t).mono fun _ h => hm h),
      ge_of_tendsto hr ((eventually_ge_atTop t).mono fun _ h => hm h)⟩,hm,hl,hr,he⟩
  · exact fun h => ⟨⟨h.mono,h.left,h.right⟩,h.eq⟩

theorem pinning_eq (hd : 0 < d) (hw : UnitDirection w) :
    pinning d w = pinSet w.1 w.2 d := by
  rw [pinSet_open_range hd hw.nonzero]
  simp only [pinning,pinned_iff]

def aPlus (d : ℝ) (z : ℝ × ℝ) := sSup (pinning d z)
def aMinus (d : ℝ) (z : ℝ × ℝ) := sInf (pinning d z)

theorem endpoints (hd : 0 < d) (hw : UnitDirection w) :
    aPlus d w = upper w.1 w.2 d ∧ aMinus d w = lower w.1 w.2 d := by
  unfold aPlus aMinus upper lower
  rw [pinning_eq hd hw]
  exact ⟨rfl,rfl⟩

theorem balance_symmetry (hd : 0 < d) (hw : UnitDirection w) :
    1/2 ∈ pinning d w ∧ (∀ a, a ∈ pinning d w ↔ 1-a ∈ pinning d w) ∧
    aMinus d w = 1 - aPlus d w := by
  rw [pinning_eq hd hw,(endpoints hd hw).1,(endpoints hd hw).2]
  refine ⟨⟨by constructor <;> norm_num,balanced_wave _ _ hd⟩,?_,lower_eq _ _ hd⟩
  exact fun a => ⟨reflected,fun ha => by simpa using reflected ha⟩

theorem closed_interval (hd : 0 < d) (hw : UnitDirection w) :
    pinning d w = Set.Icc (aMinus d w) (aPlus d w) := by
  rw [pinning_eq hd hw,(endpoints hd hw).1,(endpoints hd hw).2]
  exact pinSet_interval hd hw.nonzero

theorem interval_structure (hd : 0 < d) (hw : UnitDirection w) :
    pinning d w = Set.Icc (aMinus d w) (aPlus d w) ∧
    0 < aMinus d w ∧ aMinus d w ≤ 1/2 ∧ 1/2 ≤ aPlus d w ∧ aPlus d w < 1 ∧
    aMinus d w = 1 - aPlus d w := by
  obtain ⟨hb,_,hs⟩ := balance_symmetry hd hw
  have he := closed_interval hd hw
  rw [he] at hb
  have hlo : aMinus d w ∈ pinning d w := he.symm ▸
    (show aMinus d w ∈ Set.Icc (aMinus d w) (aPlus d w) from ⟨le_rfl,hb.1.trans hb.2⟩)
  have hhi : aPlus d w ∈ pinning d w := he.symm ▸
    (show aPlus d w ∈ Set.Icc (aMinus d w) (aPlus d w) from ⟨hb.1.trans hb.2,le_rfl⟩)
  exact ⟨he,hlo.1.1,hb.1,hb.2,hhi.1.2,hs⟩

/-- Sample the front at every phase on the original square grid. -/
theorem grid_interval (hd : 0 < d) (hw : UnitDirection w) (a : ℝ) :
    a ∈ Set.Icc (aMinus d w) (aPlus d w) ↔
      a ∈ Set.Ioo (0:ℝ) 1 ∧ ∃ φ : ℝ → ℝ, Monotone φ ∧
        Tendsto φ atBot (𝓝 0) ∧ Tendsto φ atTop (𝓝 1) ∧
        ∀ s : ℝ, Stationary standard a d
          (fun z => φ (s+w.1*z.1+w.2*z.2)) := by
  rw [← (interval_structure hd hw).1,pinning_eq hd hw,
    pinSet_open_range hd hw.nonzero]
  constructor
  · rintro ⟨ha,φ,hφ⟩
    refine ⟨ha,φ,hφ.mono,hφ.left,hφ.right,?_⟩
    intro s z
    simp only [residual,standard,Frame.e,Frame.f,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub,Int.cast_add,Int.cast_sub,Int.cast_zero,Int.cast_one]
    convert hφ.eq (s+w.1*z.1+w.2*z.2) using 1
    ring_nf
  · rintro ⟨ha,φ,hm,hl,hr,he⟩
    refine ⟨ha,φ,?_,hm,hl,hr,?_⟩
    · exact fun t => ⟨le_of_tendsto hl ((eventually_le_atBot t).mono fun _ h => hm h),
        ge_of_tendsto hr ((eventually_ge_atTop t).mono fun _ h => hm h)⟩
    intro t
    simpa [residual,standard,Frame.e,Frame.f,sub_eq_add_neg] using he t (0,0)

/-- The strict jumps of both endpoints on the full punctured unit circle. -/
theorem crystallographic_jump (p q : ℤ) (hp : IsCoprime p q) (hd : 0 < d) :
    let w := unitNormal p q
    UnitDirection w ∧ (approaches w).NeBot ∧
    aMinus d w < 1/2 ∧ 1/2 < aPlus d w ∧
    limsup (aPlus d) (approaches w) < aPlus d w ∧
    aMinus d w < liminf (aMinus d) (approaches w) := by
  let w := unitNormal p q
  obtain ⟨hw,hu,hl,_⟩ := main_theorem p q hp hd
  have he : ∀ᶠ z in approaches w, aPlus d z = upper z.1 z.2 d ∧
      aMinus d z = lower z.1 z.2 d :=
    eventually_mem_nhdsWithin.mono fun _ hz => endpoints hd hz.1
  obtain ⟨hu',hl'⟩ := endpoints hd hw
  have hup : aPlus d =ᶠ[approaches w] (fun z => upper z.1 z.2 d) := he.mono fun _ h => h.1
  have hlo : aMinus d =ᶠ[approaches w] (fun z => lower z.1 z.2 d) := he.mono fun _ h => h.2
  dsimp only
  rw [hu',hl',limsup_congr hup,liminf_congr hlo]
  exact ⟨hw,approaches_neBot hw,hl,hu,crystallographic_limits p q hp hd⟩

end Crystal
