import Crystal.Front

/-! End profiles of arrays ordered by the lexicographic limit of nearby normals. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology

structure Layer (M : Frame) (a d : ℝ) (X : Field) : Prop where
  range : ∀ z, X z ∈ Set.Icc (0:ℝ) 1
  eq : Stationary M a d X
  mono : ∀ n, Monotone (fun m => X (n,m))
  between : ∀ n m m', X (n,m) ≤ X (n+1,m')

structure Transition (M : Frame) (a d : ℝ) (X : Field) (Q U : ℤ → ℝ) : Prop
    extends Layer M a d X where
  low : Front M a d Q
  high : Front M a d U
  left : ∀ n, Tendsto (fun m => X (n,m)) atBot (𝓝 (Q n))
  right : ∀ n, Tendsto (fun m => X (n,m)) atTop (𝓝 (U n))
  bounds : ∀ n m, Q n ≤ X (n,m) ∧ X (n,m) ≤ U n
  interlace : ∀ n, U n ≤ Q (n+1)
  gap : ∀ n, Q n < U n

variable {M : Frame} {X : Field} {a d : ℝ}

theorem Layer.limit_eq (h : Layer M a d X) {u : ℤ → ℝ} {F : Filter ℤ} [F.NeBot]
    (hl : ∀ n p : ℤ, Tendsto (fun m => X (n,m+p)) F (𝓝 (u n))) :
    ∀ n, normal M.p M.q a d u n = 0 := by
  intro n
  have ht (i p : ℤ) : Tendsto (fun m => X (i,m-p)) F (𝓝 (u i)) := by
    simpa only [sub_eq_add_neg] using hl i (-p)
  have hc : Tendsto (fun m => X (n,m)) F (𝓝 (u n)) := by simpa using hl n 0
  exact pass_residual (a := a) (d := d) tendsto_const_nhds
    (hl (n+M.p) M.r) (ht (n-M.p) M.r) (hl (n+M.q) M.s)
    (ht (n-M.q) M.s) hc (fun m => h.eq (n,m))

theorem Layer.dichotomy (h : Layer M a d X) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Icc (0:ℝ) 1) :
    (∃ u, Profile M a d u ∧ ∀ n m, X (n,m) = u n) ∨
    (∃ Q U, Transition M a d X Q U) := by
  let Q := fun n => ⨅ m, X (n,m)
  let U := fun n => ⨆ m, X (n,m)
  have l (n : ℤ) : BddBelow (Set.range fun m => X (n,m)) :=
    ⟨0, by rintro _ ⟨i,rfl⟩; exact (h.range _).1⟩
  have r (n : ℤ) : BddAbove (Set.range fun m => X (n,m)) :=
    ⟨1, by rintro _ ⟨i,rfl⟩; exact (h.range _).2⟩
  have hl (n : ℤ) : Tendsto (fun m => X (n,m)) atBot (𝓝 (Q n)) :=
    tendsto_atBot_ciInf (h.mono n) (l n)
  have hr (n : ℤ) : Tendsto (fun m => X (n,m)) atTop (𝓝 (U n)) :=
    tendsto_atTop_ciSup (h.mono n) (r n)
  have hb (n m : ℤ) : Q n ≤ X (n,m) ∧ X (n,m) ≤ U n :=
    ⟨ciInf_le (l n) m, le_ciSup (r n) m⟩
  have hu (n : ℤ) : Q n ≤ U n := (hb n 0).1.trans (hb n 0).2
  have hs (n : ℤ) : U n ≤ Q (n+1) :=
    ciSup_le fun m => le_ciInf fun m' => h.between n m m'
  have hQ : Profile M a d Q :=
    ⟨fun n => isClosed_Icc.mem_of_tendsto (hl n) (Eventually.of_forall fun _ => h.range _),
    monotone_int_of_le_succ fun i => (hu i).trans (hs i),
    h.limit_eq (F := atBot) fun n k =>
      (hl n).comp (tendsto_atBot_add_const_right atBot k tendsto_id)⟩
  have hU : Profile M a d U :=
    ⟨fun n => isClosed_Icc.mem_of_tendsto (hr n) (Eventually.of_forall fun _ => h.range _),
    monotone_int_of_le_succ fun i => (hs i).trans (hu _),
    h.limit_eq (F := atTop) fun n k =>
      (hr n).comp (tendsto_atTop_add_const_right atTop k tendsto_id)⟩
  by_cases he : Q = U
  · exact Or.inl ⟨U,hU,fun n m => le_antisymm (hb n m).2 (he ▸ (hb n m).1)⟩
  have hg (n : ℤ) : Q n < U n :=
    lt_of_le_of_ne (hu n) (fun hh => he (ordered_touch hm hd hQ.eq hU.eq hu hh))
  exact Or.inr ⟨Q,U,h,hQ.front hm hd ha ⟨0,1,(hg 0).trans_le (hs 0)⟩,
    hU.front hm hd ha ⟨0,1,(hs 0).trans_lt (hg 1)⟩,hl,hr,hb,hs,hg⟩

/-- Limits commute with the finite stencil, also when the detuning varies. -/
theorem stationary_limit {ι : Type} {F : Filter ι} [F.NeBot]
    {Y : ι → Field} {A : ι → ℝ} (ha : Tendsto A F (𝓝 a))
    (h : ∀ z, Tendsto (fun i => Y i z) F (𝓝 (X z)))
    (he : ∀ i, Stationary M (A i) d (Y i)) : Stationary M a d X :=
  fun z => pass_residual ha (h (z+M.e)) (h (z-M.e)) (h (z+M.f)) (h (z-M.f))
    (h z) (fun i => he i z)

/-- A single ultrafilter chooses all the limits, without losing the order in a level
index. This compactness lemma is used once per coordinate. -/
theorem unit_limit {ι : Type} (F : Ultrafilter ι) {x : ι → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
    ∃ b ∈ Set.Icc (0:ℝ) 1, Tendsto x (F : Filter ι) (𝓝 b) := by
  exact isCompact_Icc.ultrafilter_le_nhds (F.map x)
    (le_principal_iff.mpr (show ∀ᶠ i in (F : Filter ι), x i ∈ Set.Icc (0:ℝ) 1 from
      Eventually.of_forall hx))

end Crystal
