import Crystal.Tilt
import Crystal.Variation

/-! Define pinning via the real stationary wave equation. The shifts need
not be rational. A monotone profile is allowed to jump. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology

structure Wave (x y a d : ℝ) (φ : ℝ → ℝ) : Prop where
  range : ∀ t, φ t ∈ Set.Icc (0:ℝ) 1
  mono : Monotone φ
  left : Tendsto φ atBot (𝓝 0)
  right : Tendsto φ atTop (𝓝 1)
  eq : ∀ t, d * (φ (t+x) + φ (t-x) + φ (t+y) + φ (t-y) - 4*φ t) + f a (φ t) = 0

def pinSet (x y d : ℝ) : Set ℝ :=
  {a | a ∈ Set.Icc (0:ℝ) 1 ∧ ∃ φ, Wave x y a d φ}

def upper (x y d : ℝ) := sSup (pinSet x y d)
def edge (M : Frame) (d : ℝ) := upper M.p M.q d

variable {M : Frame} {x y a d : ℝ} {φ : ℝ → ℝ} {u : ℤ → ℝ}

theorem int_bot : Tendsto (fun n : ℤ => (n:ℝ)) atBot atBot := by
  apply tendsto_atBot.mpr
  intro b
  obtain ⟨i,hi⟩ := exists_int_lt b
  filter_upwards [eventually_le_atBot i] with j hj
  exact le_trans (by exact_mod_cast hj : (j:ℝ) ≤ i) hi.le

theorem integer_wave_iff (M : Frame) (a d : ℝ) :
    (∃ φ, Wave M.p M.q a d φ) ↔ ∃ u, Front M a d u := by
  constructor
  · rintro ⟨ψ,h⟩
    refine ⟨fun n => ψ n,⟨fun _ => h.range _, fun i j he => h.mono (by exact_mod_cast he),
      ?_⟩, h.left.comp int_bot,h.right.comp tendsto_intCast_atTop_atTop⟩
    intro n
    simpa only [normal,Int.cast_add,Int.cast_sub] using h.eq n
  · rintro ⟨v,h⟩
    refine ⟨fun t => v ⌊t⌋, fun _ => h.range _, h.mono.comp Int.floor_mono,
      h.left.comp ?_,h.right.comp ?_,?_⟩
    · apply tendsto_atBot.mpr
      intro i
      filter_upwards [eventually_le_atBot (i:ℝ)] with t ht
      simpa using Int.floor_mono ht
    · exact tendsto_atTop.mpr fun i => (eventually_ge_atTop (i:ℝ)).mono fun _ ht =>
        Int.le_floor.mpr ht
    · intro t
      simp only [Int.floor_add_intCast,Int.floor_sub_intCast]
      exact h.eq _

theorem Wave.scale (h : Wave x y a d φ) {c : ℝ} (hc : 0 < c) :
    Wave (c*x) (c*y) a d (fun t => φ (c⁻¹*t)) := by
  refine ⟨fun _ => h.range _,fun _ _ he => h.mono (mul_le_mul_of_nonneg_left he
    (inv_pos.mpr hc).le),h.left.comp (tendsto_id.const_mul_atBot (inv_pos.mpr hc)),
    h.right.comp (tendsto_id.const_mul_atTop (inv_pos.mpr hc)),?_⟩
  intro t
  simpa only [mul_add,mul_sub,inv_mul_cancel_left₀ hc.ne'] using h.eq (c⁻¹*t)

theorem pinSet_scale (x y d : ℝ) {c : ℝ} (hc : 0 < c) :
    pinSet (c*x) (c*y) d = pinSet x y d := by
  ext a
  constructor
  · rintro ⟨ha,ψ,h⟩
    refine ⟨ha,fun t => ψ ((c⁻¹)⁻¹*t),?_⟩
    simpa only [inv_mul_cancel_left₀ hc.ne'] using h.scale (inv_pos.mpr hc)
  · rintro ⟨ha,ψ,h⟩
    exact ⟨ha,_,h.scale hc⟩

theorem Wave.tilt {γ : ℝ} (hg : 0 < γ)
    (h : Wave (M.p + γ*M.r) (M.q + γ*M.s) a d φ) :
    Tilt M a d γ (fun z => φ (z.1+γ*z.2)) := by
  refine ⟨fun _ => h.range _, ?_,fun _ _ _ _ he => h.mono he,?_,?_⟩
  · rintro ⟨n,m⟩
    simp only [residual,Frame.e,Frame.f,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Int.cast_add,Int.cast_sub]
    convert h.eq ((n:ℝ)+γ*m) using 1
    ring_nf
  · simpa only [Int.cast_zero,zero_add,Function.comp_def] using
      h.left.comp (int_bot.const_mul_atBot hg)
  · simpa only [Int.cast_zero,zero_add,Function.comp_def] using
      h.right.comp (tendsto_intCast_atTop_atTop.const_mul_atTop hg)

theorem pinSet_bounded (x y d : ℝ) : BddAbove (pinSet x y d) :=
  ⟨1,fun _ ha => ha.1.2⟩

theorem edge_ge (M : Frame) (hd : 0 < d) : 1/2 ≤ edge M d := by
  exact le_csSup (pinSet_bounded _ _ _) ⟨by constructor <;> norm_num,
    (integer_wave_iff M _ d).mpr (balanced_front M hd)⟩

theorem Front.le_edge (h : Front M a d u) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    a ≤ edge M d :=
  le_csSup (pinSet_bounded _ _ _) ⟨ha,(integer_wave_iff M a d).mpr ⟨u,h⟩⟩

theorem layer_edge_bound (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Icc (1/2:ℝ) 1) {X : Field} (h : Layer M a d X)
    (h₁ : X (0,-1) ≤ 1/4) (h₂ : 1/4 ≤ X (0,0)) : a ≤ edge M d := by
  have hh : a ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ha.1],ha.2⟩
  rcases h.dichotomy hm hd hh with ⟨v,hv,he⟩|⟨_,_,ht⟩
  · rw [he] at h₁ h₂
    exact (front_of_level hm hd ha hv (by linarith) (by linarith)).le_edge hh
  · exact ht.high.le_edge hh

end Crystal
