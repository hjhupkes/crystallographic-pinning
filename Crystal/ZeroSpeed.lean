import Crystal.Endpoints
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Taking right limits converts a stationary profile equation holding
Lebesgue almost everywhere into a pointwise equation, even at jumps. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter Function MeasureTheory
open scoped Topology
variable {x y a d : ℝ} {φ : ℝ → ℝ}

def zeroSpeedSet (x y d : ℝ) : Set ℝ :=
  {a | a ∈ Set.Ioo (0:ℝ) 1 ∧ ∃ φ : ℝ → ℝ, Monotone φ ∧
    Tendsto φ atBot (𝓝 0) ∧ Tendsto φ atTop (𝓝 1) ∧
    ∀ᵐ t : ℝ, d*(φ (t+x)+φ (t-x)+φ (t+y)+φ (t-y)-4*φ t) + f a (φ t) = 0}

theorem wave_rightLim (hm : Monotone φ) (hl : Tendsto φ atBot (𝓝 0))
    (hr : Tendsto φ atTop (𝓝 1))
    (he : ∀ᵐ t : ℝ, d*(φ (t+x)+φ (t-x)+φ (t+y)+φ (t-y)-4*φ t) + f a (φ t) = 0) :
    Wave x y a d (rightLim φ) := by
  have hb (t : ℝ) : φ t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_of_tendsto hl ((eventually_le_atBot t).mono fun _ h => hm h),
     ge_of_tendsto hr ((eventually_ge_atTop t).mono fun _ h => hm h)⟩
  refine ⟨fun t => isClosed_Icc.mem_of_tendsto (hm.tendsto_rightLim t)
    (Eventually.of_forall hb),hm.rightLim,?_,tendsto_rightLim_atTop_of_tendsto hr,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl
      (hl.comp (tendsto_atBot_add_const_right atBot 1 tendsto_id))
      (fun _ => hm.le_rightLim le_rfl) (fun t => hm.rightLim_le (show t < t+1 by linarith))
  intro t
  have hs (r : ℝ) : Tendsto (fun u => φ (u+r)) (𝓝[>] t) (𝓝 (rightLim φ (t+r))) := by
    apply (hm.tendsto_rightLim _).comp (f := fun u => u+r)
    rw [tendsto_nhdsWithin_iff]
    exact ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).add_const r,
      eventually_mem_nhdsWithin.mono fun u h => add_lt_add_left (show t < u from h) r⟩
  have ht := hm.tendsto_rightLim t
  have hw := (((((hs x).add (hs (-x))).add (hs y)).add (hs (-y))).sub (ht.const_mul 4)).const_mul d
  have hu := hw.add ((ht.mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub ht)).mul
    (ht.sub (tendsto_const_nhds (x := a))))
  simp only [← sub_eq_add_neg] at hu
  refine tendsto_nhds_unique_of_frequently_eq hu tendsto_const_nhds ?_
  intro h
  obtain ⟨s,hs',hs''⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨z,hz,hz'⟩ := (Measure.dense_of_ae he).inter_open_nonempty (Set.Ioo t s)
    isOpen_Ioo (Set.nonempty_Ioo.mpr hs')
  exact hs'' hz hz'

theorem zeroSpeedSet_eq (hd : 0 < d) (hn : 0 < x^2+y^2) :
    zeroSpeedSet x y d = pinSet x y d := by
  rw [pinSet_open_range hd hn]
  ext a
  constructor
  · rintro ⟨ha,φ,hm,hl,hr,he⟩
    exact ⟨ha,_,wave_rightLim hm hl hr he⟩
  · rintro ⟨ha,φ,hφ⟩
    exact ⟨ha,φ,hφ.mono,hφ.left,hφ.right,Eventually.of_forall hφ.eq⟩

end Crystal
