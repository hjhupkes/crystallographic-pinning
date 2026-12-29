import Crystal.Control
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction Complex
open scoped Topology
variable {M : Frame} {a d c δ : ℝ} {U v w : CS} {F : Finset ℤ}

def box (M : Frame) (a d δ : ℝ) (U : CS) (F : Finset ℤ) : Set CS :=
  {v | Zeros M a d v ∧ WithinTail δ U F v ∧ ∀ i, 0 ≤ (v i).im}

theorem box_closed : IsClosed (box M a d δ U F) := by
  have he : Continuous (fun v : CS => equation M (d:ℂ) v a) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((equation_analytic M (d:ℂ) _).comp
        (show AnalyticAt ℂ (fun z : CS => (z,(a:ℂ))) x from
          analyticAt_id.prod analyticAt_const)).continuousAt
  have ev (i : ℤ) : Continuous (fun v : CS => v i) := (evalCLM ℂ i : CS →L[ℂ] ℂ).continuous
  have ht : IsClosed {v | WithinTail δ U F v} := by
    unfold WithinTail
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le ((ev i).sub continuous_const).norm continuous_const
  have hp : IsClosed {v : CS | ∀ i, 0 ≤ (v i).im} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_im.comp (ev i))
  exact (isClosed_eq he continuous_const).inter (ht.inter hp)

theorem Control.box_compact (h : Control a c δ U F) (M : Frame)
    (hd : 0 < d) (ha : a ∈ Set.Ioo (0:ℝ) 1) : IsCompact (box M a d δ U F) := by
  let S := box M a d δ U F
  let f : S → (F → ℂ) := fun v i => v.val i.val
  have hc : IsClosed S := box_closed
  let : CompleteSpace S := hc.completeSpace_coe
  have hl : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul]
    exact (dist_pi_le_iff dist_nonneg).mpr fun i => dist_coe_le_dist (f := x.val) (g := y.val) i.val
  have hi : AntilipschitzWith 1 f := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    simp only [NNReal.coe_one,one_mul]
    exact h.compare hd x.property.1 y.property.1 x.property.2.1 y.property.2.1 dist_nonneg
      (fun i hi => dist_le_pi_dist (f x) (f y) ⟨i,hi⟩)
  have he := hi.isClosedEmbedding hl.uniformContinuous
  have hu : f ⁻¹' Metric.closedBall 0 (cap d) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    rw [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by unfold cap; positivity : 0 ≤ cap d)).mpr
    exact fun i => (x.val.norm_coe_le_norm i.val).trans (x.property.1.bound hd ha)
  have hk := he.isCompact_preimage (isCompact_closedBall (0 : F → ℂ) (cap d))
  rw [hu] at hk
  exact isCompact_iff_isCompact_univ.mpr hk

end Crystal
