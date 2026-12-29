import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Crystal.Grid

/-! A finite-rank alternative usable with both real and complex scalars. -/
set_option autoImplicit false
noncomputable section
namespace Crystal

section Algebra
variable {𝕜 E : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E]

theorem equiv_of_bijective (T : E →L[𝕜] E) (h : Function.Bijective T) :
    T.IsInvertible := by
  let e := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2)
  exact ⟨e,rfl⟩

omit [CompleteSpace E] in
/-- Solve (I + K)x = y by a correction in range K. -/
theorem finite_alternative {K : E →ₗ[𝕜] E} (hk : K.HasFiniteRange)
    (hi : Function.Injective (fun x => x + K x)) :
    Function.Surjective (fun x => x + K x) := by
  let T : K.range →ₗ[𝕜] K.range := LinearMap.id + K.rangeRestrict.comp K.range.subtype
  have : FiniteDimensional 𝕜 K.range := Module.Finite.iff_fg.mpr hk.fg_range
  have ht : Function.Injective T := fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))
  intro y
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective ht (K.rangeRestrict y)
  have he : (z:E) + K z = K y := congrArg Subtype.val hz
  exact ⟨y-z,by dsimp only; rw [map_sub,← he]; abel⟩

/-- Operators differing from an isomorphism by a finite-rank map have index zero. -/
theorem finite_inverse {T S : E →L[𝕜] E} (hs : S.IsInvertible)
    (hk : (T-S).toLinearMap.HasFiniteRange) (hi : Function.Injective T) :
    T.IsInvertible := by
  obtain ⟨e,rfl⟩ := hs
  let K := e.symm.toLinearEquiv.toLinearMap.comp (T-e.toContinuousLinearMap).toLinearMap
  have he (x : E) : x + K x = e.symm (T x) := by
    change x + e.symm (T x - e x) = _
    rw [map_sub, e.symm_apply_apply, add_sub_cancel]
  have hK : K.HasFiniteRange := hk.comp_left _
  have hinj : Function.Injective (fun x => x + K x) := by
    intro x y h
    dsimp only at h
    rw [he,he] at h
    exact hi (e.symm.injective h)
  apply equiv_of_bijective T
  refine ⟨hi,fun y => ?_⟩
  obtain ⟨x,hx⟩ := finite_alternative hK hinj (e.symm y)
  exact ⟨x,e.symm.injective ((he x).symm.trans hx)⟩

theorem neumann_inverse (T : E →L[𝕜] E) (ht : ‖T‖ < 1) :
    (1 - T).IsInvertible := by
  obtain ⟨U,hU⟩ := IsUnit.one_sub_of_norm_lt_one ht
  apply equiv_of_bijective
  rw [← hU]
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨⇑((U⁻¹).val),?_,?_⟩
  · intro x
    exact DFunLike.congr_fun U.inv_val x
  · intro x
    exact DFunLike.congr_fun U.val_inv x

theorem dominant_inverse {c : 𝕜} {T : E →L[𝕜] E} (ht : ‖T‖ < ‖c‖) :
    (T - c • (1 : E →L[𝕜] E)).IsInvertible := by
  have hp := lt_of_le_of_lt (norm_nonneg T) ht
  have hc := norm_pos_iff.mp hp
  have hh : ‖c⁻¹ • T‖ < 1 := by
    rw [norm_smul,norm_inv,inv_mul_lt_iff₀ hp,mul_one]
    exact ht
  have h := neumann_inverse _ hh
  have he (x : E) : (T - c • (1 : E →L[𝕜] E)) x = -c • ((1 - c⁻¹ • T) x) := by
    change T x - c • x = -c • (x - c⁻¹ • T x)
    rw [neg_smul,smul_sub,smul_inv_smul₀ hc,neg_sub]
  apply equiv_of_bijective
  constructor
  · intro x y hxy
    rw [he,he] at hxy
    have hh := congrArg (fun z => (-c)⁻¹ • z) hxy
    apply h.injective
    simpa only [inv_smul_smul₀ (neg_ne_zero.mpr hc)] using hh
  · intro y
    obtain ⟨x,hx⟩ := h.surjective ((-c)⁻¹ • y)
    exact ⟨x,by rw [he,hx,smul_inv_smul₀ (neg_ne_zero.mpr hc)]⟩
end Algebra
end Crystal
