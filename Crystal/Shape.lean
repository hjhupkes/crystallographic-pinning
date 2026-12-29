import Crystal.Bend

/-! A small concave change of phase. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology
variable {M : Frame} {a d x r : ℝ} {X Y : Curve}

def shape (r x : ℝ) := r*(x-x*x/2)
def velocity (r x : ℝ) := speed x*(r*(1-x))
def lift (r : ℝ) (X : Curve) : Curve := fun x => X (shape r x)
def weighted (r : ℝ) (X : Curve) : Curve := fun x => velocity r x • X (shape r x)

@[simp] theorem shape_zero (r : ℝ) : shape r 0 = 0 := by simp [shape]
@[simp] theorem velocity_zero (r : ℝ) : velocity r 0 = r := by simp [velocity,speed]

theorem shape_pos (hr : 0 < r) (hx : x ∈ band) (hp : 0 < x) : 0 < shape r x :=
  mul_pos hr (by nlinarith [hx.2])
theorem shape_neg (hr : 0 < r) (hn : x < 0) : shape r x < 0 :=
  mul_neg_of_pos_of_neg hr (by nlinarith)

theorem shape_deriv (r x : ℝ) : HasDerivAt (shape r) (r*(1-x)) x := by
  have hh := hasDerivAt_id' x
  convert (hh.sub ((hh.mul hh).div_const 2)).const_mul r using 1
  · rfl
  · ring

theorem velocity_deriv (r : ℝ) : HasDerivAt (velocity r) (-r) 0 := by
  have hh := hasDerivAt_id' (0:ℝ)
  convert (((hh.pow 2).const_sub 1).mul ((hh.const_sub 1).const_mul r)) using 1
  · rfl
  · simp [Pi.pow_apply]

theorem shape_reg (r x : ℝ) : AnalyticAt ℝ (shape r) x := by
  unfold shape
  fun_prop

theorem velocity_reg (r x : ℝ) : AnalyticAt ℝ (velocity r) x := by
  unfold velocity speed
  fun_prop

theorem lift_reg (h : AnalyticAt ℝ X (shape r x)) : AnalyticAt ℝ (lift r X) x :=
  h.comp (shape_reg r x)

theorem weighted_reg (h : AnalyticAt ℝ X (shape r x)) : AnalyticAt ℝ (weighted r X) x :=
  (velocity_reg r x).smul (lift_reg h)

theorem along_lift (h : AnalyticAt ℝ X (shape r x)) :
    along (lift r X) x = weighted r (deriv X) x := by
  have hh : HasDerivAt (lift r X) ((r*(1-x)) • deriv X (shape r x)) x :=
    h.differentiableAt.hasDerivAt.scomp x (shape_deriv r x)
  rw [along,hh.deriv,smul_smul]
  rfl

theorem along_weighted (h : AnalyticAt ℝ X 0) (r : ℝ) :
    along (weighted r X) 0 = (-r) • X 0 + (r^2) • deriv X 0 := by
  have ht := shape_deriv r 0
  simp only [sub_zero,mul_one] at ht
  have hh := (velocity_deriv r).smul
    ((show AnalyticAt ℝ X (shape r 0) by simpa using h).differentiableAt.hasDerivAt.scomp 0 ht)
  have he : deriv (weighted r X) 0 = _ := hh.deriv
  simp only [shape_zero,velocity_zero,smul_smul] at he
  rw [along,he,speed]
  norm_num
  rw [sq,add_comm]

theorem along_twice (h : AnalyticAt ℝ X 0) (r : ℝ) :
    along (along (lift r X)) 0 = (-r) • deriv X 0 + (r^2) • deriv (deriv X) 0 := by
  have hh : along (lift r X) =ᶠ[𝓝 0] weighted r (deriv X) := by
    have ht := (shape_reg r 0).continuousAt.tendsto
    rw [shape_zero] at ht
    exact (ht.eventually h.eventually_analyticAt).mono fun _ ht' => along_lift ht'
  rw [← along_weighted h.deriv,along,along,hh.deriv_eq]


theorem curvature_scaled (a r : ℝ) (u v : Space ℝ) :
    curvature a u (r • v) = (r^2) • curvature a u v := by
  unfold curvature
  rw [mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_smul,sq]

theorem quadratic_zero (M : Frame) (a d r : ℝ) (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0) :
    quadratic M a d (lift r X) (weighted r Y) 0 =
      (-r) • (C M d (deriv X 0) + B M d (Y 0)) +
      (r^2) • (curvature a (X 0) (Y 0) + C M d (deriv (deriv X) 0) + B M d (deriv Y 0)) := by
  unfold quadratic
  rw [along_twice hX,along_weighted hY]
  simp only [lift,weighted,shape_zero,velocity_zero,curvature_scaled,map_add,map_smul]
  module

theorem quadratic_reg (M : Frame) (a d : ℝ) (hX : AnalyticAt ℝ X x)
    (hY : AnalyticAt ℝ Y x) : AnalyticAt ℝ (quadratic M a d X Y) x := by
  have hc : AnalyticAt ℝ (fun t => curvature a (X t) (Y t)) x :=
    (((analyticAt_const (v := 1 + constSeq ℝ a)).sub
      ((analyticAt_const (v := (3 : Space ℝ))).mul hX)).mul hY).mul hY
  exact (hc.add (((C M d).analyticAt _).comp (along_reg (along_reg hX)))).add
    (((B M d).analyticAt _).comp (along_reg hY))

namespace Phase
variable {U : Space ℝ} (P : Phase M a d U)

def Z (r : ℝ) : Curve := fun x => P.solve (shape r x)
  ((-2*r^2) • (1 : Space ℝ) - quadratic M a d (lift r P.V) (weighted r P.W) x)

theorem Z_reg (hX : AnalyticAt ℝ P.V (shape r x)) (hY : AnalyticAt ℝ P.W (shape r x))
    (hS : AnalyticAt ℝ P.solve (shape r x)) : AnalyticAt ℝ (P.Z r) x := by
  have hh := quadratic_reg M a d (lift_reg hX) (weighted_reg hY)
  have hz := (analyticAt_const (v := (-2*r^2) • (1 : Space ℝ))).sub hh
  exact ((hS.comp (shape_reg r x)).contDiffAt.clm_apply hz.contDiffAt).analyticAt

end Phase

variable {u : ℤ → ℝ}

/-- Lemma 7.12. Here the remainder is exactly quadratic in the amplitude. -/
theorem Front.crossing_expansion (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) (P : Phase M a d h.bundle) :
    let v := deriv P.V 0
    let m := melnikov M d v (P.W 0)
    ∃ c : ℝ, ∀ r : ℝ, P.Z r 0 0 = r * (-(m/2) * (∑' i, v i ^ 2) + r*c) := by
  let D := C M d (deriv P.V 0) + B M d (P.W 0)
  let J := (-2:ℝ) • (1 : Space ℝ) - (curvature a (P.V 0) (P.W 0) +
    C M d (deriv (deriv P.V) 0) + B M d (deriv P.W 0))
  refine ⟨P.solve 0 J 0,?_⟩
  intro r
  have hW := P.W_reg (h.operator_inverse hm hd ha he P)
  have heq : P.Z r 0 = r • (P.solve 0 D + r • P.solve 0 J) := by
    rw [Phase.Z,shape_zero,quadratic_zero M a d r P.reg hW,← map_smul,← map_add,← map_smul]
    congr 1
    unfold D J
    module
  rw [heq]
  change r * (P.solve 0 D 0 + r * P.solve 0 J 0) = _
  have hd₀ := (h.melnikov_pairing hm hd ha he P).1
  unfold D
  rw [hd₀]

theorem Front.bend_sign (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : a = edge M d) (P : Phase M a d h.bundle) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), P.Z r 0 0 < 0 := by
  let v := deriv P.V 0
  let m := melnikov M d v (P.W 0)
  have hpos : 0 < m := (h.melnikov_pairing hm hd ha he P).2
  have hv := (h.corrector hm hd ha he P).self_of_nhds.1
  have hn := (square_of_sum hv).mass_pos (h.phase_tangent hm hd ha he P).1
  obtain ⟨c,hc⟩ := h.crossing_expansion hm hd ha he P
  let b := -(m/2) * (∑' i, v i ^ 2)
  have hb : b < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (half_pos hpos)) hn
  have ht : Continuous (fun r : ℝ => b + r*c) := by fun_prop
  have hh := (ht.tendsto 0).eventually (gt_mem_nhds (show b + (0:ℝ)*c < 0 by simpa using hb))
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with r hr hp
  rw [hc]
  exact mul_neg_of_pos_of_neg hp hr

end Crystal
