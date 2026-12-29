import Crystal.Jet
import Crystal.Uniform

/-! Derivatives of the four translated rows of the barrier. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology
abbrev Curve := ℝ → Space ℝ
variable {X Y Z : Curve} {x : ℝ}

def along (X : Curve) (x : ℝ) : Space ℝ := speed x • deriv X x

theorem along_reg (h : AnalyticAt ℝ X x) : AnalyticAt ℝ (along X) x := by
  have hs : AnalyticAt ℝ speed x := analyticAt_const.sub (analyticAt_id.pow 2)
  exact hs.smul h.deriv

theorem along_deriv (hx : x ∈ band) (r t : ℝ) (h : AnalyticAt ℝ X (flow x (t*r))) :
    HasDerivAt (fun s => X (flow x (s*r))) (r • along X (flow x (t*r))) t := by
  unfold along
  rw [smul_smul]
  exact h.differentiableAt.hasDerivAt.scomp t (flow_deriv hx r t)

theorem flow_jet (hx : x ∈ band) (r : ℝ) (h : AnalyticAt ℝ X x) :
    Jet (fun s => X (flow x (s*r))) (X x) (r • along X x) (r • r • along (along X) x) := by
  have h₀ : flow x (0*r) = x := by simp
  have ht := (flow_deriv hx r 0).continuousAt.tendsto
  rw [h₀] at ht
  refine ⟨by simp,fun t => r • along X (flow x (t*r)),?_,by simp,?_⟩
  · exact (ht.eventually h.eventually_analyticAt).mono fun t hh => along_deriv hx r t hh
  have hh := along_deriv (X := along X) hx r 0 (by rw [h₀]; exact along_reg h)
  rw [h₀] at hh
  exact hh.const_smul r

def row (X Y Z : Curve) (x t : ℝ) := X x + t • Y x + (t*t) • Z x

theorem row_jet (hx : x ∈ band) (r : ℝ)
    (hX : AnalyticAt ℝ X x) (hY : AnalyticAt ℝ Y x) (hZ : AnalyticAt ℝ Z x) :
    Jet (fun t => row X Y Z (flow x (t*r)) t) (X x) (r • along X x + Y x)
      (r • r • along (along X) x + (r • along Y x + r • along Y x) +
        ((2:ℝ) • Z x)) := by
  have hh := ((flow_jet hx r hX).add (Jet.id.smul (flow_jet hx r hY))).add
    ((Jet.id.mul Jet.id).smul (flow_jet hx r hZ))
  simp only [zero_smul,one_smul,zero_mul,mul_zero,one_mul,zero_add,add_zero,one_add_one_eq_two] at hh
  exact hh


theorem row_reg (hX : AnalyticAt ℝ X x) (hY : AnalyticAt ℝ Y x) (hZ : AnalyticAt ℝ Z x)
    {t : ℝ} : AnalyticAt ℝ (fun p : ℝ × ℝ => row X Y Z p.1 p.2) (x,t) := by
  have hh := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (x,t)
  have ht := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (x,t)
  have hc (A : Curve) (h : AnalyticAt ℝ A x) :
      AnalyticAt ℝ (fun p : ℝ × ℝ => A p.1) (x,t) :=
    (show AnalyticAt ℝ A ((ContinuousLinearMap.fst ℝ ℝ ℝ) (x,t)) from h).comp hh
  exact ((hc X hX).add (ht.smul (hc Y hY))).add ((ht.mul ht).smul (hc Z hZ))

theorem fixed_jet (hx : x ∈ band)
    (hX : AnalyticAt ℝ X x) (hY : AnalyticAt ℝ Y x) (hZ : AnalyticAt ℝ Z x) :
    Jet (fun t => row X Y Z x t) (X x) (Y x) ((2:ℝ) • Z x) := by
  simpa only [mul_zero,flow_zero,zero_smul,zero_add] using row_jet hx 0 hX hY hZ

def curvature (a : ℝ) (x y : Space ℝ) : Space ℝ :=
  (1 + constSeq ℝ a - 3*x) * y * y

theorem lin_eq (M : Frame) (d : ℝ) (V y : Space ℝ) :
    lin M d V y = lap M d y + V*y := rfl

theorem eq_jet (M : Frame) (a d : ℝ) {f : Curve} {u v w : Space ℝ}
    (h : Jet f u v ((2:ℝ) • w)) :
    Jet (fun t => equation M d (f t) a) (equation M d u a)
      (lin M d (reactionDeriv a u) v)
      ((2:ℝ) • (lin M d (reactionDeriv a u) w + curvature a u v)) := by
  have hh := (h.map (lap M d)).add
    ((h.mul ((Jet.const 1).sub h)).mul (h.sub (Jet.const (constSeq ℝ a))))
  have he (y : Space ℝ) : (2:ℝ) • y = y+y := by rw [← one_add_one_eq_two,add_smul,one_smul]
  rw [lin_eq,lin_eq]
  unfold reactionDeriv curvature
  simp only [he,map_add] at hh ⊢
  convert hh using 1 <;> first | rfl | ring

def offset (X Y Z : Curve) (p : ℤ) (r : ℝ) (x t : ℝ) : Space ℝ :=
  shift ℝ p (row X Y Z (flow x (t*r)) t - row X Y Z x t)

theorem offset_reg (hx : x ∈ band) (p : ℤ) (r : ℝ)
    (hX : AnalyticAt ℝ X x) (hY : AnalyticAt ℝ Y x) (hZ : AnalyticAt ℝ Z x) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => offset X Y Z p r z.1 z.2) (x,0) := by
  let G := fun z : ℝ × ℝ => (flow z.1 (z.2*r),z.2)
  have hg : AnalyticAt ℝ G (x,0) :=
    (flow_reg hx r 0).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (x,0))
  have hr : AnalyticAt ℝ (fun p : ℝ × ℝ => row X Y Z p.1 p.2) (G (x,0)) := by
    simp only [G,zero_mul,flow_zero]
    exact row_reg hX hY hZ
  exact ((shift ℝ p).analyticAt _).comp ((hr.comp hg).sub (row_reg hX hY hZ))

theorem offset_jet (hx : x ∈ band) (p : ℤ) (r : ℝ)
    (hX : AnalyticAt ℝ X x) (hY : AnalyticAt ℝ Y x) (hZ : AnalyticAt ℝ Z x) :
    Jet (offset X Y Z p r x) 0 (r • shift ℝ p (along X x))
      ((r^2) • shift ℝ p (along (along X) x) + (2*r) • shift ℝ p (along Y x)) := by
  have hh := ((row_jet hx r hX hY hZ).sub (fixed_jet hx hX hY hZ)).map (shift ℝ p)
  simp only [sub_self,map_zero,add_sub_cancel_right,map_add,map_smul,smul_smul] at hh
  rw [sq,two_mul,add_smul]
  exact hh

end Crystal
