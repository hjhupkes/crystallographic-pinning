import Crystal.Row
import Mathlib.Tactic.Module

/-! The exact four-neighbour residual in transverse coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology
variable {M : Frame} {a d x : ℝ} {X Y Z : Curve}

def bent (M : Frame) (a d : ℝ) (X Y Z : Curve) : Resid := fun z =>
  equation M d (row X Y Z z.1 z.2) a +
  d • (offset X Y Z M.p M.r z.1 z.2 + offset X Y Z (-M.p) (-M.r) z.1 z.2 +
    offset X Y Z M.q M.s z.1 z.2 + offset X Y Z (-M.q) (-M.s) z.1 z.2)

def quadratic (M : Frame) (a d : ℝ) (X Y : Curve) (x : ℝ) :=
  curvature a (X x) (Y x) + C M d (along (along X) x) + B M d (along Y x)

theorem bent_reg (M : Frame) (a d : ℝ) (hx : x ∈ band)
    (hX : AnalyticAt ℝ X x) (hY : AnalyticAt ℝ Y x) (hZ : AnalyticAt ℝ Z x) :
    AnalyticAt ℝ (bent M a d X Y Z) (x,0) := by
  have hh (p : ℤ) (r : ℝ) := offset_reg hx p r hX hY hZ
  have hr := row_reg (t := 0) hX hY hZ
  have hg := (equation_analytic M d _).comp (hr.prod (analyticAt_const (v := a)))
  exact hg.add ((analyticAt_const (v := d)).smul ((((hh M.p M.r).add (hh (-M.p) (-M.r))).add
    (hh M.q M.s)).add (hh (-M.q) (-M.s))))

theorem bent_jet (M : Frame) (a d : ℝ) (hx : x ∈ band)
    (hX : AnalyticAt ℝ X x) (hY : AnalyticAt ℝ Y x) (hZ : AnalyticAt ℝ Z x) :
    Jet (fun t => bent M a d X Y Z (x,t)) (equation M d (X x) a)
      (lin M d (reactionDeriv a (X x)) (Y x) + B M d (along X x))
      ((2:ℝ) • (lin M d (reactionDeriv a (X x)) (Z x) + quadratic M a d X Y x)) := by
  have hh (p : ℤ) (r : ℝ) := offset_jet hx p r hX hY hZ
  have h₀ := eq_jet M a d (fixed_jet hx hX hY hZ)
  have he := h₀.add ((Jet.const d).smul ((((hh M.p M.r).add (hh (-M.p) (-M.r))).add
    (hh M.q M.s)).add (hh (-M.q) (-M.s))))
  simp only [zero_smul,add_zero,smul_zero] at he
  unfold quadratic B C
  simp only [_root_.smul_apply,_root_.add_apply,_root_.sub_apply]
  convert he using 1 <;> first | rfl | module

theorem Jet.partials {R : Resid} {v w z : Space ℝ} (h : Jet (fun t => R (x,t)) v w z)
    (ha : AnalyticAt ℝ R (x,0)) :
    R (x,0) = v ∧ partialT R (x,0) = w ∧ partialT (partialT R) (x,0) = z := by
  have he : (fun t => partialT R (x,t)) =ᶠ[𝓝 0] deriv (fun s => R (x,s)) := by
    have hh : Tendsto (fun t : ℝ => (x,t)) (𝓝 0) (𝓝 (x,(0:ℝ))) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hh.eventually ha.eventually_analyticAt] with t ht
    exact (partial_deriv ht).deriv.symm
  exact ⟨h.1,(partial_deriv ha).unique h.first,
    (partial_deriv (partial_reg ha)).unique (h.second.congr_of_eventuallyEq he)⟩

theorem bent_eq (M : Frame) (a d : ℝ) (X Y Z : Curve) (t b : ℝ) (z : Site) :
    residual M a d (fun i => row X Y Z (coord (t*i.2+b)) t i.1) z =
    bent M a d X Y Z (coord (t*z.2+b),t) z.1 := by
  have hoff (p : ℤ) (r : ℝ) (x : ℝ) (i : ℤ) :
      offset X Y Z p r x t i = row X Y Z (flow x (t*r)) t (i+p) - row X Y Z x t (i+p) := rfl
  have step (m k : ℤ) :
      coord (t*((m:ℝ)+k)+b) = flow (coord (t*m+b)) (t*k) := by
    rw [← coord_shift]; congr 1; ring
  have back (m k : ℤ) :
      coord (t*((m:ℝ)-k)+b) = flow (coord (t*m+b)) (t*(-(k:ℝ))) := by
    rw [← coord_shift]; congr 1; ring
  simp only [residual,Frame.e,Frame.f,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Int.cast_add,Int.cast_sub,step,back,bent,add_apply,smul_apply,smul_eq_mul,hoff,
    equation_apply,normal]
  rw [sub_eq_add_neg z.1 M.p,sub_eq_add_neg z.1 M.q]
  ring

end Crystal
