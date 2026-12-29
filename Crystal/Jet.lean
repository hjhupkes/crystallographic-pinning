import Crystal.Flow

/-! Second derivatives of Banach-valued curves at zero. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology

section Jet
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def Jet (f : ℝ → E) (x y z : E) : Prop :=
  f 0 = x ∧ ∃ g : ℝ → E, (∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t) ∧ g 0 = y ∧ HasDerivAt g z 0

namespace Jet
variable {f g : ℝ → E} {x y z a b c : E}

theorem first (h : Jet f x y z) : HasDerivAt f y 0 := by
  obtain ⟨_,u,hu,rfl,_⟩ := h
  exact hu.self_of_nhds

theorem second (h : Jet f x y z) : HasDerivAt (deriv f) z 0 := by
  obtain ⟨_,u,hu,_,hh⟩ := h
  exact hh.congr_of_eventuallyEq (hu.mono fun _ ht => ht.deriv)

theorem const (x : E) : Jet (fun _ => x) x 0 0 :=
  ⟨rfl,fun _ => 0,Eventually.of_forall fun t => hasDerivAt_const t x,rfl,hasDerivAt_const _ _⟩

theorem id : Jet (fun t : ℝ => t) 0 1 0 :=
  ⟨rfl,fun _ => 1,Eventually.of_forall hasDerivAt_id',rfl,hasDerivAt_const _ _⟩

theorem add (h : Jet f x y z) (k : Jet g a b c) :
    Jet (fun t => f t + g t) (x+a) (y+b) (z+c) := by
  obtain ⟨rfl,u,hu,rfl,hu'⟩ := h
  obtain ⟨rfl,v,hv,rfl,hv'⟩ := k
  exact ⟨rfl,fun t => u t + v t,(hu.and hv).mono fun _ ht => ht.1.add ht.2,rfl,hu'.add hv'⟩

theorem sub (h : Jet f x y z) (k : Jet g a b c) :
    Jet (fun t => f t - g t) (x-a) (y-b) (z-c) := by
  obtain ⟨rfl,u,hu,rfl,hu'⟩ := h
  obtain ⟨rfl,v,hv,rfl,hv'⟩ := k
  exact ⟨rfl,fun t => u t - v t,(hu.and hv).mono fun _ ht => ht.1.sub ht.2,rfl,hu'.sub hv'⟩

theorem map (h : Jet f x y z) (L : E →L[ℝ] F) :
    Jet (fun t => L (f t)) (L x) (L y) (L z) := by
  obtain ⟨rfl,u,hu,rfl,hu'⟩ := h
  exact ⟨rfl,fun t => L (u t),hu.mono fun t ht => L.hasFDerivAt.comp_hasDerivAt t ht,
    rfl,L.hasFDerivAt.comp_hasDerivAt 0 hu'⟩

theorem smul {s : ℝ → ℝ} {a b c : ℝ} (k : Jet s a b c) (h : Jet f x y z) :
    Jet (fun t => s t • f t) (a • x) (a • y + b • x)
      (a • z + b • y + (b • y + c • x)) := by
  obtain ⟨rfl,u,hu,rfl,hu'⟩ := h
  obtain ⟨rfl,v,hv,rfl,hv'⟩ := k
  exact ⟨rfl,fun t => s t • u t + v t • f t,
    (hv.and hu).mono fun _ ht => ht.1.smul ht.2,rfl,
    (hv.self_of_nhds.smul hu').add (hv'.smul hu.self_of_nhds)⟩

theorem mul {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {f g : ℝ → A} {x y z a b c : A} (h : Jet f x y z) (k : Jet g a b c) :
    Jet (fun t => f t * g t) (x*a) (y*a+x*b) (z*a+y*b+(y*b+x*c)) := by
  obtain ⟨rfl,u,hu,rfl,hu'⟩ := h
  obtain ⟨rfl,v,hv,rfl,hv'⟩ := k
  exact ⟨rfl,fun t => u t * g t + f t * v t,
    (hu.and hv).mono fun _ ht => ht.1.mul ht.2,rfl,
    (hu'.mul hv.self_of_nhds).add (hu.self_of_nhds.mul hv')⟩

end Jet
end Jet

end Crystal
