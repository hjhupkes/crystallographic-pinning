import Crystal.NagumoEquation

/-! The four-neighbour operator and the change to integer normal/transverse coordinates.
The reaction `f a x = x*(1-x)*(x-a)` is the definition from the one-dimensional proof. -/
set_option autoImplicit false
noncomputable section
namespace Crystal

abbrev Site := ℤ × ℤ
abbrev Field := Site → ℝ

/-- Images of the two unit steps under the integer coordinate change. -/
structure Frame where
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ

def Frame.det (M : Frame) : ℤ := M.p * M.s - M.q * M.r
def Frame.unimodular (M : Frame) : Prop := M.det = 1 ∨ M.det = -1
def Frame.e (M : Frame) : Site := (M.p, M.r)
def Frame.f (M : Frame) : Site := (M.q, M.s)
def Frame.map (M : Frame) (z : Site) : Site :=
  (M.p * z.1 + M.q * z.2, M.r * z.1 + M.s * z.2)

def standard : Frame := ⟨1,0,0,1⟩

theorem Frame.surjective {M : Frame} (h : M.unimodular) :
    Function.Surjective M.map := by
  rintro ⟨n,m⟩
  have hd : M.p * M.s - M.q * M.r = 1 ∨ M.p * M.s - M.q * M.r = -1 := h
  rcases hd with h1 | h1
  · refine ⟨(M.s*n - M.q*m, M.p*m - M.r*n), ?_⟩
    apply Prod.ext <;> simp only [Frame.map]
    · linear_combination n * h1
    · linear_combination m * h1
  · refine ⟨(M.q*m - M.s*n, M.r*n - M.p*m), ?_⟩
    apply Prod.ext <;> simp only [Frame.map]
    · linear_combination -n * h1
    · linear_combination -m * h1

/-- The stationary residual in the lattice coordinates of Section 2. -/
def residual (M : Frame) (a d : ℝ) (X : Field) (z : Site) : ℝ :=
  d * (X (z + M.e) + X (z - M.e) + X (z + M.f) + X (z - M.f) - 4 * X z)
    + f a (X z)

def Stationary (M : Frame) (a d : ℝ) (X : Field) : Prop :=
  ∀ z, residual M a d X z = 0

theorem residual_pullback (M : Frame) (a d : ℝ) (X : Field) (z : Site) :
    residual standard a d (X ∘ M.map) z = residual M a d X (M.map z) := by
  have he : M.map (z + standard.e) = M.map z + M.e := by
    ext <;> simp [Frame.map, Frame.e, standard] <;> ring
  have he' : M.map (z - standard.e) = M.map z - M.e := by
    ext <;> simp [Frame.map, Frame.e, standard] <;> ring
  have hf : M.map (z + standard.f) = M.map z + M.f := by
    ext <;> simp [Frame.map, Frame.f, standard] <;> ring
  have hf' : M.map (z - standard.f) = M.map z - M.f := by
    ext <;> simp [Frame.map, Frame.f, standard] <;> ring
  simp only [residual, Function.comp_apply, he, he', hf, hf']

theorem stationary_pullback_iff {M : Frame} (h : M.unimodular) (a d : ℝ) (X : Field) :
    Stationary standard a d (X ∘ M.map) ↔ Stationary M a d X := by
  simp only [Stationary, residual_pullback]
  constructor
  · intro hx z
    obtain ⟨y, rfl⟩ := M.surjective h z
    exact hx y
  · exact fun hx z => hx (M.map z)

def normal (p q : ℤ) (a d : ℝ) (u : ℤ → ℝ) (n : ℤ) : ℝ :=
  d * (u (n+p) + u (n-p) + u (n+q) + u (n-q) - 4*u n) + f a (u n)

theorem planar_iff {M : Frame} (h : M.unimodular) (a d : ℝ) (u : ℤ → ℝ) :
    Stationary standard a d (fun z => u (M.p*z.1 + M.q*z.2)) ↔
      ∀ n, normal M.p M.q a d u n = 0 := by
  rw [show (fun z : Site => u (M.p*z.1 + M.q*z.2)) =
    (fun z : Site => u z.1) ∘ M.map from rfl, stationary_pullback_iff h]
  exact ⟨fun hX n => hX (n,0), fun hX z => hX z.1⟩

theorem axis_residual (a d : ℝ) (u : ℤ → ℝ) (n : ℤ) :
    normal 1 0 a d u n = lineResidual a d u n := by
  simp only [normal, lineResidual, stationaryResidual, add_zero, sub_zero]
  ring

theorem diagonal_residual (a d : ℝ) (u : ℤ → ℝ) (n : ℤ) :
    normal 1 1 a d u n = lineResidual a (2*d) u n := by
  unfold normal lineResidual stationaryResidual
  ring

end Crystal
