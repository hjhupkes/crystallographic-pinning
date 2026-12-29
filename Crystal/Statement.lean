import Crystal.Paper

/-! The statement uses only Lean and Mathlib vocabulary. All conventions,
including the detuning range and the punctured circle, are explicit. -/
set_option autoImplicit false
open Filter
open scoped Topology

theorem Crystal.square_grid_nagumo (d : ℝ) (hd : 0 < d)
    (p q : ℤ) (hp : IsCoprime p q) :
    let pinned := fun e : ℝ × ℝ =>
      {a : ℝ | a ∈ Set.Ioo (0:ℝ) 1 ∧ ∃ u : ℝ → ℝ, (Monotone u ∧
        Tendsto u atBot (𝓝 0) ∧ Tendsto u atTop (𝓝 1)) ∧
        ∀ t : ℝ, d * (u (t+e.1) + u (t-e.1) + u (t+e.2) + u (t-e.2) - 4*u t)
          + u t * (1-u t) * (u t-a) = 0}
    let A := fun e => sSup (pinned e)
    let B := fun e => sInf (pinned e)
    let r := Real.sqrt ((p:ℝ)^2 + (q:ℝ)^2)
    let w : ℝ × ℝ := (p/r, q/r)
    let F := 𝓝[{e : ℝ × ℝ | e.1^2 + e.2^2 = 1 ∧ e ≠ w}] w
    (∀ e : ℝ × ℝ, e.1^2 + e.2^2 = 1 →
      pinned e = Set.Icc (B e) (A e) ∧
      0 < B e ∧ B e ≤ 1/2 ∧ 1/2 ≤ A e ∧ A e < 1 ∧ B e = 1 - A e) ∧
    w.1^2 + w.2^2 = 1 ∧ F.NeBot ∧ B w < 1/2 ∧ 1/2 < A w ∧
    limsup A F < A w ∧ B w < liminf B F := by
  have hw : ((p:ℝ) / Real.sqrt ((p:ℝ)^2 + (q:ℝ)^2),
      (q:ℝ) / Real.sqrt ((p:ℝ)^2 + (q:ℝ)^2)) = Crystal.unitNormal p q := by
    simp only [Crystal.unitNormal, div_eq_inv_mul]
  have ht := Crystal.crystallographic_jump p q hp hd
  rw [← hw] at ht
  exact ⟨fun _ he => Crystal.interval_structure hd he, ht⟩
