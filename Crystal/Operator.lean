import Crystal.Inverse

/-! The two-shift linearization on bounded sequences. An off-core diagonal
dominance estimate reduces the inverse problem to finite-dimensional algebra. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction
open scoped Topology

abbrev Space (𝕜 : Type) [NormedField 𝕜] := ℤ →ᵇ 𝕜
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

def shift (𝕜 : Type) [NontriviallyNormedField 𝕜] (p : ℤ) :
    Space 𝕜 →L[𝕜] Space 𝕜 :=
  compContinuousCLM 𝕜 𝕜 ⟨fun n => n+p, continuous_of_discreteTopology⟩

def neighbours (M : Frame) (𝕜 : Type) [NontriviallyNormedField 𝕜] :
    Space 𝕜 →L[𝕜] Space 𝕜 :=
  shift 𝕜 M.p + shift 𝕜 (-M.p) + shift 𝕜 M.q + shift 𝕜 (-M.q)

def lin (M : Frame) (d : 𝕜) (V : Space 𝕜) : Space 𝕜 →L[𝕜] Space 𝕜 :=
  d • (neighbours M 𝕜 - (4:𝕜) • (1 : Space 𝕜 →L[𝕜] Space 𝕜)) +
    ContinuousLinearMap.mul 𝕜 _ V

theorem lin_apply (M : Frame) (d : 𝕜) (V u : Space 𝕜) (i : ℤ) :
    lin M d V u i =
      d*(u (i+M.p) + u (i-M.p) + u (i+M.q) + u (i-M.q) - 4*u i) + V i * u i := by
  rw [sub_eq_add_neg i M.p, sub_eq_add_neg i M.q]
  rfl

theorem norm_neighbours (M : Frame) : ‖neighbours M 𝕜‖ ≤ 4 := by
  have hs (p : ℤ) : ‖shift 𝕜 p‖ ≤ 1 := norm_compContinuousCLM_le_one _
  unfold neighbours
  calc
    _ ≤ ‖shift 𝕜 M.p + shift 𝕜 (-M.p) + shift 𝕜 M.q‖ + ‖shift 𝕜 (-M.q)‖ := norm_add_le _ _
    _ ≤ ‖shift 𝕜 M.p + shift 𝕜 (-M.p)‖ + ‖shift 𝕜 M.q‖ + ‖shift 𝕜 (-M.q)‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ ≤ 4 := by
      linarith only [norm_add_le (shift 𝕜 M.p) (shift 𝕜 (-M.p)), hs M.p,hs (-M.p),hs M.q,hs (-M.q)]

def spike (n : ℤ) (x : 𝕜) : Space 𝕜 :=
  ofNormedAddCommGroup (fun j => if n=j then x else 0) continuous_of_discreteTopology
    ‖x‖ (fun j => by split <;> simp)

def finiteDiag (V : Space 𝕜) (s : Finset ℤ) : Space 𝕜 →L[𝕜] Space 𝕜 :=
  ∑ i ∈ s, (evalCLM 𝕜 i).smulRight (spike i (V i))

theorem finiteDiag_apply (V : Space 𝕜) (s : Finset ℤ) (u : Space 𝕜) (i : ℤ) :
    finiteDiag V s u i = if i ∈ s then V i * u i else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [finiteDiag]
  | @insert j s hj ih =>
    rw [finiteDiag,Finset.sum_insert hj]
    change u j * (if j=i then V j else 0) + finiteDiag V s u i = _
    rw [ih]
    by_cases he : j=i
    · subst j
      simp [hj,mul_comm]
    · simp [he, Ne.symm he]

theorem finiteDiag_range (V : Space 𝕜) (s : Finset ℤ) :
    (finiteDiag V s).toLinearMap.HasFiniteRange := by
  induction s using Finset.induction_on with
  | empty => simp [finiteDiag]
  | @insert j s hj ih =>
    rw [finiteDiag,Finset.sum_insert hj]
    let T : 𝕜 →L[𝕜] Space 𝕜 := ContinuousLinearMap.toSpanSingleton 𝕜 (spike j (V j))
    have ht : T.toLinearMap.HasFiniteRange := .of_finite_dom
    exact (ht.comp_right (evalCLM 𝕜 j : Space 𝕜 →L[𝕜] 𝕜).toLinearMap).add ih

variable [CompleteSpace 𝕜]

theorem lin_split (M : Frame) (d c : 𝕜) (V : Space 𝕜) {b : ℝ} (hb : 0 ≤ b)
    (hc : 4*‖d‖ + b < ‖c‖)
    (ht : ∀ᶠ i in cofinite, ‖V i + c - 4*d‖ ≤ b) :
    ∃ S : Space 𝕜 →L[𝕜] Space 𝕜, S.IsInvertible ∧
      (lin M d V - S).toLinearMap.HasFiniteRange := by
  classical
  let W : Space 𝕜 := V + BoundedContinuousFunction.const ℤ (c-4*d)
  have he (i : ℤ) : W i = V i + c - 4*d := (add_sub_assoc _ _ _).symm
  let F := (eventually_cofinite.mp ht).toFinset
  let K := finiteDiag W F
  let B := ContinuousLinearMap.mul 𝕜 (Space 𝕜) W - K
  have hB : ‖B‖ ≤ b := by
    apply ContinuousLinearMap.opNorm_le_bound _ hb
    intro u
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hb (norm_nonneg u))).mpr
    intro i
    change ‖W i * u i - finiteDiag W F u i‖ ≤ b * ‖u‖
    rw [finiteDiag_apply]
    by_cases hi : i ∈ F
    · simp only [ite_eq_left hi,sub_self,norm_zero]
      exact mul_nonneg hb (norm_nonneg _)
    · have hwi : ‖V i + c - 4*d‖ ≤ b := by simpa [F] using hi
      rw [ite_eq_right hi,sub_zero,norm_mul,he]
      exact mul_le_mul hwi (u.norm_coe_le_norm i) (norm_nonneg _) hb
  let T := d • neighbours M 𝕜 + B
  have hT : ‖T‖ < ‖c‖ := by
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_smul]
    have hn := mul_le_mul_of_nonneg_left (norm_neighbours (𝕜 := 𝕜) M) (norm_nonneg d)
    linarith only [hc,hB,hn]
  refine ⟨T - c • 1, dominant_inverse hT, ?_⟩
  have hid : lin M d V - (T - c • 1) = K := by
    apply ContinuousLinearMap.ext
    intro u
    apply BoundedContinuousFunction.ext
    intro i
    change lin M d V u i - (d * (u (i+M.p)+u (i+ -M.p)+u (i+M.q)+u (i+ -M.q)) +
      (W i * u i - K u i) - c * u i) = K u i
    rw [lin_apply,he]
    simp only [sub_eq_add_neg]
    ring
  rw [hid]
  exact finiteDiag_range W F

end Crystal
