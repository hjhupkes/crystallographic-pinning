/-
Definition 2.1. Discrete pinned profile
Manuscript label: def:front

\begin{definition}[Discrete pinned profile]\label{def:front}
A \emph{discrete pinned profile} at $a$, or simply a \emph{discrete profile},
is an admissible sequence $U\colon\Zs\to\R$ satisfying \eqref{eq:normal}.
\end{definition}
-/

import Crystal.Audit
import Crystal.Paper

set_option autoImplicit false
noncomputable section
namespace Crystal.DefinitionChecks
open Filter
open scoped Topology

theorem discrete_profile (M : Frame) (a d : ℝ) (U : ℤ → ℝ) :
    Front M a d U ↔ Admissible U ∧ ∀ n, normal M.p M.q a d U n = 0 := by
  constructor
  · exact fun h => ⟨⟨h.mono,h.left,h.right⟩,h.eq⟩
  rintro ⟨⟨hm,hl,hr⟩,he⟩
  exact ⟨⟨fun n => ⟨le_of_tendsto hl ((eventually_le_atBot n).mono fun _ h => hm h),
    ge_of_tendsto hr ((eventually_ge_atTop n).mono fun _ h => hm h)⟩,hm,he⟩,hl,hr⟩

/-- At the physical site h k the two forward neighbours are h(k+p) and h(k+q). -/
theorem grid_recurrence (M : Frame) (h a d : ℝ) (φ : ℝ → ℝ) (k : ℤ) :
    normal M.p M.q a d (fun i => φ (h*i)) k =
      d*(φ (h*k+h*M.p) + φ (h*k-h*M.p) + φ (h*k+h*M.q) + φ (h*k-h*M.q)
        - 4*φ (h*k)) + φ (h*k)*(1-φ (h*k))*(φ (h*k)-a) := by
  simp only [normal,Int.cast_add,Int.cast_sub,mul_add,mul_sub,Crystal.f]

theorem discrete_pinning (M : Frame) {a d h : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hu : UnitDirection (h*M.p,h*M.q)) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    a ∈ pinning d (h*M.p,h*M.q) ↔ ∃ U, Front M a d U := by
  rw [pinning_eq hd hu]
  change a ∈ pinSet (h*M.p) (h*M.q) d ↔ _
  rw [pinSet_scale _ _ _ hh,← integer_wave_iff]
  exact ⟨fun h => h.2, fun h => ⟨⟨ha.1.le,ha.2.le⟩,h⟩⟩

#check_certificate Crystal.DefinitionChecks.discrete_profile
#check_certificate Crystal.DefinitionChecks.grid_recurrence
#check_certificate Crystal.DefinitionChecks.discrete_pinning

end Crystal.DefinitionChecks
