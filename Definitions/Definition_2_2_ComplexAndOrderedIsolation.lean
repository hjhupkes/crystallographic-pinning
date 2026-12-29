/-
Definition 2.2. Complex and ordered isolation
Manuscript label: def:isolation

\begin{definition}[Complex and ordered isolation]\label{def:isolation}
\leavevmode
\begin{enumerate}[label=\textup{(\roman*)},itemsep=2pt]
\item A discrete profile $U$ at $a$ is \emph{$\C$-isolated} if there is an
$\eta>0$ such that every solution $u\in\seqC$ of
\eqref{eq:normal} at $a$ with $\norm{u-U}_\infty<\eta$ equals $U$.
\item We say that \emph{ordered isolation} holds at $a$ if for each discrete
profile $U$ at $a$ there is an $\eta>0$ such that every discrete profile
$u$ at $a$ with $u\le U$ and $\norm{u-U}_\infty<\eta$ equals $U$.
\end{enumerate}
\end{definition}
-/

import Crystal.Audit
import Crystal.Disk

set_option autoImplicit false
noncomputable section
namespace Crystal.DefinitionChecks
open Filter
open scoped Topology

theorem complex_isolation (M : Frame) (a d : ℝ) (U : CS) :
    LocallyAlone M a d U ↔ ∃ η : ℝ, 0 < η ∧ ∀ v : CS, ‖v-U‖ < η → Zeros M a d v → v = U := by
  simp only [LocallyAlone,Metric.eventually_nhds_iff,dist_eq_norm]

theorem ordered_isolation (M : Frame) (a d : ℝ) :
    OrderedIsolation M a d ↔ ∀ u (hu : Front M a d u), ∃ η : ℝ, 0 < η ∧
      ∀ v (hv : Front M a d v), v ≤ u → ‖hv.bundle-hu.bundle‖ < η → v = u := by
  constructor
  · intro H u hu
    obtain ⟨η,hη,h⟩ := H u hu
    refine ⟨η,hη,fun v hv hle hdist => h v hv hle fun n => ?_⟩
    rw [← dist_eq_norm] at hdist
    exact (Real.dist_eq _ _).symm.le.trans_lt
      ((BoundedContinuousFunction.dist_coe_le_dist (f := hv.bundle) (g := hu.bundle) n).trans_lt hdist)
  · intro H u hu
    obtain ⟨η,hη,h⟩ := H u hu
    refine ⟨η/2,half_pos hη,fun v hv hle hh => h v hv hle ?_⟩
    rw [← dist_eq_norm]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hη).le).mpr ?_) (half_lt_self hη)
    intro i
    rw [Real.dist_eq]
    exact (hh i).le

#check_certificate Crystal.DefinitionChecks.complex_isolation
#check_certificate Crystal.DefinitionChecks.ordered_isolation

end Crystal.DefinitionChecks
