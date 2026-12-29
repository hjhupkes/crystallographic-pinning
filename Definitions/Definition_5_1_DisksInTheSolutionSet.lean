/-
Definition 5.1. Disks in the solution set
Manuscript label: def:disk

\begin{definition}[Disks in the solution set]\label{def:disk}
Let $K\subset\mathcal Z$. A \emph{disk in $K$} is a set of the form
$\Phi(\Omega)\subset K$, where $\Omega\subset\C$ is an open disk
and $\Phi\colon\Omega\to\seqC$ is injective and holomorphic.\footnote{A disk has the
smallest positive complex dimension. Even when several local complex
coordinates are available, varying just one suffices to rule out a
strict interior maximum of the modulus of a holomorphic function.}
\end{definition}
-/

import Crystal.Audit
import Crystal.Initial

set_option autoImplicit false
noncomputable section
namespace Crystal.DefinitionChecks
open Filter
open scoped Topology

theorem disk_in (K : Set CS) (Φ : ℂ → CS) (c : ℂ) (r : ℝ) :
    DiskIn K Φ c r ↔ 0 < r ∧ AnalyticOnNhd ℂ Φ (Metric.ball c r) ∧
      Set.InjOn Φ (Metric.ball c r) ∧ Φ '' Metric.ball c r ⊆ K := by
  rw [DiskIn,Set.image_subset_iff]
  rfl

theorem disk_in_kernel {K : Set CS} {Φ : ℂ → CS} {c : ℂ} {r : ℝ}
    (h : DiskIn K Φ c r) : Set.MapsTo Φ (Metric.ball c r) (heart K) := by
  intro t ht
  have hu := Metric.isOpen_ball.mem_nhds ht
  exact (disk_mem (h.2.1 t ht) (mem_of_superset hu (fun _ hx => h.2.2.2 hx))
    hu h.2.2.1).self_of_nhds

#check_certificate Crystal.DefinitionChecks.disk_in
#check_certificate Crystal.DefinitionChecks.disk_in_kernel

end Crystal.DefinitionChecks
