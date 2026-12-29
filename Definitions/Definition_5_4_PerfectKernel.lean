/-
Definition 5.4. Perfect kernel
Manuscript label: def:perfect

\begin{definition}[Perfect kernel]\label{def:perfect}
For a compact set $K\subset\seqC$ we define its
\emph{perfect kernel} by
\begin{equation}\label{eq:perfect}
 S:=\bigcup\{E\subseteq K:E\text{ has no isolated points}\}.
\end{equation}
Here $E$ has no isolated points if for every $u\in E$ and every
$\varepsilon>0$ there is a $w\in E$ with $0<\norm{w-u}_\infty<\varepsilon$.
\end{definition}
-/

import Crystal.Audit
import Crystal.Heart

set_option autoImplicit false
noncomputable section
namespace Crystal.DefinitionChecks
open Filter
open scoped Topology

theorem perfect_kernel (K : Set CS) (p : CS) :
    p ∈ heart K ↔ ∃ S : Set CS, S ⊆ K ∧
      (∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, 0 < ‖y-x‖ ∧ ‖y-x‖ < ε) ∧ p ∈ S := by
  constructor
  · rintro ⟨S,hS,hp,h⟩
    refine ⟨S,hS,?_,h⟩
    intro x hx ε hε
    obtain ⟨y,⟨hy,hy'⟩,hne⟩ := preperfect_iff_nhds.mp hp x hx _ (Metric.ball_mem_nhds x hε)
    exact ⟨y,hy',norm_pos_iff.mpr (sub_ne_zero.mpr hne),by rwa [← dist_eq_norm]⟩
  · rintro ⟨S,hS,hp,h⟩
    refine ⟨S,hS,preperfect_iff_nhds.mpr ?_,h⟩
    intro x hx U hU
    obtain ⟨ε,hε,hu⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨y,hy,hn,hd⟩ := hp x hx ε hε
    exact ⟨y,⟨hu (by rwa [Metric.mem_ball,dist_eq_norm]),hy⟩,
      sub_ne_zero.mp (norm_pos_iff.mp hn)⟩

#check_certificate Crystal.DefinitionChecks.perfect_kernel

end Crystal.DefinitionChecks
