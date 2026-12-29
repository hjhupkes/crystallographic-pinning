/-
Definition 1.1. Pinned profiles
Manuscript label: def:pinning

\begin{definition}[Pinned profiles]\label{def:pinning}
For $I\subseteq\R$ unbounded in both directions, $u\colon I\to\R$ is \emph{admissible}
if it is nondecreasing with $u(-\infty)=0$ and $u(+\infty)=1$.
An admissible $\phi\colon\R\to\R$ is a \emph{pinned profile}
at $a$ in the direction $\sigma$ if it satisfies
\eqref{eq:profile} for every $\xi\in\R$.\footnote{Requiring \eqref{eq:profile}
only almost everywhere gives the same $\pin(\sigma)$. Taking right limits
in all five terms shows that $\xi\mapsto\phi(\xi+)$ then solves
\eqref{eq:profile} everywhere.}
For fixed $d>0$ and $\sigma\in\sphere$, let $\pin(\sigma)$ be the set
of all $a\in(0,1)$ admitting such a profile.
We write
\[
 a^-(\sigma):=\inf\pin(\sigma),\qquad a^+(\sigma):=\sup\pin(\sigma).
\]
\end{definition}
-/

import Crystal.Audit
import Crystal.Paper
import Crystal.ZeroSpeed

set_option autoImplicit false
noncomputable section
namespace Crystal.DefinitionChecks
open Filter
open scoped Topology

/-- The limits, the order and the equation at every argument are part of Definition 1.1. -/
theorem pinned_profile (d a : ℝ) (σ : ℝ × ℝ) (φ : ℝ → ℝ) :
    PinnedProfile d σ a φ ↔ (Monotone φ ∧ Tendsto φ atBot (𝓝 0) ∧ Tendsto φ atTop (𝓝 1)) ∧
    ∀ ξ, d*(φ (ξ+σ.1)+φ (ξ-σ.1)+φ (ξ+σ.2)+φ (ξ-σ.2)-4*φ ξ)
      + φ ξ*(1-φ ξ)*(φ ξ-a) = 0 := Iff.rfl

theorem pinning_interval (d : ℝ) (σ : ℝ × ℝ) :
    pinning d σ = {a | 0 < a ∧ a < 1 ∧ ∃ φ, PinnedProfile d σ a φ} ∧
    aMinus d σ = sInf (pinning d σ) ∧ aPlus d σ = sSup (pinning d σ) := by
  simp only [pinning,Set.mem_Ioo,and_assoc,aMinus,aPlus,true_and]

/-- Footnote to Definition 1.1. -/
theorem right_limits {d : ℝ} {σ : ℝ × ℝ} (hd : 0 < d) (hw : UnitDirection σ) :
    zeroSpeedSet σ.1 σ.2 d = pinning d σ := by
  rw [zeroSpeedSet_eq hd hw.nonzero,pinning_eq hd hw]

#check_certificate Crystal.DefinitionChecks.pinned_profile
#check_certificate Crystal.DefinitionChecks.pinning_interval
#check_certificate Crystal.DefinitionChecks.right_limits

end Crystal.DefinitionChecks
