/-
Definition 2.4. Transverse transition
Manuscript label: def:transition

\begin{definition}[Transverse transition]\label{def:transition}
A \emph{transverse transition} at $a$ is a solution $X\colon\grid\to\R$
of \eqref{eq:array}, nondecreasing in $m$ for each $n$, for which two
discrete profiles $Q<U$ at $a$ satisfy
\begin{equation}\label{eq:interlace}
 Q_n=\lim_{k\to-\infty}X_{n,k}\le X_{n,m}\le
 \lim_{k\to+\infty}X_{n,k}=U_n\le Q_{n'}
\end{equation}
for all $n,n'\in\Zs$ with $n<n'$ and all $m\in\Z$.
\end{definition}
-/

import Crystal.Audit
import Crystal.Transition

set_option autoImplicit false
noncomputable section
namespace Crystal.DefinitionChecks
open Filter
open scoped Topology

theorem transverse_transition (M : Frame) (a d : ℝ) (X : Field) (Q U : ℤ → ℝ) :
    Transition M a d X Q U ↔ Stationary M a d X ∧
      (∀ n, Monotone fun m => X (n,m)) ∧ Front M a d Q ∧ Front M a d U ∧
      (∀ n, Q n < U n) ∧
      (∀ n, Tendsto (fun m => X (n,m)) atBot (𝓝 (Q n))) ∧
      (∀ n, Tendsto (fun m => X (n,m)) atTop (𝓝 (U n))) ∧
      ∀ n n' : ℤ, n < n' → ∀ m, Q n ≤ X (n,m) ∧ X (n,m) ≤ U n ∧ U n ≤ Q n' := by
  constructor
  · intro h
    exact ⟨h.eq,h.mono,h.low,h.high,h.gap,h.left,h.right,fun n n' hn m =>
      ⟨(h.bounds n m).1,(h.bounds n m).2,(h.interlace n).trans (h.low.mono (by omega))⟩⟩
  rintro ⟨he,hm,hq,hu,hg,hl,hr,hb⟩
  have hh (n m : ℤ) := hb n (n+1) (by omega) m
  refine ⟨⟨?_,he,hm,?_⟩,hq,hu,hl,hr,fun n m => ⟨(hh n m).1,(hh n m).2.1⟩,
    fun n => (hh n 0).2.2,hg⟩
  · rintro ⟨n,m⟩
    exact ⟨(hq.range n).1.trans (hh n m).1,(hh n m).2.1.trans (hu.range n).2⟩
  · exact fun n m k => (hh n m).2.1.trans ((hh n m).2.2.trans (hh (n+1) k).1)

#check_certificate Crystal.DefinitionChecks.transverse_transition

end Crystal.DefinitionChecks
