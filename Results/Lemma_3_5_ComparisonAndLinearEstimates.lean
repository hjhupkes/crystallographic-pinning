/-
Lemma 3.5. Comparison and linear estimates
Manuscript label: lem:split

\begin{lemma}[Comparison and linear estimates]\label{lem:split}
Suppose $\alpha$ satisfies \eqref{hyp:alpha} and let $\mathcal B=\D+\alpha$.
\begin{enumerate}[label=\textup{(\roman*)},itemsep=2pt]
\item For $\mathbb K=\R$, if $z\in\seqR$ satisfies
\[
 z_n\le0\quad(n\in I_0),\qquad (\mathcal B z)_n\ge0\quad(n\in\Zs\setminus I_0),
\]
then $z_n\le0$ for every $n\in\Zs$.
\item In \eqref{eq:split}, $T$ is invertible on $\seqK$ and
$\operatorname{rank}M_\alpha\le |I_0|$. In particular, if $\mathcal B$ is injective,
then it is invertible.\footnote{As a finite-rank perturbation of the
invertible operator $T$, $\mathcal B$ is Fredholm of index zero.
We did not certify this statement in Lean.}
\item If $z\in\seqK$ and $\mathcal B z\in\seqone{\mathbb K}$, then $z\in\seqone{\mathbb K}$.
\end{enumerate}
\end{lemma}
-/

import Crystal.Audit
import Crystal.Preliminaries
import Crystal.LocalCurve
import Crystal.Estimates
import Crystal.Operator
import Crystal.Inverse
import Crystal.Mass

#check_certificate Crystal.finiteDiag_rank
#check_certificate Crystal.complex_summable
#check_certificate Crystal.comparison
#check_certificate Crystal.lin_split
#check_certificate Crystal.finiteDiag_apply
#check_certificate Crystal.finiteDiag_range
#check_certificate Crystal.dominant_inverse
#check_certificate Crystal.finite_inverse
#check_certificate Crystal.lin_summable
