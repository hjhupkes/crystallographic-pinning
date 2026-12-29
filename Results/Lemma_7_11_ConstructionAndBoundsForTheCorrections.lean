/-
Lemma 7.11. Construction and bounds for the corrections
Manuscript label: lem:corrections

\begin{lemma}[Construction and bounds for the corrections]\label{lem:corrections}
Let $W$ be as in Lemma~\ref{lem:drift}. For all sufficiently small
$\rho>0$ the maps defined for $y\in\R$ and $t=T(y)$ by
\begin{equation}\label{eq:rows}
 Z^{(1)}(y):=T'(y)W(t),\qquad
 Z^{(2)}(y):=R_t\big(-2\rho^2\one-\mathcal Q(y)\big)
\end{equation}
satisfy \eqref{eq:correctors}. For $j=0,1,2$ the map
$Z^{(j)}\colon\R\to\seqR$ and its first three derivatives are bounded.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Expansion
import Crystal.Shape
import Crystal.Correct
import Crystal.Residual

#check_certificate Crystal.phase_derivatives_bounded
#check_certificate Crystal.Phase.Z_reg
#check_certificate Crystal.along_weighted
#check_certificate Crystal.along_twice
#check_certificate Crystal.Phase.solve_eq
#check_certificate Crystal.Phase.solve_reg
#check_certificate Crystal.Front.good
#check_certificate Crystal.Phase.R_reg
