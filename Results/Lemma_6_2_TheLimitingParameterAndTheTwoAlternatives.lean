/-
Lemma 6.2. The limiting parameter and the two alternatives
Manuscript label: lem:dichotomy

\begin{lemma}[The limiting parameter and the two alternatives]\label{lem:dichotomy}
We have $a_*=A$. For each $0<l<1/2$ precisely one of the following holds.
\begin{enumerate}[label=\textup{(\roman*)},itemsep=2pt]
\item There is a discrete profile $u$ at $A$ with $u_0=l$ such that
$\widetilde X^l_{n,m}=u_n$ for every $(n,m)\in\grid$.
\item $\widetilde X^l$ is a transverse transition at $A$
in the sense of Definition~\ref{def:transition}.
\end{enumerate}
\end{lemma}
-/

import Crystal.Audit
import Crystal.Tilt
import Crystal.Direction

#check_certificate Crystal.Layer.alternatives
#check_certificate Crystal.layer_edge_bound
