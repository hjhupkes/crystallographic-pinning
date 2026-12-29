/-
Lemma 5.8. Absence of holomorphic constraints
Manuscript label: lem:constraints

\begin{lemma}[Absence of holomorphic constraints]\label{lem:constraints}
Let $(u,\Theta,R)$ be chosen as above and let $\psi$ be a
complex-valued holomorphic function on an open neighbourhood of
$\Theta(u)$ in $\C^n$. If $\psi(\Theta(w))=0$ for every $w\in S$
sufficiently close to $u$, then $\psi$ vanishes identically on a
neighbourhood of $\Theta(u)$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Heart
import Crystal.Flat
import Crystal.Reduce

#check_certificate Crystal.constraint_zero
#check_certificate Crystal.ChartAt.stable
#check_certificate Crystal.line_flat
#check_certificate Crystal.vector_constraint
#check_certificate Crystal.ChartAt.reduce
