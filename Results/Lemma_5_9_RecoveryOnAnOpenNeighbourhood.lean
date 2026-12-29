/-
Lemma 5.9. Recovery on an open neighbourhood
Manuscript label: lem:recovery

\begin{lemma}[Recovery on an open neighbourhood]\label{lem:recovery}
Let $(u,\Theta,R)$ be chosen as in Lemma~\ref{lem:constraints}.
For every $y\in\C^n$ sufficiently close to $\Theta(u)$, we have
$R(y)\in O$ and
\[
 F(R(y);A)=0,\qquad \Theta(R(y))=y.
\]
\end{lemma}
-/

import Crystal.Audit
import Crystal.Heart

#check_certificate Crystal.ChartAt.recovery
