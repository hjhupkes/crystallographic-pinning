/-
Lemma 5.14. Interior points
Manuscript label: lem:inside

\begin{lemma}[Interior points]\label{lem:inside}
If $u\in K_J(U,\delta)$ and $\operatorname{Re}P(u)>0$, then every solution of
$F(w;A)=0$ sufficiently close to $u$ in $\seqC$ belongs to $K_J(U,\delta)$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Score
import Crystal.Interior

#check_certificate Crystal.Control.score_pos
#check_certificate Crystal.Control.interior
#check_certificate Crystal.Control.inside
#check_certificate Crystal.Zeros.positive
