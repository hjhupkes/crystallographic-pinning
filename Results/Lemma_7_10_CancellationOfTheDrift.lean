/-
Lemma 7.10. Cancellation of the drift
Manuscript label: lem:drift

\begin{lemma}[Cancellation of the drift]\label{lem:drift}
There exist $r_0>0$ and a real analytic map
$W\colon(-r_0,r_0)\to\seqR$ satisfying \eqref{eq:first} and
$W_0(t)=0$ for every $|t|<r_0$. Moreover,
$V'(t),W(t)\in\seqone{\R}$ for all such $t$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Pair
import Crystal.Correct

#check_certificate Crystal.drift_zero
#check_certificate Crystal.drift_corrector
#check_certificate Crystal.symmetric_zero
#check_certificate Crystal.Phase.W_reg
#check_certificate Crystal.Front.corrector
