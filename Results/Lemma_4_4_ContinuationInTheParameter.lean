/-
Lemma 4.4. Continuation in the parameter
Manuscript label: lem:continue

\begin{lemma}[Continuation in the parameter]\label{lem:continue}
Let $a_0\in(0,1)$ and let $U\in\seqR$ solve \mbox{$F(U;a_0)=0$}.
Suppose that $\mathcal L(U;a_0)$ is invertible on $\seqR$.
Then there exist $r>0$ and a continuous map
$u\colon(a_0-r,a_0+r)\to\seqR$ such that
\[
 u(a_0)=U,\qquad F(u(a);a)=0\quad (|a-a_0|<r).
\]
If $U$ is a discrete profile at $a_0$, then $u(a)$ is a discrete profile
at $a$ for every $|a-a_0|<r$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Kernel
import Crystal.Analytic
import Crystal.Nearby

#check_certificate Crystal.continuation_interval
#check_certificate Crystal.continue_parameter
#check_certificate Crystal.Front.nearby
