/-
Lemma 3.9. Order from a finite interval
Manuscript label: lem:finiteorder

\begin{lemma}[Order from a finite interval]\label{lem:finiteorder}
Let $U$ be a discrete profile at $a_0\in(0,1)$.
Take $\mu_0,\delta_0,N_0$ from Lemma~\ref{lem:sec} and put
$J=[-N,N]\cap\Zs$ with $N\ge N_0$. Suppose $u,w\in\seqR$
solve \eqref{eq:normal} at the same parameter $a$ and satisfy
\[
 \max\{|a-a_0|,|u_n-U_n|,|w_n-U_n|\}\le\delta_0\qquad(n\notin J).
\]
If $u<w$ on $J$, then $u<w$ on $\Zs$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Defect
import Crystal.Sign

#check_certificate Crystal.order_from_finite
#check_certificate Crystal.kernel_comparison
#check_certificate Crystal.chord_lin
