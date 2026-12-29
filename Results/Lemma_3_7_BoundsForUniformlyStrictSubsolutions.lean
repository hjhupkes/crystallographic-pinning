/-
Lemma 3.7. Bounds for uniformly strict subsolutions
Manuscript label: lem:strict-tail

\begin{lemma}[Bounds for uniformly strict subsolutions]\label{lem:strict-tail}
Let $U$ be a discrete profile at $a_0\in(0,1)$ and take $\delta_0$
from Lemma~\ref{lem:sec}. If $w$ is a uniformly strict subsolution
at $a_0$ with $\norm{w-U}_\infty\le\delta_0$, then
\[
 \sup_{n\in\Zs}w_n<1,\qquad
 w_n\le U_n\quad\text{for all but finitely many }n\in\Zs.
\]
\end{lemma}
-/

import Crystal.Audit
import Crystal.Preliminaries
import Crystal.Sign
import Crystal.Strict

#check_certificate Crystal.Front.strict_bounds
#check_certificate Crystal.strict_sup
#check_certificate Crystal.margin_below_one
#check_certificate Crystal.strict_tail
