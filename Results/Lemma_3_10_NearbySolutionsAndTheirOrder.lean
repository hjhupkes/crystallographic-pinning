/-
Lemma 3.10. Nearby solutions and their order
Manuscript label: lem:nearby

\begin{lemma}[Nearby solutions and their order]\label{lem:nearby}
Let $U$ be a discrete profile at $a_0\in(0,1)$. There exist $\delta>0$
and a finite interval $J$ containing zero so that every $u\in\seqR$
that satisfies
\[
 F(u;a)=0,\qquad \max\{|a-a_0|,\norm{u-U}_\infty\}<\delta
\]
is a discrete profile at $a$. If also $a=a_0$ and $u<U$ on $J$,
then $u<U$ on $\Zs$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Preliminaries
import Crystal.Nearby
import Crystal.Defect
import Crystal.Sign

#check_certificate Crystal.Front.nearby_order
#check_certificate Crystal.Front.nearby
#check_certificate Crystal.monotone_of_secant
#check_certificate Crystal.order_from_finite
#check_certificate Crystal.Front.tail_chord
