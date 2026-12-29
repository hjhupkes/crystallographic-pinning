/-
Lemma 6.1. Simultaneous limits
Manuscript label: lem:simultaneous

\begin{lemma}[Simultaneous limits]\label{lem:simultaneous}
After passage to a single ($l$-independent) subsequence, still indexed by $j$, the limits
\[
 \widetilde X^l_{n,m}:=\lim_{j\to\infty}\widetilde Y^{\gamma_j,l}_{n,m}
\]
exist for all $0<l<1/2$ and $(n,m)\in\grid$.
The limits $\widetilde X^l$ solve $\F(\widetilde X^l;a_*)=0$,
are nondecreasing in $l$ and satisfy
\begin{equation}\label{eq:limitorder}
 \widetilde X^l_{0,-1}\le l\le\widetilde X^l_{0,0},\qquad
 \widetilde X^l_{n,m}\le\widetilde X^l_{n,m+1},\qquad
 \widetilde X^l_{n,m}\le\widetilde X^l_{n',m'}
\end{equation}
for all $n,n'\in\Zs$ with $n<n'$ and all $m,m'\in\Z$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Tilt
import Crystal.Transition

#check_certificate Crystal.Tilt.first
#check_certificate Crystal.layers_of_tilts
#check_certificate Crystal.rowShift_eq
#check_certificate Crystal.stationary_limit
