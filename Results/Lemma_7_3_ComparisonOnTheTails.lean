/-
Lemma 7.3. Comparison on the tails
Manuscript label: lem:tailorder

\begin{lemma}[Comparison on the tails]\label{lem:tailorder}
Let $X$ be a transverse transition at $A$ with limits $Q<U$.
There exist a finite interval $J\subset\Zs$ containing zero and a number $0<\delta<1$
with the following property. Suppose
$Y\in\ell^\infty(\grid;\R)$ satisfies $\sup_{n,m}|Y_{n,m}-U_n|<\delta$
and, for some $\kappa>0$, $\F(Y;A)_{n,m}\le-\kappa$ at every site.
If $X\le Y$ on $J\times\Z$, then $X\le Y$ on $\grid$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Sliding
import Crystal.Jump

#check_certificate Crystal.compare_core
#check_certificate Crystal.cubic_left
#check_certificate Crystal.cubic_right
