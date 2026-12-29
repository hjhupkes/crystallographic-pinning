/-
Lemma 7.5. Uniform separation
Manuscript label: lem:ordergap

\begin{lemma}[Uniform separation]\label{lem:ordergap}
Let $X$ be a transverse transition at $A$ and let $\kappa>0$.
Suppose $Y\in\ell^\infty(\grid;\R)$ satisfies $X\le Y\le2$ and
$\F(Y;A)_{n,m}\le-\kappa$ at every site. Then
\[
 Y_{n,m}-X_{n,m}\ge\frac{\kappa}{4d+13}
 \qquad (n,m)\in\grid.
\]
\end{lemma}
-/

import Crystal.Audit
import Crystal.Sliding

#check_certificate Crystal.order_gap
#check_certificate Crystal.cubic_lower
