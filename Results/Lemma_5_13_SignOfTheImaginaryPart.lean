/-
Lemma 5.13. Sign of the imaginary part
Manuscript label: lem:tail-sign

\begin{lemma}[Sign of the imaginary part]\label{lem:tail-sign}
Suppose $u\in\mathcal Z$ satisfies $|u_n-U_n|\le\delta$ for every
$n\notin J$. If $\im u_n\ge0$ for every $n\in J$, then
$\im u_n\ge0$ for all $n\in\Zs$ and hence $u\in K_J(U,\delta)$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Control

#check_certificate Crystal.Control.sign
