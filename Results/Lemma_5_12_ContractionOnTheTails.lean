/-
Lemma 5.12. Contraction on the tails
Manuscript label: lem:box

\begin{lemma}[Contraction on the tails]\label{lem:box}
For $u,w\in K_J(U,\delta)$ and every $n\notin J$ we have
\begin{equation}\label{eq:contraction}
 (4d+\mu_0)|u_n-w_n|\le d\sum_{\nu\in\E}|u_{n+\nu_1}-w_{n+\nu_1}|.
\end{equation}
\end{lemma}
-/

import Crystal.Audit
import Crystal.Estimates

#check_certificate Crystal.Control.contraction
