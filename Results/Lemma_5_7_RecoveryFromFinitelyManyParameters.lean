/-
Lemma 5.7. Recovery from finitely many parameters
Manuscript label: lem:finite

\begin{lemma}[Recovery from finitely many parameters]\label{lem:finite}
For every $u\in S$ there exist an integer $n\ge0$, an open
neighbourhood $O$ of $u$ in $\seqC$, an open set
$Y\subset\C^n$ and holomorphic maps $\Theta\colon O\to Y$ and
$R\colon Y\to\seqC$ such that
\begin{equation}\label{eq:chart}
 R(\Theta(w))=w\qquad(w\in S\cap O).
\end{equation}
\end{lemma}
-/

import Crystal.Audit
import Crystal.Initial

#check_certificate Crystal.finite_chart
