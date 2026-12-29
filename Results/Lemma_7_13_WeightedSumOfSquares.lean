/-
Lemma 7.13. Weighted sum of squares
Manuscript label: lem:weighted

\begin{lemma}[Weighted sum of squares]\label{lem:weighted}
For $z\in\seqtwo{\R}$ put $\eta_n:=z_n/v_n$. Then
\[
 -\ip z{Lz}=\frac d2\sum_{n\in\Zs}\sum_{\nu\in\E}
 v_nv_{n+\nu_1}(\eta_{n+\nu_1}-\eta_n)^2 .
\]
\end{lemma}
-/

import Crystal.Audit
import Crystal.FourNeighbours
import Crystal.Transverse

#check_certificate Crystal.weighted_identity
#check_certificate Crystal.four_squares_sum
#check_certificate Crystal.weighted_squares
#check_certificate Crystal.neighbour_bounds
