/-
Lemma 7.12. Expansion at the phase crossing
Manuscript label: lem:bend

\begin{lemma}[Expansion at the phase crossing]\label{lem:bend}
For the correction $Z^{(2)}$ in \eqref{eq:rows}, the expansion
\eqref{eq:crossing-expansion} holds with
\begin{equation}\label{eq:melnikov}
 M_*:=\frac{2\ip v{Cv+Bw}}{\ip vv}.
\end{equation}
\end{lemma}
-/

import Crystal.Audit
import Crystal.Shape
import Crystal.Correct

#check_certificate Crystal.Front.crossing_expansion
#check_certificate Crystal.quadratic_zero
#check_certificate Crystal.Front.melnikov_pairing
