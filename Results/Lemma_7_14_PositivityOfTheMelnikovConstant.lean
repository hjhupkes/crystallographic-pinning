/-
Lemma 7.14. Positivity of the Melnikov constant
Manuscript label: lem:diff

\begin{lemma}[Positivity of the Melnikov constant]\label{lem:diff}
The constant $M_*$ in \eqref{eq:melnikov} satisfies
\begin{equation}\label{eq:diff}
 M_*=\frac{d}{\ip vv}\sum_{n\in\Zs}\sum_{\nu\in\E}v_n v_{n+\nu_1}
 (\nu_2+\chi_{n+\nu_1}-\chi_n)^2>0 .
\end{equation}
\end{lemma}
-/

import Crystal.Audit
import Crystal.FourNeighbours
import Crystal.Transverse
import Crystal.Energy
import Crystal.Shape

#check_certificate Crystal.melnikov_identity
#check_certificate Crystal.melnikov_squares
#check_certificate Crystal.energy_local
#check_certificate Crystal.energy_pos
#check_certificate Crystal.transverse_obstruction
#check_certificate Crystal.Front.bend_sign
