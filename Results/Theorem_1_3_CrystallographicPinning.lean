/-
Theorem 1.3. Crystallographic pinning
Manuscript label: th:jump

\begin{theorem}[Crystallographic pinning, see {\S}\ref{sec:proof}]\label{th:jump}
Let $d>0$ and let $\sigmaStar$ be the rational direction
associated with a primitive pair $(p,q)$ by \eqref{eq:direction}. Then
\begin{equation}\label{eq:jump}
 \limsup_{\substack{\sigma\to \sigmaStar\\\sigma\ne \sigmaStar}} a^+(\sigma)<a^+(\sigmaStar),
 \qquad
 a^-(\sigmaStar)<\liminf_{\substack{\sigma\to \sigmaStar\\\sigma\ne \sigmaStar}}a^-(\sigma).
\end{equation}
Both limits are taken on the unit circle. In particular,
$a^-(\sigmaStar)<1/2<a^+(\sigmaStar)$.
\end{theorem}
-/

import Crystal.Audit
import Crystal.Paper
import Crystal.Statement
import Crystal.Theorem
import Crystal.Isolation
import Crystal.Angular

#check_certificate Crystal.crystallographic_jump
#check_certificate Crystal.square_grid_nagumo
#check_certificate Crystal.approaches_neBot
#check_certificate Crystal.crystallographic_limits
#check_certificate Crystal.main_theorem
#check_certificate Crystal.endpoint_gap
#check_certificate Crystal.crystallographic_pinning
#check_certificate Crystal.combine_sides
#check_certificate Crystal.OneSidedJump.positive
