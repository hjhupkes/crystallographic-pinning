/-
Proposition 7.2. Construction near a single discrete profile
Manuscript label: prop:build

\begin{proposition}[Construction near a single discrete profile, see {\S}\ref{sec:correction}]\label{prop:build}
Let $U$ be a discrete profile at $A$ whose defect $b$ in
\eqref{eq:family} satisfies $b(t)<0$ for all sufficiently small real
$t\ne0$. For every finite interval $J\subset\Zs$ containing zero
and every $\delta>0$ there exist a uniformly continuous curve
$H\colon\R\to\seqR$ and $\eps,\kappa>0$ satisfying
\eqref{eq:fit}--\eqref{eq:below}.
\end{proposition}
-/

import Crystal.Audit
import Crystal.Supersolution
import Crystal.Build

#check_certificate Crystal.Front.supersolution
#check_certificate Crystal.Front.construct
#check_certificate Crystal.Phase.barrier
#check_certificate Crystal.Phase.family_uniform
