/-
Proposition 4.2. Reduction to a scalar equation
Manuscript label: prop:defect

\begin{proposition}[Reduction to a scalar equation, see {\S}\ref{sec:linear}]\label{prop:defect}
Let $U$ be a discrete profile at $A$ and let $V$ and $r$ be as in
Proposition~\ref{prop:family}\textup{(ii)}. For $|t|<r$ we have
\begin{equation}\label{eq:family}
 F(V(t);A)=b(t)e^{(0)},\qquad b(t):=V_0(t)-U_0-t .
\end{equation}
Every solution $u\in B_r(U)$ of $F(u;A)=0$ is of the form $V(t)$
with $t=u_0-U_0$ and $b(t)=0$. If $U$ is not $\C$-isolated,
then $b$ vanishes identically on $|t|<r$.
\end{proposition}
-/

import Crystal.Audit
import Crystal.Radii
import Crystal.LocalCurve
import Crystal.Phase
import Crystal.Disk

#check_certificate Crystal.Front.common_radii
#check_certificate Crystal.Phase.local_identities
#check_certificate Crystal.scalar_reduction
#check_certificate Crystal.Phase.defect_eq
#check_certificate Crystal.Phase.defect_reg
#check_certificate Crystal.Phase.flat
