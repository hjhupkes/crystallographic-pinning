/-
Proposition 4.1. The modified equation
Manuscript label: prop:family

\begin{proposition}[The modified equation, see {\S}\ref{sec:linear}]\label{prop:family}
Let $U$ be a discrete profile at $A$. There exist $0<r<R$ with the
following properties.
\begin{enumerate}[label=\textup{(\roman*)},itemsep=2pt]
\item $\mathcal G$ maps $B_R(U)$ biholomorphically onto an open set
containing $B_r(\mathcal G(U))$. For each $u\in B_R(U)$,
$\mathcal G'(u)^{-1}$ maps $\seqone{\C}$ into itself.
\item For $t\in\C$ with $|t|<r$, the equation
\begin{equation}\label{eq:gauge}
 \mathcal G(u)=\mathcal G(U)-t e^{(0)}
\end{equation}
has a unique solution $u=V(t)$ in $B_R(U)$. The map $V$ is
holomorphic, is real for real $t$ and satisfies $V(0)=U$.
\item The tangent $v=V'(0)\in\seqone{\R}$ satisfies
\[
 Lv=0,\qquad v_0=1,\qquad v_n>0\quad(n\in\Zs).
\]
On $\seqK$ we have $\ker L=\operatorname{span}_{\mathbb K}\{v\}$
for $\mathbb K=\R$ or $\C$.
\end{enumerate}
\end{proposition}
-/

import Crystal.Audit
import Crystal.Radii
import Crystal.LocalCurve
import Crystal.Analytic
import Crystal.Phase
import Crystal.Disk
import Crystal.Complexify
import Crystal.Correct

#check_certificate Crystal.Front.common_radii
#check_certificate Crystal.inverse_balls
#check_certificate Crystal.Front.inverse_preserves_sums
#check_certificate Crystal.Front.phase_real
#check_certificate Crystal.Front.complex_kernel
#check_certificate Crystal.local_chart
#check_certificate Crystal.phase_exists
#check_certificate Crystal.Front.phase
#check_certificate Crystal.Front.phase_tangent
#check_certificate Crystal.Phase.linear_identity
#check_certificate Crystal.Front.complex_tangent
#check_certificate Crystal.Front.complex_inverse
#check_certificate Crystal.Front.corrector
