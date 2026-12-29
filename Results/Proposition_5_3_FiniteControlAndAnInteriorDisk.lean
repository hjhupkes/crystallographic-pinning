/-
Proposition 5.3. Finite control and an interior disk
Manuscript label: prop:interior

\begin{proposition}[Finite control and an interior disk, see {\S}\ref{sec:compact}]\label{prop:interior}
Let $U$ be a discrete profile at $A$, let $V,r$ be as in
Proposition~\ref{prop:family}\textup{(ii)} and let $b$ be given by \eqref{eq:family}.
For every sufficiently small $\delta>0$ there exists $N_\delta>0$
such that the following hold for all $N\ge N_\delta$.
\begin{enumerate}[label=\textup{(\roman*)},itemsep=2pt]
\item $K_J(U,\delta)$ is compact and $\pi_J$ is injective on $K_J(U,\delta)$.
At each $u\in K_J(U,\delta)$ the linearization $\mathcal L(u;A)$ is the sum
of an invertible operator and a finite-rank operator.
\item If $b$ vanishes identically on $|t|<r$, there are a holomorphic
polynomial $P\colon\seqC\to\C$ and an open disk
$\Omega\subset\{|t|<r\}$ such that
\[
 \operatorname{Re}P\le0\ \text{on }\partial_{\mathcal Z}K_J(U,\delta),\qquad
 V(\Omega)\subset K_J(U,\delta),\qquad \operatorname{Re}P>0\ \text{on }V(\Omega).
\]
\end{enumerate}
\end{proposition}
-/

import Crystal.Audit
import Crystal.Interior
import Crystal.Box
import Crystal.Control
import Crystal.Rise
import Crystal.Score
import Crystal.Isolation

#check_certificate Crystal.Control.finite_control
#check_certificate Crystal.Control.splitting
#check_certificate Crystal.stationary_chart
#check_certificate Crystal.Control.separates
#check_certificate Crystal.Control.box_compact
#check_certificate Crystal.Control.compare
#check_certificate Crystal.price_strip
#check_certificate Crystal.score_deriv
#check_certificate Crystal.increase
#check_certificate Crystal.score_reg
#check_certificate Crystal.Control.no_score
#check_certificate Crystal.Control.interior_disk
#check_certificate Crystal.Control.no_disk
