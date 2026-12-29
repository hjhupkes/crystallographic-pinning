/-
Proposition 5.2. Maximum principle
Manuscript label: prop:maximum

\begin{proposition}[Maximum principle, see {\S}\ref{sec:peak}]\label{prop:maximum}
Let $K\subset\mathcal Z$ be compact and suppose that $\pi_J$ is
injective on $K$ for some finite $J\subset\Zs$. Assume that for each $u\in K$
the linearization $\mathcal L(u;A)$ is the sum of an invertible operator
and a finite-rank operator.
If $P\colon\seqC\to\C$ is holomorphic and
$\operatorname{Re}P\le0$ on $\partial_{\mathcal Z}K$, then
$\operatorname{Re}P\le0$ on every disk in $K$.
\end{proposition}
-/

import Crystal.Audit
import Crystal.Initial
import Crystal.Heart

#check_certificate Crystal.maximum_principle
#check_certificate Crystal.maximum_on_kernel
#check_certificate Crystal.disk_mem
