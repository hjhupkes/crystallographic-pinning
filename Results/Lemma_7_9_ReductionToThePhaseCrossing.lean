/-
Lemma 7.9. Reduction to the phase crossing
Manuscript label: lem:residual

\begin{lemma}[Reduction to the phase crossing]\label{lem:residual}
Fix $\rho>0$ small enough that $b(t)<0$ for $0<|t|\le3\rho/2$.
Suppose the corrections in \eqref{eq:barrier} satisfy, for all
$y\in\R$ and $t=T(y)$,
\begin{equation}\label{eq:correctors}
 L_t Z^{(1)}(y)=-B(Z^{(0)})'(y),\qquad
 (L_t-\Pi)Z^{(2)}(y)=-2\rho^2\one-\mathcal Q(y).
\end{equation}
If $Z^{(2)}_0(0)<0$, then \eqref{eq:strict} holds with
$\kappa=\rho^2\eps^2$ for all sufficiently small $\eps>0$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Residual
import Crystal.Uniform

#check_certificate Crystal.Phase.R_values
#check_certificate Crystal.Phase.R_strict
#check_certificate Crystal.strict_uniform
