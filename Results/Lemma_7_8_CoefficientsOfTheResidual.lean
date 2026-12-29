/-
Lemma 7.8. Coefficients of the residual
Manuscript label: lem:expansion

\begin{lemma}[Coefficients of the residual]\label{lem:expansion}
Fix $\rho>0$ sufficiently small and let $H$ be given by \eqref{eq:barrier}.
As $\eps\downarrow0$, the expansion \eqref{eq:expansion} holds with
a remainder that is uniform in $m$ and $\theta$ in the sup norm. For $y\in\R$
and $t=T(y)$ the coefficients are given by
\begin{equation}\label{eq:coefficients}
 \begin{aligned}
 \mathcal R^{(1)}(y)&=L_t Z^{(1)}(y)+B(Z^{(0)})'(y),\\
 \mathcal R^{(2)}(y)&=L_t Z^{(2)}(y)+\mathcal Q(y),\\
 \mathcal Q(y)&:=B(Z^{(1)})'(y)+C(Z^{(0)})''(y)
              +\tfrac12g''(Z^{(0)}(y);A)Z^{(1)}(y)^2 .
 \end{aligned}
\end{equation}
Products of sequences are taken pointwise.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Expansion
import Crystal.Bend
import Crystal.Row
import Crystal.Uniform

#check_certificate Crystal.uniform_expansion
#check_certificate Crystal.bent_jet
#check_certificate Crystal.bent_eq
#check_certificate Crystal.row_jet
#check_certificate Crystal.eq_jet
#check_certificate Crystal.curvature_estimate
