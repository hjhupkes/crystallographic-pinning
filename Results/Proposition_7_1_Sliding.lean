/-
Proposition 7.1. Sliding
Manuscript label: prop:slide

\begin{proposition}[Sliding, see {\S}\ref{sec:slide}]\label{prop:slide}
Let $X$ be a transverse transition at $A$ with limits $Q<U$.
There exist a finite interval $J\subset\Zs$ containing zero and a number $\delta>0$
such that, for every uniformly continuous $H\colon\R\to\seqR$
and $\eps,\kappa>0$ satisfying \eqref{eq:fit} and \eqref{eq:strict}, we have
$X\le Y^\theta$ for all $\theta\in\R$.
\end{proposition}
-/

import Crystal.Audit
import Crystal.Supersolution
import Crystal.Jump
import Crystal.Sliding

#check_certificate Crystal.Transition.slide_curve
#check_certificate Crystal.Transition.sliding
#check_certificate Crystal.slide_family
#check_certificate Crystal.slide_all
