/-
Lemma 7.4. Nonemptiness of $\mathcal T$
Manuscript label: lem:slide-nonempty

\begin{lemma}[Nonemptiness of $\mathcal T$]\label{lem:slide-nonempty}
Let $X$ be a transverse transition at $A$ with limits $Q<U$.
There exist a finite interval $J\subset\Zs$ containing zero and a number
$0<\delta<1$ with the following property. If a uniformly continuous
curve $H\colon\R\to\seqR$ and $\eps,\kappa>0$ satisfy \eqref{eq:fit}
and \eqref{eq:strict}, then $\mathcal T$ in \eqref{eq:slide-set}
contains all sufficiently large $\theta$. In particular,
$\mathcal T\ne\varnothing$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Jump
import Crystal.Sliding

#check_certificate Crystal.Transition.sliding
#check_certificate Crystal.slide_start
