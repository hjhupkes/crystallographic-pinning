/-
Lemma 7.6. Openness of $\mathcal T$
Manuscript label: lem:slide-open

\begin{lemma}[Openness of $\mathcal T$]\label{lem:slide-open}
Let $X$ be a transverse transition at $A$ and let $H\colon\R\to\seqR$
be uniformly continuous with $H(y)\le2$ for all $y\in\R$.
If \eqref{eq:strict} holds for $\eps,\kappa>0$, then
$\mathcal T$ in \eqref{eq:slide-set} is open in $\R$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Sliding

#check_certificate Crystal.slide_open
