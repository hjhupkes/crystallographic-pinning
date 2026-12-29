/-
Lemma 7.7. Persistence of the order
Manuscript label: lem:fit

\begin{lemma}[Persistence of the order]\label{lem:fit}
For all sufficiently small $\rho>0$ and any bounded
$Z^{(1)},Z^{(2)}\colon\R\to\seqR$, the map $H$ in
\eqref{eq:barrier}--\eqref{eq:shape} satisfies \eqref{eq:fit} and
\eqref{eq:below} for all sufficiently small $\eps>0$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Persistence
import Crystal.Build

#check_certificate Crystal.Front.persistence
#check_certificate Crystal.Front.fit
#check_certificate Crystal.Phase.barrier
