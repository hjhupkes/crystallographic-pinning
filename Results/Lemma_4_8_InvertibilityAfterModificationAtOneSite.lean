/-
Lemma 4.8. Invertibility after modification at one site
Manuscript label: lem:modified

\begin{lemma}[Invertibility after modification at one site]\label{lem:modified}
Let $U$ be a discrete profile at $A$.
Then $L-\Pi$ is invertible on both $\seqR$ and $\seqC$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Phase
import Crystal.Complexify

#check_certificate Crystal.Front.gauge_inverse
#check_certificate Crystal.Front.complex_inverse
