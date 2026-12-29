/-
Lemma 4.7. Positivity and simplicity
Manuscript label: lem:simple

\begin{lemma}[Positivity and simplicity]\label{lem:simple}
Let $U$ be a discrete profile at $A$. The kernel of $L$ on $\seqR$
is spanned by a strictly positive $v\in\seqone{\R}$ with $v_0=1$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Simple
import Crystal.Phase
import Crystal.Correct

#check_certificate Crystal.Front.positive_kernel
#check_certificate Crystal.Front.simple_kernel
#check_certificate Crystal.Front.phase_tangent
#check_certificate Crystal.Front.corrector
