/-
Lemma 5.6. Moving a peak
Manuscript label: lem:relocate

\begin{lemma}[Moving a peak]\label{lem:relocate}
Let $u\in S$ be a peak point and let $h\colon O\to\C$ be holomorphic
on an open neighbourhood $O$ of $u$ in $\seqC$.
If $h$ is nonzero at points of $S$ arbitrarily
close to $u$, then there are peak points $z\in S$ arbitrarily close
to $u$ with $h(z)\ne0$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Peak

#check_certificate Crystal.Peak.relocate
