/-
Lemma 3.2. End states
Manuscript label: lem:ends

\begin{lemma}[End states]\label{lem:ends}
Let $0<a\le1$ and suppose that there exists a nonconstant
nondecreasing solution $u\colon\Zs\to[0,1]$ of \eqref{eq:normal}.
Then $a<1$ and $u$ is a strictly increasing discrete profile at $a$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Estimates
import Crystal.Front

#check_certificate Crystal.Profile.end_states
#check_certificate Crystal.Profile.both_signs
#check_certificate Crystal.flux_exists
