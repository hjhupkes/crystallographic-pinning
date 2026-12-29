/-
Lemma 5.5. Producing a peak
Manuscript label: lem:produce

\begin{lemma}[Producing a peak]\label{lem:produce}
If $\operatorname{Re}P$ is positive somewhere on $S$, there is
a peak point $u\in S$ with $\operatorname{Re}P(u)>0$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Initial
import Crystal.Peak

#check_certificate Crystal.produce_peak
#check_certificate Crystal.tilt_max
#check_certificate Crystal.peak_of_linear
