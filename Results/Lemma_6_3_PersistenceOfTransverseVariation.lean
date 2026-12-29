/-
Lemma 6.3. Persistence of transverse variation
Manuscript label: lem:variation

\begin{lemma}[Persistence of transverse variation]\label{lem:variation}
If ordered isolation holds at $A$, then for some $0<l<1/2$ the limit
$\widetilde X^l$ of Lemma~\ref{lem:simultaneous} depends on $m$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Tilt

#check_certificate Crystal.persistent_variation
#check_certificate Crystal.no_cover
#check_certificate Crystal.uniform_of_pointwise
