/-
Lemma 5.10. Exclusion of interior peak points
Manuscript label: lem:peak

\begin{lemma}[Exclusion of interior peak points]\label{lem:peak}
Every peak point $u\in S$ belongs to the relative boundary
$\partial_{\mathcal Z}K$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Initial
import Crystal.Heart

#check_certificate Crystal.no_local_peak
#check_certificate Crystal.ChartAt.no_peak
