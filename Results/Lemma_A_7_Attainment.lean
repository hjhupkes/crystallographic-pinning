/-
Lemma A.7. Attainment
Manuscript label: lem:attain

\begin{lemma}[Attainment]\label{lem:attain}
The upper endpoint $a^+(\sigma)$ belongs to $\pin(\sigma)$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Attainment
import Crystal.Endpoints

#check_certificate Crystal.upper_mem
#check_certificate Crystal.Wave.quarter
#check_certificate Crystal.wave_of_quarter
#check_certificate Crystal.pinSet_open_range
