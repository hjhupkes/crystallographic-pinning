/-
Lemma A.4. Stationarity at balance
Manuscript label: lem:stationary

\begin{lemma}[Stationarity at balance]\label{lem:stationary}
Every minimizer $u$ of $\mathcal J_{p,q}$ among admissible sequences
satisfies $F_{(p,q)}(u;1/2)=0$ on $\Z$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Variation

#check_certificate Crystal.Minimum.stationary
