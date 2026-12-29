/-
Lemma A.3. Energy minimization
Manuscript label: lem:min

\begin{lemma}[Energy minimization]\label{lem:min}
There exists $C_d>0$ such that for every $p,q\in\Z$ there is an
admissible sequence $u\colon\Z\to[0,1]$ with the following properties.
\begin{enumerate}[label=\textup{(\roman*)},itemsep=2pt]
\item $\mathcal J_{p,q}(u)\le\mathcal J_{p,q}(v)$ for every admissible $v$.
\item $u_0\le1/2\le u_1$.
\item $\#\{n\in\Z:1/4\le u_n\le3/4\}\le C_d(1+|p|+|q|)$.
\end{enumerate}
\end{lemma}
-/

import Crystal.Audit
import Crystal.NormalizedMinimum
import Crystal.Minimum
import Crystal.WidthBound

#check_certificate Crystal.normalized_minimum
#check_certificate Crystal.exists_minimum
#check_certificate Crystal.Minimum.total
#check_certificate Crystal.Minimum.central
