/-
Proposition 1.2. Interval structure
Manuscript label: prop:interval

\begin{proposition}[Interval structure, see Appendix~\ref{sec:interval}]\label{prop:interval}
For every $d>0$ and $\sigma\in\sphere$ we have
\begin{equation}\label{eq:interval}
 \pin(\sigma)=[a^-(\sigma),a^+(\sigma)],\qquad
 0<a^-(\sigma)\le\tfrac12\le a^+(\sigma)<1,\qquad
 a^-(\sigma)=1-a^+(\sigma).
\end{equation}
\end{proposition}
-/

import Crystal.Audit
import Crystal.Paper

#check_certificate Crystal.interval_structure
