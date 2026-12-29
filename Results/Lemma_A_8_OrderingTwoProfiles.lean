/-
Lemma A.8. Ordering two profiles
Manuscript label: lem:orderprofiles

\begin{lemma}[Ordering two profiles]\label{lem:orderprofiles}
Let $0<a_1<b<a_2<1$ and let $u,v\colon\R\to[0,1]$ be
pinned profiles at $a_1$ and $a_2$, respectively.
There exists $\eta\in\R$ such that $w(\xi):=u(\xi+\eta)$ satisfies
\[
 v\le w,\qquad F_\sigma(v;b)\ge0,\qquad F_\sigma(w;b)\le0.
\]
\end{lemma}
-/

import Crystal.Audit
import Crystal.Interval

#check_certificate Crystal.Continuum.compare
#check_certificate Crystal.Wave.translated
