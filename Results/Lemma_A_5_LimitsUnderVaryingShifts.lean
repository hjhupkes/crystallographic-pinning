/-
Lemma A.5. Limits under varying shifts
Manuscript label: lem:varying-shifts

\begin{lemma}[Limits under varying shifts]\label{lem:varying-shifts}
Suppose $\sigma^N\in\R^2$ converges to $\sigma$ and the nondecreasing
functions $\phi_N\colon\R\to[0,1]$ satisfy $F_{\sigma^N}(\phi_N;1/2)=0$
on $\R$. If there exists $T>0$ such that
\begin{equation}\label{eq:balance-bounds}
 \phi_N(-T)\le1/4,\qquad \phi_N(T)\ge3/4
 \qquad\text{for every }N,
\end{equation}
then $1/2\in\pin(\sigma)$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Balance
import Crystal.WidthBound

#check_certificate Crystal.varying_shifts
#check_certificate Crystal.waves_of_crossing
#check_certificate Crystal.approximants
