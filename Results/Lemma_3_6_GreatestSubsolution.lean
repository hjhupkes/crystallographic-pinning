/-
Lemma 3.6. Greatest subsolution
Manuscript label: lem:perron

\begin{lemma}[Greatest subsolution]\label{lem:perron}
Fix $a\in(0,1)$ and any direction $\sigma\in\sphere$.
Let $W\colon I_\sigma\to[0,1]$ be a nondecreasing supersolution at $a$.
Then there exists a function $u\colon I_\sigma\to[0,1]$ with the following
properties.
\begin{enumerate}[label=\textup{(\roman*)},itemsep=2pt]
\item $u$ is nondecreasing and $u\le W$.
\item $F_\sigma(u;a)=0$.
\item Every subsolution $w$ with $w\le W$ satisfies $w\le u$.
\end{enumerate}
\end{lemma}
-/

import Crystal.Audit
import Crystal.Perron
import Crystal.Continuum

#check_certificate Crystal.greatest_subsolution
#check_certificate Crystal.Continuum.greatest_subsolution
