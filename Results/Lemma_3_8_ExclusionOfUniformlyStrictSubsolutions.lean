/-
Lemma 3.8. Exclusion of uniformly strict subsolutions
Manuscript label: lem:margin

\begin{lemma}[Exclusion of uniformly strict subsolutions]\label{lem:margin}
Let $U$ be a discrete profile at $A$. There exists $\delta>0$ such
that no uniformly strict subsolution $w$ at $A$ satisfies
$\norm{w-U}_\infty<\delta$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Sign
import Crystal.Strict
import Crystal.Perron

#check_certificate Crystal.Front.no_margin_near
#check_certificate Crystal.Front.no_margin
#check_certificate Crystal.Front.no_subsolution
