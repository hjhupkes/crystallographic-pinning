/-
Lemma 3.11. A common subsequence
Manuscript label: lem:selection

\begin{lemma}[A common subsequence]\label{lem:selection}
Let $\mathcal I$ be countable and let $I\subseteq\R$ be an open interval.
For each $i\in \mathcal I$ let $(f_{j,i})_{j\ge0}$ be a sequence of
nondecreasing functions from $I$ to $[0,1]$. There is a subsequence
$(j_k)$ such that $f_{j_k,i}(l)$ converges for every $i\in \mathcal I$
and every $l\in I$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Selection

#check_certificate Crystal.common_subsequence
