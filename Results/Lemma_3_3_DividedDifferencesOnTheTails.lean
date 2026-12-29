/-
Lemma 3.3. Divided differences on the tails
Manuscript label: lem:sec

\begin{lemma}[Divided differences on the tails]\label{lem:sec}
Let $U$ be a discrete profile at $a_0\in(0,1)$. There exist
$\mu_0,\delta_0,N_0>0$ with the following property.
For every $n\in\Zs$ with $|n|>N_0$ and all $a\in\R$ and $x,y\in\C$ satisfying
\[
 \max\{|a-a_0|,|x-U_n|,|y-U_n|\}\le\delta_0,
\]
we have the bound
\begin{equation}\label{eq:sec}
 |1+g[x,y;a]|\le1-\mu_0.
\end{equation}
In particular, $g[x,y;a]\le-\mu_0$ for real $x,y$.
\end{lemma}
-/

import Crystal.Audit
import Crystal.Estimates

#check_certificate Crystal.Front.tail_secants
