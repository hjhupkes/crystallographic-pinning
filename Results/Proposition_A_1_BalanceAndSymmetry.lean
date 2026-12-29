/-
Proposition A.1. Balance and symmetry
Manuscript label: prop:balance

\begin{proposition}[Balance and symmetry, see {\S}\ref{sec:minimize}]\label{prop:balance}
The set $\pin(\sigma)$ contains $1/2$ and is symmetric about $1/2$.
In particular, $a^-(\sigma)=1-a^+(\sigma)$.
\end{proposition}
-/

import Crystal.Audit
import Crystal.Paper
import Crystal.Balance
import Crystal.Theorem

#check_certificate Crystal.balance_symmetry
#check_certificate Crystal.balanced_wave
#check_certificate Crystal.Wave.reflect
#check_certificate Crystal.lower_eq
