/-
Proposition 2.6. Exclusion
Manuscript label: prop:exclude

\begin{proposition}[Exclusion, see {\S}\ref{sec:bend}]\label{prop:exclude}
Assume ordered isolation at $A$. Then there is no transverse
transition at $A$.
\end{proposition}
-/

import Crystal.Audit
import Crystal.Build
import Crystal.Jump

#check_certificate Crystal.exclude_transition
#check_certificate Crystal.exclude_layer
