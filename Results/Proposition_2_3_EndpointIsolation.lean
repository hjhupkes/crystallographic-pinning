/-
Proposition 2.3. Endpoint isolation
Manuscript label: prop:order

\begin{proposition}[Endpoint isolation, see {\S}\ref{sec:maximum}]\label{prop:order}
Every discrete profile at $A$ is $\C$-isolated.
In particular, ordered isolation holds at $A$.
\end{proposition}
-/

import Crystal.Audit
import Crystal.Isolation
import Crystal.Disk

#check_certificate Crystal.Front.isolated
#check_certificate Crystal.endpoint_isolation
#check_certificate Crystal.ordered_of_alone
