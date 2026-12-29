/-
Lemma 3.4. Bounds for the discrete diffusion operator
Manuscript label: lem:extrema

\begin{lemma}[Bounds for the discrete diffusion operator]\label{lem:extrema}
For every $z\in\seqR$ and $n\in\Zs$ the operator $\D$ in
\eqref{eq:normal} satisfies
\begin{equation}\label{eq:extrema}
 4d(m_z-z_n)\le(\D z)_n\le 4d(M_z-z_n).
\end{equation}
If $(n_j)$ is minimizing and $(k_j)$ is maximizing for $z$, then
\[
 \liminf_{j\to\infty}(\D z)_{n_j}\ge0,\qquad
 \limsup_{j\to\infty}(\D z)_{k_j}\le0.
\]
\end{lemma}
-/

import Crystal.Audit
import Crystal.Estimates

#check_certificate Crystal.diffusion_bounds
#check_certificate Crystal.diffusion_limits
