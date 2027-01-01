# Checking the direction of a transfer-gap argument

22 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Wilson strip comparison](WILSON_LOG_STRIP.md) · [Scalar audit](UnifiedTheory/Audit/WilsonLogStrip.lean)

## 1. What the arguments would have to supply

The [Clay formulation](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) requires a nontrivial four-dimensional continuum theory with a positive gap for every compact simple gauge group. Here we focus on the pure $SU(2)$ Wilson measure. Even for that group, strict positivity of the gap of each compact finite-lattice transfer gives no uniform lower bound in physical units.

In [Faizal and Shabir, arXiv:2606.19362v1, Theorem 11.1, (11.3)–(11.5)](https://arxiv.org/pdf/2606.19362#page=131), write $S$ for the compressed old transfer and $T'$ for the next transfer. Equation (11.3) reads
$$
                  T'\ge S-R,\qquad 0\le R,\quad \|R\|\le\epsilon.
$$
For unit $f$ perpendicular to the retained vacuum this gives
$\langle f,T'f\rangle\ge\langle f,Sf\rangle-\epsilon$.
The first inequality in (11.5) needs
$\langle f,T'f\rangle\le\langle f,Sf\rangle+\epsilon$.
Reflection positivity and vacuum preservation do not reverse the order. For example use
$$
   T(x)=\tfrac12\begin{pmatrix}1+x&1-x\\1-x&1+x\end{pmatrix}.
$$
Take $S=T(1/2)$, $T'=T(3/4)$, $R=0$ and identity compression. The transfer increases on the centered line. Its one-tick spectral gap $1-x$ decreases.

There is a second issue in [equations (11.7)–(11.8)](https://arxiv.org/pdf/2606.19362#page=131). Even with an upper comparison, convergence of the sum of losses does not guarantee a positive remaining margin. The gaps $2^{-k}$ have summable losses $2^{-k-1}$ that exhaust the initial gap. Also for steps of physical duration $a_k$ the rate is $-a_k^{-1}\log q_k$, where $q_k$ is the top excited ratio. Fixed physical mass $m$ gives one-tick gaps $1-e^{-a_km}\to0$ as $a_k\to0$.

## 2. The lower comparison allows a gapless limit

Consider $\{-1,1\}^{\mathbb N_{>0}}$ with fair product measure and orthonormal basis $\chi_S(x)=\prod_{j\in S}x_j$ for finite $S$. Set
$$
 a_k=2^{-k},\qquad H_k\chi_S=\left(\sum_{j\in S}(2^{j-k}+2^{-j})\right)\chi_S,
               \qquad T_k=e^{-a_kH_k}\quad(k\ge0).
$$
Use the nonnegative diagonal operators on their maximal domains. At each fixed $k$,
$$
 T_k(x,y)=\prod_{j\ge1}\left(1+e^{-a_k(2^{j-k}+2^{-j})}x_j y_j\right).
$$
The coefficients are summable, so the product converges uniformly to a strictly positive continuous kernel. Its trace is the finite limit of the partial products at $x=y$. The operators are reversible, positive semidefinite Markov transfers with a unique vacuum. Their stationary chains have positive reflection pairings, by conditional independence at a site and by positivity of the transfer across a bond.

The initial physical gap is $5/2$. Each diagonal multiplier of $T_k$ increases with $k$, so $T_{k+1}\ge T_k$ with identity comparison and zero error. For every $t\ge0$,
$$
       T_k^{\lfloor t/a_k\rfloor}\longrightarrow e^{-tH}
       \quad\text{strongly},\qquad H\chi_S=\left(\sum_{j\in S}2^{-j}\right)\chi_S .
$$
This follows first on finite linear combinations and then by contraction. The vacuum is still unique. The singleton modes have strictly positive energies $2^{-j}\downarrow0$. Already the cutoff gaps approach zero by testing $j$ near $k/2$.

This tests the **operator implication** in the cited proof. The example is a spin process. It makes no claim about the paper's other geometric renormalization assumptions. Those would have to supply an independent estimate of the correct sign.

## 3. Additional estimates and the direction of transport

[Theorem 5.1, (5.5)](https://arxiv.org/pdf/2606.19362#page=48) proposes a different comparison involving subtraction of a positive defect. A genuine positive defect there would give an upper comparison in that direction. A [two-cell calculation in the companion project](../yang_mills_mass_gap/circle/PROGRAM.md#removing-correlations-between-different-spatial-cells) identifies a problem in obtaining this positivity by retaining just the mixed entries of a covariance. For $0<|\rho|\le1$ the matrix with both diagonal entries one and both off-diagonal entries $\rho$ is positive. Its off-diagonal part evaluated at $(1,-\rho)$ gives $-2\rho^2$. An independent proof is needed if the defect includes additional diagonal terms.

An upper bound on a **compression** alone can miss an excited vector orthogonal to the retained space. The [December paper of Shabir, Gunara and Faizal, Hypothesis 4.2, (4.21) and Theorem 4.3](https://arxiv.org/pdf/2612.30552#page=21) explicitly calls for a terminal estimate, coercivity on the eliminated states and a positive margin through the reverse comparisons. [Theorem 1.1](https://arxiv.org/pdf/2612.30552#page=4) also explicitly assumes uniform cutoff control and reconstruction hypotheses. I did not find an unconditional Wilson bound there.

A sufficient comparison is
$$
           P^h\le U^*U+\epsilon I
$$
for the original normalized transfer $P$ and a conditional expectation $U$ into a space of retained observations. On centered functions this implies
$\|P^{s+h}\|\le\|UP^sU^*\|+\epsilon$ by inserting $P^{s/2}$ on each side. It explicitly controls $\ker U$. The [logarithmic strip calculation](WILSON_LOG_STRIP.md) derives this for one particular Wilson observation. Its remaining correlation norm is an open estimate. Iterating that calculation on a changed action requires a further proof.

[Finite checks](scripts/wilson_log_strip.py) test the two-state comparison and finite products. [Lean](scripts/CheckWilsonLogStrip.lean) checks the sign, loss and quadratic-form calculations. The limiting example and Wilson identifications are written arguments.
