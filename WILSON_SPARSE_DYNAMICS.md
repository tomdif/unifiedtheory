# A sufficient condition on slow modes of the level-zero dynamics

27 December 2026 (New York) · Conditional proof for review · [Difference estimate](WILSON_DIFFERENCE_FRAME.md) · [Inverse sampling](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#4-removing-many-levels) · [Route D, MH4O](mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4O_UNCONDITIONAL_KSTAR_ZERO_RP_WIGHTMAN_AND_MULTI_J_BETA0.md)

## 1. Statement and open inputs

Take the ordinary Wilson four-cubes and the hypotheses on the continuum reconstruction, sampling, selection, rotations and primary words in [the difference test §3](WILSON_DIFFERENCE_FRAME.md#3-these-differences-still-test-the-whole-positive-edge). Assume the estimate (V14) of the second link with its calendar and inverse Markov sampling, giving (V17). Write $Y=U_0$ for the **actual** level-zero random field in the forward coupling from the fine cube of side $PD_N$. Its spacing is one in physical units. In particular we keep the same tuning and the same ordered limits. No assumption on a second torus shape or the normalization of the coarse action is needed.

On $L^2(\nu)$ of the law $\nu$ of $Y$ let $P_i$ denote conditional expectation given all links except $i$. Put
$$
           D_i=1-P_i,\quad L=\sum_i D_i,\quad S_t=e^{-tL},
           \qquad \mathcal E(f)=\sum_i\|D_i f\|_2^2 .
$$
Time $t$ here is the time of the heat bath with rate one per link. Let $J$ denote conditional averaging of fine readings given $Y$. It is a contraction on $L^2$ and on $L^\infty$. We use $L$ on the whole space, or on the gauge-invariant space when the joint law has the corresponding gauge covariance and invariant fine readings lift to gauge-invariant functions. In the latter case $\nu$ is gauge-invariant and each $D_i$ preserves the space. Equivalently use a reducing subspace containing the lifts and the local readings below.

Here are two **additional, unproved** hypotheses.

* **Propagation.** For some $\theta>0$ and $A<\infty$, with $d$ the circular distance of the starting times in physical units,
$$
   \sup_i\sum_{j\ne i}\rho_{ij}(e^{\theta d(i,j)}-1)^2\le A.        \tag{1}
$$
Here $\rho_{ij}$ bounds the maximal correlation between links $i,j$ in their joint conditional law given all other links, essentially uniformly in the conditioning. One may use just the quadratic estimate (4) below in place of (1).
* **Number of slow directions.** For some $\lambda>0$ the range of $Q=\mathbf1_{[0,\lambda)}(L)$ has dimension $k$ with
$$
                         \limsup_P\limsup_N k/P^4=0 .                \tag{2}
$$
Use the indicated subspace. If $J$ intertwines the physical integer translations, one may discard in counting $k$ the part supported on any $o(P^4)$ four-dimensional Fourier labels, with arbitrary multiplicities. More precisely the range may lie in the sum of those full character spaces and a space of dimension $k$ orthogonal to them.

Then the selected Wightman theory has a mass gap at least
$$
          \boxed{\quad
          \min\left\{c_B\alpha,\
                    \frac{\lambda\theta(1-\alpha/2)}{\lambda+A/2}
               \right\},\qquad 0<\alpha<1 .\quad}                   \tag{3}
$$
Here $c_B$ is a rate in (V17) with the joint level-zero record as in §3. The hypotheses may hold just on the eventual tails of the ordered limits. In (2) there is no bound on the smallest nonzero relaxation rate. In particular no rate is imposed on the vacuum sector or on the entire subspace invariant under one coordinate translation in the character version. No reflection positivity at level zero, entropy inequality or uniform mixing for pinned boundary values is used.

## 2. Weighted propagation

The maximal correlation is the norm of the cross inner product between centered functions of the two single variables, with both functions of unit conditional $L^2$ norm. It is at most one. It is at most $e^\delta-1$ if the mixed rectangular oscillation of the conditional log density is at most $\delta$. Indeed exponentiate the four-point bound, integrate in the second pair of arguments and compare with the product of the marginals. Apply Cauchy–Schwarz against that product. Finite range of the conditional interaction suffices for (1), as does a uniform exponential bound in the full four-dimensional distance.

For fixed other variables, on the space orthogonal to the constants, $P_i,P_j$ project onto the centered functions of the two variables individually. Their sum has norm at most $1+\rho_{ij}$ by squaring the addition map from the orthogonal direct sum of the two ranges. Thus $T=D_i+D_j$ has $T^2\ge (1-\rho_{ij})T$, including on the constants. Integrating the resulting inequality gives
$$
       2\Re\langle D_i h,D_j h\rangle
            \ge -\rho_{ij}\big(\|D_i h\|_2^2+\|D_j h\|_2^2\big).
$$
For weights $w_i=\exp(\theta d(i,U))$ from any nonempty set of times $U$, or from any function of Lipschitz constant one in that metric replacing $d(i,U)$, (1) gives
$$
 -\sum_{i,j}(w_i-w_j)^2\Re\langle D_i h,D_j h\rangle
                      \le A\sum_i w_i^2\|D_i h\|_2^2 .               \tag{4}
$$
Only (4) on the functions along the needed orbits is used. In fact for $h=S_s f$ and $W_f(s)=\sum_i w_i^2\|D_i h\|_2^2$ the exact differential identity is
$$
       W_f'(s)=-2\Big\|\sum_i w_i D_i h\Big\|_2^2
                     -\sum_{i,j}(w_i-w_j)^2\Re\langle D_i h,D_j h\rangle .
$$
This follows from $D_i^2=D_i$ and symmetrizing the ordered sum. The finite-volume generator is bounded. We can even keep the first term on the left of (4), with its negative sign, as a further weakening. Therefore $W_f(s)\le e^{As}\mathcal E(f)$ if $U$ contains the times of all the links read by $f$.

Use the weights from the two read sets for $f,g$ respectively. Their product at every link is at least $e^{\theta d_0}$ where $d_0$ is the separation of the two time sets. Integrating the derivative of $\langle S_{s/2}f,S_{s/2}g\rangle$ and applying weighted Cauchy–Schwarz gives
$$
    |\langle f,g\rangle-\langle f,S_t g\rangle|
      \le t e^{-\theta d_0+At/2}\sqrt{\mathcal E(f)\mathcal E(g)}.     \tag{5}
$$
There is no smallness requirement on $A$. A smaller $\theta$ may help since (1) is quadratic near zero when the row has an exponential moment.

## 3. Keeping the level-zero record

For the two fine regions of (V17) use the strengthened comparison
$$
 \left\|\mathcal L(Y,U_N|_{A_1},U_N|_{A_2})
       -\nu(dY)\,K_1(Y,dU_{A_1})K_2(Y,dU_{A_2})\right\|_{\rm TV}
        \le C_B(1+R+r)^4 e^{-c_B r} =:\epsilon.                      \tag{6}
$$
The kernels read only their own $r/4$ neighborhoods. Indeed (V14) keeps the whole next coarser record. Start the reverse simulation with the true law at level zero. Replace stages in order from the finest towards the coarsest, so the input of the stage being replaced still has the exact marginal. At that stage, given its full input, the earlier coarser history can be appended by the same conditional kernel on the two sides of (V14) by the Markov property. The already replaced stages need only the enlarged restrictions and are contractions of total variation. Thus one sums exactly the errors and halos used for (V17). In particular keeping $Y$ in (6) costs no square root. A marginal comparison of just the two fine restrictions would not by itself give this assertion.

For fine readings $F_1,F_2$ of modulus at most $M$ on these regions, write $f_i$ for their local kernel averages. Then
$$
 \|JF_i-f_i\|_{L^1(\nu)}\le 2M\epsilon,\qquad
 |\mathbb E[\overline{F_1}F_2]-\langle f_1,f_2\rangle|
                                      \le 2M^2\epsilon.              \tag{7}
$$
The first claim follows by integrating the conditional TV distance, or testing with the phase of the discrepancy. For the invariant version, one may average the $f_i$ over gauge transformations on the coarse links. The $L^1$ bounds persist by invariance. In the product term the two incident site sets are disjoint at large separations, so the simultaneous gauge average already integrates the two averages independently.

Now $S_t$ is a Markov contraction, for example by the series for the Poisson number of independent uniform link updates. Consequently (5) and (7) imply
$$
 \begin{split}
  |\mathbb E[\overline{F_1}F_2]|&\le
   6M^2\epsilon+t e^{-\theta d_0+At/2}
                       \sqrt{\mathcal E(f_1)\mathcal E(f_2)}\\
       &\quad + M^2 e^{-\lambda t}+\|QJF_1\|_2\|QJF_2\|_2 .          \tag{8}
 \end{split}
$$
It is essential here to return to the **exact** lifts inside the semigroup pairing before splitting the spectrum. Neither of the local approximations has to satisfy an estimate on its slow spectral projection.

## 4. Removing the exceptional directions

Use $F_1=\overline{\Theta BF}$ and $F_2=\tau_0^n BF$ as in the difference test, and translate both together by every $x\in(\mathbb Z/P)^4$. Take $M=2^{12}$ and a fixed $R$ allowing all differences and the reflected supports. For large $n$ and then large $P$ use $r=\lfloor\alpha n\rfloor$. We have $d_0\ge (1-\alpha/2)n-O_R(1)$ and the number of coarse links in each read set is $O((1+R+n)^4)$. The energies in (8) are bounded by those counts times $M^2$ since $D_i$ are projections.

The left side of (8) is unchanged by the common translation. By [the two projection estimates](WILSON_DIFFERENCE_FRAME.md#2-orthogonal-exceptions) and Cauchy–Schwarz in $x$, the average of the last term tends to zero for each fixed $n$ under (2). Reflection and conjugation of the first reading just reverse a difference direction and change the original bounded reading, up to sign and translation. Using
$$
                         t=\frac{\theta(1-\alpha/2)n}{\lambda+A/2}
$$
in (8) proves (4) of the difference test at the rate (3), with a polynomial prefactor. That test proves the selected gap.

For example, if (1) holds but the selected gap is zero, for **every** $\lambda>0$ the slow space must violate (2), even after the indicated exclusions when equivariance is available. This is a statement about counts or Fourier support and does not say that the bottom relaxation eigenvalue alone must distinguish a gap.

## 5. Which locality is missing

The strip estimate on $K_*$ in MH4O concerns a quadratic kernel. Equation (1) here concerns conditional laws of the nonlinear field $Y$. Also the mixed score estimate adjacent to (V16) integrates over the conditioning. Neither is a proof of (1). The slow-space bound is a separate problem even for strictly local actions. The use of actual level-zero units here avoids an identification of a perturbative stopping time with a fixed physical length.

