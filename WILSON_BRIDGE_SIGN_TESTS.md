# Sixty-four decisions from ordinary Wilson bridges

28 December 2026 · Conditional reduction · [Persistence inequalities](WILSON_INVARIANT_PERSISTENCE.md) · [Sparse list](WILSON_SPARSE_INVARIANT_RETURN.md) · [Field conclusion and hypotheses](WILSON_INVARIANT_CLUSTER_CRITERION.md)

**Update.** The [rank-one calculation](WILSON_BRIDGE_SAMPLE_SIZE.md) reduces the sufficient list size to $\lceil10^6(1+L)e^L\rceil$ with $L=a+2Qv$. It keeps both detection thresholds below.

## 1. A finite test with no eigenfunctions supplied

At each aspect in the sparse list use $s,Q,\tau,l,v,a,m,K$ from [the persistence calculation](WILSON_INVARIANT_PERSISTENCE.md#3-physical-choices-and-a-finite-tolerance). Use $N_c=\lceil 10^6\exp(2a+4Qv)\rceil$ independent samples of one cut $Y_i$ from the ordinary time-$2v$ ring. The number is fixed before refining and can be enormous.

For each sampled $y$ let $f_y(x)$ be the **square root** of the density relative to slice Haar of the opposite cut given $y$, on that same ring. Let $g_y$ be its average over the spatial symmetries of the invariant test acting on $x$. Use the actual powers of the transfer, with any common positive scalar normalization. The positive kernel and the two equal arcs give
$$
  f_y(x)=K^l(x,y)/\sqrt{K^{2l}(y,y)},\qquad
  g_y=\Pi f_y,\qquad
  \langle g_y,g_z\rangle=
         \frac{(\Pi K^{2l})(y,z)}
                    {\sqrt{K^{2l}(y,y)K^{2l}(z,z)}}.               \tag{1}
$$
Here $\Pi$ projects to the fully invariant physical space, with gauge invariance automatic at a positive step. In particular all scalar transfer normalizations cancel. The Gram entry is also an average of affinities over a relative symmetry. These are requirements on measurable densities or kernel ratios in the test, not just on the sample points.

Form the real matrix $G_{ij}=\langle g_{Y_i},g_{Y_j}\rangle/N_c$. Take its leading two orthonormal eigenvectors $u_j$ with positive eigenvalues $\mu_j$, resolving ties by any fixed measurable rule. Set
$$
              w_j=\frac{\sum_i (u_j)_i g_{Y_i}}{\sqrt{N_c\mu_j}},
                  \qquad j=1,2 .
$$
If the second eigenvalue vanishes use score zero. Otherwise take the 64 events
$$
    A_i=\{w_1\cos(2\pi i/64)+w_2\sin(2\pi i/64)>0\},\qquad 0\le i<64.
$$
For either choice $d=b$ or $c$ of the [persistence statistic](WILSON_INVARIANT_PERSISTENCE.md#1-a-rate-without-perron-vectors-in-the-measurement), define the random score
$$
                S_d=\max_i\min(d(A_i),d(A_i^c)).
$$
Each probability for the persistence score uses a separate ordinary periodic law with the list fixed. The list and the event functions remain the same on the two periods if ratios are used.

**Sufficient input.** At every listed shape it suffices to establish, for either score,
$$
               \limsup_{\rm mesh}\Pr_{\rm list}\{S_d>0.80\}
                              \le 1/2 .                            \tag{2}
$$
This would give the invariant gaps of the [shorter criterion](WILSON_SPARSE_INVARIANT_RETURN.md#1-a-different-list-at-one-width), subject to its other hypotheses. No union bound over the tested shapes is needed. Neither (2) nor the equivalent need to rule out slow modes has been established on a physical Wilson trajectory.

## 2. Why a low invariant state is detected

On the Haar Hilbert space put
$$
 C=\mathbb E[g_Y\otimes g_Y]=\Pi K^{2l}\Pi/z_{2l},\qquad
 \widehat C=N_c^{-1}\sum_i g_{Y_i}\otimes g_{Y_i}.
$$
The cut density $K^{2l}(y,y)/z_{2l}$ cancels the denominator of (1). The $w_j$ are orthonormal eigenvectors of $\widehat C$ at $\mu_j$. Each summand has Hilbert–Schmidt norm $\|g_Y\|^2\le1$. Independence gives
$$
 \mathbb E\|\widehat C-C\|_{\rm HS}^2\le1/N_c,\qquad
 \Pr\{\|\widehat C-C\|_{\rm op}>d_*/100\}\le1/100,\qquad
                  d_*=\exp(-a-2Qv).                               \tag{3}
$$
Suppose the first invariant excitation has scaled energy at most $Q$. Then $\lambda_2(C)\ge e^{-2Qv}/z_{2l}\ge d_*$ because $z_{2l}\le z_l\le e^a$. On the good event in (3), $\mu_2\ge0.99\,\lambda_2(C)$ by the min-max principle. No gap between the second and third eigenvalue is assumed.

Let $F$ be the orthogonal projection onto energies above $9Q/8$ inside $\mathcal I$, including the nullspace of $K$. Then $\|FC\|\le e^{-Qv/4}\lambda_2(C)<0.02\lambda_2(C)$ since $Qv\ge16$. For every unit $w$ in the sampled two-plane write $w=\widehat C u$ with $\|u\|\le1/\mu_2$. Hence
$$
 \|Fw\|\le(0.02+0.01)/0.99,\qquad
 \langle w,(1-K)w\rangle\le 9Q\tau/8+(3/99)^2<0.075.                \tag{4}
$$
It is the entire plane which obeys (4). The eigenvectors themselves may be unstable under sampling.

Along its unit circle there exists a real $w$ with equal squared norms of the two nodal parts, since their difference is continuous and changes sign at the antipode. A listed direction has distance at most $\pi/64<0.05$ from that vector. Both nodal parts of this listed direction have norm at least $1/\sqrt2-0.05$, with square $>0.43$. The sum of their two forms for $1-K$ is at most the form of their difference by kernel positivity. Thus the two normalized Rayleigh quotients of $K$ are each at least
$$
                  1-0.075/0.43>0.825 .
$$
Their supports lie on the two sides of the listed event. Both compression norms exceed $0.825$. By [the per-event lower bounds](WILSON_INVARIANT_PERSISTENCE.md#2-compression-to-a-set), both $b$ and $c$ on each side exceed $0.80$. For instance $0.825^{256/255} e^{-1/255}>0.80$. Thus if the invariant gap is $\le Q$ at a fine mesh, the chance of detection is at least $0.99$. A liminf strictly below $Q$ contradicts (2). In the other direction an actual invariant gap $\ge16Q$ at a mesh gives score below $0.72$ for **every** list by the persistence bound.

## 3. An alternative with just a matrix and a small threshold

With the same sample size, one may instead ask for
$$
       \limsup_{\rm mesh}\Pr_{\rm list}
              \{\mu_2/\mu_1>\tfrac12 e^{-2Qv}\}\le1/2.             \tag{5}
$$
Indeed under the small-gap hypothesis on the good event of (3), $\mu_1\le1.01/z_{2l}$ and $\mu_2\ge0.99e^{-2Qv}/z_{2l}$. If the true invariant gap is at least $2Q$, then $\mu_2\le (e^{-4Qv}+0.01e^{-2Qv})/z_{2l}$ and $\mu_1\ge0.99/z_{2l}$ there. Thus (5) has a different separation factor, and the allowed numerical error may be very small. It avoids estimating any constrained probabilities. The matrix requires knowledge of (1), including the group averages, at the sampled inputs.

These are finite-dimensional tests at fixed physical parameters in the sense of the size of the sample matrix. The Wilson integration and the bound on the probability as the regulator is removed are still necessary. A finite numerical run with a truncated transfer cannot certify the required limsup.

## 4. Replays and limitations

The [model script](scripts/wilson_bridge_sign_tests.py) and [record](data/wilson_bridge_sign_tests.json) test 112 positive symmetric transfers with an extra binary symmetry. The extra bit has one-step correlation $0.9999999$ and is removed by the projection. These finite examples include 2,408 complementary pairs of events, 560 empirical Gram matrices and 240 slow cases, including 60 with stationary mass $10^{-12}$ on one block. The finite sample experiment uses 512 draws and $l=16$, **different** from the sufficient analytic sizes, and skips numerical second eigenvalues below $10^{-11}$. All designated slow cases passed the detection threshold in this experiment. This is a check of the mechanism on model matrices, not evidence for the uniform Wilson estimate.

The [Lean file](UnifiedTheory/Audit/WilsonInvariantPersistence.lean) and [axiom list](scripts/CheckWilsonInvariantPersistence.lean) cover twelve individual deductions, including the opposite-side bound, ratio comparison, plane estimate and sign margins. They do not formalize the operator sampling argument or any mass gap.

