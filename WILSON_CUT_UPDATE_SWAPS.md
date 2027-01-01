# Reordering conditional updates of four cuts

28 December 2026 · Probability lemma · [Small mixed informations](WILSON_SMALL_ARC_INFORMATION.md) · [Information loss under updates](WILSON_INFORMATION_BY_VARIANCE.md)

## 1. A swap estimate in the stationary law

Let $W=(A,B,C,D)$ have a probability law $\mu$ on a product of standard Borel spaces. Use the kernel $P_i$ redrawing coordinate $i$ from its true law given the other three. Write products of kernels in time order. Each $P_i$ preserves $\mu$ and as an operator is an orthogonal projection. For $i\ne j$ let $I_{ij}$ be their conditional mutual information given the remaining two coordinates. With TV the supremum over events,
$$
   \int \|P_iP_j(w,\cdot)-P_jP_i(w,\cdot)\|_{\rm TV}\,d\mu(w)
                       \le \sqrt{2 I_{ij}}.                        \tag{1}
$$
For the proof fix the other two coordinates and use the conditional law $p(dx,dy)$ of $i,j$. With initial $y$ fixed, the law after $P_iP_j$ is $p(dx'\mid y)p(dy'\mid x')$. Compare directly to $p(dx')p(dy'\mid x')$. Its TV error, averaged over $y$, equals the TV of $p$ from its product of marginals. The same bound holds for the reverse order. The triangle inequality and Pinsker's inequality, followed by averaging, give (1).

The bound also applies to a joint law retaining an arbitrary earlier variable $Z$ when the pre-swap state is marginally stationary and the updates use fresh randomness. Average over the actual $(Z,w)$ and contract by all common subsequent kernels. No uniform conditional estimate given $Z$ is used.

## 2. Initial and final observations

Call $A,B$ the left coordinates and $C,D$ the right. Start at stationarity with $Z=C_{\rm initial}$. Take one prescribed first update $P_C$, then $T$ independent uniformly chosen updates, so the operator after the first update is
$$
                    S^T,\qquad S=(P_A+P_B+P_C+P_D)/4.
$$
Assume each of the four cross informations between left and right is at most $\eta$. Let $W_{\rm end}$ denote the final state. Then
$$
 \boxed{\displaystyle
  \|\mathcal L(C,A)-\mathcal L(C)\otimes\mathcal L(A)\|_{\rm TV}
    \le
       \|\mathcal L(Z,W_{\rm end})-\mathcal L(Z)\otimes\mu\|_{\rm TV}
                                      + 3(T+1)^2\sqrt\eta.}          \tag{2}
$$
The left-hand pair is simultaneous in the original law, with its original marginals.

Condition on the entire update word, including the first step. Move every right update after all left updates by adjacent interchanges across the partition. All intermediate words consist of the same measure-preserving kernels, so (1) applies at every interchange, including interchanges involving the prescribed first step. The total TV cost for the retained initial coordinate and the final state is at most $3(T+1)^2\sqrt\eta$. Average over the words. In the reordered process the initial $C$ has not changed by the end of the left updates, and the state at that point has law $\mu$. The final $A$ will no longer change. Consequently the reordered law of $(Z,A_{\rm end})$ is precisely the simultaneous law of $(C,A)$. Projecting the original law and using the triangle inequality proves (2).

This argument is also valid with any deterministic ordering or random distribution over words independent of the initial state and the update draws, using the corresponding mixing bound on the right. Here the first update removes the need to start an information estimate with the sometimes infinite information that an exact continuous cut has about itself.
