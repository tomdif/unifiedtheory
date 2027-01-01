# Alternating readings of the 33 spatial traces in the neutral law

27 December 2026 (New York) · Conditional proof for review · [Quarter-lag implication](WILSON_ONE_NEUTRAL_LAG.md) · [Local readings](WILSON_SPATIAL_LOOP_READINGS.md) · [Disagreement lemma](WILSON_GUARD_AGREEMENT.md)

## 1. A test that permits even high correlation

In addition to the ordinary-law criterion for four arrays there is an alternative allowing some very strongly correlated events. It uses the **neutral** law. On a periodic spatial $s^3$ box with time length $s$, sum the eight positive Wilson weights with the electric closing twists through time, then normalize once. Place each twist at the same seam. Do not normalize each law first and then mix uniformly. The resulting marginal on the quotient at each of any ordered sublist of times is precisely the ring with transfer $Q P_0$.

To verify this use a fundamental kernel with a group element in the closing boundary condition. Test only independently invariant functions of the retained cuts. Averaging over their representatives with independent uniform elements of $G=(\mathbb Z/2)^3$, and over the closing twist, averages the **relative** group elements on every arc independently. Indeed each sequence of such relative elements has the same number of preimages, with the total twist fixed by their product. This gives the neutral kernel in every arc, with the trace of its full-period power in the normalization. Gauge averaging already holds in $Q$.

Take $0<d\le1$, $u=\log(100/d^2)$ and $8\mid k$ with $2600u\le k\le s$. On the $k$ slices at ticks $\lfloor is/k\rfloor$ use only the 33 numbers per site of [the spatial trace list (1)](WILSON_SPATIAL_LOOP_READINGS.md#1-an-ordinary-lattice-test), rounded there. Suppose all pairs of events on the even and odd lists of **rounded** arrays satisfy
$$
  \boxed{\quad
     \Pr(A\triangle B)\ge\frac{60u}{k}\,m,\qquad
     m=\tfrac12[\Pr(A)+\Pr(B)]\in[e^{-u}/2,1/2] .
      \quad}                                                       \tag{1}
$$
With $b=O(\log s)$ this implies a mesh lower limit of $D^0_{s/4}$ at most $d^2$ if (1) holds on sufficiently fine meshes, or on a subsequence defining those same spectra. The argument is at fixed $P,d$ even when $k$ depends on the mesh.

Consequently, under [the stated common-coefficient and field assumptions](WILSON_QUOTIENT_GAP.md#1-statement), it suffices to prove (1) for $d=(\log P)^{-1-\delta}$, any fixed $\delta>0$, on the indicated dense tail. One can take $k=s$. In that case the forbidden relative disagreement is only $O(\log\log P/s)$, measured against the minority probability, and decisions of very small minority probability are excluded from the test. This version uses many observations but does not require a weak-correlation bound on the two interlaced records. Establishing (1) is open.

## 2. Passing the test through the randomized reconstruction

Use [the approximate quotient reconstruction (4)](WILSON_SPATIAL_LOOP_READINGS.md#3-probabilities-and-rounding) on the $k$ slices. In the neutral law the comparison holds on each twisted component as proved there. With $n=3ks^3\le3s^4$ the joint TV error $e$ is $O((1+b)^{3/2}s^{-4})$, hence $o(1/k)$ at fixed $P$. Independent random seeds are used on every slice. They need to be treated in passing a lower bound on disagreement.

Take two events on **unrounded quotient cuts** in their respective parities with mean mass $m\in[\tau,1/2]$, $\tau=e^{-u}$, and disagreement $q$. On the approximate law write the resulting mean and disagreement as $\bar m,\bar q$. Both differ from the originals by at most $e$. At fixed seeds on the two sides let $a,b'$ be the marginal event probabilities, $M=(a+b')/2$. These two probabilities are independent random variables of the seeds. Since the absolute marginal difference is at most disagreement for fixed seeds,
$$
 \mathbb E|a-b'|\le\bar q,\qquad
 \mathbb E|a-\mathbb E b'|\le\bar q,\qquad
                \mathbb E|M-m|\le\tfrac32\bar q+e .
$$
The second inequality is Jensen using independence. The third uses the corresponding bound on the other side and $|\mathbb E a-\mathbb E b'|\le\bar q$.

Put $M_*=\min(M,1-M)$. By complementing both events for each pair of fixed seeds when necessary, (1) applies to $M_*$ if it is at least $\tau/2$. Since $|M_*-m|\le|M-m|$, we have
$$
         M_*\,\mathbf1_{\{M_*\ge\tau/2\}}\ge m-2|M-m|.
$$
Writing $z=u/k$, averaging now gives
$$
         \bar q\ge60z(m-3\bar q-2e),\qquad
        q\ge \frac{60z}{1+180z}(m-2e)-e.
$$
For $z\le1/2600$, $60/(1+180z)>56$. Since $e=o(z\tau)$ at fixed $P$, the right side is at least $52zm$ eventually, uniformly in both events.

The cyclic quotient law has the exact conditional independence used in [the band proof](WILSON_GUARD_PROPAGATION.md#1-a-variance-test-with-an-absolute-allowance). Apply [the agreement-to-variance comparison](WILSON_GUARD_AGREEMENT.md#1-two-separated-readers) at threshold $\tau$ and $\phi=26u/k$. The full quarter positions are among these cuts, giving $D^0_{s/4}\le26 e^{-u}<d^2$. This proves the claim. In particular, the additional randomization used in demonstrating the quality of the observations does not have to be included as shared randomness in the disagreement hypothesis.
