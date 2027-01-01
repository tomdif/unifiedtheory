# Low-energy concentration and a finite matrix for the spectrum

24 December 2026 AST · Conditional proof for review · [Ring comparison](WILSON_SYM27_RING_JOIN.md) · [Qualitative visibility and purity](WILSON_SYM27_FINITE_TEST.md)

## 1. Two bounds with no dependence on the number of refinements

Use the hypotheses of the [ring comparison](WILSON_SYM27_RING_JOIN.md#1-a-one-sided-comparison-on-the-original-fine-cut), including the analytic assumptions of the marked construction. Use $D=2^k$, spatial side $D m$, $V=m^3$ and the stationary spatial cut law $\pi$. The original positive transfer divided by its top eigenvalue, conjugated by its Perron function to act on $L^2(\pi)$, is $Q$. We use all positive eigenvalues with multiplicities. Write $Q\phi_j=e^{-E_j/D}\phi_j$ in an orthonormal real eigenbasis, with $E_0=0$, $\phi_0=1$, and $E_1=D\gamma_B(Dm)$. Write $H$ for the energy operator on the positive spectral subspace. The zero eigenspace of $Q$ is omitted. Put
$$
       W_E=\sum_{E_j\le E}|\phi_j|^2,\qquad
       R(y)=(1+y)^3\log^2(2+y).
$$

**Concentration.** For all $E\ge0$ and $1\le q<\infty$,
$$
                 \boxed{\ \|W_E\|_{L^q(\pi)}
                                \le \exp[C V R(qE)]\ }.              \tag{1}
$$
The constant is independent of $q,E,k,m$. This bounds both the number of levels and how strongly they can concentrate on rare vacuum configurations.

**Spectral readings.** Fix $h$ sufficiently large, $k\ge h$ and use the finite polynomial channel of [the observation test](WILSON_SYM27_FINITE_TEST.md#5-visibility-of-the-low-spectrum) at level $i=k-h$. Time at this level uses $d=2^i$ ticks, so $e_j=E_j/2^h$ is the energy per observed step. On the stationary cylinder let $O$ be the entire observed band of radius $2r$ about zero. Let $O'$ be the corresponding band centered at $s$. For each nonzero-probability record let $p_u=\Pr(O=u)$ and define the ordinary finite matrix
$$
            C_r(s)_{uv}
               =\frac{\Pr\{O=u,O'=v\}}{\sqrt{p_u p_v}}.
$$
Denote its singular values in decreasing order by $\sigma_0,\sigma_1,\ldots$, padding by zeros. Then $\sigma_0=1$. There exist $c,C,\omega>0$ independent of $k,m$ for the fixed $h$ such that if $r\ge C V$ and $s\ge12r$ are integers, then
$$
   \boxed{\displaystyle
       (1-e^{-cr})\,e^{-s e_j}\le\sigma_j(C_r(s))
                       \le e^{-(s-2a_r)e_j}\qquad(e_j\le\omega),}      \tag{2}
$$
where $a_r\le 2r+C_h$ is a deterministic radius for the fine dependency of the band. The upper bound applies to every $j$. In particular with this *one fixed width per spatial size*, taking $s$ large recovers every energy up to $\omega$ per observed step including multiplicities, by $-s^{-1}\log\sigma_j$. This improves the lattice-dependent width in the qualitative statement. The matrix on the left uses no auxiliary record other than the link outcomes.

Neither bound asserts a positive lower bound on $E_1$ independent of $m$. The last section gives the estimate still required.

## 2. Spectral weight of a rare event

First,
$$
                  1\le z(T)=\sum_j e^{-TE_j}\le e^{C V}
                              \qquad(T\ge T_0).                      \tag{3}
$$
Here $T_0$ is a sufficiently large fixed integer. At $T_0$ use $z(T_0)\le z(T_0)^2/z(2T_0)$ by monotonicity. The ratio equals the corresponding raw partition ratio. In the extended representation at $k$ the volume scalar cancels. On each of the two terminal boxes the remaining log integral is bounded in absolute value by $C V T_0$. For the upper bound sum the [activity envelopes (5)](WILSON_SYM27_MARKED_FLOW.md#2-inductive-data) without exclusions, bound optional and error log sums by their volume estimates and use the bounded terminal action per site. The lower bound uses the empty family and fixed identity caps with all local tests passing. The terminal parameter stays in the fixed interval. This proves (3) also for real $T\ge T_0$ by monotonicity.

The ordinary fine cut on a time circle of length $D T$ has density $\sum_j e^{-TE_j}|\phi_j|^2/z(T)$ relative to $\pi$. This follows either from the continuous kernel expansion or by integrating the diagonal against a bounded test using the trace formula. Therefore for any event $A$, $p=\pi(A)$,
$$
          \int_A W_E\,d\pi\le e^{ET}z(T)\mu_T(A).                    \tag{4}
$$
Write $c_0$ for a rate in [the ring comparison (1)](WILSON_SYM27_RING_JOIN.md#1-a-one-sided-comparison-on-the-original-fine-cut). Choose $h$ the least integer above its minimum with $c_0 2^h\ge4qE$. Thus $2^h\le C(1+qE)$ and $b_{k-h}\le C\log(2+qE)$ when $k\ge h$. For such $k$, (3), (4) and that comparison give
$$
           \int_A W_E\,d\pi
               \le \exp[C V R(qE)+ET]
                        \big(p+\exp[-c_0 2^h T]\big).                 \tag{5}
$$
Choose $T=T_0+\lceil(c_0 2^h)^{-1}\log(1/p)\rceil$ for $p>0$. The factors $2$ and $\exp((T_0+1) E)$ fit in the first exponential after increasing $C$. It follows that
$$
           \int_A W_E\,d\pi\le \exp[C V R(qE)] p^{1-1/(4q)}.          \tag{6}
$$
The case $p=0$ is immediate.

For $k<h$ use the original one-tick kernel. Relative to product probability Haar it is between $e^{-C B(Dm)^3}$ and one, by the positive plaquette weights with half static factors at the ends and the normalized gauge integral. The Perron value lies in this same interval and the maximum-to-minimum ratio of its positive unit eigenfunction is $\le e^{C B(Dm)^3}$ by the eigenfunction equation. Hence the one-tick density $Q(x,y)$ relative to $\pi$ is bounded by $e^{C' B(Dm)^3}$. Using the two-tick diagonal (or integrating the squared one-tick kernel) gives $W_E(x)\le e^{2E/D+C''B(Dm)^3}$ almost everywhere. Since $D<2^h$ and $B\le C(1+k)$ by the running parameter bounds, this implies (6) with the same form of constant.

Set $K_E=\exp[C V R(qE)]$ as in (6). Applying (6) to $\{W_E>y\}$ gives
$$
          \pi(W_E>y)\le\min\big(1,(K_E/y)^{4q}\big).
$$
Layer integration gives $\int W_E^q\le(4/3)K_E^q$, proving (1). For every unit $f$ in the span $\mathcal H_E$ of these eigenvectors one has $|f|^2\le W_E$ by Cauchy–Schwarz. In particular for each fixed $E_*$ we have $\|f\|_4\le e^{C_{E_*}V}$ for the entire unit sphere of $\mathcal H_{E_*}$.

### A consequence for rare supports

If $\log(1/\pi(A))\ge C_1 V R(E)$, with $C_1$ sufficiently large, (6) at $q=1$ gives $\int_A W_E\le1/2$. Every unit vector supported in $A$ has projection onto $\mathcal H_E$ of squared norm at most $1/2$, by applying Cauchy–Schwarz to its individual coefficients. Thus its stationary autocorrelation at duration $D$ ticks is at most $(1+e^{-E})/2$. A sequence of unit vectors with arbitrarily small transfer energy cannot be confined to sets whose log reciprocal probabilities are arbitrarily large multiples of $V$. This leaves room for probabilities of order $e^{-C V}$.

## 3. A uniform lower bound for both overlap maps

Let the end spatial cuts of the full fine dependency slab be $X_-,X_+$ at times $\pm a_r$ in observed units. All variables inside the observation are generated by fine data and independent seeds in this slab, with a spare tick at both ends. One may take $a_r=2r+C_h$ for a fixed integer $C_h$ by summing the radii of the forward stencils. For functions on a cut put
$$
     J f={\bf E}[f(X_0)\mid O],\qquad
     B_\pm f={\bf E}[f(X_\pm)\mid O].
$$
These contractions take values in $L^2(p)$, including the independent observation noise. Write $P=Q^d$, thus $P\phi_j=e^{-e_j}\phi_j$.

There is a small fixed $\beta>0$ with, for $f$ supported spectrally on $e_j\le\beta$ and $r\ge C V$,
$$
                 \|B_\pm f\|_2\ge(1-e^{-c r})\|P^{a_r} f\|_2 .       \tag{7}
$$
To prove this, start with the two fine cuts at $0,10r$ or $0,-10r$. The [joint approximation (2)](WILSON_SYM27_FINITE_TEST.md#2-obtaining-the-two-channels) is valid also in the infinite-time stationary law by the limiting argument in §5 there. It has error at most $\eta=C V e^{-c_1 r}$, including the records. Use the version keeping the actual separate conditional kernels. Under this approximation the expectation of $F(X_0)G(X_{\pm10r})$ is the expectation of $(JF)(O)G(X_{\pm10r})$ with the joint of $O,X_{\pm10r}$ from the approximation. The latter joint may be replaced by the true one, at the same total variation cost. In either comparison both single-cut marginals, or the record and far-cut marginals, are exact.

For two laws of total variation distance $\le\eta$ and the same marginals, the difference of expectations of a product $F G$ is at most $2\sqrt\eta\,\|F\|_4\|G\|_4$. Indeed apply Cauchy–Schwarz against the absolute measure difference of mass $\le 2\eta$, then bound the integral of $|FG|^2$ under each law by the product of fourth norms squared. Jensen gives $\|JF\|_4\le\|F\|_4$. Consequently
$$
 \left|\langle F,P^{10r} G\rangle-
      \langle JF,B_\pm P^{10r-a_r}G\rangle\right|
                     \le 4\sqrt\eta\,\|F\|_4\|G\|_4 .                \tag{8}
$$
Here the Markov property at the slab end, and reversibility of the fine chain for the negative time, have been used. There is no reversibility premise for the emitted process.

On the indicated subspace take $G=P^{-(10r-a_r)} f$, $F=P^{a_r} f/\|P^{a_r} f\|_2$ for $f\ne0$. The first term on the left equals $\|P^{a_r} f\|_2$. The absolute value of the second is at most $\|B_\pm f\|_2$. By the fourth-norm result of §2 for $E_*=2^h\beta$, the error relative to the first term is bounded by
$$
                  C\sqrt V \exp[C_h' V-c_1 r/2+10\beta r].
$$
Take $\beta<c_1/40$ and $r\ge C V$ for sufficiently large $C$. This proves (7), simultaneously in all directions of the subspace. In particular $B_\pm$ are injective there with this refinement-independent width.


## 4. Singular values of the actual observation

In the orthonormal record basis $\mathbf1_{\{u\}}/\sqrt{p_u}$, disjoint seeds and the Markov property give
$$
                         C_r(s)=B_+ P^{s-2a_r} B_-^*                 \tag{9}
$$
for $s>2a_r$, with the first record indexing rows. Both sides are contractions taking constants to constants with the same property for their adjoints. This proves $\sigma_0=1$. The upper singular bound of (2) follows by approximating the middle operator by its first $j$ modes and using the operator norm on the complement.

Restrict first to the subspace $\mathcal L$ of $e_j\le\beta$. The contribution from its orthogonal complement in (9) has operator norm $\le e^{-\beta(s-2a_r)}$. On $\mathcal L$ set $A_\pm=B_\pm P^{-a_r}|_{\mathcal L}$. Their least singular values are at least $1-e^{-c r}$ by (7). Thus
$$
          \sigma_j(A_+ P^s|_{\mathcal L} A_-^*)
                    \ge (1-e^{-c r})^2 e^{-s e_j}
                            \qquad(j<\dim\mathcal L).
$$
For example apply the upper singular inequality to the product with the two one-sided inverses, each of norm at most $(1-e^{-cr})^{-1}$. Perturbation by the complement costs its operator norm in each singular value. For $a_r\le 5r/2$, $s\ge12r$ and $e_j\le\omega=\beta/4$ the relative cost is at most
$$
                   \exp[-\beta(3s/4-5r)]\le e^{-4\beta r}.
$$
Reducing the exponent and enlarging the lower cutoff of $r$ gives the first inequality of (2). In particular the upper and lower bounds apply to the same ordered levels, with no hypothesis on spacings between successive eigenvalues and no factor from the number of excited states.

## 5. A second finite criterion

For $r=\lceil C m^3\rceil$ as above, take $s=12r$. Then for every tested spatial size
$$
 \min\!\left(\omega,\frac1s\log\frac{1-e^{-cr}}{\sigma_1(C_r(s))}\right)
             \le \frac{D\gamma_B(Dm)}{2^h}
             \le \frac1{s-2a_r}\log\frac1{\sigma_1(C_r(s))}.         \tag{10}
$$
Use the value $+\infty$ for a logarithm at zero singular value. The first nonconstant singular value is exactly the maximal correlation of the two finite records. The lower bound follows from (2) when the energy is below the threshold and is immediate otherwise.

Thus, in the refining regime on these spatial cubes, a strictly positive uniform lower bound on $D\gamma_B(Dm)$ as $m\to\infty$ is equivalent to a bound $\sigma_1(C_r(12r))\le e^{-\epsilon r}$ for all sufficiently large $m$ and some fixed $\epsilon>0$ uniform in the refinement. Each band uses $O(m^6)$ bits independent of $k$. This is a stationary law with unbounded exterior time. The [shorter purity test](WILSON_SYM27_FINITE_TEST.md) works on a periodic ring and uses fewer bits at a single physical size, with a separate spatial propagation theorem. Neither test has been shown to pass in the required regime. The analytic inputs for the reduction itself also remain subject to proof review.

