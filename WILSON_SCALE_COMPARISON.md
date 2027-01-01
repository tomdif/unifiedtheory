# How accurately an ordinary Wilson trace fixes the running length

26 December 2026 · Proof for review with ultraviolet hypotheses · [Dyadic parameter](WILSON_DYADIC_SCALE.md) · [Finite trace limit](WILSON_PERIODIC_TRACE_LIMIT.md) · [Short-period calculation](WILSON_RADIAL_SHORT_BOXES.md)

## 1. An intrinsic scale to within a bounded factor

Keep the **same** bare $SU(2)$ Wilson action $B\sum_p(1-\operatorname{Re}U_p)$ and all sectors. For even $N$ define
$$
    D_B(N)=2\log Z_B(N/2,N,N,N)-\log Z_B(N,N,N,N),\qquad
    Q(B)=q(B+h_0),\quad q(x)=x/\kappa+(\alpha/\kappa^2)\log x .
$$
The data in $D_B$ need no normalization by the infinite-volume pressure or by a Perron eigenvalue. Here $\kappa=11\log2/(3\pi^2)$ and $\alpha$ is [the unevaluated second coefficient (9)](WILSON_ISOTROPIC_COEFFICIENTS.md#4-a-two-loop-quantity-and-a-normalization-check). We prove the following on the estimates in the links.

For a sufficiently large **fixed** $C$ and any fixed $0<\nu<1$, define the integer
$$
       j_C(B)=\min\{j\ge1: 2^j\ge B^\nu,\ D_B(2^j)\le C\}.
$$
Then for all sufficiently large $B$ this exists and
$$
                   \boxed{\displaystyle j_C(B)=Q(B)+O(1).}          \tag{1}
$$
The lower cutoff merely avoids any need for a fixed-lattice stationary phase assertion. One can take $\nu=1/2$. The choices of $\nu$ give the same first crossing eventually for a common $C$. The statement is unchanged, with bounded additive error, if we take the logarithm to base two of the first **even** length above the same lower cutoff at which the inequality holds. Neither monotonicity of $D_B$ in $N$ nor monotonicity in $B$ is used.

In particular the log power is forced by the bare traces. With natural logs except where indicated,
$$
 \alpha=\kappa^2\lim_{B\to\infty}
                \frac{j_C(B)-B/\kappa}{\log B},\qquad
 2^{-j_C(B)}\asymp
             e^{-(3\pi^2/11)B}\,B^{-\alpha\log2/\kappa^2}.          \tag{2}
$$
These are identities with the unknown coefficient. The value of $C$ here can be very large. A crossing at this $C$ does **not** give the much smaller [gap test](WILSON_PERIODIC_TRACE_LIMIT.md#5-a-sharp-alternative-for-one-observable).

## 2. A moving ultraviolet length in the original integral

The needed two bounds are
$$
 \begin{array}{ll}
 D_B(N)=O_A(1), &|\log_2 N-Q(B)|\le A,\\[2pt]
 D_B(N)=\tfrac32\log(\kappa H)+\log\log(\kappa H)
             +2\log A_0(1/2)-\log A_0(1)+O(1/\log H),
       &H=Q(B)-\log_2 N\to+\infty,\quad N\ge B^\nu .
 \end{array}                                                        \tag{3}
$$
In the second line $A_0$ is the product denoted $A$ in [the short-period argument (1)](WILSON_RADIAL_SHORT_BOXES.md#1-conclusions-in-units-of-2n-ticks). The first bound follows at once by using index $n=\lfloor Q(B)\rfloor$ and compact sets of periods and parameters in the rectangular theorem. This argument needs only boundedness on these sets.

For the second bound work **on the lattice**, since a fixed-shape limiting formula would not alone cover $N/2^n\to0$. Let $0<\omega<\nu$ be small enough for the first range in [the short-period argument §3](WILSON_RADIAL_SHORT_BOXES.md#3-from-the-terminal-integral-to-the-two-temperature-ranges). Stop at
$$
         j=\lfloor\log_2 N-\omega\log_2(\kappa H)\rfloor .
$$
This is nonnegative eventually since $H\le C' B$ and $N\ge B^\nu$. The remaining depth $k=\lfloor Q(B)\rfloor-j$ satisfies $k=H+O(1+\log H)$. We have
$$
               b_j=\kappa H+O(1+\log H),\qquad
                           N/2^j\asymp b_j^\omega .                 \tag{4}
$$
Indeed fix any sequence and pass if necessary to a subsequence with convergent fractional part of $Q(B)$ in $[0,1]$. The uniform-in-index scale comparison [in (9)](WILSON_DYADIC_SCALE.md#4-forward-sequences-and-a-reduction-to-fixed-tori) applies to every earlier stop on this sequence, and $t_k=\kappa k+O(1+\log k)$ uniformly on that compact parameter set. Equivalently, for the weaker accuracy in (4) sum the compensated decrements $\kappa+O(1/b_i)$ from a fixed large remaining depth backwards over $k$ steps. The lower bound on each compensated decrement makes the reciprocal sum logarithmic. Bounds can be taken uniform by these same estimates or a compact subsequence contradiction.

Use the two normalized traces at the **same** spatial $N$, clocks $N/2,N$. The result of the chart argument holds uniformly for the original integer lengths with no requirement that they be divisible by $2^j$. The Perron terms cancel. Taking logs and substituting (4) gives the second line of (3). In particular it tends to positive infinity on every such sequence, even if $H$ diverges arbitrarily slowly.

Choose $C$ above the first bound at $A=1$. Then $2^{\lfloor Q(B)\rfloor}$ gives an admissible crossing. If the first crossing were earlier by an unbounded number of logarithmic units, the second line of (3) would contradict that crossing on a subsequence. This proves (1), for either choice of the length grid. It also proves eventual independence from the specified lower cutoff, by applying the argument to the smaller of two fixed exponents. Expanding $q(B+h_0)$ now gives (2).

## 3. Comparison without calculating the graphs again

Consider any other prescription predicting a real depth $Q'(B)$ for the **same bare integral**. Suppose $Q'(B)\gg\log B$ in the sense $Q'(B)/\log B\to\infty$ and suppose it proves these two properties:
 
1. $D_B(2^{\lfloor Q'(B)\rfloor})$ stays bounded.
2. If $j\ge\nu\log_2 B$ and $Q'(B)-j\to+\infty$, then $D_B(2^j)\to\infty$.

Then necessarily
$$
                             Q'(B)-Q(B)=O(1).                         \tag{5}
$$
Indeed take a common $C$ exceeding both bounds and use the same first crossing. One can use the two properties separately: the first rules out $Q-Q'\to+\infty$ on any subsequence on which the bound holds, and the second rules out the opposite divergence. These statements also work on restricted bare sequences. Thus any two such prescriptions of the form $a B+b\log B+O(1)$ have the same $a$ and $b$. Different order-one transients are permitted. This conclusion does not assume that a change of pin law or local gauge produces the same anchored interactions.

For example matching a length formula $2^{-Q'}\asymp B^{51/121}\exp[-3\pi^2 B/11]$ by this argument would force
$$
                      \alpha=-\frac{17\log 2}{3\pi^4}.
$$
This last step is a conditional substitution only. A statement just about the leading slope of $Q'$ does not verify the two properties for that formula. A trajectory establishing the two properties with the displayed log power, or a direct evaluation of the absolutely convergent graph expression, is still needed to obtain that value in this argument.

## 4. Comparison of phases and the aspect criterion

If $Q'(B)=Q(B)+v+o(1)$, both choices use the same dyadic length $2^n$ at phases $u$ and $u+v$ respectively. Any rectangular or shifted limits at these phases therefore agree in $2^n$ units by using identical bare sequences. This does not imply independence of the fractional part of $Q(B)$ when lengths are measured in $2^{Q(B)}$ units. In particular (5) alone is not a proof of continuous changes of regulator.

Write $D_u(m)$ for the limiting ratio in [the rectangular result](WILSON_PERIODIC_TRACE_LIMIT.md). For a compact period of phases $0\le u\le1$ define
$$
        A(R)=\max_{0\le u\le1}\ \min_{2^{-R}\le m\le 2^R}D_u(m).
$$
Then $A(R)$ decreases, and $A(R)<c_*$ for some finite $R$ if and only if every phase has a successful test at some positive $m$. For the forward statement just use the definition. Conversely each strictly successful choice works on an open neighborhood by continuity. Take a finite subcover and enlarge $R$ to contain all its lengths. Continuity on the compact product makes the maximum strictly less than $c_*$. The same holds with a sufficiently dense finite grid of $m$ values, by uniform continuity. The first bound in (3) and existence of (1) say nothing about this strict inequality.

If it holds, [the aspect comparison](WILSON_ASPECT_SEED.md) and a compact subsequence argument give $2^{Q(B)}\gamma_B\ge c>0$ on every spatial triple with sides at least $C_1 2^{Q(B)}$ for all sufficiently large $B$, with the same constants. Indeed use $n=\lfloor Q(B)\rfloor$, choose even lengths tending to one of the finitely many successful $m$ in units $2^n$ on every putative failing sequence with converging phase, and apply the comparison. By (1) this is also a bound in the length convention defined by the large-$C$ trace crossing. It is the **small** crossing that remains to be proved.

