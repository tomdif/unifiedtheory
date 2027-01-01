# An additive test on a single Wilson box with four observed arms

25 December 2026 AST · Proof for review · [Conditional propagation](WILSON_PIN_EXTERIOR.md) · [Earlier information chain rule, D100](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/band.md) · [Finite entropy](WILSON_FINITE_ENTROPY.md) · [Marked analogue](WILSON_SYM27_FINITE_TEST.md)

## 1. One box, any depth of local observation

Use the ordinary isotropic periodic four-dimensional $SU(2)$ Wilson law at any coefficient $B>0$, time $n$ even, spatial sides $2n$. Observe the full spatial cuts $X,Y$ at $0,n/2$. Around each center cut take a band of half-width $r$ ticks, $1\le r<n/4$, with its two outer spatial cuts called $Z_X$ or $Z_Y$ as a pair. Generate records $A,B'$ using only the links within the respective closed bands and separate randomness. They can be multiscale observations at arbitrary fixed depth if their whole dependency regions fit. Define
$$
 \begin{split}
  I_* &= I(A;B')+I(X;Z_X\mid A)+I(Y;Z_Y\mid B'),\\
  T_* &= T(A;B')+T(X;Z_X\mid A)+T(Y;Z_Y\mid B'),
 \end{split}                                                        \tag{1}
$$
where $I$ is information in nats and $T$ the total variation between the joint and the product of the marginals. For both, condition first, use the two **conditional** marginals, and average over the conditioning variable. If $n\ge3500$, either of the following two conditions suffices:
$$
                   I_*\le0.0309\qquad\text{or}\qquad T_*\le0.0153.   \tag{2}
$$
The conclusion for the original Wilson transfer is
$$
   \boxed{\displaystyle
         \gamma_B(L)\ge0.0375/n,\qquad
         z_{B,L}(t)-1\le e^{-0.0375\,t/n}
             \quad(L\ge2n,\ t\ge L/2) .}                           \tag{3}
$$
Here $L$ is an integer spatial side, $t$ an integer time and $z$ the trace in Perron units, with all sectors. The same observation need not be defined on any of the other boxes. In particular a common proof of (2) for one such $n$ per coefficient with $n\le C D$ would give a uniform lower bound $0.0375/C$ in units of $D$ ticks on those boxes. This criterion has no marked integration hypothesis. No proof of the input in that regime is assumed.

## 2. Additive bounds

The ordinary cut separation of the Wilson law implies
$$
 \begin{split}
 I(X;Y)&\le I(X,A;Y,B')\\
   &=I(A;B')+I(X;Y,B'\mid A)+I(A;Y\mid B')
    \le I_* .                                                       \tag{4}
 \end{split}
$$
Indeed the exterior of a band and its internal links and randomness are conditionally independent given its two outer cuts. Including the interior observation in the conditioning preserves that separation. Conditional data processing therefore applies to the last two terms separately. No monotonicity under adding a new conditioning variable is used.

For variation, replace $X$ in the joint law with a separate draw from its true conditional given $A$. This changes the law of $X,A,Y,B'$ by at most $T(X;Z_X\mid A)$, using the same cut separation. Next replace $Y$ from its true conditional given $B'$. This costs at most $T(Y;Z_Y\mid B')$, since after the first replacement the law of $A,Y,B'$ is unchanged and the extra $X$ is just a separate channel. Finally replace the joint of $A,B'$ by the product, leaving the two channels alone. The total cost proves $T(X;Y)\le T_*$. All three terms are measured in the original joint law.

The positive symmetric Wilson transfer gives
$$
  \mathcal P_n=
      \frac{Z(2n,2n,2n,2n)}{Z(n,2n,2n,2n)^2}
      =\|M_{XY}\|_4^4
      \ \ge\ \max\{ e^{-2I_*},(1-\min(T_*,1))^4\}.                   \tag{5}
$$
Here $M$ is the pointwise square root kernel of the joint density and the norm is the Schatten norm. Indeed the two arcs between the cuts contribute identical kernels. Testing on the square roots of the marginal densities bounds the operator norm below by the affinity to the product. Jensen and the overlap of two densities give the two separate lower bounds on this affinity as in [the opposite cut proof](WILSON_AVERAGE_CUT.md#1-what-to-measure). At either threshold (2) the right side of (5) exceeds $0.94$. Use [the finite-size theorem](WILSON_FINITE_ENTROPY.md#1-statement) to obtain (3). The same rule with any verified purity row is valid.

## 3. Four pinned arms

Here is a sufficient estimate of the two conditional costs in (1). Split each band at its center. Require the observations on its two arms to be generated separately from the links within the arm, allowing the center links to be used by both. This can be ensured by dropping observations too close to the cuts. Denote the fixed-record Wilson kernels from the center to the two outer cuts by $K_-,K_+$, including the likelihood of the record, with usual half spatial weights. For example each can be the product of many smaller positive kernels in the [conditional propagation proof](WILSON_PIN_EXTERIOR.md). The estimate here requires ordinary cut kernels or an exactly equivalent integration, with all shared variables at the center specified. One may use a single joint kernel for the whole band instead if the two arms have shared randomness.

For a band record $A$ let $U_A=\Delta(K_-)+\Delta(K_+)$, using the log cross ratio (3) of that proof. Then
$$
 \begin{split}
   T(X;Z_X\mid A)&\le\mathbb E\tanh(U_A/4),\\
   I(X;Z_X\mid A)&\le\tfrac12\mathbb E[U_A\tanh(U_A/4)] .
 \end{split}                                                        \tag{6}
$$
The same formulas apply at $Y$. In particular the two variation bounds together cost at most the sum of the four mean $\theta$ values. They can be integrated separately over **one arm at a time**. Arbitrarily bad records count in this variation budget by at most their probability.

Indeed at fixed $A$ the conditional law of $(x,z_-,z_+)$ has density proportional to
$$
                 K_-(x,z_-)\,K_+(x,z_+)\,H(z_-,z_+)
$$
where $H$ integrates the complementary arc, including its full Wilson weight. Its log cross ratio between $x$ and the pair $z$ is at most $U_A$, regardless of $H$. For a joint band kernel with both endpoints and center simply take its cross ratio between $x$ and $z$. Any two conditional laws $P_x,P_{x'}$ of $z$ have variation at most $\tanh(U_A/4)$ by the row proof in [§3](WILSON_PIN_EXTERIOR.md#3-proof-of-the-contraction). Averaging one of them over $x'$ proves the first bound. For the second, convexity of divergence in its second argument bounds the information by the mean divergence between two such rows sampled with independent $x,x'$. Symmetrize, using
$$
   D(P_x\Vert P_{x'})+D(P_{x'}\Vert P_x)
        =\int\log(dP_x/dP_{x'})\,d(P_x-P_{x'})
        \le U_A\,\|P_x-P_{x'}\|_{\rm TV}.
$$
This proves (6). Multiplication of kernels permits the additional bound $\theta(K_1\cdots K_m)\le\prod_i\theta(K_i)$. Product expectations always use the actual record correlations.

The direct conditional terms in (1) may be smaller than (6), particularly when extreme exterior configurations have negligible probability. The total budget also includes the dependence of the **two records on each other**. Observing everything makes the screening easy but does not settle that term. Conversely independent noise erases record dependence at the expense of screening. The remaining problem is to obtain both bounds on the same law at a physically bounded width.

[Finite checks](scripts/wilson_pin_information.py) · [Data](data/wilson_pin_information.json) · [Weak-pin limit and scope of the Wave 100 replay](WILSON_WEAK_PINS.md)
