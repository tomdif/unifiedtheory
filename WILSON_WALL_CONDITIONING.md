# Conditioning on two walls gives two identical channels

28 December 2026 · Exact finite-lattice construction · [Split transfer](WILSON_REFLECTION_MATRICES.md) · [Skew rank estimate](WILSON_SKEW_RANK.md) · [Gap consequence](WILSON_ODD_CHANNEL_GAP.md)

## 1. An open temporal interval

Work at fixed Wilson coefficient and fixed periodic spatial sizes as in the first link. Choose a positive integer time separation $l$ and an integer padding $h\ge0$. On the time interval
$$
                         [-h,l+h]
$$
use the ordinary Wilson weight from that many transfer steps with constant end vectors. Spatial plaquettes at the two outside ends have half weight. This is a probability law after normalization by $\langle1,T^{l+2h}1\rangle$ in Perron units. Equivalently sample without any Perron normalization and normalize just once.

Use the two site planes in the long spatial direction $y$ at 0 and $N_y/2$. Record as $W$ **all** tangential spatial links there and all temporal links along both walls throughout the interval. Denote the first open arm data on the two selected time slices by $A,C$ at times $0,l$. Use reflected arm coordinates $B,D$ for the opposite arm on those slices. Each arm contains its normal links up to the walls.

Conditionally on $W$ the pair $(A,C)$ and the pair $(B,D)$ are independent with the same distribution. Indeed the entire action is a sum on the two half cylinders and on their common walls. The wall action is fixed, and reflection identifies the two remaining actions with identical boundary data. All remaining link Haar measures factor. This argument would be invalid with a general interacting boundary vector on each outer temporal end.

In terms of (1) of the first link, write $L_i$ for the positive one-arm kernel of the step $i\to i+1$ at the recorded walls. Put
$$
 M=L_0\cdots L_{l-1},\quad
 a=(L_{-h}\cdots L_{-1})^*1,\quad b=(L_l\cdots L_{l+h-1})1 .
$$
Missing products are identities. The conditional joint density with respect to two Haar measures is
$$
                p(x,z)=\frac{a(x)M(x,z)b(z)}{\langle a,M b\rangle}.
                                                                    \tag{1}
$$
The record law itself has density proportional to $\langle a,M b\rangle^2$ when all wall-only weights are included in the two arms as in (1) there. No adversarial choice or uniform bound on the recorded fields is needed.

## 2. Singular values and a measurable statistic

Use the ordinary marginal densities $p_X,p_Z$. On unweighted Haar spaces the conditional expectation operator of [the rank estimate](WILSON_SKEW_RANK.md#2-two-independent-copies-of-a-channel) is unitarily represented by the kernel
$$
 D_W(x,z)=\frac{p(x,z)}{\sqrt{p_X(x)p_Z(z)}}
       = M(x,z)\sqrt{\frac{a(x)b(z)}{(M b)(x)(M^*a)(z)}} .          \tag{2}
$$
This is the density divided by the square root of its two marginals. It differs from a kernel obtained by taking the square root of the joint density. At fixed mesh, sizes and finite interval all factors are continuous and strictly positive on compact field spaces. In particular the operator is Hilbert–Schmidt and its sorted singular values depend measurably on $W$ by continuity in kernel norm.

For $0<\rho<1$ let $d_\rho(W)$ count singular values of (2) strictly greater than $\rho$, with the leading one included. Define
$$
       \mathcal R_\rho(l)=
            \limsup_{h\to\infty}
              \mathbb E_h\left[\frac{1}{1+d_\rho(W)^2}\right] .      \tag{3}
$$
The order in (3) is first at each fixed lattice, with $\mathbb E_h$ the actual law of the record from §1. One may replace the upper limit by a lower limit as a stronger input. The quantity lies in $[0,1/2]$. A bound $d_\rho(W)\le D$ on events of probability at least $\pi$ along arbitrarily large paddings gives $\mathcal R_\rho(l)\ge\pi/(1+D^2)$. No bound on an exceptional set is needed.

## 3. Only the two cuts need their stationary limit

Let $X,Y$ denote the complete spatial cuts at 0 and $l$. For any fixed bounded (possibly complex) functions on the cuts,
$$
 \lim_{h\to\infty}\mathbb E_h[\overline{f(X)}g(Y)]
       =\langle\Psi f,T^l(\Psi g)\rangle ,
$$
where $\Psi$ is the positive normalized Perron vector. This follows from $T^h1\to\langle\Psi,1\rangle\Psi$ in norm at each finite mesh. The limit is the stationary time-chain pairing. The padding may depend arbitrarily on the mesh. No estimate on the approach to this limit uniform in the physical parameters or in the spacing is used.

The conditional operators in (2) are used at finite padding, where the two arms are exactly conditionally independent. There is no exchange of a singular-value cutoff with an infinite-record limit. In particular, if $f$ is odd under $R_y$ and $|f|\le1$, the rank estimate at each $W$, averaged and then passed to the limit on the two cuts, yields
$$
             1-\Re\langle\Psi f,T^l(\Psi f)\rangle
                     \ge \frac{1-\rho^2}{48}\mathcal R_\rho(l).     \tag{4}
$$
Choose a skew version of the function by antisymmetrization; it is used with the correct wall values at each time. The record is held fixed during the application of (2) of the rank estimate. The [gap argument](WILSON_ODD_CHANNEL_GAP.md) uses (4) only on a bounded phase of a normalized eigenfunction.

