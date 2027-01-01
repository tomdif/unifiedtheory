# Uniform estimates for an integrated rotation on the Wilson chart

29 December 2026 · Proposed proof for review · [Rotation identity](WILSON_LOCAL_ROTATION_IDENTITY.md) · [Color application](WILSON_STRETCHED_COLOR_CHARGE.md)

## 1. Claim

Use (1)–(4) of [the rotation identity](WILSON_LOCAL_ROTATION_IDENTITY.md#2-formula), including the same cutoff, $B=\sqrt b$, $t_B=B^{1/100000}$, $S=e^{t_B}$, $N=\lceil t_B^4\rceil$ and side $L\asymp S^{4/3}$. Let an overline denote conditional evaluation on the auxiliary Gaussian and normalized odd fields given the Wilson configuration, so the inputs $a$ and the one-form with its derivatives are then fixed. Set
$$
   \mathcal K^{ja}=\int_0^T \overline{[\mathcal B_s^{ja}]_{\le N}}\,ds,
       \qquad
   v^a=\int_0^T \overline{[(V_s T_{0,s})^a]_{\le N}}\,ds .
$$
Only even link endpoints are needed. Here $a$ as an index of a link component is unrelated to the log field. Write $y_i$ for the midpoint of component $i$, and $w_i=1+|y_i-y_*|^2$ where $|y_*|\le1$. Repeat each value on the color components and put $W=\operatorname{diag}(w_i)$. We claim the uniform bounds on the chart support
$$
 \boxed{\begin{aligned}
    |\mathcal K^{ja}| &\le C(1+|y_j-y_a|)^{-2},&
    \|W^{-1/2}\mathcal K W^{-1/2}\|_{2\to2}&\le C,\\
    |v^a| &\le C B^{1/10}(1+|y_a|)^{-1},&
    \|W^{-1/2}v\|_2&\le C B^{1/10}\sqrt{t_B}.
 \end{aligned}}                                                       \tag{1}
$$
For $\mathcal E$ of the rotation identity use maxima over the even component indices, with absolute values and with the fields set to zero outside the chart collar. Then for sufficiently large $B$,
$$
 \boxed{\displaystyle
 |\mathcal E|\le e^{-t_B^3}\mathbb E[|\alpha|_{\max}
                                    +|\partial\alpha|_{\max}]
       + L^{100}\mathbb E[{\bf1}_{\chi<1}|\alpha|_{\max}] .}          \tag{2}
$$
The expectation on the right uses the ordinary Wilson law. In particular no supremum of the derivative on unlikely configurations is required.

## 2. Tangent estimates

We detail the norm calculation since taking absolute values of all intermediate spatial entries separately would destroy the estimate. Use the [quantitative force bound (1)](WILSON_QUANTITATIVE_JOINT_FLOW.md#1-quantitative-claim), the [moment estimates](WILSON_UNIFORM_JOINT_ITERATION.md#2-uniform-costs-in-the-pairing-argument) and the [local column bounds](WILSON_COMPACT_SHELL_COLUMNS.md). Fix a term in the sequence of species and the choices of paired slots for the odd variables. Use common ordinary Gaussian substitutions across all matrix indices, independent per pair as in [the low pairing prescription](WILSON_LOW_GHOST_PAIRINGS.md#3-applying-the-estimates-to-products). Use absolute estimates **after** these substitutions. Differentiated slots are filled by the actual transported inputs. Signs from the species persist as fixed signs until taking absolute bounds. The following are estimates on the resulting ordinary maps. Suppress their order costs temporarily, to be counted in §3.

At any earlier time $u$ write $\ell=2^u$. For a vector $z$ define its amplitude at length $\ell$ by
$$
                A_\ell(z)=\max_{0\le j\le2}
                                \ell^j\|\nabla^j z\|_\infty .
$$
Use all coordinate differences and take componentwise suprema. The input multiplier in the force estimate is $\ell A_\ell(z)$. If the input is supported only near an interior stencil, use a smooth cutoff over an additional distance $C\ell$ in taking the norm. For a single force coefficient of order $n\ge1$, the following length factors suffice:
$$
 \begin{array}{c|c}
 \text{expression} & \text{bound apart from order and field costs}\\ \hline
 F_{u,n} & \ell^{-3}\ \text{in sup norm}\\
 b_{u,n}=\dot A_u F_{u,n} & A_\ell(b_{u,n})\le C\ell^{-1}\\
 z L_{u,n} & A_\ell(z L_{u,n})\le C A_\ell(z)\\
 \sum_{ij} z^i h^j\partial_i\partial_j b_{u,n}
     & A_\ell(\cdot)\le C\ell A_\ell(z) A_\ell(h).
 \end{array}                                                         \tag{3}
$$
Indeed the absolute row sums of $\nabla^j\dot A_u$ are at most $C\ell^{2-j}$. Each differentiated input adds the multiplier just specified, by polarization of the force. This explains why a tangent passes along the product from the **latest toward the earliest** time. If $u'\le u$ then $A_{2^{u'}}(z)\le A_\ell(z)$, with no change of amplitude. In particular a row of first derivatives of the force need not itself have a useful absolute sum on rough inputs. The matrices $C'$ in the remaining terminations of the [earlier recursion (4)](WILSON_PAST_DERIVATIVE_TRANSPORT.md#2-linear-transport-on-a-path-of-fields) agree in size with $L$ in any fixed species chain, by (3) there.

For a chain starting with columns of $K$ at time $s$, take an arbitrary ordinary vector of norm one on the column space. Its image has $A_r\le C/r$ by the row estimate (3) of the column construction. Thus after any such chain of $L$ or $C'$ the output has pointwise size at most $C/r$, apart from order costs. This is also the Euclidean norm bound on an entire row of the resulting map from column space. The row bound holds for every realization of the substitution arrays, since their multipliers are independent of this choice of unit vector. A pairing of two such maps across $B_s=K J\widehat\Phi_s\Omega K^t$ therefore costs $C/r^2$ per entry, by operator Cauchy–Schwarz in column space. This proves the required size for the transported $\mathcal B$ before integration. The support is within distance $C(m+1)r$ between the two final positions at total order $m$, since a matrix of order $n$ has range $C n\ell$. The same bound holds on displacement from a column center.

## 3. Uniformity in the degree and in the number of times

Each ordinary input slot from $Z_u$ has multiplier bounded in conditional $L^p$ by $C B^{1/10}$ through $p\le C_0(N+4)^2$ for any fixed $C_0$ and all sufficiently large $B$. This is the Gaussian maximum estimate in the cited uniform iteration, including the deterministic part from the primitive of $a$. To bound a product use Hölder with one factor per slot, allowing also a fixed number of extra factors. All moments here are given the chart field. Paired slots need not be independent for this use of Hölder.

For precision, the following coarse bookkeeping bound will suffice, including all sums and ordered integrals at total order $m$, except the final $s$ integral. After retaining the displayed length factors, the bound is
$$
              (C P)^{600(m+1)} B^{-m+(2m+6)/10},
                   \qquad P=2+N+T .                                \tag{4}
$$
Here the allowance $+6$ covers a last exact force or Taylor remainder, and a fixed number of additional input or noise slots. When there are no extra slots replace it by zero. For one extra slot replace it by one. A noise singularity $(1-\{s\})^{-1/2}$ for a single column score is retained separately, as are the spatial variation factors below. The braces denote fractional part.

To verify (4), at a termination or in either principal expression there are at most two ordered chains and at most two final force factors, or the unexpanded $D$ with one exact or polynomial force or one derivative. A derivative of a product chooses at most one factor to hit. All matrices count a positive power, with at most $2m+6$ ordinary slots altogether since a force of degree $n$ has at most $n+1$. As in §2 of the uniform iteration an $E_0$ Taylor remainder can be counted at $N+1$ by analytic majorization. The degrees here satisfy $m\le 4(N+4)^2$, including the last products. Each running factor costs $(C P)^{256n}$ and at most two field derivatives add $(C P)^2$. Per factor at most $(C P)^8$ choices cover species, homogeneous degrees, orders and the derivative positions. The number of factors is at most $m+4$. The possible chain lengths, splits and choice of termination contribute at most $(C P)^{10(m+1)}$, and time volumes at most $(1+T)^{m+2}$. At most $(2m+6)! \le(C P)^{16(m+1)}$ signed pairing choices suffice. The factors in (3), the fixed costs of cutoffs of smooth inputs and all fixed constants per slot are absorbed in (4). This leaves more than $100(m+1)$ powers of $P$ available for the fixed powers of $m+1$ from spatial variation and range used below. For $m\ge1$ and at most one extra slot, (4) with those powers absorbed is bounded by $B^{-3m/5}$, since $C P\le B^{5\delta}$ eventually. With all six extra slots the bound is at most $B^{-3m/4+7/10}$. At $m=0$ use (3) and the individual slot bounds directly, with no power of $P$.

## 4. The velocity at the top of the chain

Let $y$ be the output location at time $s$, and put
$$
             d_s(y)=\frac{r}{t_B(r+|y|)},\qquad u=s-\lfloor s\rfloor .
$$
We use local amplitude bounds in (3), meaning that they include the differences through order two in a ball of radius $C r$ around $y$ with weights $r^j$. At order $m$ the velocity $V_s$ of [the rotation formula (3)](WILSON_LOCAL_ROTATION_IDENTITY.md#2-formula) has this local amplitude bounded by
$$
               \frac{d_s(y)}r\big(1+(1-u)^{-1/2}\big)                \tag{5}
$$
apart from fixed order costs as in (4) with at most one extra slot and fixed powers of $m+1$. The same estimate holds for its propagated pointwise values after the decreasing-time chain.

Here are the individual bounds.

* On a ball of radius $C(n+1)r$ about $y$, $\Phi_s-\phi_s(y)$ has amplitude at most $C(n+1)^2 d_s(y)$. In fact its variation follows by integrating the bound $C/[t_B(r+|z|)]$ on the first derivative. Its first two derivatives have bounds $C/[t_B(r+|z|)^j]$ for $j=1,2$. Compare $r+|z|$ to $r+|y|$ at a loss $C(n+1)$, and use the global bound with $r$ for one of the two denominators when necessary. The same estimates apply with endpoint averages. The time derivative $\dot\Phi_s$ has amplitude at most $C d_s(y)$ on the smaller $C r$ ball by differentiating the rounded logarithm. This gives (5) for $J\dot\Phi_s Z_s$ with one extra slot.
* In $J\Phi_s b_s-X_s L_s$ subtract the constant $\phi_s(y)$ from both multipliers by exact color equivariance, **before** any slot substitutions. Use this one constant on the whole output difference stencil. For order $n$ apply (3) and the first item at the input and at the output, with one extra slot allowed for $Z_s$. This gives (5) without the singular factor.
* A row of $\nabla^j D_s^0$ has Euclidean norm at most $C r^{-1-j}d_s(y)$ for $0\le j\le2$. Indeed on the support of the relevant columns their centers are within $C r$ of $y$. Use the difference rule on $\Phi_s K-K\widehat\Phi_s$, the preceding variation bounds and the row norm of $K$ and its differences. For $D_s^1 F_s$ one needs $K^t F_s$ on this same set of centers. Its Euclidean norm is at most the operator norm $C r$ of $K$ times the Euclidean norm of the force restricted to a ball of radius $C r$. The latter is at most $C r^2 r^{-3}$ apart from the order costs. Here $\|K\|\le C r$ follows from (1) of the column construction and the bound on $-\dot M_s/\lambda$. This proves (5) for this term.
* For $D_s^0\Omega\rho_s$ the deterministic part of the even score costs $C B^{1/10}$ in Euclidean norm at these centers by [the localized estimate (4)](WILSON_COMPACT_SHELL_COLUMNS.md#1-a-factorization-with-local-columns). For both types of Gaussian endpoint after substitution, each row applied to the noise has standard deviation bounded by its Euclidean norm times $C(1-u)^{-1/2}$ by [the additional slot bound](WILSON_COMPACT_SHELL_COLUMNS.md#3-bounds-for-the-additional-odd-slots). Take a maximum of the resulting **output** and differences, normalized by (5), on $O(L^4)$ sites. The Gaussian maximum contributes at most $C B^{1/10}$ in the required moments, as one extra slot. There is no maximum on column labels.

To see the propagated version, for an individual final site restrict the initial velocity to the ball of radius $C(m+1)r$ containing its backward stencil, with a smooth cutoff over a further $C r$. Then $d_s$ on this ball costs at most $C(m+1)$ times its value at that final site. The amplitude in (3) now propagates to the final point. Equivalently apply the local norm estimates on nested balls containing each earlier input stencil. This does not require any independence between fields and the tangent.

## 5. Integration and the remainders

At fixed $s$ the order-zero kernel costs $C/r^2$ on distances at most $C r$. For $m\ge1$ use §2 with (4) and distance at most $C(m+1)r$. Integrating $r^{-2}$ over these allowed times costs at most $C(m+1)^2/(1+|y_j-y_a|)^2$. Sum the bounds to get the first estimate in (1). For the Schur test use the positive comparison vector $(1+|y|)^{-2}$. In four dimensions
$$
     \sum_z (1+|y-z|)^{-2}(1+|z|)^{-3}\le C(1+|y|)^{-1}.
$$
Split at $|z|\le |y|/2$, $|z-y|\le |y|/2$, the remainder through $2|y|$, and the farther dyadic shells. Each of the first three costs $O((1+|y|)^{-1})$ and the tail is geometric. Bounded $y$ follows by direct summation. This proves the row and column tests for the weighted kernel since $w_i^{1/2}\asymp1+|y_i|$. For the velocity integrate (5), using $1/(r+|y|)\le1/(1+|y|)$ and $\int_0^T(1+(1-\{s\})^{-1/2})\,ds\le C t_B$. Sum (4), paying $C B^{1/10}$ at zero order. The remaining weighted square sum costs $C B^{1/5}\log(2L)$, as required.

Finally check the terminations described after (5) of the rotation identity. Every branch starts with the two column factors in $B_s$. For a terminal force, cutoff gradient, or $E_0$, propagate along both chains to the endpoints as in §2. Bound the terminal force in sup norm after substitutions and sum at most $C L^8$ possible pairs of endpoints. The residual $R$ is a sum of products of the force with its derivative after a shell, of total order above $N$ by the flow equation. It has length factor $\ell^{-3}$ by (3). For the earlier derivative of $U$ in the last unexpanded node, either it differentiates $\alpha$ at zero, producing these same two endpoint sums, or it hits a matrix in the original transport. In the latter case the chain from the error component ends at this differentiated slot. On its way it uses only times at least the hit time, since the derivative acts strictly earlier than the last node. Thus **both** incoming tangents can be inserted in the bilinear estimate in (3). The column contraction in this last case deserves care, since a sum of diagonal bilinear values does not follow from two Euclidean row bounds alone.

To handle this case explicitly one may use the reduced column family in §1 of the column construction, giving at most $C r L^4$ active columns instead of the row pairing bound. For each column and its $\Omega$ partner use two ordinary unit inputs and the amplitude bounds (3), allowing one extra factor $C L$ from the second derivative. The same crude column count is permissible for every termination. One remaining chain may continue to the one-form, again at decreasing times. Thus in every branch a loss no greater than $L^{50}$ suffices for all spatial sums, the one bilinear insertion, $\partial\chi$ of size $C L^6{\bf1}_{\chi<1}$, and fixed constants for large $B$. This loss is **once per terminating expression**, not per matrix. The cutoff term uses no derivative of $\alpha$. Every other branch has $m>N$ by the stopping rule, the bare remainder, or the residual. By (4) the sum over those orders, even with $L^{50}$ and the last time volume, is less than $e^{-t_B^3}$ since $N\ge t_B^4$ and $\log L=O(t_B)$. The cutoff terms at all orders fit in the $L^{100}$ bound, using the direct zero-order estimate. This proves (2).

