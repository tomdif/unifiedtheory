# The adjoint Laplacian in two limits and an averaged inverse

25 December 2026 AST · Proof for review · [Route F, Wave 51 experiment 2](mass_gap_swarm_20261221/route_f_formal_comp/WAVE51_MECHANISM_DISCOVERY_LAB.md) · [Route D, Mechanism Hunt 4 §2](mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4_NONABELIAN_STRONG_SEAM_AND_TOMBOULIS_DECIMATION.md) · [Nonlinear seam](WILSON_SEAM_ISLANDS.md)

## 1. Quantifiers matter

Take the four-dimensional $SU(2)$ Wilson measure at finite coefficient $b\ge0$, and use the links either on the whole torus ($d=4$) or on a fixed spatial slice ($d=3$). Use a side $L$ in the directions being tested, $V=L^d$, and nondegenerate periods in the remaining directions. Put $B=1+b$. For real color vectors write
$$
    \mathcal E_U(f)=\langle f,H_U f\rangle
           =\sum_{e=(x,y)}|f_x-\operatorname{Ad}(U_e)f_y|^2,
               \qquad \lambda_U=\min\operatorname{spec}H_U .
$$
Each unoriented edge occurs once. This is the unnormalized positive adjoint connection Laplacian, not the gauge-invariant Wilson time transfer. Three results hold.

1. At **fixed $b$**, with probability tending to one as $L\to\infty$,
$$
      \boxed{\displaystyle
           c_b\left(\frac{\log\log V}{\log V}\right)^{2/d}
              \le\lambda_U\le
           C_b\left(\frac{\log\log V}{\log V}\right)^{2/d}.}          \tag{1}
$$
In particular the positive volume-independent floor inferred from small boxes in Wave 51 fails in this limit. The [earlier rare-region observation of Route D](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE50_FRUSTRATED_SEAM_AND_COUPLED_ECOVER.md) concerns the same issue for seam comparisons.
2. For **growing $b$**, if $L\ge C\sqrt B$ then
$$
            \Pr\{\lambda_U<c/B\}\le C V e^{-c' B^{d/2}} .              \tag{2}
$$
In particular this gives a positive lower bound of order $1/b$ with high probability when $\log V=O(b)$ as $b\to\infty$. It holds simultaneously on all individual spatial cuts if the extra number of cuts is at most exponential in $b$, by a union bound. The independent coefficients $3.80$ and $2.53$ fitted in Wave 51 are not recovered here.
3. Even in arbitrarily large volumes, for any fixed $1\le p<\infty$, $L\ge C_p$ and $a\ge0$,
$$
        \boxed{\displaystyle
          (\mathbb E\|[(H_U+aI)^{-1}]_{xy}\|^p)^{1/p}
                  \le C_p B\exp\left(-c_p\,{\rm dist}(x,y)/\sqrt B\right).}  \tag{3}
$$
This is an averaged **spatial** inverse estimate with constants independent of $b,L,a$. The inverse at zero exists almost surely on these finite tori. An operator norm on the full volume cannot obey the same uniform estimate by (1). The proof of (3) uses only local conditional inequalities and a count of paths. Neither clustering of the gauge background nor independence between neighboring plaquettes is assumed.

## 2. Two plaquettes and an estimate uniform in exterior links

In a small cube use two plaquettes based at a vertex $x$ with no common edge, for instance in the directions $(1,2)$ and $(-1,3)$. Put
$$
          W_x=\min_{|n|=1}
            \sum_{i=1}^2|(I-\operatorname{Ad} U_{p_i})n|^2 .
$$
For a holonomy $Q$ the summand is $4|\Im Q\times n|^2$. By summing the four transported differences around each square and using Cauchy–Schwarz,
$$
                W_x |f_x|^2\le 4\sum_{e\in p_1\cup p_2}
                         |f_{e^-}-\operatorname{Ad}(U_e) f_{e^+}|^2 . \tag{4}
$$
This uses the two-axis geometry in Route D. For every $s>0$,
$$
       \Pr(W_x\le s\mid\text{all links outside this pair})\le C B s. \tag{5}
$$
Here and below a probability bound exceeding one is harmless.

For the proof let $v,w$ be the imaginary parts. If $|v|\le|w|$, then $W_x/4$ is the smaller eigenvalue of the two-column Gram matrix of $v,w$. Its determinant divided by its trace is at least $|v_\perp|^2/2$, with perpendicular taken to $w$. Zero vectors have probability zero. Hence if $W_x\le s$ then either one or the other imaginary vector has projection onto the plane perpendicular to the other of length at most $\sqrt{s/2}$. For each alternative condition on everything except **one** link of the tested plaquette. The other holonomy is fixed. The conditional law of the tested holonomy has normalized density proportional to $e^{h\cdot q}$ on $S^3$ with $|h|\le6b$, since the six incident Wilson terms are linear and the holonomy differs from the free link by orthogonal transformations.

For any fixed two-plane the density of the orthogonal projection $y$ of $q$ onto it is bounded by $C(1+|h|)$ on $|y|\le1/2$. Indeed the untilted projection is uniform on the unit disk, with the remaining conditional direction uniform on the circle. Write $h=(h_1,h_2)$ according to the plane and its complement. The resulting numerator relative to disk probability is
$$
               e^{h_1\cdot y} I_0(|h_2|\sqrt{1-|y|^2}) .
$$
The circle integral gives $I_0(t)\le C e^t/\sqrt{1+t}$ by the quadratic chord bound, and the sphere normalizer is at least $c e^{|h|}/(1+|h|)^{3/2}$ by a cap of angular radius $(1+|h|)^{-1/2}$. If $|h_2|\ge |h|/4$ the desired bound follows by Cauchy–Schwarz. Otherwise the numerator is at most $e^{3|h|/4}$. Integrate over the small disk and sum the two alternatives. This proves (5) without any required relation between the two local conditional means. For disjoint sets of plaquette links, simultaneous smallness at $m$ specified pairs has probability at most $(C B s)^m$ by successive conditioning.

## 3. The lower tail of the bottom eigenvalue

Partition each axis into intervals of lengths $R$ to $2R$, for $C\le R\le L$. In each product box put at least $c R^d$ disjoint constant-size cubes with one pair as above per cube. Mark a pair if $W_x\ge R^{-2}$. The probability that any box has fewer than half its pairs marked is at most
$$
           C (V/R^d)\big(C' B/R^2\big)^{c R^d},\qquad R^2\ge C'B .    \tag{6}
$$
Use (5) and the union bound on subsets of at least half the size, increasing $C'$ to include the binary count.

On the complementary event, in each box a fixed fraction of the sites are marked anchors. Put $v_x=|f_x|$. The ordinary box Poincaré bound gives $\sum|v_x-\bar v|^2\le C R^2\sum_{e\text{ internal}}|\nabla v|^2$. It follows by the one-dimensional telescope and variance decomposition over the axes. Compare $\bar v$ with the values at the marked fraction, giving
$$
            \sum_{\rm box} v_x^2\le C R^2\sum_{e\text{ internal}}|\nabla v|^2+
                                    C\sum_{\rm marked} v_x^2 .
$$
The first gradients obey $|\nabla v|\le|\nabla_U f|$, and (4) bounds the second term by $C R^2$ times the same internal connection energy. Summing proves $\lambda_U\ge c R^{-2}$. Choose $R=\lceil C_0\sqrt B\rceil$ with large fixed $C_0$ for (2). At fixed $b$ choose $R=\lceil A(\log V/\log\log V)^{1/d}\rceil$ for large constant $A$. In (6) the negative exponent from $R^d\log(R^2/(C'B))$ then beats $\log V$, proving the first inequality in (1).


## 4. A matching rare patch at fixed coupling

Take disjoint cubes of side $R$. Conditional on arbitrary values outside the links internal to one cube, the probability that every internal link has chord at most $1/R$ from identity is at least
$$
                p_R=\exp(-C R^d (1+b+\log R)).
$$
Indeed a cap has Haar measure at least $c R^{-3}$ and the conditional density of any one link dominates $e^{-12b}$ times Haar. Use this bound successively. At most $dR^d$ links are needed per cube. The probability no cube works is at most
$$
                       \exp(-c V p_R/R^d).                            \tag{7}
$$
Conditioning successively gives the product upper bound on failure even for neighboring cubes. At fixed $b$ take $R=\lfloor a_0(\log V/\log\log V)^{1/d}\rfloor$ with small constant $a_0>0$. With probability tending to one some cube works. Use a constant unit color multiplied by a cutoff supported inside that cube, equal to one on the middle half and with gradients at most $C/R$. The adjoint matrix differs from identity by at most twice the link chord, so the energy is bounded by $C R^{d-2}$ and the squared norm below by $c R^d$. This proves the upper bound in (1).

## 5. Local weights for the inverse

Fix a positive integer $m$ to be chosen in terms of $p$. Partition into boxes of side between $r$ and $2r$ where $r=r(m)$ is a fixed integer large enough for $m$ disjoint pairs per box. Put
$$
          w_Q=\min(1,\max_{x\text{ chosen in }Q} W_x).
$$
These random variables are strictly positive almost surely and, for $0<s<1$, obey
$$
     \Pr(w_Q<s\mid\text{outside the box's test links})\le(C B s)^m .
$$
The bound multiplies over disjoint boxes for simultaneous smallness. For $0<t<m$ it gives $\mathbb E w_Q^{-t}\le C_{t,m} B^t$ by integration below and above $1/(C B)$. A comparison along bounded internal paths to the maximizing anchor and (4) show
$$
         \sum_x w_{Q(x)}|f_x|^2\le C_m\mathcal E_U(f).               \tag{8}
$$
In the path comparison use $|f_x|$ and ordinary scalar differences, then use $w_Q\le1$. In particular the inverse in (3) exists at zero almost surely.

Call a box good for $w_Q\ge a_0/B$ with $a_0>0$ small. On the graph of boxes sharing a face assign cost one to a step when both boxes are good, zero otherwise. Let $l$ be the shortest total cost from $Q(y)$ to a box, and put $\psi(x)=\delta\, l(Q(x))/\sqrt B$. Every neighboring difference is zero or has absolute value at most $\delta/\sqrt B$ with both boxes good. For $T=H_U+aI$ and $T_\psi=e^\psi T e^{-\psi}$ one has
$$
       \Re\langle v,T_\psi v\rangle
                  \ge \tfrac12 \mathcal E_U(v)+a\|v\|^2             \tag{9}
$$
if $\delta>0$ is sufficiently small depending on $m,a_0$. Indeed the symmetric part of an edge changes by the factor $\cosh(\psi(x)-\psi(x'))-1$ on its off-diagonal blocks. Its cost is bounded by $C\delta^2 B^{-1}(|v_x|^2+|v_{x'}|^2)$ on the good edges and zero elsewhere. Sum and use (8). The argument also applies to complex vectors by real and imaginary parts.

Writing $w$ for the site diagonal matrix, (8)–(9) give $\|w^{1/2}T_\psi^{-1}w^{1/2}\|\le 2 C_m$. This follows by applying the real-part lower bound to $w^{-1/2}T_\psi w^{-1/2}$ and using Cauchy–Schwarz. In particular,
$$
            \|T^{-1}_{xy}\|\le 2C_m
               (w_{Q(x)}w_{Q(y)})^{-1/2}
                        e^{-\delta l(Q(x))/\sqrt B}.                \tag{10}
$$

## 6. The probability of a cheap path

Write $s$ for the ordinary graph distance between the two boxes. A path realizing cost less than $s/2$ may be taken simple by deleting loops. If it has length $n\ge s$, at least $n/2$ of its edges touch a bad box, hence at least $n/4$ distinct boxes on it are bad. At most $(2d)^n$ paths start at the first box. Allow $2^{n+1}$ choices of bad locations on the path and use the product bound with $(C a_0)^m$ per specified location. Choose $a_0$ sufficiently small. Summing the geometric tail proves
$$
                       \Pr(l(Q(x))<s/2)\le C e^{-cs}.
$$
Take $m>2p$ and apply Cauchy–Schwarz to (10) raised to power $p$. The weight part uses $\mathbb E w_Q^{-2p}\le C B^{2p}$, also when both sites belong to the same box. The path part has an exponential bound at distance $s/\sqrt B$ by the last display. Since $s\ge c_m\,{\rm dist}(x,y)-C_m$, this proves (3).

This estimate supplies absolute summability of averaged kernels and their finite spatial moments at every fixed coupling. For instance a moment of order $r'$ of the absolute row in (3) is bounded by $C_{p,r'} B^{1+(d+r')/2}$ by the count of sites in shells. The proof uses noncommuting color rotations through (5). The adjoint of $U(1)$ is trivial, so (5) is impossible there. The bound does not imply decay of gauge-invariant time correlations. A nonlinear seam Hessian can also contain signed terms absent from $H_U$. See [the seam argument](WILSON_SEAM_ISLANDS.md).

