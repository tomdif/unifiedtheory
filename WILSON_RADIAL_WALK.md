# Moving a fundamental charge by the sphere mean identity

29 December 2026 (New York) · Proof for review · [Area bound](WILSON_RADIAL_AREA.md) · [Local integrals](WILSON_PAIR_TILT.md) · [Walk sum](WILSON_WALK_CAPACITY.md)

## 1. A path expansion on a time crossing

Use the four-dimensional periodic $SU(2)$ Wilson law, with normalized Haar and face weights $\exp(b\tau(U_p))$, $\tau=\operatorname{Tr}/2$, at $0<b\le B$. Take even spatial periods at least six and time circumference at least six. Identify a group element with a real unit quaternion. Write
$$
 z(s)=\int_{S^3} e^{s u_0}\,du
 =\sum_{n\ge0}\frac{s^{2n}}{4^n n!(n+1)!}=\frac{2I_1(s)}{s},
 \qquad z(0)=1.
$$
On one time crossing $t$ write $U_x$ for its vertical link at spatial vertex $x$. A temporal face crossing over a spatial edge $xy$ contributes $g_{xy} U_x\cdot S_{xy}(U_y)$ to the exponent. Here $S_{xy}$ transports $U_y$ back by the two spatial links of that face, with one inverse. The map is orthogonal. The couplings start at $b$.

Consider an insertion with one occurrence of $U_a$ and one of $U_d$ at distinct sites, possibly inverted, in products of half traces of words. On this crossing it has no other vertical occurrence, and initially it uses no spatial links of layers $t,t+1$. We can perform the calculation on several such crossings at once, at cyclic distances at least two. Assume these conditions at each chosen crossing. Unused factors may also be bounded functions of the remaining links, of modulus at most one.

At the moving site $x$, until reaching $d$, the word is real linear in $U_x$. With $H=\sum_{y\sim x}g_{xy} S_{xy}(U_y)$ use the identity
$$
 \int u e^{H\cdot u}\,du
  =\frac{H}{4}\int_0^1 4s^3 z(s|H|)\,ds.                         \tag{1}
$$
Indeed the left side is $\nabla_H z(|H|)$ and the series agree termwise. Thus take a sum over the six possible steps $x\to y$. Replace the occurrence by $S_{xy}(U_y)$, with the same inverse convention. Multiply by $g_{xy}/4$, draw $s$ with density $4s^3$, and multiply **all six** current face coefficients incident to $U_x$ by $s$. The variable $U_x$ stays in the integral, implementing $z(s|H|)$. It can be visited again.

Stop when the moving occurrence meets the fixed one at $d$, or at a prescribed number of steps $m_0$. The resulting identities for unnormalized integrals are finite. The replacement only adds spatial factors and moves one vertical occurrence. The two occurrences at the meeting vertex will be left alone. At different chosen crossings the modified face sets are disjoint.

## 2. Price for repeated visits

Fix a path $v_0,\ldots,v_m$ with $v_0=a$. Let $n_x$ count departures from $x$, let $s_{xi}$ be the successive draws there and put $r_x=\prod_i s_{xi}$. At the end the coupling over $xy$ is $b r_x r_y$. The step factors including all draw densities are exactly
$$
 \left(\frac b4\right)^m
 \prod_x r_x^{\mathbf 1_{\{v_m=x\}}}
 \prod_{i=1}^{n_x}4s_{xi}^{3+2(n_x-i)}\,ds_{xi},                    \tag{2}
$$
where the inner product is inside the product over $x$. After departure $i$ there are $n_x-i$ subsequent departures and $n_x-i+\mathbf 1_{\{v_m=x\}}$ subsequent arrivals using that draw. This count includes an immediate reversal.

Drop the terminal factor, which is at most one. Integrating the separate powers gives a factor $(b/2)^{n_x}/(n_x+1)!$ at each site. Under the remaining probability law the $r_x$ are independent with
$$
 \mathbb E r_x^{2j}
  =\prod_{\ell=2}^{n_x+1}\frac{\ell}{\ell+j}
  =\frac{(j+1)!(n_x+1)!}{(n_x+j+1)!}.                              \tag{3}
$$
Equivalently $r_x^2$ is Beta$(2,n_x)$ for $n_x>0$ and is one otherwise. Independence holds across the chosen crossings as well. This reduction is applied to absolute upper bounds on the integral for a fixed path.

## 3. The partition ratio for diminished temporal faces

Let $\mathcal Z(g)$ have the modified temporal couplings from the paths and uniform spatial coupling $b$. Then
$$
       \frac{\mathcal Z(g)}{\mathcal Z(b)}
       \le\prod_{t,xy}\frac{z(g_{t,xy})}{z(b)}.                       \tag{4}
$$
In particular the right side need only include the chosen crossings. To see this, normalize the temporal convolution on each spatial link by $z(g)$. In representation degree $j$ the multiplier is $I_{j+1}(g)/I_1(g)$. This follows by integrating the character $\sin((j+1)\theta)/\sin\theta$ against the class density $2\sin^2\theta/\pi$ and dividing by the dimension. Each multiplier is increasing in the non-strict sense. It is the product of the ratios $I_{i+1}/I_i$, $1\le i\le j$, each the tilted mean of the first coordinate of $S^{2i+1}$ with nonnegative variance derivative. Use the continuous values at zero.

The product convolution $K_t$ commutes with the projection $P$ onto gauge invariants, including for unequal link coefficients. Let $M$ multiply by the spatial half weight. The normalized step $T_t=M K_t P M$ satisfies $0\le T_t\le T_b$. These operators are trace class by the summable convolution spectrum and bounded multiplication at fixed volume. The trace of their cyclic product times the removed $z$ factors is the partition function, since the vertex projection integrals supply the temporal links. For time circumference $L$ use trace Hölder and eigenvalue order,
$$
     |\operatorname{Tr}\prod_t T_t|
       \le\prod_t(\operatorname{Tr} T_t^L)^{1/L}
       \le\operatorname{Tr} T_b^L .
$$
This is why arbitrary patterns of temporal weakening are allowed. We do not need the different $T_t$ to commute.

## 4. From edge factors to independent vertex factors

Write $f(r,r')=z(brr')/z(b)$. Split the spatial edges of one crossing into the six matchings by axis and parity of the base along that axis. Apply Hölder with six equal exponents. Within each matching the factors are independent. If $r_n,r_k$ have the laws in (3), all draws independent, write $D_{nk}=\mathbb E f(r_n,r_k)^6$. Then
$$
 \mathbb E\prod_{xy} f(r_x,r_y)
 \le\prod_{xy}D_{n_x n_y}^{1/6}\le\prod_x D_{n_x n_x}^{1/2}.
$$
Indeed the series of $z^6$ has nonnegative coefficients, so $D$ is a Gram matrix of moment vectors. Apply Cauchy–Schwarz and count the six incidences at a site.

This gives a vertex factor
$$
 V_n(b)=\frac{(b/2)^n}{(n+1)!}
       \left[\mathbb E\left(\frac{z(br_n r'_n)}{z(b)}\right)^6\right]^{1/2},
 \qquad V_0=1,                                                       \tag{5}
$$
where the prime denotes an independent copy. For $n\ge1$ it is increasing on $0<b\le1.07$. The numerator series is increasing and the lower bound on the log derivative is $n/b-3z'(b)/z(b)\ge n/b-3b/4>0$ by (1).

## 5. The bound to sum

For a path, let $q_x$ be the triple counting, by axis, the incident undirected edges traversed exactly once in that path. The [spatial integration](WILSON_PAIR_TILT.md#4-which-spatial-links-to-integrate) gains a factor $\prod_x c^{h(q_x)}$ relative to $\mathcal Z(g)$, at every realization of the radial draws. That argument is simultaneous over crossings. It is applied **before** (4), so the boosted faces used to prove that gain are gone when taking the transfer comparison.

After dividing by $\mathcal Z(b)$, each fixed collection of paths therefore costs at most the product over crossings of
$$
                      w(v)=\prod_x V_{n_x}(B)c^{h(q_x)}.             \tag{6}
$$
No cancellation between paths is used. In particular, one can sum the upper bounds separately on each crossing. The [walk estimate](WILSON_WALK_CAPACITY.md) handles both the stopped paths and the terms still moving at the cutoff.

