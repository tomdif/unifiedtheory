# Counting only invariant singular values of alternating Wilson cuts

27 December 2026 (New York) · Proof for review · [Cut theorem](WILSON_CUT_MULTIPLICITY.md) · [Linear energy comparison](WILSON_INVARIANT_MULTIPLICITY.md) · [Frequency tightness](WILSON_SPECTRAL_ROUNDNESS.md)

## 1. A finite comparison with the square of the singular value

Let $C f=\mathbb E[f(X)\mid Y]$ for a joint probability with compact cross operator. Suppose a finite group $G$ preserves the joint law, acting separately on $X,Y$. Use complex spaces. Let $A$ be an abelian subgroup of index $d$. For each character $\chi$ of $A$ write $\sigma_i$ for the singular values on the $\chi$ space. Write $b_j$ for the singular values on the full $G$ invariants. This is well defined because both $C$ and $C^*$ intertwine, including for groups with kernels of their actions. For $0<t<a^2\le1$ we have
$$
  \boxed{\displaystyle
     \#\{i:\sigma_i\ge a\}\le\frac{d(1-t)}{a^2-t}\#\{j:b_j>t\}.}    \tag{1}
$$
In fact for every $0<a<1$ and every $r>2$,
$$
  2a\sum_i(\sigma_i-a)_+\le d\sum_j(b_j-a^2)_+,\qquad
       \sum_i\sigma_i^r\le d\,\frac{r-1}{r-2}\sum_j b_j^{r/2}.      \tag{2}
$$
This is a logarithmic comparison, in particular no small-energy limit is needed. If $A$ is trivial, use $d=|G|$ to control the whole space.

Choose $m$ orthonormal right and left singular vectors $f_i,g_i$ in the character, with positive singular values and phases aligned. Form two $m\times d$ matrices
$$
        U_{il}(X)=d^{-1/2}(\gamma_l f_i)(X),\qquad
        V_{il}(Y)=d^{-1/2}(\gamma_l g_i)(Y)
$$
using representatives of left cosets $\gamma_l A$. Set $B=(UU^*)^{1/2},\,D=(VV^*)^{1/2}$. Entries of $B,D$ are invariant since the columns of each array are permuted up to phases. We have
$$
  \mathbb E\operatorname{tr}B^2=\mathbb E\operatorname{tr}D^2=m,\qquad
  \mathbb E\operatorname{tr}UV^*=\sum_{i=1}^m\sigma_i .
$$
For any unit $h$ on the $X$ space, $\sum_{i,j}|\langle h,B_{ij}\rangle|^2\le d$, and likewise for $D$ on the other side. Indeed write $U=BJ$ by polar decomposition with $\|J\|\le1$ and $B=UJ^*$. Cauchy–Schwarz in the columns followed by Bessel in the rows gives an upper bound $\mathbb E |h|^2\operatorname{tr}(J^*J)\le d$. This is [the matrix estimate (3)](WILSON_INVARIANT_MULTIPLICITY.md#2-a-matrix-made-from-an-orthonormal-family).

The new inequality uses the whole cross product. Write $V=DK$, $L=JK^*$ a contraction. By Hilbert–Schmidt Cauchy–Schwarz,
$$
  |\operatorname{tr}UV^*|^2
     =|\operatorname{tr} B L D|^2
     \le \operatorname{tr}(BD)\,\operatorname{tr}(B L D L^*)
     \le \operatorname{tr}(BD)\,\|B\|_{\rm HS}\|D\|_{\rm HS}.
$$
Use the factors $B^{1/2}LD^{1/2}$ and $D^{1/2}B^{1/2}$ in the first step. Two more scalar Cauchy–Schwarz inequalities give
$$
 \frac{(\sum_{i=1}^m \sigma_i)^2}{m}
   \le \mathbb E \operatorname{tr}(BD)
   \le tm+d\sum_j(b_j-t)_+,\qquad 0<t<1 .                           \tag{3}
$$
For the upper bound expand the pairing of $B_{ij},D_{ij}$ in the invariant singular systems. The contribution using $\min(t,b_j)$ is bounded by $tm$ by the two total norms. Each remaining coefficient sum over the matrix entries is bounded by $d$ by the unit-vector bounds above. Zeros in the singular systems give no term.

Taking the values through $a$ proves (1). Alternatively the left side of (3) is at least $2a\sum_{i=1}^m \sigma_i-ma^2$. Use $t=a^2$ and $\sigma_i>a$ to get (2), then integrate its first inequality against $a^{r-3}da$ on $(0,1)$. The two scalar integrals are $2\sigma^r/((r-1)r)$ and $2b^{r/2}/((r-2)r)$. All sums are nonnegative. In the example of independent correlated signs and simultaneous global reversal from [the sharpness test](WILSON_INVARIANT_MULTIPLICITY.md#4-sharpness-for-markov-operators-and-exact-finite-tests), arbitrary multiplicity at $a$ in the odd character accompanies a first nonconstant invariant singular value exactly $a^2$.

## 2. A single symmetry sector suffices

Use the assumptions of [the cut theorem §1](WILSON_CUT_MULTIPLICITY.md#1-a-test-on-the-original-four-cube). Take its operator on even and odd spatial cuts separated by one physical time unit. Let $\mathcal I$ impose invariance under time translations by two physical units. One may add the order-two time reversal preserving the parities, spatial cubic symmetry, electric center flips, and either of the following spatial translations.

* **Integer units.** Impose all integer spatial translations. In this case the test below needs no additional frequency assumption.
* **Every tick.** Impose every fine spatial translation. In this case assume also the bounded-energy momentum tightness for bounded local readings used in [the pressure argument §2](WILSON_PROJECTED_PRESSURE_DENSITY.md#2-a-finite-band-inequality).

The cut laws and the two operators are equivariant on gauge-invariant functions. Positive singular vectors are gauge-invariant because one can gauge rotate either list independently with the other list fixed. Spatial electric flips move to different parallel representative seams by gauge transformations. Thus one can take $A$ generated by the translations and use $d\le 2\cdot48\cdot8$ on this quotient. For time translations alone use $d=1$.

Suppose for a fixed $0<t<1$ and even $k\ge2$ that in the ordered upper limits
$$
             \#\{j:\sigma_j(C|_{\mathcal I})>t\}
                        = o(P^{k-r_0}),                             \tag{4}
$$
with $r_0=4$ for time and space translations, $r_0=1$ if only the time translations are used. Take $k>r_0$. Then the selected gap satisfies
$$
              \boxed{\displaystyle
                     m\ge\operatorname{arcosh}(t^{-1/(2k)}).}        \tag{5}
$$
The power loss is fixed even for **every tick** of spatial translation. In particular any fixed polynomial bound at one threshold in this small sector suffices. This is still a dynamical input. For just integer translations there are $O(P^{r_0})$ characters. Apply (1) at $a>\sqrt t$, sum the counts, and use the cut theorem with $s=a$. Let $a\downarrow\sqrt t$.

## 3. No fine denominator in the count

For the fine translation version (1) and (4) give $o(P^k)$ singular values above $a$ on every fixed bounded physical spatial momentum window, summed over all time characters. Indeed $\|p\|_\infty\le K$ costs $O_K(P^3)$ spatial characters. Counting the entire Brillouin zone here would give an unwanted power of $D$.

Fix such a window. Start the cut argument with $F$ averaged over spatial translations against the product of three normalized Fejér kernels on the fine circle, each of degree parameter $L=\lceil 2+KP/\pi\rceil$. That is, on mesh label $j$ use the multiplier $(1-|j|/L)_+$ with the centered convention. For $2L<PD$ the weights are the nonnegative squared geometric sums divided by $L\,PD$ in each coordinate, summing to one. At $p=2\pi j/P$ in the desired window the product is at least $1/8$. The averaged reading still has fixed time width and modulus at most one. There is **no** spatial support requirement in the time-product bound, bridge argument, or Chebyshev propagation. All projections used to form $g$ in that proof intertwine translations, so each $u_i$ there has spectral support in $\|p\|_\infty\le K'$ for a fixed $K'$.

The normalized tensor $U$ in §3 of that proof is not necessarily band limited. Nevertheless its squared norm above a sufficiently large fixed spatial frequency threshold can be made at most $\epsilon M$, uniformly in $P,D$, for any $\epsilon>0$. For clarity let $x=|u|^2/M\in[0,2^{2q}]$. Replace $U$ by
$$
            M^{(1-k)/2} p(x)\,u^{\otimes k}.
$$
The pointwise squared error divided by $M$ is
$$
                     |\sqrt x - x^{k/2}p(x)|^2 .
$$
This can be made uniformly small by first using $\max(x,\delta)^{(1-k)/2}$ and then approximating it uniformly by a polynomial $p$ on that compact interval. The tensor polynomial has spatial frequencies at most $(k+2\deg p)K'$ by multiplication of translation characters, with reduction modulo the mesh reciprocal periods. This proves the assertion by orthogonal projection.

For the contribution of the large singular values in this bounded window use (6) of the cut theorem on the original normalized tensor. For the outside use the squared error bound. All singular projections commute with translations. Since $N\ge\eta M$ there, letting $\epsilon\to0$ proves the same negligible overlap and gives (3) of the cut theorem for the averaged reading. The reflected measure is multiplied by the squared modulus of its Fejér multiplier. Thus the positive-energy exclusion holds for the original reading on the desired window. Exhaust the momentum windows and apply the stated tightness and the local-to-selected theorem. This proves (5).

## 4. A scalar integral option

A sufficient condition for polynomial count in (4) is, for any fixed $t<1$ and some $p=\lceil c\log P\rceil$, $c>0$,
$$
             \limsup_D\operatorname{Tr}_{\mathcal I} R^p
                            \le C P^\beta .                         \tag{6}
$$
Indeed the count is at most $t^{-2p}$ times this trace. Use $k>r_0+\beta+2c\log(1/t)$. Each trace is a positive integral. If $h(x,y)$ denotes the joint density of $X,Y$ relative to the product of their true marginals, integrate
$$
                \prod_{j=1}^p h(x_j,y_j)h(x_{j+1},y_j)
$$
against the separate marginals of all variables with $x_{p+1}=\gamma x_1$, averaged over the group defining $\mathcal I$. This is the kernel trace with the invariant projector. The use of actual marginals, including the denominator of $h$, is essential. We have no bound (6) on the refining Wilson history.

