# Convergence in the number of steps at every fixed order

26 December 2026 · Proof for review · [Radial increment](WILSON_ISOTROPIC_LOOP.md) · [Regular stationary limit](WILSON_ISOTROPIC_APPROACH.md) · [Earlier finite-order recursion](WILSON_SYM27_FINITE_ORDER.md)

## 1. Result

Take the four-dimensional $SU(2)$ Wilson action, 79 transverse paths, $m=12r(t)$, $r(t)=t/\sqrt{c+(1-c)t^2}$ with $c=1/401$, and **normalized** observations. Work on the regular cover, without winding terms. Let $A_i$ be the stationary action with unit leading coefficient and $U_i(V)$ the one-step stationary interpolation. Denote composition with it by $\mathcal P_i$ on actions, including the sum over the 16 lower origins per output site. Use the same prescription at the limiting $A_\infty$.

Given a fixed integer $P\ge1$, initialize $D_{0,l}=0$ for $0\le l<P$. Define the running coefficients by matching the local expansion of one step including Haar, the new normalizers and the weak interactions, through $b^{1-P}$:
$$
 \begin{aligned}
 D_i(U;b)&=\sum_{l<P}b^{-l}D_{i,l}(U),\qquad
 b_+=b+\lambda_i(b),\qquad
 \lambda_i(b)=\sum_{l<P}b^{-l}\lambda_{i,l},\\
 b A_i+D_i(\cdot;b)&\quad\longmapsto\quad
 M d_i(b)+ b_+ A_{i+1}+D_{i+1}(\cdot;b_+),\quad
 d_i(b)=\sum_{l<P} b^{-l}d_{i,l}.                                     \tag{1}
 \end{aligned}
$$
This omits the common Gaussian power, flat pin normalizers and coordinate factors specified below. $M$ is the number of output sites. The $D_{i,l}$ have vanishing constant and vanishing marginal coefficient $\ell=2[B^2]$ on a constant abelian plaquette angle of the output.

**Theorem.** At this fixed order the regular recursion is well defined with uniform bounds. All its data converge as $i\to\infty$. In the norm of [regular gauge-invariant words](WILSON_STATIONARY_WORDS.md#1-result) at some common positive radii, allowing equivalent representations,
$$
 \boxed{\begin{aligned}
 |d_{i,l}-d_{\infty,l}|+|\lambda_{i,l}-\lambda_{\infty,l}|
                         &\le C_P(i+1)^{2l+1}4^{-i},\\
             \|D_{i,l}-D_{\infty,l}\|&\le C_P(i+1)^{2l+3}4^{-i}.
 \end{aligned}}                                                       \tag{2}
$$
The limiting data obey the autonomous coefficient equations at $A_\infty$. In particular $\lambda_{\infty,0}=-11\log2/(3\pi^2)$, and §4 gives a convergent expression for the next number. No claim is made here about its numerical value. Equations (1)–(2) concern fixed-order coefficients. They do not require or establish convergence of the series in $1/b$. The result that is additional to a uniform bound is convergence in **depth**, including the entire irrelevant action at each fixed order.

## 2. Normalizer and local graph inputs

Take as omitted factor
$$
        \mathcal N_b=w(12b)^{-4M}(2\pi^2)^{-49M}
                                   (2\pi/b)^{147M/2}.
$$
Use $X$ for the 49 free exponential vectors per cell centered on the stationary field, $F_i(X,V)$ for the centered classical change, $H_i=F_i''(0,V)$ and $G_{\rm H}(X)=-\sum_f\log((\sin|X_f|/|X_f|)^2)$. On the regular domain, put
$$
 R(U;b)=\sum_h\log\frac{w(12b\,r(t_h(U)))}{w(12b)}
              \ \sim\ \sum_{l\ge0}b^{-l}R_l(U),\qquad
      R_0=-\tfrac32\sum_h\log r(t_h).
$$
Here $h$ always indexes **outgoing** observations. For $l\ge1$,
$$
 R_l=a_l\,12^{-l}\sum_h(r(t_h)^{-l}-1),\quad
 a_l=[z^l]\log\left(
     \sum_{k\ge0}{1/2\choose k}(-1/2)^k
       \frac{\Gamma(k+3/2)}{\Gamma(3/2)} z^k\right).                    \tag{3}
$$
In particular $a_1=-3/8$. To verify this formula, expand $\sqrt{1-u/2}$ in the endpoint integral for $w(q)$ through order $P-1$ on $[0,1]$. Its remainder is bounded by $C_P u^P$, and the upper tail is exponentially small for $\mathrm{Re}\,q\ge c_1 |q|$. This gives (3) by formal division and logarithm, with real remainder bounded by $C_P b^{-P}$ per link on any fixed small neighborhood of $t=1$. Cauchy's estimate gives the same bound for fixed numbers of derivatives on a smaller neighborhood. Equivalently differentiate the endpoint integral. These local functions have regular word representations since $|M|^2$ is a sum of closed relative paths and is one at flat links. For the real extension of a coefficient one may clip its face representation far from the regular branch. The exact $R(U;b)$ is used only where its arguments are regular, or with a separate estimate on the true positive ratio.

For a formal $z=b^{-1}$ and Gaussian variable $Y$ of covariance $H_i^{-1}$ define the interactions
$$
 \begin{aligned}
 T(z,Y)={}&z^{-1}\left(F_i(\sqrt z Y,V)
                    -\tfrac z2\langle Y,H_i Y\rangle\right)
                  +G_{\rm H}(\sqrt z Y)\\
       &+\sum_{l\ge0} z^l\{(D_{i,l}+R_l)(U(\sqrt zY))
                                      -(D_{i,l}+R_l)(U(0))\}.
 \end{aligned}
$$
$U(X)$ uses left exponential coordinates and $U(0)=U_i(V)$. Define fresh sources including their flat values by
$$
  H_{i,0}^{\rm new}=\tfrac12\log\det H_i+R_0(U_i(V)),\qquad
  H_{i,l}^{\rm new}=R_l(U_i(V))-[z^l]\log\mathbb E e^{-T(z,Y)}
                                                     \quad(l\ge1).   \tag{4}
$$
Only connected Gaussian contractions enter the second expression. In fact every term in $T$ has positive half-order, and expanding the log selects connected lists by the partition formula. Odd half-orders vanish by parity. The centered $D_{i,l}$ in $T$ starts at order $l+1/2$, so (4) at order $l$ uses only $D_{i,k}$ for $k<l$.

We specify the continuity needed here. Each expression (4) is bounded and locally Lipschitz in the input regular series $A_i$ and $D_{i,k}$ at their fixed radii, with a fixed decrease of radii depending on the order and the available uniform bounds. This is an estimate on differences of values with word representations, irrespective of the representatives used at other stages. Near the limiting input it follows as follows.

* The one-step implicit solution changes by $O(\|A_i-A_\infty\|)$ in the smaller word algebra by the marked equation of [the stationary convergence proof §5](WILSON_ISOTROPIC_APPROACH.md#5-recovering-the-sharper-rate). The free pivot and its inverse obey the same estimate in the two-endpoint algebra, by marking twice and using the inverse identity. This proves it for the determinant as in [the normalized loop proof (3)](WILSON_ISOTROPIC_LOOP.md#2-which-functional-has-this-coefficient).
* For the other diagrams mark the bounded number of letters required by each vertex. Opening a word with $n$ ordinary steps and $k$ insertions in $a$ slots costs a polynomial in $n+4k$ of degree depending on $a$. A spare exponent and insertion radius pay it, including the mark for a change in a substituted link. An inverse joins two slots by two paths with exponential lengths. Pairing the imaginary indices leaves real quaternion words by $\sum e_a Q e_a=Q-4\operatorname{Re}Q$ and $\sum \operatorname{Re}(e_aQ)\operatorname{Re}(e_aR)=\operatorname{Re}(\bar Q R)-\operatorname{Re}Q\operatorname{Re}R$. Sum vertices from a spanning tree with one prescribed anchor. Routes used to move the resulting closed factors to that anchor cost at most a fixed multiple of the total length at the given order. This is the [rooted graph calculation](WILSON_SYM27_FINITE_ORDER.md#2-higher-order-sources-as-local-functions). Telescoping one changed factor at a time proves the difference assertion, using the same spare exponents. After subtracting the constant, real closed loops gain two insertions, and the real part of a single insertion alone vanishes. These reductions use bounded operations at smaller fixed radii.
* The values are invariant under signed permutations. This follows at fixed volume from symmetry of the stationary germ on the quotient with probability Haar. Any change of tree is a gauge choice with unit volume ratio. A change of tube outside a common smaller neighborhood affects no coefficient by positivity of the local pivot. Passage to cover coefficients uses the exponentially small winding tail on large repeats of the torus. For a connected graph an inconsistent lifted edge requires total length at least a fixed multiple of the shortest period. Thus fixed order gives $C_P M e^{-s_P m}$ error in value for shortest period $m$. In particular this reasoning treats the Haar vertices together with the other diagrams.

All these estimates are uniform in $i$ since a finite number of initial indices can be included individually. For a single difference of terms evaluated at two different inputs one can vary the input regular action on its segment near the limit. Uniform positive one-step pivots persist there. The other formulas only require bounded arguments and spare radii.


## 3. The triangular recursion and its rate

Define the re-expansion and the centered source by
$$
 \begin{aligned}
 B_{i,l}&=[z^l]\sum_{1\le k<l}z^k
        \left(1+z\sum_{a<l}\lambda_{i,a}z^a\right)^{-k}D_{i+1,k},\\
 J_{i,l}&=H_{i,l}^{\rm new}-B_{i,l},\qquad
 d_{i,l}=\text{flat value per output site of }J_{i,l},\\
 \lambda_{i,l}&=\ell(J_{i,l}-M d_{i,l}),\\
 S_{i,l}&=J_{i,l}-M d_{i,l}-\lambda_{i,l} A_{i+1},\\
 D_{i+1,l}&=\mathcal P_i D_{i,l}+S_{i,l}.                             \tag{5}
 \end{aligned}
$$
The value $M d$ denotes a constant density on the cover. Empty sums vanish. The first line is required by using the new parameter on the outgoing interaction in (1). Collection of powers gives precisely (5). At fixed flux the stationary interpolation divides the angle by four, hence $\ell(\mathcal P_i H)=\ell(H)$, while $\ell(A_i)=1$. Each $S_{i,l}$ therefore has zero flat and marginal parts. The same is true of $D_{i,l}$ by induction.

For any independent bounded source $S$ of these symmetries with zero constant and marginal, [the full transport estimate (2)](WILSON_ISOTROPIC_APPROACH.md#1-statement) gives
$$
  \|\mathcal P_{i+h-1}\cdots\mathcal P_i S\|
                           \le C(h+1)4^{-h}\|S\| .                    \tag{6}
$$
It uses the original source radii and a single fixed reduction for all $h$. For each $l$ in turn the lower orders bound $H_{i,l}^{\rm new}$ and $B_{i,l}$, hence $S_{i,l}$. Iterating (5) by (6) from the birth of each source gives uniform bounds for $D_{i,l}$. Use the resulting representation only at the next order, or in an independent one-step comparison below. There is no cumulative decrease of radii in a long product.

Let $\Delta$ denote the forward difference in $i$. We prove
$$
 \begin{aligned}
 |\Delta d_{i,l}|+|\Delta\lambda_{i,l}|+\|\Delta S_{i,l}\|
                                  &\le C_l(i+1)^{2l+1}4^{-i},\\
 \|\Delta D_{i,l}\|&\le C_l(i+1)^{2l+3}4^{-i}.                         \tag{7}
 \end{aligned}
$$
For the first line at $l=0$, apply the one-step difference estimates in §2 and the rate for $A_i$. At order $l\ge1$, differences of all lower $D$ terms have polynomial exponent at most $2(l-1)+3=2l+1$. Differences of their $\lambda$ have still smaller degree. Hence (4), the finite polynomial in (5) and boundedness of the linear functional $\ell$ at smaller radii give the first line. Extraction of $\ell$ is bounded by the same fixed marking estimates, or by keeping the two constant-flux insertions.

For the second line write
$$
 \Delta D_{i+1,l}=\mathcal P_{i+1}\Delta D_{i,l}
       +(\mathcal P_{i+1}-\mathcal P_i)D_{i,l}+\Delta S_{i,l}.        \tag{8}
$$
The middle term has norm at most $C_l(i+1)4^{-i}$ by one more marking of the uniformly bounded $D_{i,l}$ and the stationary interpolation difference. All terms are symmetric and zero marginal. Use (6) along the sequence starting one step later. The sum of the source bounds for a final index $n$ is at most
$$
        C_l4^{1-n}\sum_{i<n}(n-i)(i+1)^{2l+1}
                        \le C'_l(n+1)^{2l+3}4^{-n}.
$$
The initial difference has the same bound after transport. This proves (7) using reductions only once per order for the uniform bound and once for the differences. Summing their tails proves (2). Taking the limit in (4)–(5) with these differences and spare radii proves the limiting equations. Bounded zero-marginal solutions of the stationary inhomogeneous equation are unique as regular action values. Indeed (6) holds for $\mathcal P_\infty^h$ by first passing to the limit at fixed $h$. To justify use of the same final domain, evaluate on small real fields on any fixed torus. The finite products have the bound (6), and the endpoint remains in the uniform domain by the whole-history bound. For each fixed $h$, continuity of the one-step equations gives convergence there to the limiting product, on taking the endpoint small independently of $h$. Iterating a homogeneous fixed point and letting $h$ increase gives zero.

The representations used for bounding **differences** need not be the ones used under a spatial cutoff. For the actual terms in (1) an anchored scheme is obtained from the proof of (6) by keeping the quadratic lifts at each age, the cubic and higher initial remainder, and one new cubic and higher source at each step from subtracting the next lift. The latter has size $O(4^{-h})$ at age $h$, as in [the transport identity (7)](WILSON_ISOTROPIC_APPROACH.md#3-transport-of-a-source). Higher-degree substitutions in the [whole-history construction](WILSON_STATIONARY_WORDS.md) preserve their projected bases. In particular the descending expression for each inserted face can be chosen at its own base before surrounding it by the rest of its original word. The two representations on either side of one step evaluate to the same function **at that projected base** on a regular completion by composition. Thus after clipping, the errors of those terms at distance $d$ from an exception cost an additional $O(e^{-s d})$ times their respective norm bounds at that age. The quadratic reductions may transfer a term to a different base. Use the two-slot reduction with the flux test in all six planes from [the earlier coefficient proof §§3–4](WILSON_SYM27_FINITE_ORDER.md#3-removing-the-constant-and-the-marginal-part). At the age-$h$ reduction assign the signed transfers before combining equal offsets, keeping the clipped evaluation for both copies. Their distance costs a spare fraction of the word length, giving total exponential bound $O(4^{-h})$ for them per base. Their sums cancel. This uses the scalar quadratic coefficient from the six-plane test without a change of anchoring by a global rotation. The age sums are absolutely summable. Thus matching regular coefficients on regions with holes costs a bounded amount per hole and the winding error at every fixed order, independent of the previous number of steps.

## 4. A two-loop quantity and a normalization check

For a centered Gaussian $Y$ with covariance $H_\infty^{-1}$ in the one-step equation define at the limiting input
$$
 \begin{aligned}
   G(X)&=(D_{\infty,0}+R_0)(U(X))+G_{\rm H}(X),\\
   T_1(Y)&=F_\infty^{(3)}(0)[Y^3]/6+G'(0)[Y],\\
   T_2(Y)&=F_\infty^{(4)}(0)[Y^4]/24+G''(0)[Y^2]/2 .
 \end{aligned}
$$
Then
$$
 \boxed{\displaystyle
  \lambda_{\infty,1}=\ell\!\left(R_1(U_\infty(V))+
                  \mathbb E T_2-\tfrac12\mathbb E T_1^2\right).}      \tag{9}
$$
The expectation denotes the connected bulk expression. $\mathbb E T_1=0$, so the two vertices in the square are connected after Wick pairing. Equation (9) follows by taking the coefficient of $z$ in (4), since the conversion $B_{i,1}$ vanishes. The inverse pivot is gapped at zero curvature on the free links, and all sums for this coefficient, including the two derivatives used in $\ell$, are absolutely convergent per anchor by §2. One must include the order-zero **running** interaction $D_{\infty,0}$ in this formula. Neither a pure Wilson input nor just the quartic classical vertex gives (9).

For example (3) gives $R_1=-\sum_h(r(t_h)^{-1}-1)/32$. On the flux field $r=1-c B^2/16+O(B^4)$ in two directions. This particular summand contributes $-c/128$ to (9), before the other terms. It is a check on the normalization, not a determination of the full second coefficient. Also (5) leaves an order-one, zero-marginal $D_{i,0}$ at every step. A putative $O(1/b)$ bound on the remaining action after extracting a constant and coupling must specify that this order-one term has already been retained or canceled.

No estimate here treats the finite-coupling crossover. Even taking all fixed orders would not settle the effect of defects that are exponentially small in $b$ per cell on volumes growing exponentially in $b$.

