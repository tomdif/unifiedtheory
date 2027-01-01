# A quantitative upper bound from contractible Wilson rectangles

24 December 2026 AST · Research proof for review · [Transfer setup](WILSON_CENTER_SLOW.md) · [One-box test](WILSON_ONE_BOX_LEAN.md)

## 1. Statement

Use probability Haar, unit quaternions, and the plaquette weight $\exp(b\,\mathrm{Re}\,U_p)$ in four-dimensional $SU(2)$ Wilson theory. Write $V=N_1 N_2 N_3$ for spatial volume on a periodic rectangular lattice. Normalize the positive semidefinite time transfer by its Perron eigenvalue, calling the result $P$ and the normalized positive eigenfunction $\psi$. Its first excited energy is $\gamma=-\log\lambda_2(P)$, in lattice units. The neutral space is invariant under the three spatial electric center flips. Write $z_0(n)$ for the trace of $P^n$ there, **including** the Perron state, and $z(n)$ for the full trace.

The following are proposed analytic bounds with absolute constants. For all sufficiently large $b$,

$$
 \boxed{\gamma \le C b^{-1/3}\qquad\text{uniformly in all three periods}.} \tag{1}
$$

For $\min N_i\ge C_0 b^{1/3}$ a stronger statement holds. There are at least $c V/b$ neutral excited eigenvalues with energy at most $C b^{-1/3}$, and

$$
 \boxed{\quad \log z_0(n) \ \ge\ c\, (V/b)\exp(-C n/b^{1/3})
                      \qquad(n=1,2,\ldots).\quad} \tag{2}
$$

Here and below $C$ and $c$ can change. In the large boxes a **single local, contractible, center-even observable** also gives the following bound in the stationary vacuum law, uniformly over integer $n\ge0$,

$$
 \mathbb E \overline{f(X_0)} f(X_n) \ \ge\ c \exp(-C n/b^{1/3}),
 \quad \mathbb E f=0,\qquad |f|\le2. \tag{3}
$$

The centering can use the vacuum mean in the given box. This passes to every local weak limit of these vacuum laws, after centering there. In particular the slow decay is visible to local observables at each fixed large $b$. The support grows with $b$.

These are **upper** bounds on a lattice mass and **lower** bounds on thermal effects. They supply no lower bound on the continuum mass. A refining family with a gap bounded below in physical units must exhibit a diverging correlation length in lattice steps. These estimates control one side of that requirement without assuming a continuum construction.

The ingredients are a Gaussian kernel inequality for polynomial observables, an average over translated rectangles with random connecting paths, a localized change of variables, and the chain rule for information. The last step retains a volume factor in the logarithm even at arbitrarily large time.

## 2. A Gaussian inequality including higher derivatives

For a finite torus, cut across two neighboring slices and gauge their intervening links to one. In any transfer direction of period at least two the law of the transverse links $X,Y$, in their real quaternion coordinates, has density proportional to
$$
 H(X,Y) G_b(X,Y),\qquad G_b(X,Y)=\exp(-b|X-Y|^2/2).
$$
Here $H$ is pointwise nonnegative and positive semidefinite. Indeed, with $T$ the unnormalized transfer, $M$ the half-weight of the transverse plaquettes and $\ell$ the period, $H=M T^{\ell-1} M$ up to a scalar. The gauge projection on the remaining slab absorbs the change of variables. See [the slice argument](WILSON_CENTER_SLOW.md#2-slices-and-a-one-plaquette-bound). In the infinite time limit at fixed spatial volume $H$ is proportional to $(M\psi)\otimes(M\psi)$ for a time cut. Gauge-invariant functions of the two slices can be evaluated in these variables.

Let $B$ be a real polynomial in the ambient coordinates, of degree $d$, possibly vector-valued. Then
$$
 \begin{aligned}
 \mathbb E |B(X)-B(Y)|^2
 &\le \sum_{j=1}^d\frac{1}{j!\,b^j}
       \mathbb E\langle D^jB(X),D^j B(Y)\rangle_{\rm HS}\\
 &\le \sum_{j=1}^d\frac{1}{j!\,b^j} \mathbb E\|D^j B(X)\|_{\rm HS}^2 .
 \end{aligned} \tag{4}
$$

Here derivatives are ordinary partials in all four coordinates per link. The polynomial extension matters. The second inequality uses identical marginals. For the first it suffices to prove that the cross-derivative sum minus the squared difference, multiplied by $G_b$, is a positive semidefinite kernel. Its product with $H$ then has nonnegative integral by the Gram kernel product rule. Work one component at a time.

Use the orthonormal basis indexed by multiindices $\nu$ in the space of square summable sequences. Let $A_i e_\nu=\sqrt{\nu_i/b}\,e_{\nu-e_i}$, with zero at $\nu_i=0$, and put
$$
 u_X(\nu)= e^{-b|X|^2/2}\frac{b^{|\nu|/2} X^\nu}{\sqrt{\nu!}}.
$$
Then $\langle u_X,u_Y\rangle=G_b(X,Y)$, $A_i u_X=X_i u_X$, and $[A_i,A_j^*]=\delta_{ij}/b$. Every finite word in these operators is defined on $u_X$, with factorial tails justifying all inner products and adjoints below. With $L=B(A)$, commuting the lowering operators past the raising ones gives
$$
 LL^*-L^*L
   =\sum_{|\alpha|>0}\frac{(\partial^\alpha B)(A)^*
                                (\partial^\alpha B)(A)}
                              {\alpha!\,b^{|\alpha|}} .
$$
Indeed, on the monomials $A^\mu(A^*)^\nu$ the coefficient at contraction $\alpha$ is $\binom{\mu}{\alpha}\binom{\nu}{\alpha}\alpha! b^{-|\alpha|}$, by induction on the powers in each coordinate. The term with no contractions is the reversed product. Now expand
$\langle(L-L^*)u_X,(L-L^*)u_Y\rangle$.
The part without the commutator gives $-(B(X)-B(Y))^2G_b(X,Y)$. The commutator gives the derivative terms, since there are $j!/\alpha!$ ordered coordinate lists at multiindex $\alpha$ of size $j$. This proves the assertion.

For a product of $s$ quaternion links or conjugates with each unoriented link used at most $h$ times,
$$
                    \|D^j B\|_{\rm HS}^2\le(4hs)^j . \tag{5}
$$
A specified ordered coordinate derivative has at most $h^j$ nonzero slot assignments, each of norm one. Use Cauchy–Schwarz on these assignments and count at most $(4s)^j$ total assignments including coordinate choices. The same upper bound works for averages, imaginary parts, and an irrelevant additive constant. A difference of two such products costs at most a factor four on the right.

## 3. Two estimates on thin and wide strips

For a transverse path of $r$ distinct links let $D$ be its ordered product. The chord across the elementary strip swept through one step in a fixed orthogonal direction satisfies
$$
 \mathbb E|D(X)-D(Y)|^2\le \min(4,e^{4r/b}-1)\le C r/b. \tag{6}
$$
This follows from (4) and (5). It includes bent paths and negatively oriented links. In the original variables the endpoints are joined by the two one-step transporters.

For a rectangle of sides $k,r$ with $k$ even and smaller than the period in its direction and $r$ smaller than its period,
$$
                      \mathbb E|1-U_{k,r}|^2\le C k r/b . \tag{7}
$$
For detail, transfer along the $k$ direction of period $l$ and write $D$ for the straight transverse side. Insert $q\mapsto BqC^{-1}$ into the transfer kernel before integration of the intervening links, where $B,C$ are the two parallel straight one-step transporters at the ends of $D$. The resulting operator $S$ on quaternion-valued slice functions is self-adjoint by reversal. Write $A$ for the isometry $f\mapsto D f$. As in [the periodic comparison](WILSON_CENTER_SLOW.md#3-transporting-one-step-errors-around-a-periodic-direction),
$$
 a_j=\frac{\operatorname{Tr}(A^* S^j A\,T^{l-j})}{\operatorname{Tr}T^l}
      =\mathbb E\,\mathrm{Re}\,U_{j,r},\qquad a_0=1.
$$
For $t\ge0$, $s$ real, use
$s^k t^{l-k}\ge k s t^{l-1}-(k-1)t^l$.
This is the tangent inequality for an even power. Sum in orthonormal eigenbases of $T,S$ against the squared matrix elements of $A$. Hilbert–Schmidt bounds and the isometry justify the traces. Thus $1-a_k\le k(1-a_1)$, proving (7) from (6). The parity condition is on the rectangle, with no parity restriction on the period.

## 4. The trial observable

Take an integer $R\ge1$, $R^3\le b$, spatial periods at least $10R+2$ and time period at least $4R+4$. All spatial paths below lie in plane $t=0$. Use a uniform translate
$$
                 r=(x,y,z)\in [R,2R)^3\cap\mathbb Z^3
$$
and then a uniform shortest monotone path from the origin to $r$, with product $D$. Write $L_r$ for the square of side $6R$ at $r$ going first in positive $x$, then positive $y$, then closing in the plane at height $z$. The symbols $\operatorname{av}$ and $\mathbb E$ denote the finite average over choices and the Wilson expectation respectively. Set
$$
 W=\operatorname{av}_{r,D}\mathrm{Im}\,[D(L_r-1)D^*],\qquad F=|W|.
$$
The three components of $W$ rotate together under a gauge change at the origin. $F$ is gauge invariant and center-even because every contributing path is contractible with its return. Keep the subtraction of $1$ when extending the polynomial to ambient coordinates.

Let $p_e$ be the probability the path to $r$ uses edge $e$. Then
$$
                         \sum_e p_e^2\le C. \tag{8}
$$
Indeed at distance $j$ a possible vertex $v$ with $\sum v_i=j$ has conditional probability $\prod_i\binom{r_i}{v_i}/\binom{n}{j}$ given $r$, $n=\sum r_i\ge j$. At fixed $n$ enlarge the sum over $r$ to all nonnegative triples with that sum. The numerator sums to $\binom{n+2}{j+2}$ by multiplication of the three generating functions $t^{v_i}/(1-t)^{v_i+1}$. Divide by $\binom{n}{j}$, sum over $n\le6R$ and divide by $R^3$. We obtain at most $C/((j+1)(j+2))$ for the vertex probability. Each edge has at most this load and total edge load at that level is at most one. Sum the resulting series.

For the square itself the probability $q_e$ of using any edge is at most $2/R^2$, since two coordinates are fixed up to the choice of side. Also $\sum_e q_e=24R$. Differentiate $W$ in one component of link $e$. A derivative through the square costs at most $q_e$. A derivative through $D$ or $D^*$ retains the factor $L_r-1$, so its $L^2$ norm costs at most $2p_e C R/\sqrt b$ by (7) and the triangle inequality. Consequently
$$
 \mathbb E\|DW\|_{\rm HS}^2\le C(1/R+R^2/b).
$$
Each word has length at most $36R$ and link multiplicity at most three. By (5) the terms $j\ge2$ in (4) cost at most $C R^2/b^2$ in total. The reverse triangle inequality for the norm now gives
$$
 \mathbb E (F(X_0)-F(X_1))^2
     \le C\big(1/(bR)+R^2/b^2\big)\le C/(bR). \tag{9}
$$
The gain $1/R$ in the derivative through the square uses the average **before** taking a norm.

## 5. A local change of variables

We show that for a small absolute $\kappa>0$ and $R=\lfloor \kappa b^{1/3}\rfloor$, the complex observable
$$
                           f_*=\exp(i\sqrt b\, F)
$$
obeys
$$
       \mathbb E|f_* - Z|^2\ge c>0                                      \tag{10}
$$
for every complex predictor $Z$ unchanged by the transformations below. This includes all functions of links outside the spatial patch, on the same slice. We first work on the finite torus. Control of probabilities, including very small ones, is important here.

Let $a$ run over the six signed imaginary quaternion coordinate units. For $x$-links $\ell$ starting at $(j,y,z,t)$ with $3R\le j<5R$ put
$$
 \begin{aligned}
 \alpha&=(2R\sqrt b)^{-1},\qquad \delta=b^{-1/2},\\
 h(y,z,t)&=\chi(y)\chi(z)(1-|t|/R)_+,\\
 U'_\ell&=B_\ell^{-1}\exp(\alpha h a)B_\ell U_\ell .
 \end{aligned}                                                        \tag{11}
$$
Here $\chi$ is one on $[R,2R]$, zero off $[0,3R]$, and linear in between. Use the time representative near zero. $B_\ell$ goes from the origin to the tail of the link along axes in order $x,y,z,t$, using negative $t$ steps if needed. Only define paths where $h$ or a neighbor is nonzero. The common $x$ trunk is unchanged because $h(0,0,0)=0$. None of the paths read a changed link. All other links are left unchanged. The map $T_a$ has inverse $T_{-a}$ and preserves product Haar by conditioning on the unchanged links.

### 5.1. Cost in relative entropy

Write $\mu$ for the periodic Wilson law and $D_{\rm KL}$ for relative entropy with natural logs. We claim
$$
              D_{\rm KL}((T_a)_*\mu\Vert\mu)\le C(1+R^3/b).              \tag{12}
$$
By Haar preservation this entropy is the mean loss of log weight. Sum the losses for $a$ and $-a$, using nonnegativity of both entropies. In an affected plaquette the two parallel $x$-links are in the same longitudinal layer. Transport their unit colors to the same tail using the transverse edge $E$ there. They are
$c=B_\ell^{-1}a B_\ell$ and
$d=E B_{\ell'}^{-1}a B_{\ell'}E^{-1}$.
The canonical paths differ up to common factors by a width-one strip over the path in the **later** transverse axes. For a step in $y$ these are $z,t$, for a step in $z$ only $t$, and for a step in $t$ the mismatch is zero. Thus (6) gives
$$
                 \mathbb E |c-d|^2\le C R/b .                            \tag{13}
$$
This comparison also holds at a zero of the cutoff adjacent to its support.

With the plaquette product $Q$ based and oriented from the first tail along $x$, cyclicity gives the new real part as $\mathrm{Re}(e^{-v d} e^{u c} Q)$ where $u,v$ are the two values of $\alpha h$. After averaging the two signs the prefactor equals $\cos u\cos v-dc\sin u\sin v$. Its real part differs from one by at most
$$
                (u-v)^2/2+\alpha^2|c-d|^2/2 ,
$$
and its imaginary part has norm at most $\alpha^2|c-d|$. The latter multiplies at most $|1-Q|$ in the change of real part. Use $|u-v|\le\alpha/R$, (13), Cauchy–Schwarz and (6) for a single plaquette. The expected loss after sign averaging is bounded above by
$C b\alpha^2(R^{-2}+R/b)$ per affected plaquette. There are at most $C R^4$ of them. This proves (12).

### 5.2. Displacement in the frame at the origin

The path $D$ is unchanged. Exactly $2R$ links on the lower side of each square change, all with $h=1$, and the other sides are unchanged. Moving the inserted rotations to the front of the word gives
$$
 D L'_r D^*=\bigg(\prod_{j=3R}^{5R-1} C_j e^{\alpha a} C_j^{-1}\bigg)
                                D L_r D^* ,
$$
where $C_j$ follows $D$ and the lower side up to $j$, then returns by $B_\ell^{-1}$. Both forward paths are monotone. Move successive $x$ steps left across the preceding subpath in $y,z$, then move $y$ steps left across $z$ steps. Each move of a step is a whole width-one strip of length at most $C R$ in the other directions. There are at most $C R$ moves. Multiplication by unit quaternions is isometric, so (6) gives
$\||1-C_j|\|_2\le C R^{3/2}/\sqrt b$.
Telescoping the inserted product against $e^{\delta a}$ costs at most $2\alpha\sum_j |1-C_j|$. Now use (7) on the original $L_r$, and $|e^{\delta a}-1-\delta a|\le\delta^2/2$. We obtain
$$
 \big\|\,|W(T_aU)-W(U)-\delta a|\,\big\|_2
   \le C\delta\big(R^{3/2}/\sqrt b+R/\sqrt b+\delta\big).                \tag{14}
$$

Choose $\kappa$ sufficiently small and then $b$ sufficiently large. With probability at least $1/2$ all six errors in (14) have norm at most $\delta/10$, by a union bound. For every $W$ there is a signed coordinate $a$ with $|W+\delta a|\ge |W|+\delta/\sqrt3$, by projection on the direction of $W$ when nonzero. Thus for at least one **fixed** choice of $a$ on an event of probability at least $1/12$,
$$
       \delta/3\le F(T_aU)-F(U)\le 2\delta .
$$
On that event the chord $|f_*(T_aU)-f_*(U)|$ is larger than $1/4$. For $A=\{|f_*-Z|\ge1/8\}$, invariance of the predictor gives
$\mu(A)+(T_a)_*\mu(A)\ge1/12$.
If $\mu(A)<1/24$, binary relative entropy and (12) give
$$
 \tfrac1{24}\log(1/\mu(A))\le D_{\rm KL}((T_a)_*\mu\Vert\mu)+\log2
                              \le C .
$$
This proves (10). For predictors on the original slice away from the patch both (9) and (10) pass to the infinite-time law. For instance use bounded predictors and trace convergence with bounded multipliers, and truncate for $L^2$ predictors. All estimates are uniform in the spatial dimensions.

## 6. Spectral weight and a volume factor in the logarithm of the trace

The stationary time chain on slices has invariant law $\pi=\psi^2 dX$. Write $K$ for the Markov operator unitarily equivalent to $P$ by multiplication by $\psi$, so $0\le K\le1$ in operator order. On gauge-invariant functions its correlations agree with those of the Wilson vacuum. We can keep the original projected kernel for all functions.

Pack $M\ge c V/R^3$ spatially disjoint translates of the patch with buffers. Cubes of side $10R+2$ suffice. Let $f_i$ be the phase $f_*$ at translate $i$, $\mathcal F_i=\sigma(f_1,\ldots,f_i)$, $\mathcal F_0$ trivial, and
$$
         g_i=f_i-\mathbb E_\pi(f_i\mid\mathcal F_{i-1}).
$$
These bounded functions are neutral and mutually orthogonal in $L^2(\pi)$. Indeed a Borel function of the earlier gauge-invariant phases is itself gauge invariant and neutral, and the conditional residual has mean zero against every such function. By (9), (10) and the Lipschitz constant of the phase,
$$
 |g_i|\le2,\quad \|f_i\|_2=1,\quad
 \langle g_i,f_i\rangle=\|g_i\|_2^2\ge d>0,\qquad
 \langle f_i,(1-K) f_i\rangle\le A/R,                                  \tag{15}
$$
for absolute $d,A$. No differentiability of the predictors is needed.

For $B\ge 4A/d^2$ let $E$ be the spectral projection of $K$ on $[1-B/R,1]$. Take $R\ge 2B$. Then
$\|(1-E)f_i\|_2\le d/2$ and $\|g_i\|_2\le1$. In particular
$$
 \|E g_i\|_2\ge d/2,\qquad
 \langle g_i,K^n g_i\rangle\ge (d^2/4)\exp(-2Bn/R).                      \tag{16}
$$
Bessel's inequality applied to the orthonormal list $g_i/\|g_i\|_2$ gives at least $M d^2/4$ dimensions in this interval orthogonal to constants in the neutral space. Taking $i=1$ also proves (3), including the limit claim by convergence of bounded continuous local functions.

For the trace, pair $X\sim\pi$ with $Y$ at time $n\ge1$, using $K^n$ with the projection onto the neutral space. This is a Markov kernel since the projection is averaging over the eight center flips, and it preserves every correlation in (16). If $k_n$ is the joint density relative to $\pi\otimes\pi$, the mutual information satisfies
$$
 I(X;Y)=\int k_n\log k_n\,d(\pi\otimes\pi)
       \le \log\int k_n^2\,d(\pi\otimes\pi)=\log z_0(2n).
$$
The inequality is Jensen under the joint law, and the equality is the Hilbert–Schmidt trace formula. On the other hand, data processing and the chain rule imply
$$
 I(X;Y)\ge\sum_{i=1}^M I(f_i(X);Y\mid f_1(X),\ldots,f_{i-1}(X)).
$$
To bound term $i$, keep the earlier phases of $X$ fixed and compare the conditional joint law of $f_i(X),Y$ to the product of its two conditional marginals. Under the product, the test $\mathrm{Re}\,[\overline{g_i(X)}g_i(Y)]$ has mean zero. It is a measurable function of the variables being compared and the fixed phases, of absolute value at most four. By Pinsker and Cauchy–Schwarz, the unconditional absolute mean of this test is at most $\sqrt{32 I_i}$, with $I_i$ the conditional information in this term. Thus (16) gives $I_i\ge c e^{-4Bn/R}$. Summing proves (2) since $z_0(n)\ge z_0(2n)$.

For example, the unnormalized periodic partition functions $Z_n$ obey
$$
        2\log Z_n-\log Z_{2n}\ge\log z(n)\ge c (V/b)e^{-C n/b^{1/3}} .
$$
The same bound holds for the neutral traces. Dividing by $V$ and taking a lower limit gives a positive bound for the corresponding spatial pressure difference. The estimate does not require an independent-patch hypothesis.

## 7. Short periods

If some spatial period $m<10R+2$, take the real part $p$ of a straight winding line of length $m$ in that direction. Its expectation is zero by a center flip. For any period, including odd $m$, $\mathbb E p^2\ge1/4$. Here is the positivity argument.

Transfer in the winding direction and let $T'=M D_b M$ be the unprojected positive semidefinite transfer. In the kernel for a step, denote the independent site gauges on the intervening links by $h$. The ordinary transfer integrates $T' R_h$ against Haar, where $R_h$ is the unitary action on slice functions. Inserting the adjoint transporter along the distinguished straight link gives, with a consistent orientation,
$$
          S=(T'\otimes 1)\int R_h\otimes\mathrm{Ad}_{h(v)}\,dh
$$
at the selected transverse site $v$. The integral is an orthogonal projection commuting with $T'\otimes1$ by gauge invariance. For example take $(R_h f)(X)=f(h^{-1}\cdot X)$, so the kernel is $T'(X,h\cdot Y)$ and the link from the first slice to the second is $h(v)$. Hence $S$ is positive semidefinite, and $4\mathbb E p^2-1=\operatorname{Tr}S^m/\operatorname{Tr}T^m\ge0$. This proof only uses the product kernels and also applies with self-links under the periodic quotient convention.

The temporal cut and (4) give
$\mathbb E(p(X_0)-p(X_1))^2\le e^{4m/b}-1\le C m/b$.
The Perron Rayleigh quotient therefore gives $\gamma\le C m/b$ for large $b$, sufficient for (1). In large boxes (1) follows directly from (16).

## 8. What this controls

A fixed-coupling estimate at large $b$ that would force the full or local neutral gap to stay above a positive constant as $b\to\infty$ contradicts this argument. In contrast a gap proportional to a lattice spacing exponentially small in $b$ is entirely consistent with it. The calculation gives no such scaling law. The two costs limiting this proof to $R^3\lesssim b$ are the derivative of the connecting paths in §4 and the variation of transported colors in §5. Merely enlarging the square in the same estimates does not suffice.

## 9. An explicit version

For a check with conservative constants impose $R\ge1$ and $R^3/b\le10^{-10}$. Use the same construction with **both** occurrences of the displacement scale changed consistently,
$$
 \delta=1/(160\sqrt b),\qquad \alpha=\delta/(2R),\qquad
                       f_*=\exp(iF/\delta).
$$
The small factor permits ordinary Pinsker in place of binary entropy.

* All elementary strips used in the proof up to length $6R$ have mean square at most $5r/b$ by (6). The square costs at most $180R^2/b$. In (8) the constant can be $168$ since $\sum_{n=0}^{6R}(n+1)(n+2)=(6R+1)(6R+2)(6R+3)/3$, and $\sum_{j\ge0}1/((j+1)(j+2))=1$. Hence the gradient costs at most $8(48/R+4\cdot180\cdot168 R^2/b)$. The higher derivatives cost at most $4(e^u-1-u)\le400000R^2/b^2$ for $u=432R/b$. It follows that (9) holds with $400/(bR)$.
* In (13) the color mismatch has $L^2$ norm at most $2\sqrt{15R/b}\le8\sqrt{R/b}$. The plaquette error has norm at most $\sqrt{5/b}$, so the coefficient of $R/b$ in the sign-averaged cost can be $32+8\sqrt5<50$. At most $2R\cdot(3R)^2\cdot2R$ links change with at most six plaquettes per link. Including both signs, (12) is at most $2\cdot216\,b\alpha^2 R^4(1/(2R^2)+50R/b)\le55/160^2$. Total variation is therefore at most $1/24$.
* Each $C_j$ needs at most $7R$ strips of length at most $4R$, giving norm of the mismatch at most $32\sqrt{R^3/b}$. Divide (14) by $\delta$. The resulting bound is at most $(2\cdot32+14+1)\sqrt{R^3/b}\le1/1000$. Thus the union of the six bad events has probability at most $6/10000$. Keeping only good probability $1/2$ suffices. In §5.2 use $\mu(A)+(T_a)_*\mu(A)\ge1/12$ and $(T_a)_*\mu(A)-\mu(A)\le1/24$ to get $\mu(A)\ge1/48$.
* In (15) take $d=1/3072$, $A=200\cdot160^2$. One can use $B=63000000000$ by sharpening the cutoff to $B\ge4A/d$. Indeed write $t=\|g_i\|^2$. The lost inner product is at most $\sqrt{t A/B}\le t/2$ because $t\ge d$. For $R\ge 2B$ the energy bound in §6 is $2B/R$ and the lower bound on $\log z_0(2n)$ is $M d^4 e^{-4Bn/R}/512$. Here one can take $M=\prod_i\lfloor N_i/(10R+2)\rfloor$.

These constants are intended to make the estimates reproducible. Their size precludes a useful numerical prediction for moderate $b$.

## 10. Independent checks

[The script](scripts/wilson_spread_rectangles.py) and [record](data/wilson_spread_rectangles.json) check the constants with rational arithmetic, the path loads by an exact backward recursion through $R=8$, the residual Gram inequality on 90 small matrices and the noncommuting changes of variables on 1,000 individual plaquettes and 12 full lower sides. On correlated reversible finite chains the information, projection and trace tests include 45 chain rule comparisons and 165 spectral checks. These are finite controls of formulas. [Nineteen Lean statements](UnifiedTheory/Audit/WilsonSpreadRectangles.lean) and [their axiom checker](scripts/CheckWilsonSpreadRectangles.lean) cover Gram, even-power, loading, cost, spectral and information inequalities under their displayed assumptions. They leave the infinite-dimensional identities, probability and geometry arguments in the analytic proof above.
