# Excitation coordinates for the gauge-invariant transfer

24 December 2026 AST · Proof for review · [Fisher comparison](WILSON_FISHER_SOURCE.md) · [Rational verifier](scripts/wilson_excitation_flow.py) · [Results](data/wilson_excitation_flow.json) · [Lean arithmetic](UnifiedTheory/Audit/WilsonExcitationFlow.lean)

## 1. Bounds

Consider the three-dimensional periodic spatial lattice with all periods at least four. Each positive link carries $L^2(SU(2),dU)$ with probability Haar and vacuum vector $1$. Write $P$ for the one-link projection onto constants. On a link let $K=P+R$ with $PR=RP=0$, commuting with the left and right regular actions, and let $\kappa$ be an upper bound on $\|R\|$. No self-adjointness is needed in the discrete result. Use the same $K$ on all links, or a separate one at each link subject to the same bound. Set
$$
 V=\sum_p X_p,\qquad X_p=\tfrac12\operatorname{Tr}U_p,\qquad
 T=\bigotimes_i K_i\ \cdot\ \exp(sV).
$$
The sum uses each elementary spatial plaquette once. Work on the Gauss-invariant subspace. The symmetric transfer with a half spatial factor on each side is similar. Assume a finite spatial lattice throughout the operator argument. The constants below are independent of its size.

**Discrete result.** For complex $s$ with $|s|\le0.024$, put $\eta=(107/76)\kappa$. If $\eta<1$, $T$ has a simple leading eigenvalue $\Lambda\ne0$, and
$$
       |\lambda/\Lambda|\le\eta^4                                     \tag{1}
$$
for the rest of the spectrum. The same holds with $\eta=\kappa\exp(40|s|/3)$ when $\exp(40|s|/3)\le923/921$. In particular if the temporal convolution is the normalized Wilson kernel at complex coupling $z$, and $s=z$,
$$
                 -\log|\lambda/\Lambda|
                   \ge4\log(2.84/|z|),\qquad 0<|z|\le0.024.           \tag{2}
$$
For $z\to0$ the constant 2.84 can be replaced by $4-O(|z|)$. See [the source comparison](WILSON_FISHER_SOURCE.md) for the complex normalization and consequence for the Green function inequality. The statements also hold upon restriction to the electric-neutral subspace.

**Continuous time.** Let $H_0$ be the sum of $-\Delta_{S^3}/2$ over the spatial links with unit-radius spheres. Its single-link excitation energies are $l(l+2)/2$ for integers $l\ge1$. On the Gauss space the difference between the lowest two eigenvalues of $H=H_0-dV$, counted with multiplicity, satisfies
$$
         E_1-E_0\ \ge\ 6-\tfrac{160}3 d,\qquad 0\le d<9/80.           \tag{3}
$$
An additive constant in $H$ does not affect this difference. This limit keeps a spatial lattice. It does not remove the spatial cutoff.

## 2. Coordinates on the vacuum chart

For the finite set of links $\mathcal I$, decompose the Hilbert tensor product by the subset $S\subset\mathcal I$ excited relative to $1$. Its summand is $\mathcal H_S=\bigotimes_{i\in S}1^\perp$, with the other factors constant. Denote the full vacuum by $\Omega$. Identify $c_S\in\mathcal H_S$ with the bounded operator $\widehat c_S=|c_S\rangle\langle1_S|\otimes I_{S^c}$. Two such operators on nonempty sets give zero product when their sets overlap and commute in all cases. On disjoint sets the product creates their tensor product. The positive-degree algebra is nilpotent.

For every vector with vacuum coefficient one there is a unique expression
$$
                 \Psi(c)=e^{\widehat c}\Omega,\qquad
                 \widehat c=\sum_{S\ne\varnothing}\widehat c_S .
$$
Indeed multiplication is disjoint union or zero on the creation coefficients, and the finite exponential and logarithm give inverse polynomial charts. All projections onto exact supports commute with gauge rotations. A vector is gauge invariant exactly when its coefficients in this chart are gauge invariant on each support. If an endpoint has degree one in $S$, the incident nonconstant link cannot be invariant under rotations there. Thus a nonzero coefficient requires a graph of minimum nonzero degree at least two. It contains a cycle. The spatial graph is simple and has no triangles at the allowed periods, hence
$$
                         c_S\ne0\quad\Longrightarrow\quad |S|\ge4.   \tag{4}
$$
This also holds for tangent vectors in this chart.

For $u>0$ define
$$
 a_S=u^{|S|}\|c_S\|,\quad
 B_x=\sum_{S\ni x}a_S,\quad H_x=\sum_{S\ni x}|S|a_S,\quad
 \|c\|_u=\max_x B_x .
$$
Here $x$ is a spatial link. This defines a Banach norm equivalent to the Hilbert norm of the coefficient vector at every fixed volume. The equivalence constants need not be uniform. Applying the product of $K_i$ to $\Psi(c)$ replaces each $c_S$ by $(\bigotimes_{i\in S}R_i)c_S$, directly by disjointness.

## 3. A local bound for spatial multiplication

Write $s=|s|e^{i\phi}$. Follow multiplication by $\exp(t e^{i\phi}V)$ for $0\le t\le |s|$, factoring out the evolving vacuum coefficient. In the chart the equation is
$$
      \dot c=e^{i\phi}\Big[\sum_p e^{-\widehat c} X_p
                                 e^{\widehat c}\Omega\Big]_{\ne\emptyset}.       \tag{5}
$$
The vacuum component of the same expression gives the logarithmic derivative of the scalar. This follows by commuting the creation operators when differentiating the exponential. Conversely solve the polynomial equation first. A bounded solution on the time interval reconstructs the exact multiplication, with a nonzero scalar given by an exponential. In particular there is no prior nonvanishing assumption.

Fix a plaquette $p$ and use the same letter for its four links. Creations on sets missing $p$ commute through $X_p$ and cancel in (5). A term on the right of $X_p$ is a disjoint family of sets meeting $p$, with the factorial cancelled by ordering. Let $A\subset p$ be the occupied places from this family and $k=|A|$. Creations on the left are another disjoint family meeting $p$. All their sites outside $p$ must avoid the right family. We can drop this last restriction in the upper sum once the norm factors have been taken.

For an input vector $\xi$ supported on the right family, every link of $p\setminus A$ is in its vacuum. After multiplication by $X_p$ it is excited, since the mean in that one variable is zero. Decompose the result by the set $D\subset A$ of links of $p$ left vacant, with orthogonal projections $Q_D$ onto these exact vacancy patterns. Left creations can only meet $p$ in $D$. Suppose $\|c\|_u\le B$. The total product of charges $a_S$ over choices of the left family is at most $(1+B)^{|D|}$, by assigning each set to a specified one of its occupied slots in $D$. These slots are distinct. If a member $S$ on the left has been specified in advance, use $a_S(1+B)^{|D|}$ instead and require $S\cap p\subset D$.

The weight factor for the change at $X_p$ is $u^{4-k-|D|}$. For $k<4$, integrating over any incoming vacuum link gives $\|X_p\xi\|=\|\xi\|/2$. By Cauchy–Schwarz, after paying the product of right charges, the bound including all the left choices is given by
$$
           F_k=\tfrac12 u^{4-k}(1+v)^{k/2},\qquad
                 v=((1+B)/u)^2,\qquad k<4 .                        \tag{6}
$$
A specified left member adds its factor as above. This bound treats each $D$ as one vector. Outside $p$ the right support is unchanged, so no dimension factor appears.

For $k=4$, write $P_i$ for the constant projection at a link $i$ of $p$. We have
$$
 \sum_D(1+|D|)\|Q_D X_p\xi\|^2
   =\|X_p\xi\|^2+\sum_{i\in p}\|P_i X_p\xi\|^2
   \le\tfrac{25}{16}\|\xi\|^2 .
$$
Indeed at fixed other links, $X=X_p$ has density $2\sqrt{1-X^2}/\pi$ on $[-1,1]$. For $a>1$ integration with $X=\cos\theta$ and then $\tan\theta$ on the half interval gives $\mathbb E[1/(a-X^2)]=2(1-\sqrt{1-1/a})$. At $a=25/16$, $\mathbb E[X^2/(a-X^2)]=1/4$. Thus weighted Cauchy–Schwarz on the single-link integral gives $\|P_i X_p\xi\|^2\le(a\|\xi\|^2-\|X_p\xi\|^2)/4$. Add the four bounds. The resulting price is
$$
                    F_4=\tfrac54\sqrt{\sum_{j=0}^4
                                      {4\choose j}\frac{v^j}{1+j}}.              \tag{7}
$$

## 4. Counting families and keeping the chart bounded

Suppose $a$ slots are already occupied on the right. To count $j$ additional disjoint sets, define for $0\le a\le4$, $0\le j\le4-a$,
$$
 H_{a,0}=F_a,\qquad
 H_{a,j}=\frac{(4-a)B}{j}
      \max_{1\le t\le 5-a-j}\frac{H_{a+t,j-1}}{t},
 \qquad U_a=\sum_{j=0}^{4-a} H_{a,j}.                                \tag{8}
$$
These majorize the family sums after (6)–(7), with fixed right charges omitted. Mark one of the $j$ extra sets which consumes $t$ places. The sum of $t a_S$ over candidate sets is at most $(4-a)B$ by counting the free slots they use. The other $j-1$ sets require that many remaining slots. Apply induction and divide by $j$, since any member could have been marked.

For a link $x\in p$ use $U_0$ for the norm sum contributed there. For $x\notin p$ an output containing $x$ requires a set $S\ni x$ on the right or on the left, meeting $p$ in $a\ge1$ places. On the right this costs at most $a_S U_a$. On the left fix one place in $S\cap p$. It was vacant just after multiplication, so the right family must have covered it. Choosing its unique right set there costs at most $B$, then use the corresponding $U_t$ with its $t$ slots already occupied. Thus both contributions together cost at most $a\,a_S D_*$ where
$$
             D_*=\max_{1\le a\le4} U_a/a+B\max_{1\le a\le4} U_a .
$$
In three spatial dimensions each link is in four plaquettes. For $S\ni x$, summing $|S\cap p|$ over $p$ missing $x$ gives at most $4(|S|-1)$. Including the variation of the weight and using upper right derivatives gives
$$
 D^+ B_x\le (\log u)'H_x+4\big[U_0+(H_x-B_x)D_*\big].               \tag{9}
$$
The bound $H_x\ge4B_x$ comes from (4). At $B_x=B$, (9) is strictly negative whenever
$$
          -(\log u)'>G(u,B):=\max(4D_*,\, U_0/B+3D_*).             \tag{10}
$$
A first contact argument on the finitely many links keeps the ball bounded. More explicitly, at a first contact from the interior the left derivative of the sum of norms is nonnegative and bounded by the same right side, even for a zero coefficient. Starting on the boundary use the strictly negative upper right derivative, or approximate from the interior. The polynomial vector field is bounded and locally Lipschitz on bounded balls at fixed volume, so there is no earlier breakdown.

Consequently a spatial step sends the ball of radius $B$ in $\|\cdot\|_{u_+}$ to the ball of the same radius in $\|\cdot\|_{u_-}$ whenever
$$
                 |s|<\int_{u_-}^{u_+}\frac{du}{u\,G(u,B)}.          \tag{11}
$$
Choose the descent speed a fixed multiple greater than one of (10) to fit the time. A piecewise linear descent with strict room works as well. The chart map is holomorphic on the open ball by multiplication followed by scalar division and the finite logarithm.

## 5. Turning the ball estimate into a spectral bound

Take $\kappa>0$ and $\eta=\kappa u_+/u_-<1$. For $|\xi|<1$ replace $R_i$ by $\xi R_i/\eta$ in the kinetic step after multiplication. Let $\Phi_\xi$ denote this projective transfer in the chart, in the starting norm. Its image lies in the ball of radius $B|\xi|^4$, by the tensor estimate in §2 and (4). More precisely each output coefficient contains the factor $\xi^{|S|}$. All iterates are holomorphic for $|\xi|<1$.

For two inputs $c,d$ in the open starting ball the difference $\Phi_\xi^N(c)-\Phi_\xi^N(d)$ vanishes to order at least $4N$ at zero. This follows by induction using holomorphy in the input for the multiplication step and the coefficient factors in the kinetic step. Its norm is at most $2B$, so applying the disk Schwarz bound to scalar functionals and evaluating at $\xi=\eta$ gives
$$
             \|\Phi_\eta^N(c)-\Phi_\eta^N(d)\|_{u_+}
                            \le 2B\eta^{4N}.                        \tag{12}
$$
Use $d=\Phi_\eta(c)$ to get convergence of iterates to an interior fixed point. It is unique and gives a nonzero eigenvalue $\Lambda$ by the scalar reconstruction. The state is electric-neutral, since iteration from the vacuum preserves that symmetry. For $\kappa=0$ the conclusion is immediate from rank one and the nonvanishing scalar on the vacuum.

At the fixed point use the Cauchy estimate in the input on any smaller ball about it in (12). The $N$th power of the derivative is bounded by $C\eta^{4N}$ with $C$ independent of $N$. In the normalized vector chart the derivative is precisely $T/\Lambda$ on the quotient by the fixed ray. Indeed normalizing after one linear transfer subtracts only a multiple of the eigenvector in the derivative. The polynomial chart has an invertible derivative, so the same spectral bound holds on the quotient. Its radius is at most $\eta^4$. The one-dimensional invariant space and the quotient then prove simplicity and (1), including possible nonnormal operators. There is no exchange of the large-power limit with a volume limit.

## 6. Two checks of the constants

For (1), use $B=0.085$, $u_+=1.070$, $u_-=0.760$. The [Python calculation](scripts/wilson_excitation_flow.py) bounds each $F_k$ on each interval of width 0.001 using the upper endpoint for positive powers of $u$ and the lower one in $v$. Each square root is rounded up at denominator $10^{12}$. Bound (8) and (10) by monotonicity in those inputs. If $\bar G$ is the resulting upper bound on an interval $[l,h]$, allocate time at most $(h-l)/(h\bar G)$. The sum rounded downward one interval at a time at scale $10^{12}$ is
$$
                              0.024075707530>0.024 .
$$

The [Lean calculation](UnifiedTheory/Audit/WilsonExcitationFlow.lean) uses an alternate partition with only eleven evaluations. As functions of $\log u$, the $F_k$ are log convex. Their squares are positive sums of exponentials. Positive sums, positive rescaling and maxima preserve log convexity, so $G$ is convex in $\log u$. For $l<h$ the integral in (11) over this interval is at least
$$
 \frac{2\log(h/l)}{G(l,B)+G(h,B)}
       \ge\frac{4(h-l)}{(h+l)(G(l,B)+G(h,B))}.                    \tag{13}
$$
The first inequality follows by pairing points reflected about the logarithmic midpoint, using convexity to bound the sum of their values and the arithmetic-harmonic mean inequality. The second follows by integrating $1/t$ or using $\log x\ge2(x-1)/(x+1)$ for $x\ge1$. With $u_j=(760+31j)/1000$, the upward numerators of $G$ at denominator $10^6$ are

~~~text
15732744 14851102 14198789 13744055 13462886 13337269
13468246 13880161 14412948 15082990 16266065
~~~

The integer calculation bounds the squares in (6)–(7), then uses upward-rounded rows in (8). In (13) the ten downward numerators at denominator $10^8$ sum to 2408612, again sufficient. For the short interval $[0.921,0.923]$, $B=0.092$, both checks give $G<40/3$ throughout. Take $u_+=0.923$ and $u(t)=u_+\exp(-40t/3)$ for the second version of (1). At $s=0$ this reduces to the product estimate directly.

Run

~~~sh
python3 -B scripts/wilson_excitation_flow.py --write
~~~

The [record](data/wilson_excitation_flow.json) includes all 310 intervals. The [Lean checks](scripts/CheckWilsonExcitationFlow.lean) cover the scalar gates, local differential inequality, two finite comparisons and some arithmetic used in the Fisher comparison. They do not formalize the Hilbert space construction, transfer dynamics or the operator limit.

## 7. Continuous time with the spatial lattice retained

Let $g=6-160d/3>0$ and use
$$
 A_t=e^{tdV/2} e^{-tH_0}e^{tdV/2},\qquad t>0 .
$$
Its kinetic factor is a product with $\kappa=e^{-3t/2}$. The short estimate for $s=td$ applies for all sufficiently small $t$ and gives a ratio of the second eigenvalue to the first at most $e^{-gt}$. Here all eigenvalues are nonnegative. Denote the two lowest levels of $(I-A_t)/t$ by $b_0(t),b_1(t)$.

For clarity, convergence of these two levels follows directly on every fixed finite torus. Put $M_t=e^{tdV/2}$ and $f_t(E)=(1-e^{-tE})/t$. The form on a unit vector $\psi$ is
$$
        \langle M_t\psi,f_t(H_0)M_t\psi\rangle+
                  \langle\psi,(I-M_t^2)\psi\rangle/t .
$$
The second operator tends in norm to $-dV$. The first term tends to the kinetic form on the form domain by monotone convergence and $\|f_t(H_0)^{1/2}(M_t-I)\|=O(\sqrt t)$. The min-max principle on the span of the first one or two eigenvectors of $H$ gives $\limsup b_i(t)\le E_i$. Conversely, normalized lowest vectors with these bounded form values have kinetic tails for $M_t\psi$ of squared norm at most $C/f_t(R)$ above energy $R>0$. The low spectral projections of $H_0$ have finite rank. Taking $t\downarrow0$ and then $R\to\infty$ therefore gives convergent subsequences of the two orthonormal vectors, since $\|M_t-I\|\to0$. Apply the form lower bound on every finite kinetic spectral projection to each fixed linear combination of the vectors, then let the projection increase to the identity. The limiting subspace and min-max give the reverse bound for each $i$.

Finally
$$
      b_1(t)-b_0(t)\ \ge\
             (1-t b_0(t))(1-e^{-gt})/t\ \longrightarrow\ g
$$
in the sense that the right side tends to $g$. This proves (3). The conclusion uses no assumption about how a finite-volume spatial gap behaves as the spatial mesh is refined.
