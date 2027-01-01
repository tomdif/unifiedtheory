# Conditioning thermal columns when zero energy is degenerate

26 December 2026 · Conditional proof for review · [Spatial tails](WILSON_MOMENTUM_PARALLELOGRAM.md) · [Reflected approximations](WILSON_ADJACENT_READINGS.md) · [Momentum cells](WILSON_OCCUPIED_MOMENTA.md)

## 1. A projected word

We will transfer a selection of thermal columns to a **positive operator commuting with spacetime symmetries**. This permits momentum tests without assuming clustering in a single vacuum. There are two issues. Projection onto energy zero must get rid of the distinguished direction of the transfer. The weighting of columns can depend on the cutoff and need not itself be symmetric.

Use a smooth, Euclidean covariant hierarchy of Schwinger functions off all coincidences, with the usual tensor label transformations, reflection positivity, and a separable positive-time reconstruction. Write $[F]$ for a point word vector, $\theta$ for time reflection with conjugation, $S$ for the expectation, $H,\mathbf P$ for the generators, and $U(t,x)=e^{-tH+i\mathbf P\cdot x}$ for $t\ge0$. Assume $H\ge|\mathbf P|$ and the usual compatibility of $U$ with translation of positive-time words. The scalar product is linear on the right. We assume strict positive-time words span a dense subspace. Point vectors at distinct points with a tie in time are obtained by continuity of the norm from the reflected kernels. This uses positive distance from the reflection plane. In particular simultaneous rotations of positive words give smooth vector-valued functions as long as the words stay strictly positive. For this last assertion differentiate the scalar product kernel in its two arguments. Mixed differences of order $j,j$ give the norm comparison for the $j$th difference quotients, which are Cauchy by smoothness.

Let $P_0$ be the projection onto $\ker H$. For an arbitrary word at distinct Euclidean points set
$$
                 h(F)=P_0[\tau_T F]
$$
after translating the whole word sufficiently far into positive time. This is independent of $T$ and of all ordinary Euclidean translations because $\mathbf P=0$ on $\ker H$. The word is allowed to be a linear combination. No restriction on the dimension of $\ker H$ is made.

**Lemma.** $h(RF)=h(F)$ for every proper Euclidean rotation $R$, with all labels rotated along with the word.

For a unit vector $d$ with positive time component the limit
$$
          L(F,G)=\lim_{a\to\infty} S(F\,\tau_{ad}G)
                           =\langle h(\theta F),h(G)\rangle           \tag{1}
$$
does not depend on $d$. Indeed after fixed translations into the respective halves, $e^{-tH+i\mathbf P\cdot x}$ tends strongly to $P_0$ as $t\to\infty$, uniformly in $x$ on each vector. By Euclidean covariance the limit is constant on **each** open hemisphere of directions, taking any rotated time axis. The constants agree by overlap, including opposite hemispheres by using an intermediate one. Thus $L$ is invariant under simultaneous rotations.

For a rotation $R_r$ by angle $r$ in a time-space plane, $\theta R_r=R_{-r}\theta$. Hence
$$
       \langle h(R_r F),h(G)\rangle=L(\theta F,R_r G)
                                     =\langle h(F),h(R_r G)\rangle.  \tag{2}
$$
The map on the span of projected words is well defined, since a null relation is sent to a vector in the span orthogonal to the span. It is symmetric and positive there, being the square of the symmetric half-angle map. At rational multiples of $2\pi$ the orbit of a vector is finite. On its finite-dimensional span this positive operator has finite order and must equal the identity. Continuity gives the assertion for all angles. These plane rotations generate the proper rotation group. This proof uses no uniqueness of the invariant vector.

## 2. The rotations on the unprojected vectors

We give the continuation needed later so the symmetry required of a conditional form is explicit. Write $f(r)=[R_r F]$ for a positive word and real $r$ in an open interval about zero small enough for positivity. Locally
$$
       \langle f(r),g(t)\rangle=C_{FG}(r+t),\qquad
       C_{FG}(u)=S((\theta F)R_u G).
$$
For a single word, restrict the angle interval so all sums are valid. Then $C_{FF}^{(2n)}(2r)=\|f^{(n)}(r)\|^2\ge0$. Taylor's formula to order $2n+1$ at $2r$, applied at both $2r\pm\delta$ within this range, gives
$$
 \frac{\delta^{2n}}{(2n)!}\|f^{(n)}(r)\|^2\le
       \tfrac12(C_{FF}(2r+\delta)+C_{FF}(2r-\delta)).
$$
The even remainders have the needed sign. On smaller compact intervals this bounds the norms of the derivatives by $C n!(2/\delta)^n$. The Taylor remainder proves vector analyticity there.

In a complex neighborhood the identity
$\|f^{(n)}(z)\|^2=C_{FF}^{(2n)}(2\Re z)$ follows by complexifying the two real arguments separately, conjugating the first. It persists by real analytic continuation. The same derivative bounds now hold independently of the imaginary part as long as the real part stays in a smaller interval. This gives continuation throughout a vertical strip about the imaginary axis. In detail one can use disks with a common radius on a fixed smaller interval of real parts, extend by Taylor series in successive vertical steps of less than half that radius, and use uniqueness on overlaps. The derivatives and norms in each new disk obey the identity by continuation. Taking the strip still narrower if necessary keeps the double angles inside the real interval for $C$.

For a pair of words the identities near zero continue along the imaginary axes:
$$
 \langle f(iy),g(iy)\rangle=\langle f(0),g(0)\rangle,\qquad
 \langle f(iy),g(0)\rangle=\langle f(0),g(-iy)\rangle.
$$
For example analytically continue the simultaneous imaginary shift of both arguments, which preserves the sum after conjugation of the first. Thus $V_y f(0)=f(iy)$ extends by density to a unitary with inverse $V_{-y}$. The same simultaneous shift gives the group law and continuity follows first on the word vectors.

These unitaries act as boosts. Use the sign of $R_r$ for which a translation $(t,x_a)$ becomes $(t\cos r-x_a\sin r,x_a\cos r+t\sin r)$. The identity expressing rotation of a translated positive word holds at small real $r$ for any $t>0,x$. Continue to $r=iy$ to obtain
$$
 V_y U(t,x)V_y^*=
 \exp\left(-t(H\cosh y+\mathbf P_a\sinh y)
        +i x_a(\mathbf P_a\cosh y+H\sinh y)
        +i\sum_{b\ne a}x_b\mathbf P_b\right).                         \tag{3}
$$
Indeed the rotated complex translation has real time part $t\cosh y$ and imaginary spatial part of norm $t|\sinh y|$ on this line. The cone bound makes the translation operator holomorphic in a neighborhood of every point there. This suffices for continuation of the identity along the line. Equation (3) gives covariance of the joint resolution by uniqueness of the joint transforms.

Consequently a bounded operator $D$ satisfying
$$
            \langle f(r),Dg(0)\rangle=\langle f(0),Dg(r)\rangle          \tag{4}
$$
for every pair of positive words at small real angles commutes with each $V_y$. In continuing (4) remember to conjugate the angle in the first slot. This gives $V_{-y}^*D=DV_y$.


## 3. Arbitrary weights on transfer columns

Use the simultaneous transfer basis and thermal probabilities $p_j$ of [the column calculation](WILSON_THERMAL_COLUMNS.md). Let $a_j\in[0,1]$ be any numbers, chosen independently of the test words. They may vary freely with the mesh and period. For a slab of $w$ ticks with insertion $A(L)$ define
$$
                    \ell_j(L)=\lambda_j^{-w} A(L)_{jj}.
$$
Any free padding cancels out. This diagonal is invariant under all lattice translations of the reading, using a translated slab if needed. For two positive words $F,G$ place their near boundaries at the same plane, with the first reflected across it. With the usual half weights,
$$
 \ell_j((\theta F)G)=
          \sum_i \overline{A(F)_{ij}} A(G)_{ij}
                                  \lambda_j^{-w_F-w_G}.              \tag{5}
$$
This is a positive form for each $j$. A fixed small physical padding is possible for positive-time words. Use the opposite orientation of the slab insertion if necessary so the row index lies at the near boundary.

For passage to the limit use the generic placement averages and separated-product hypotheses of [the adjacent reading argument §§1 and 4](WILSON_ADJACENT_READINGS.md#4-dealing-with-tied-coordinates). Equivalently, require the following directly for a dense set of positive point words, with lengths and placements first fixed. Take the ordered limits, followed by the auxiliary limit on the averages. The ordinary pairings converge to the stated Schwinger functions. For any finite linear combination $L$ of pair words $(\theta F)G$, the reflected product of $L$ with itself across any fixed sufficiently large integer gap converges to the corresponding Schwinger value. Both assertions apply to cross terms between the chosen readings as well. Section 4 of the adjacent reading argument gives this for words with strictly separated times, also when an array entry occurs twice or more in an expansion since the repeated choices occupy fraction $O(1/n)$. The same applies to the identity. Include integer translates of the underlying positive words.

For such $L$ the key estimate is
$$
         \limsup_{n,P,D_{\rm tick}} \mathbb E_p|\ell_j(L)|^2
                                  \le \|h(L)\|^2 .                  \tag{6}
$$
Here $D_{\rm tick}$ denotes fine ticks per physical unit and $n$ the optional array size. To see this, pad to a common slab with an integer physical width and shift the whole word by an integer so it is positive. The diagonal contribution to the reflected trace
$$
      \frac{\operatorname{Tr} A(L)^* K^u A(L)K^{s-2w-u}}{z(s)}
$$
is the desired mean square for every admissible gap $u$. All other spectral terms are nonnegative, without a symmetry assumption on $A(L)$. Take the limits at fixed large physical gap, then send the gap to infinity. The limiting form tends to $\|h(L)\|^2$ by the spectral theorem. For a sum use one common origin and upper width throughout. No decay of the part in $\ker H$ is needed.

Take subsequential limits of the conditioned pairings $\mathbb E_p a_j\ell_j((\theta F)G)$. On any countable dense family and the required countably many shifts and coefficient combinations this is ordinary diagonal extraction of bounded complex numbers. Denote the result by $b(F,G)$. From (5), $0\le b(F,F)\le\|[F]\|^2$, so it has the form
$$
                    b(F,G)=\langle [F],D_a[G]\rangle,\quad
                             0\le D_a\le I.                          \tag{7}
$$
More precisely, for every finite sum $L=\sum c_{FG}(\theta F)G$,
$$
       \left|\sum c_{FG} b(F,G)\right|
             \le (\limsup\mathbb E_p a_j^2)^{1/2}\|h(L)\|.             \tag{8}
$$
This follows by Cauchy-Schwarz and (6). Thus $b$ depends linearly on the projected composite through a **single bounded functional**. Extend from the dense point words to all strictly positive point placements by continuity of $[F]$ and $h((\theta F)G)$ in their respective norms. One can take the original countable family closed under the needed integer shifts, dense in all real placements and including dense choices of labels.

Since $h$ is translation invariant, (8) gives the same conditioned form after a common spatial translation, and after transferring any positive time shift from one slot to the other. Consequently $D_a$ commutes with spatial translations and the heat semigroup. By §1,
$$
       h((\theta R_r F)G)=h((\theta F)R_r G)
$$
for small real angles. Thus (4) holds and $D_a$ also commutes with boosts. This is stronger than invariance of the individual scalar thermal expectations under integer translations.

## 4. Families indexed by a second momentum

Let $\chi_j(k)\in[0,1]$ be measurable on a fixed three-torus with probability Haar measure $dk$, with cutoff and box dependence allowed. Use weights $a_j=\int a(k)\chi_j(k)\,dk$ for continuous $0\le a\le1$. On a further common extraction there is a weakly measurable field of positive contractions $D(k)$ such that
$$
            D_a=\int a(k)D(k)\,dk.                                   \tag{9}
$$
Almost every $D(k)$ commutes with translations and boosts. Indeed extract first on a countable uniformly dense rational algebra of real tests, extending the integral linearly to signed tests. For positive $a$ we have the stronger $0\le D_a\le(\int a) I$ by (5). Uniform approximation gives the result for continuous tests. On each vector of a countable rational complex dense space the resulting scalar measure has a density between zero and the squared vector norm, by domination. Use polarization and discard a common null set to preserve all form identities and inequalities, then extend by continuity on the space. This gives (9). Test the commutation identities on countable dense vectors and countable dense parameter sets. Use uniqueness of scalar densities and strong continuity to conclude. If all the $\chi$ vanish off a shrinking neighborhood of a fixed closed set, $D(k)$ vanishes almost everywhere off that set. In particular the construction applies to arbitrary moving sets of empty momentum cells.

For the identity word, $\langle\Omega,D_a\Omega\rangle=\lim\mathbb E_p a_j$. If the zero-energy space is one dimensional, (8) and (1) give $D_a=(\lim\mathbb E_p a_j) I$. In several vacua no such scalar assertion has been used. A nonzero operator with a null space may arise, and a lower bound on its vacuum expectation alone need not rule out light states in that null space.

