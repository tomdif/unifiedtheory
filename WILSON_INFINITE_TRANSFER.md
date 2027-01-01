# Local observables and the infinite-volume Wilson transfer

26 December 2026 (New York) · Proof for review · [Arithmetic](scripts/wilson_infinite_transfer.py) · [Checks](UnifiedTheory/Audit/WilsonInfiniteTransfer.lean)

## 1. From a thermal estimate to a nontrivial lattice theory

This note separates the infinite-volume inference from the work to bound a finite-cube integral. In four-dimensional Wilson $SU(2)$ put $\tau(U)=\operatorname{Tr}(U)/2$ and weight a face by $\exp(b\tau(U_p))$. We use integer translations and fixed lattice spacing throughout.

Consider a weak local limit of the periodic laws on a sequence of even $L^4$ cubes tending to infinity. There exists at least one such limit by compactness of the link configuration space and diagonal extraction. Each is gauge invariant, translation and lattice reflection invariant, and satisfies the local Gibbs equations by continuity of the finite-region specifications. At $b=51/50$ use the conclusion of [the parallel contact estimate](WILSON_PARALLEL_CONTACTS.md) as input. We get the following consequences for every such limit.

1. Bounded local observables $F,G$ on two time strips with $k$ intervening time steps have connected correlation bounded in absolute value by $\|F\|_\infty\|G\|_\infty e^{-.0267 k}$. The same statement holds along each coordinate.
2. On the gauge-invariant positive-time reflection Hilbert space, translation by one step defines an injective positive contraction $V$. The lattice Hamiltonian $-\log V$ has a simple vacuum and no spectrum in $(0,.0267)$. The positive spectrum is nonempty. In fact its infimum is less than 22.
3. For the plaquette observable $A=\tau(U_p)$ on a spatial face at time zero, centered by its expectation, its positive-energy spectral measure $\nu$ satisfies
$$
        \nu((0,\infty))\ge\frac{3}{(4+6b)(3+12b)},\qquad
        \int e^E\,d\nu(E)\le6^{10}.                                  \tag{1}
$$

The new local estimate in §§4–5 controls **inverse** transfer on the range needed for reconstruction. It avoids a volume-dependent loss in undoing a time step. It works on the finite spatial lattices for every $b\ge1$, with constants independent of $b$ for fixed polynomial data. The decay rate in the first two conclusions uses the earlier fourth-moment argument at one coefficient. There is no assertion here of a gap after removing the lattice regulator.

## 2. Transfers with and without gauge projection

Use product Haar measure on a spatial section of the finite torus. Let $M$ multiply by the square root of the spatial weight, and let $K$ be the product of the single-link convolutions with probability density
$$
        k_b(u)=e^{b\tau(u)}/Z(b),\qquad Z(b)=2I_1(b)/b.
$$
The spectrum of one convolution on degree $j$ is $c_j=I_{j+1}(b)/I_1(b)>0$ by character integration. It is trace class by the Bessel series. $K$ commutes with the spatial gauge action by centrality. Denote the gauge projection by $P$. Integrating the temporal links gives $M K P M$. Indeed the temporal links act as a spatial gauge transformation of the next slice. Up to a common scalar this is unitarily equivalent to [the transfer in magnetic probability](WILSON_MAGNETIC_ROWS.md#2-use-the-second-singular-value-once-more) by multiplying by the square root of its density.

Write $\ell$ for the norm of $M K M$. Its top eigenvector $\psi$ is strictly positive, simple and invariant under spatial gauge transformations. For example the compact positive operator has strictly positive continuous kernel, so taking absolute value strictly increases the quadratic form of a real vector changing sign. This proves simplicity and gives a strictly positive representative from the eigenvalue equation. The positive normalized representative is fixed by the gauge action. Thus
$$
        S=M K M/\ell,\qquad H=S P=P S
$$
both have norm one and vacuum $\psi$. Here $H$ is the normalized physical **transfer**. It vanishes on the gauge complement. The thermal trace above the vacuum is $\operatorname{Tr} H^n-1=U(n;L^3)$. All normalization constants cancel from expectations.

For a bounded observable $F$ supported on the strip of vertices from time zero to time $r$, write $B_F$ for the strip integral from the first spatial configuration to the last. Include half the magnetic weight on each boundary, all intervening spatial weights, the normalized temporal terms and the factor $\ell^{-r}$. For $r=0$ use multiplication. At $r>0$ the kernel is dominated in modulus by $\|F\|_\infty H^r$ pointwise. Consequently $\|B_F\|\le\|F\|_\infty$, by testing on absolute values in the bilinear form. Enlarging the strip on the right multiplies $B_F$ by a power of $H$, without changing $B_F\psi$. Products of strips are operator compositions with the appropriate powers of $H$ in the intervening gaps. This includes strips sharing a boundary slice.

## 3. Passing to infinite volume

For clarity assume just
$$
        U(n;L^3)\le e^{-g n} \quad(n\ge200,\ L\le2n,\ L\ge6)          \tag{2}
$$
with $g>0$. Taking $n$ to infinity at fixed $L$ shows $\|H-\Pi\|\le e^{-g}$ with $\Pi=|\psi\rangle\langle\psi|$. If $j$ is fixed then $\|H^{L-j}-\Pi\|_1=U(L-j;L^3)\to0$ by (2), where the norm here is trace norm. For any fixed strips, taking the normalized periodic trace therefore gives
$$
 \begin{aligned}
    \langle F\rangle &=\lim_{L\to\infty}\langle\psi,B_F\psi\rangle,\\
    \langle F\,\mathcal T^{r+k}G\rangle
       &=\lim_{L\to\infty}\langle\psi,B_F H^k B_G\psi\rangle .
 \end{aligned}
$$
Limits are on the chosen subsequence and $\mathcal T$ translates a function to later times. First use continuous local observables. Replacing $H^k$ by $H^k-\Pi$ in the second line gives exactly the connected expression, proving conclusion 1 including $k=0$. Bounded local functions follow by bounded approximation in the limiting finite-dimensional marginal laws. Equivalently these local laws have uniformly bounded conditional densities on each finite link set.

For site reflection $\theta$ at zero include complex conjugation and the reversal of reflected directed links. Its strip operator is the adjoint. For gauge-invariant positive-time $F,G$ the same argument gives
$$
       \langle(\theta F)\,\mathcal T^k G\rangle
           =\lim_{L\to\infty}\langle B_F\psi,H^k B_G\psi\rangle .        \tag{3}
$$
In particular this is reflection positive at $k=0$. Quotient by the null space and complete, writing $[F]$ for the class of $F$ and $\Omega=[1]$. The one-step shift has norm at most one by (3) at $k=2$ and time-translation invariance. Its form is positive and symmetric at $k=1$. It extends to $V$ with $V\Omega=\Omega$. After centering, the bound $H\le\Pi+e^{-g}(1-\Pi)$ gives $V\le e^{-g}$ on $\Omega^\perp$ and hence uniqueness of the vacuum in this Hilbert space. This argument does not require uniqueness among all Gibbs measures.

There are two separate questions left. The transfer could in principle have a kernel, and a centered local vector could have all its measure there. The next two sections address both points.

## 4. Removing electric convolutions at finitely many links

For a set $A_0$ of $s$ spatial links use $K_{A_0}$ for the convolution on those links and $K_o$ for the product on the complement, identities on the other coordinates understood. For spatial periods at least six we claim
$$
         \boxed{\displaystyle
             \|M K_o M\|\le 6^{3s/2}\,\|M K M\|.}                      \tag{4}
$$
Only that a spatial link occurs in four spatial plaquettes, once in each, is needed here. In particular the factor has no dependence on the total number of links.

The left operator acts separately at each fixed assignment $a$ of the $s$ links. Its norm is the maximum of the fiber norms, by continuity on a compact set with Haar measure of full support. Take any fiber and a nonnegative unit vector $h$ of the remaining links. Around $a$ use configurations $a_i u_i$ at one endpoint and $a_i v_i$ at the other. Use as a test vector at the first configuration the value $h$ times
$$
             \phi(u)=\exp\big(-3b\sum_i(1-\tau(u_i))\big)
$$
and the same prescription at the second. In the integral independently replace any $u_i,v_i$ by its inverse and average over those signs. The test factors are unchanged. The mean of $u_i,u_i^{-1}$ is $\tau(u_i)I$. Thus on any spatial face the average of the plaquette trace in the exponent is its value at $a$ multiplied by the product of the corresponding $\tau(u_i)$, and similarly for $v$. The decrease is at most the sum of $1-\tau(u_i)$ on that face, by telescoping a product of numbers of modulus at most one. Each magnetic half contributes at worst $-2b\sum_i(1-\tau(u_i))$ relative to the corresponding fiber. The mean electric trace on link $i$ is $\tau(u_i)\tau(v_i)$ and costs at most the two deficits there relative to one.

By Jensen on the full exponential, the quadratic form of $M K M$ on this test vector is at least the fiber quadratic form times
$$
             (e^b/Z(b))^s \big(\int\phi^2\big)^2.
$$
The nonnegativity of $h$ is used here. Dividing by the squared test norm gives a factor $[e^{-5b}Z(6b)/Z(b)]^s$. This is at least $6^{-3s/2}$. Indeed $b^{3/2}e^{-b}Z(b)$ is increasing by the radial change $t=\sqrt{2b(1-\tau)}$, which gives the integral
$$
         \frac{2}{\pi}\int_0^{2\sqrt b} e^{-t^2/2} t^2
                   \sqrt{1-t^2/(4b)}\,dt .
$$
Taking the supremum over the fibers proves (4), since the positive convolution kernel allows nonnegative vector tests.


## 5. An inverse moment for every local polynomial

Let $f$ be a polynomial on $A_0$, acting by multiplication. Denote by $P_x$ the harmonic projection there with label vector $x=(x_i)$, and by $d_x=\prod_i c_{x_i}$ the convolution eigenvalue. Choose the set $I_y$ of input labels that can reach an output $y$ on multiplication by $f$. If the link degrees of $f$ are at most $D_i$, it suffices to take $|x_i-y_i|\le D_i$ by the $SU(2)$ tensor product rule. For example multiplication by a fundamental entry shifts the degree by exactly one, up or down. Put
$$
           C_f^2=\sup_y \sum_{x\in I_y}d_x^2/d_y .
$$
Cauchy–Schwarz on the contributions into each output gives
$$
 \begin{aligned}
  \|K_{A_0}^{-1/2} f K_{A_0} h\|^2
      &\le C_f^2\sum_{x,y}\|P_y f P_x h\|^2
       \le C_f^2\|f\|_\infty^2\|h\|^2 .
 \end{aligned}                                                       \tag{5}
$$
This first holds on finite expansions. Bounded extension gives the same formula on every vector by closedness of the inverse square root.

Here $C_f$ is finite uniformly for $b\ge1$. Write $r_j=I_{j+1}(b)/I_j(b)$. Then $0<r_j<1$ by the tilted spherical mean and
$$
      1/r_j=2(j+1)/b+r_{j+1}
$$
by the Bessel recurrence. In one coordinate with degree bound $D$ this gives
$$
  c_k^2/c_l\le c_k\prod_{i=1}^D(1+2(k+i+1)/b)
       \quad(|k-l|\le D).
$$
The ratio of successive majorants is at most $\frac{b}{2(k+2)}(1+\frac{D}{k+2})$ and therefore at most one from $k\ge b+D$. Before and including $\lceil b+D\rceil$ the majorant is at most $(7+4D)^D$. Each sum has at most $2D+1$ terms per coordinate. When the shifts are just $+1,-1$ we have the better bound six for this sum. Indeed $c_k^2/c_{k-1}\le1$ and
$$
 c_k^2/c_{k+1}\le c_k(1+2(k+2)/b)
 \le \begin{cases}5 &k=0,\\
                1+(k+2)/(k+1)&k\ge1
     \end{cases}
$$
by $c_k\le1$ and $c_k\le b/(2(k+1))$ at $k\ge1$.

Put $D_*=M K^{1/2}/\sqrt\ell$, so $D_*D_*^*=S$. Equations (4)–(5) give the factorization
$$
      f S=D_* B,\qquad
      B=(K_{A_0}^{-1/2} f K_{A_0})K_o^{1/2} M/\sqrt\ell,\qquad
      \|B\|\le6^{3s/4} C_f\|f\|_\infty.                              \tag{6}
$$
In particular for any two vectors $v,h$ one has
$$
      |\langle v,f S h\rangle|
         \le6^{3s/4} C_f\|f\|_\infty \|S^{1/2}v\|\,\|h\|.
$$
The use of the unprojected $S$ allows individual intermediate factors with no gauge invariance.

Consider a gauge-invariant local polynomial $F$ on a strip of fixed length $r$. In $B_F\psi$ we may set the temporal links of the open strip to one by spatial gauge changes on successive slices starting with the identity on the initial slice. The final vector is invariant and the new spatial variables have the same Haar differentials. This leaves integrations by $S$ on the interior steps. With temporal links set to one, expand $F$ in a finite sum of products $\prod_{i=0}^r f_i$ of polynomials on the individual slices. The resulting vectors are
$$
           f_0 S f_1 S \cdots S f_r\psi .
$$
For $r=0$ use $S\psi=\psi$. Applying (6) to the initial step and using $\|S\|\le1$ later yields
$$
      |\langle v,B_F\psi\rangle|\le C(F)\|H^{1/2}v\|                  \tag{7}
$$
for every invariant $v$. The constant depends only on the given finite expansion, uniformly in spatial size and $b\ge1$. The left vector to use in (3), $v=B_G\psi$, is invariant for gauge-invariant $G$ by a gauge change on its initial slice.

It follows that $|\langle [G],[F]\rangle|\le C(F)\|V^{1/2}[G]\|$. This extends by continuity to every test vector. Thus $[F]$ is in the range of $V^{1/2}$ with a preimage of norm at most $C(F)$, by the bounded functional on that range and the Riesz theorem. The classes of gauge-invariant local polynomials are dense. One can approximate continuous functions of finitely many links uniformly by matrix polynomials and average over the gauge group at their vertices. Averaging preserves finite polynomial degree, and uniform approximation implies convergence in the reflection norm. Hence the kernel of $V$ is zero. The spectral calculus defines $-\log V$ on a dense domain. In particular for $A$ in (1), $s=4$, $\|A\|_\infty=1$, $C_A\le6^2$, so (7) uses $C(A)=6^5$. Projection away from the invariant unit vector commutes with $V$, proving the second inequality in (1).

## 6. A positive-energy state

Condition on all links except one in the spatial face of $A$. Its conditional distribution on $S^3$ is proportional to $\exp(h X)$ for a coordinate $X$, with $0\le h\le 6b$ from the six incident faces. Conditionally $A$ is a unit linear functional of the link quaternion. The transverse variance is $\mathbb E(1-X^2)/3=c_1(h)/h$, with value $1/4$ at zero. This follows by integration by parts with weight $e^{hx}\sqrt{1-x^2}$. The same operation with $X-\mathbb EX$ gives
$$
 \mathbb E(1-X^2)
    =\operatorname{Cov}\big(X,\,3X-h(1-X^2)\big)
    \le(3+2h)\operatorname{Var}X ,
$$
by the Lipschitz constant, using two independent copies. Since $c_1(h)/h\ge1/(4+h)$ by the recurrence, all covariance eigenvalues are at least $3/((4+h)(3+2h))$. Averaging conditional variance gives the first inequality of (1) because reflection fixes the spatial face. The centered class is orthogonal to the vacuum. At $b=51/50$,
$$
     6^{10}(4+6b)(3+12b)/3 < e^{22}.
$$
Consequently its spectral measure has positive mass below energy 22. This proves the nontriviality and the stated lattice upper bound. The first two conclusions use (2), while the finite-volume comparison (4)–(7) and the local variance estimate do not require any smallness of a thermal trace.


### Checks and limitations

~~~sh
python3 -B scripts/wilson_infinite_transfer.py
~~~

The [record](data/wilson_infinite_transfer.json) checks the final comparison at 160 and 256 bits and samples the bounds on the radial factor, the variance and the adjacent shifts. The uniform claims use the analytical inequalities above. The [13 Lean checks](UnifiedTheory/Audit/WilsonInfiniteTransfer.lean) cover individual scalar and finite-product steps. The existence of a lattice state with a transfer gap does not construct the nontrivial four-dimensional continuum theory. In particular (6) is independent of volume but can be exponential in the size of a growing support.
