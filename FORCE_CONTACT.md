# A loop can measure a step without a zero

18 December 2026 · UnifiedTheory · [Reproduction program](scripts/force_contact.py) · [Data](data/force_contact.json) · [Earlier winding exchange](WINDING_SELECTOR.md)

**Main result.** The last construction set the contact at an isotropic site to identity. Here the same loop signal follows from a single response law on every edge. All site shapes can be anisotropic. In the second family every contact has a nonzero winding order. The loop records the **change** of order. Two outer contacts of order one and two inner contacts of order two work just as well for the angle as orders zero and one.

The derivation uses the mixed second derivative of the existing real overlap energy. Its strongest angular harmonic switches at computable products of radii. A smooth contact with two measurement settings gives the exact selection on separated bands. A different, analytic averaging procedure loses amplitude at finite depth. Its cost can be measured.

**What remains supplied.** We use a repeated pattern of reference shapes, a bounded region for the moving shapes, a static bend during each auxiliary trace, the frame-following radial kinetic prescription, and a coupling that reads a particular feature of the response. The old overlap does not force this choice or stabilize those bands. The earlier proof that the bare scalar energy favors collapse still applies. The time limit below keeps the spatial lattice fixed.

## 1 · Using the new mirror experiment in the other workstream

This uses the [mirror extension of the Clock project, commit f672f54](https://github.com/tomdif/the-clock-with-one-button/blob/f672f54d99beedf52b14d05debb010e8246a0609/README.md#L25), added after the short film. Its [Lean theorem about a mirror on an infinite chain](https://github.com/tomdif/the-clock-with-one-button/blob/f672f54d99beedf52b14d05debb010e8246a0609/chain/Chain.lean#L1616) is particularly useful here. A mirror exchanging beads $x,z$ sends a third bead $y$ to $x-y+z$ in any consistent integer chart. No bead needs to be named zero to perform this operation. A marked zero fixes addition and still leaves [two choices for multiplication under the project's recursion axioms](https://github.com/tomdif/the-clock-with-one-button/blob/f672f54d99beedf52b14d05debb010e8246a0609/chain/Chain.lean#L1649).

Take an outer order $b$ and an inner order $a$. To reproduce the same step starting at bead $c$, mirror $b$ by the mirror that exchanges $a$ and $c$. Its output $d$ satisfies
$$
 d-c=a-b .
$$
This is a test on the chain itself. For example, the mirror about bead one carries zero to two. The [new cross-project proof](experiments/clock_flux/ContactStep.lean) imports the actual source and proves the following loop consequence.

For angular labels $z,u,v,w$ in the circle group, a hop of order $m$ from $x$ to $y$ reads $m(x-y)$. Around $z\to u\to v\to w\to z$ use orders $b,a,a,b$. The accumulated angle is
$$
 b(z-u)+a(u-v)+a(v-w)+b(w-z)=(a-b)(u-w).
 \tag{1}
$$
Hence a mirror match gives equal loop phases at fixed outer active directions. Reversing the chain's orientation reverses the signed phase. The [earlier one-meeting test](https://github.com/tomdif/the-clock-with-one-button/blob/f672f54d99beedf52b14d05debb010e8246a0609/chain/Chain.lean#L1414) singles out $|a-b|=1$. If $u=z+\lambda$ and $w=z-\lambda$, a positive step reads $2\lambda$.

More generally, shifting every order on a closed route by the same integer adds a telescoping sum. For fixed angular labels it is exactly a change of the local frame. The mirror result compares **relative steps**. It does not make the physical response strengths invariant under relabeling. Those strengths have a distinguished zero harmonic and a handed scan. A bare unmarked chain also supplies no handedness. In the two-hand energy measurement the complex conjugate loops have the same spectrum.

## 2 · A reason to switch orders

### Start with the force response

Use a common reference metric of determinant one and work in its orthonormal coordinates. Section 3 constructs the reference from the supplied shape path. Write $z_i=r_i e^{i\phi_i}$ in the disk. The shape $S_i$ and its disk coordinate are related by
$$
 (S_i-I)(S_i+I)^{-1}=
 \begin{pmatrix}-\Re z_i&-\Im z_i\\-\Im z_i&\Re z_i\end{pmatrix}.
$$
The [existing Gaussian overlap](SHAPE_CLOCK_CONNECTION.md) is
$$
 h_{ji}=\frac{2}{\sqrt{\det(S_i+S_j)}}=
 \frac{\sqrt{(1-r_i^2)(1-r_j^2)}}{|1-z_i\bar z_j|}.
$$
Use the actual scalar energy $-3\log h_{ji}$. On the two disk tangent planes take the negative mixed energy derivative, in the orthonormal tangent frames $(1-r^2)(\partial_x,\partial_y)/2$, multiplied by $4/3$. This is the [connected response from the marker model, §2](SHAPE_CLOCK_CONNECTION.md) in disk coordinates. Indeed the separate endpoint terms vanish. For ordinary plane variations $v_i,v_j$ the mixed derivative of $-\log|1-z_i\bar z_j|$ is
$$
 \Re\frac{\bar v_j v_i}{(1-z_i\bar z_j)^2}.
$$
Consequently the response matrix is complex multiplication by $C_{ji}=(1-r_i^2)(1-r_j^2)/(1-z_i\bar z_j)^2$. This is a normalized [disk Bergman kernel with exponent two](https://arxiv.org/pdf/math/0508169#page=2). The force derivation here fixes the exponent. In particular this is not the single traveling marker amplitude.

Rotate the source of a test measurement by $\chi$ in the disk, using the same radial convention for the tangent frames. Set $w=z_i\bar z_j=p e^{i\varphi}$, $p=r_i r_j$, $D=(1-r_i^2)(1-r_j^2)$. The scan has Fourier expansion
$$
 C(\chi)=\frac{D}{(1-w e^{i\chi})^2}
 =D\sum_{n\ge0}(n+1)p^n e^{in\varphi}e^{in\chi}.
 \tag{2}
$$
The independent calculation differentiates the **real matrices** using $M=S_i+S_j$ and $\tfrac12(1-r_i^2)(1-r_j^2)\operatorname{tr}(M^{-1}\partial S_j M^{-1}\partial S_i)$ for each matrix entry. In 52 pairs and 192 angles each, the largest matrix discrepancy was below $3.4\,10^{-14}$. The first 24 Fourier coefficients agreed to within $3.4\,10^{-16}$.

### Global maximum over all harmonics

The contact prescription is to take the direction of the largest coefficient. One variational meaning is best fitting a single complex exponential with freely fitted complex amplitude in squared angular error. For a fixed order the least-squares amplitude is the Fourier coefficient. The reduction of squared error is its squared magnitude. This specifies an extra experimental objective.

Write $a_n=(n+1)p^n$. The ratios $a_{n+1}/a_n=p(n+2)/(n+1)$ decrease strictly when $p>0$. The unique winning order is $m$ when $m/(m+1)<p<(m+1)/(m+2)$. At zero only order zero survives. At a threshold the adjacent orders tie. In particular

| Product of radii | Selected order | Unit contact |
|---|---:|---|
| $0\le p<1/2$ | 0 | $1$ |
| $1/2<p<2/3$ | 1 | $e^{i\varphi}$ |
| $2/3<p<3/4$ | 2 | $e^{2i\varphi}$ |

The earlier special assignment at an isotropic site now follows from (2). It persists throughout a neighborhood of that site. At $p=0$ the whole scan is a strictly positive constant, so its zeroth direction is unambiguous. A one-copy response proportional to $(1-we^{i\chi})^{-1}$ would instead have decreasing magnitudes $p^n$ on the entire disk and every contact would be trivial. The observable matters.

There is a limit to any purely two-endpoint construction. Without a common third reference, put a pair of shapes in their own midpoint frame. They are reciprocal and can be simultaneously diagonalized. Reflection symmetry fixes both shapes and conjugates the phase. A covariant rotation in those frames can therefore only be $+I$ or $-I$. Continuity and the positive coincident value give the original [midpoint transport](SHAPE_OSCILLATOR_EXCHANGE.md) on a connected domain. The new experiment uses the surrounding geometry to define a common scan center. Choosing a fresh midpoint on **each hop** would make $w$ real and lose the intended continuously variable phase.

## 3 · A common center without a site at the center

### Two families of shape paths

One link is a cyclic list of $2dN$ five-hop cells, with $d$ a positive integer. Alternate $\sigma=+1,-1$. In a frame to be recovered below, one cell is
$$
 W_\sigma=\sigma t \ \longrightarrow\
 \sigma A e^{i\lambda}\ \longrightarrow\ \sigma B\
 \longrightarrow\ \sigma C e^{-i\lambda}\ \longrightarrow\
 W_\sigma\ \longrightarrow\ W_{-\sigma}.
 \tag{3}
$$
Here $A,B,C$ denote positive radii, $t$ is a common reference radius, and different cells have independent bends and active radii. The endpoints of each link agree at $W_+$. The sites are indexed separately even when their shape values agree. Reverse a link by reversing its path. The contact rule uses the ordered link data, before concatenating different links around a face.

| Family | $A,C$ each | $B$ | $t$ | Orders on the five hops | $d$ |
|---|---|---|---|---|---:|
| Low | .720 to .723 | .725 to .728 | .010 to .100 | 0, 1, 1, 0, 0 | 1 |
| High | .835 to .839 | .841 to .845 | .720 to .754 | 1, 2, 2, 1, 1 | 7 |

The products are $tA,AB,BC,Ct,t^2$. The bounds in the table imply the listed orders by (2). [Lean checks the whole boxes](UnifiedTheory/Audit/ContactBands.lean), including their endpoints. Equation (1) gives $2\lambda$ in both cases through the first four hops. The fifth contact is $+1$ in the low family and $-1$ in the high family. Each link contains an even number of fifth contacts, giving product $+1$. Thus both links read $\exp(2i\sum\lambda)$ with no dependence on any of the active radii. A high-family **single cell with its connector** has the extra half-turn. Dropping it before pairing would give the wrong answer.

### Finding the center, starting from matrices

For determinant-one shapes define the invariant distance by $\cosh d(S,T)=\operatorname{tr}(S^{-1}T)/2$. In disk coordinates the radial distance to the center is $2\operatorname{atanh} r$.

1. On the cyclic list find the positions $i$ where the shapes four hops apart have distance less than .002. In either family precisely the beginning of each four-hop return is detected. For the other positions the compared radial bands are distinct with radial gap at least .002, hence distance at least .004 by the reverse triangle inequality. The test still works if each reported four-hop distance has error strictly below .002.
2. Take the matrices $U,V$ at $i+4,i+5$ for each such position. Their reference is
$$
 M=(U+V)/\sqrt{\det(U+V)} .
$$
In the coordinates of (3) the matrices are reciprocal, so their sum is scalar. Under any common determinant-$\pm1$ coordinate change they transform by congruence and so does $M$. Thus every reference agrees. This midpoint also uniquely maximizes the product $h(U,M)h(M,V)$ by the distance triangle inequality and strict convexity of $\log\cosh(d/2)$.
3. Whiten by $D=M^{-1/2}$, extract the disk coordinates from $D^T S_i D$ by the Cayley formula in §2, and apply the **same** response measurement on all contacts. A different whitening changes only a common orthogonal frame. It preserves the products of radii and preserves or conjugates $w$. Traversal reversal conjugates the link as well.

This uses a repeated motif already present in (3). No marked index, preferred lab axes, or sample with $S=M$ is required. The midpoint lies on the shape manifold and is not occupied by a site. The measurement model does require consistent returns and a common center. The program rejects a collapsed list and another with incompatible centers. Perturbing the inferred center can change the angles. The distance margin by itself protects identification of the return positions only.

### The earlier radial interval is a falsification control

Use a fixed bend of $60^\circ$, $t=.05$, $B=.730$, $C=.754$. Vary $A$ from $.72s$ to $.86s$ with the earlier $s\simeq.917768623$. The first inner contact crosses $AB=1/2$ at $A=1/(2B)\simeq.684932$. The second inner contact stays at order one. The four-hop angle from the strongest component goes from $60^\circ$ to $120^\circ$. There are two separate controls using the [previous prescription](WINDING_SELECTOR.md). With its original $t=0$ pin the angle stays at $120^\circ$. With the same nonzero $t=.05$ as the new test, all four sites count as active under the previous rule and its loop angle is zero. The new law agrees with the pinned angle only on the appropriate side of this switch. The experimental sweep holds the scan center fixed. It tests the contact beyond the bands used for the calibrated lattice.

## 4 · Two measurements suffice and the loss at a switch matters

The hard choice of a maximum is singular where two orders tie. For an exact readout on the separated families there is also a smooth, bounded alternative. It is a specific additional constitutive law.

Take the complex responses $C_+=C(0)$ and $C_-=C(\pi)$ reconstructed from the two real matrices. Recover
$$
 u=\sqrt{C_+/C_-},\qquad w=\frac{u-1}{u+1}.
 \tag{4}
$$
The principal root is unambiguous because $u=(1+w)/(1-w)$ has positive real part for $|w|<1$. The common amplitude cancels. This procedure uses the model (2). Two arbitrary measurements could not determine an arbitrary Fourier series.

Define $H(y)=0$ for $y\le0$, $H(y)=\exp(-1/y)$ otherwise. With $\eta=1/20$ set
$$
 S(x)=\frac{H(1+x/\eta)}{H(1+x/\eta)+H(1-x/\eta)},\qquad
 s_0=1,\qquad s_n=S((n+1)^2|w|^2-n^2)\quad(n\ge1).
$$
These are softened comparisons of adjacent squared amplitudes, after canceling $p^{2n-2}$. Define the actual contact
$$
 B(w)=\sum_{n\ge0}(s_n-s_{n+1})(w/|w|)^n,\qquad B(0)=1.
 \tag{5}
$$
On every compact subdisk the sum is finite. With $W_n=(n+1)^2p^2-n^2$, if $W_{n+1}\ge-\eta$ then $W_n>\eta$ for $n\ge1$. This follows by substituting the lower bound on $p^2$ or by [the rational inequality](UnifiedTheory/Audit/ContactReadout.lean). Thus the weights are nonnegative and sum to one. At most two consecutive terms are present. The map is smooth throughout the open disk, including a constant neighborhood of zero. It is contractive and is exactly the winning unit character on both families. Only the first three nonconstant comparisons need evaluation there. A real-analytic function constant on an open disk could not do this on a connected disk. The plateau is an intentional nonanalytic choice.

At a tie the contact is the equal mix of the two characters. Its modulus is $|\cos(\varphi/2)|$. At the first switch the $60^\circ$ control above consequently gives **$90^\circ$ total and relative amplitude $\sqrt3/2$**. At relative angle $\pi$ the two contributions cancel completely. This is an amplitude zero, with no phase assignment. Indeed any continuous interpolation between unit characters of different degree must have a zero somewhere on the intervening annulus. Otherwise normalization gives a homotopy of unit circles of unequal degree. Keeping the amplitude reconciles the switch with the obstruction in the earlier study. A detector that restores the magnitude to one by hand would erase a testable consequence.

### Uniform error margin within the bands

Allow independent complex multiplicative errors $1+e_\pm$ in the two responses with $|e_\pm|\le\varepsilon\le .001$. Set $a=\sqrt{(1+e_+)/(1+e_-)}$ on the principal branch. Then $|a-1|\le2\varepsilon/(1-\varepsilon)$ since $|a+1|\ge1$. Both $u$ and $au$ have positive real part. Indeed $|w|<.71$ in the two families, $|\arg u|\le2\arctan(.71)$ and $|\arg a|\le\arcsin\varepsilon$. Thus (4) uses the correct root and
$$
 |\widehat w-w|=\frac{2|u||a-1|}{|au+1||u+1|}
 \le\frac{4\varepsilon}{1-\varepsilon}<.005 .
$$
Even with this error the inferred radii products are respectively in $[0,.080]$, $[.513,.638]$, or $[.697,.714]$ for orders zero, one, two. The rational plateau inequalities hold on the three enlarged intervals. Hence the selected order cannot change. The phase can change by up to $n\arcsin(|\widehat w-w|/p)$ on a nonzero selected order. A guarantee on each order alone is insufficient for an exact long-loop phase.

Relative amplitude here is the modulus of the complex contact in (5). If a detector measures squared amplitude, the corresponding fraction at the first $60^\circ$ tie is $3/4$.

The [readout tests](data/force_contact.json) used 1,920 contacts with independently randomized errors of magnitude .001. No order changed. Maximum observed phase errors were $0.06754^\circ$ or less in the low family and $0.11904^\circ$ or less in the high family. The angular bounds in this sentence round the sample maxima upward. No fixed-noise continuum claim is made.

## 5 · Hamiltonian and absolute calibration

### Laboratory tensors

Let $E_i=(D^T S_i D)^{1/2}D^{-1}$, so $E_i^TE_i=S_i$. Write $R$ for real plane multiplication by $B(w)$. Use
$$
 X=E_j^T R E_i,\qquad Y=E_j^{-1} R E_i^{-T},
 \qquad y_j^TX y_i+\pi_j^TY\pi_i .
 \tag{6}
$$
The position and momentum blocks are both $R$ in the normalized oscillator coordinates. This conserves oscillator number even at zero contact. For unit $B$, $Y=X^{-T}$ recovers the earlier formula. For $|B|<1$ that inverse rule would give the wrong strength and fail at zero. The stated formula is regular. The reverse hop uses the transposes. In either circular hand the hopping is complex scalar multiplication with the appropriate conjugation. Its modulus is bounded by one, so the ring with unit diagonal is positive at $J<1/2$.

The computer tests used 144 cyclic paths after shifts of the starting index, both directions of traversal, and lab congruences including reflections. The largest Frobenius error in the recovered reference was below $8\,10^{-16}$ and the maximum loop discrepancy below $6\,10^{-15}$. In 72 separate quadratic ring checks the largest frequency difference between the lab Hessians and the circle calculation was below $2.2\,10^{-13}$. These tests include the lossy variant in §6.

### Scalar heat trace

Keep $t$ fixed. The two occurrences of each $W_\sigma$ have fixed shape and no kinetic term. The other three radii move independently in their stated boxes with unit Neumann kinetic energy in arclength $2\operatorname{atanh}r$. The common center is fixed throughout that motion. The radial frame connection is zero in the [frame-following convention](MOVING_MARKER_QUANTA.md). All five ideal phases are independent of radius, so the oscillator and scalar operators separate exactly in the chosen coordinates, including when adjacent faces share the link data.

Use uniform bend labels before tracing and retain the old $-3\log h$ cost on **every** hop. Write $D_p(\lambda)=1-2p\cos\lambda+p^2$. Up to terms depending on $t$ only, a cell has scalar potential
$$
 V_\lambda=-3\sum_{r=A,B,C}\log(1-r^2)
     +\frac32\sum_{p=tA,AB,BC,Ct}\log D_p(\lambda).
$$
The connector contributes a constant. Set $Z(\lambda)=\operatorname{Tr}e^{-G_\lambda}$ with $G_\lambda$ the stated scalar operator. Define
$$
 c_j=\frac{\int Z(\lambda)\cos(2j\lambda)\,d\lambda}{\int Z(\lambda)\,d\lambda},
 \qquad \rho=c_1 .
$$
For the high family the extra connector sign cancels in the even number of cells before taking link coefficients. The link has coefficients $b_j=c_{|j|}^{2dN}$.

The [heat-loop argument in the previous note, §4](WINDING_SELECTOR.md) applies with four products. In brief, the reflecting heat paths give a positive mixture of factors
$\exp[-(3/2)\sum_p\int_0^1 \log D_{p(s)}(\lambda)\,ds]$.
Expansion in $\cos\lambda$ has strictly positive coefficients. In each even power the Fourier coefficients at frequencies $2j$ decrease with $j$ by the binomial formula. This gives $1>c_1>c_2>\cdots>0$ and absolute summability. The normalized harmonic at any fixed frequency increases with every product along a fixed path. To see this, write the angular log weight up to a constant as $\sum a_n\cos n\lambda$ with $a_n=3\sum_p\int p(s)^n ds/n$. The derivative in $a_n$ is a covariance of cosines. In two copies $\lambda=x+y,\lambda'=x-y$ the product of cosine differences is $4\sin kx\sin nx\sin ky\sin ny$. Expanding $\exp(2\sum a_j\cos jx\cos jy)$ gives nonnegative multiples of squares of integrals. All series converge uniformly on the compact boxes. Apply the endpoint bounds to each normalized path, then average with its positive normalizing mass. We need no monotonicity of the mixture weights.

### An exact bracket for each family

At either common corner $A=C=a,B=b$, the angular weight is $[D_{ab}D_{at}]^{-3}$. Put $P=ab,Q=at$ and $h(z)=(1-Pz)^3(1-Qz)^3=\sum_{i=0}^6 h_i z^i$. Let $r_k$ denote the normalized Fourier coefficient at frequency $k$ of $1/|h(e^{i\lambda})|^2$. Multiplication by $h$ leaves only nonpositive powers on the circle. Hence
$$
 r_0=1,\qquad \sum_{i=0}^6 h_i r_{|k-i|}=0\quad(1\le k\le6).
$$
The calculation solves this six-by-six system in rational arithmetic with every pivot checked. The required coefficient is $r_2$. All endpoint radii are rational. The bounds in the table are rounded for display. The [exact fractions](data/force_contact.json) were compared after raising to the integer power $d$.

| Family | Upper bound at smallest $t$ | Required $\rho=(10/13)^{1/d}$ | Lower bound at largest $t$ | Estimated matching $t$ |
|---|---:|---:|---:|---:|
| Low | 0.76291623 | 0.76923077 | 0.77713096 | 0.051584893 |
| High | 0.96294613 | 0.96321310 | 0.96431485 | 0.732424198 |

At fixed boxes $t$ changes only bounded potentials continuously. The heat trace is continuous by min-max comparison with the fixed box Laplacian. Thus each family has at least one matching $t$. The numerical values are estimates, with no uniqueness assumption. The program uses tensor cosine bases with two through five modes per radial variable, 128 to 256 bend angles, 20 to 32 quadrature nodes and the full common middle coordinate. At the four-mode fits the independent five-mode evaluations of $\rho^d$ were within $6\,10^{-11}$ of $10/13$. The exact limit uses the exact match. Relative errors in $\rho^d$ must be $o(1/N)$ if the specified time calibration is held fixed.

### Why the same lattice Hamiltonian results

On a fixed finite simple bipartite spatial graph include all simple spatial squares. Supply oscillator rings only on the temporal faces. Count the scalar density of a shared spacetime link once. Set
$$
 \delta=\rho^{2dN}=(10/13)^{2N},\quad x=2g^2\delta^4,\quad
 L=40dN,\quad \alpha=-\log(1-g\sqrt{x}),\quad
 J=1/(2\cosh(\alpha/L)).
$$
The two circular hands have temporal Fourier coefficient
$\mu_n=e^{-|n|\alpha}(1+|n|\tanh\alpha)+O(Le^{-L})$ by the [thermal ring estimate](SHAPE_OSCILLATOR_EXCHANGE.md). The larger $L$ still gives $Le^{-L}=o(x)$. The unit electric term tends to $g^2/2$. For the scalar link,
$\sum_{j\ge2} b_j\le c_2^{2dN-1}\sum_{j\ge2}c_j=o(\delta)$.

These are exactly the two inputs to [the leading-order transfer proof](WINDING_SELECTOR.md) and [the fixed-graph convergence argument](COLLECTIVE_SHAPE_MOTION.md). The nonzero-divergence block costs at least two factors $\delta$. Returning to zero divergence keeps a vertical square term as well as the spatial square shifts. All other closed currents are smaller at order $\delta^4$, including repeated windings by the tail estimate. After the same per-step scalar subtraction $\exp[-2\delta^4(|E|+|P_4|)]$ the transfer powers converge strongly at positive time to the semigroup on conserved fluxes with
$$
 aH=\frac{g^2}{2}\sum_e n_e^2+
      \frac{1}{g^2}\sum_{p\in P_4}(1-\cos\Theta_p).
 \tag{7}
$$
Here $a$ is the spatial spacing, $E$ the edges, $P_4$ the squares and $\Theta_p$ the signed loop angle. The two realizations have the same limiting coefficients. They have different scalar densities and microscopic lengths. In particular one high-family cell per low-family cell would not match this clock.

The [finite square audit](scripts/force_contact.py) uses $g=.83$, $13^4=28,561$ integer flux states **before** imposing the Gauss constraint, and compares $9^4=6,561$ states. The target diagonalizes the limiting single conserved flux through cutoff 24. Ring sampling directly verifies the determinant formula at $N=3,5$. Later rows use that formula.

| $N$ | Low gap | High gap | Limit |
|---:|---:|---:|---:|
| 3 | 2.224435 | 2.223081 | 1.819842 |
| 5 | 1.867372 | 1.867368 | 1.819842 |
| 7 | 1.825608 | 1.825608 | 1.819842 |
| 9 | 1.820548 | 1.820548 | 1.819842 |

At $N=9$ the change of flux cutoff moves either gap by less than $5.5\,10^{-7}$. Their mutual difference of about $1.8\,10^{-7}$ is smaller. These data support convergence and do not resolve a physical difference at that precision. The equal limit follows from the transfer argument.

## 6 · Stress test of an analytic alternative

The plateau in (5) has an engineering cost. It uses a nonlinear decision with flat regions. One might instead repeatedly combine the unsaturated response (2) and let the dominant mode emerge. This section retains the attenuation of that other law. None of its depth requirements apply to the exact plateau contact in the separated families.

### Repeated angular response

Let $T$ act by circle convolution with $C(\chi)$ in normalized angular volume. For integer $s\ge1$ take
$$
 B_s=\frac{\operatorname{Tr}[T(T^*T)^s]}
 {\sqrt{\operatorname{Tr}[(T^*T)^s]\operatorname{Tr}[(T^*T)^{s+1}]}}
 =\frac{\sum a_n^{2s+1}e^{in\varphi}}
 {\sqrt{\sum a_n^{2s}\sum a_n^{2s+2}}}.
 \tag{8}
$$
This uses the Fourier eigenvalues of a convolution. The common $D$ cancels. It is an overlap of two normalized vectors and thus contractive. For $p>0$ equality is impossible at finite $s$, because the sequence of positive magnitudes is not constant on its support. At $p=0$ the result is one. Independent tests of (8) used 72 sampled circulant matrix computations, with absolute disagreement below $6.8\,10^{-11}$.

The singular change of winding leaves a visible trace in this analytic version too. For $s=1$ the numerator on the opposite ray is $(1-4p^3+p^6)/(1+p^3)^4$ from the series for $\sum(n+1)^3 z^n$. Its first zero is $(2-\sqrt3)^{1/3}\simeq.644690$. On that ray the computed first transition near $1/2$ occurs at .504610 for $s=4$, .500223 for $s=8$ and .50000114 for $s=16$. At a tie (8) tends to the equal mixture of the tied characters.

### A constant depth ultimately fails

For fixed $s$ on either compact family, $|B_s|\le1-\eta_s$ uniformly for some $\eta_s>0$. In particular the smallest oscillator frequency is at least $\eta_s$ for $J\le1/2$. The coupled Hamiltonian is bounded below by the scalar operator plus $\eta_s$ times the total occupation $m$. The scalar vacuum contribution is at least $e^{-CL}$ and the half-temperature trace is at most $e^{C_s L}$ by the compact box estimates and the geometric sum for each oscillator. Jensen's inequality gives $\langle m\rangle\le C'_s L$ at unit inverse temperature from the log ratio of these traces. The same estimates hold after averaging labels.

Insert a uniform external twist on one ring, relative to its calibrated center. At a maximizing angle the [Gibbs comparison from §2](WINDING_SELECTOR.md) gives a trace ratio at any circular displacement $v$ of at least $\exp[-Jv^2\langle m\rangle/L^2]$. It tends to one uniformly. The first angular coefficient therefore tends to zero and the unit electric energy diverges. This failure includes the moving geometry. Dividing by $|B_s|$ during readout would hide the failure and define a different exchange.

### Growing depth and the full graph

Let $q$ be the worst second-to-first amplitude ratio over the family, where first here means the largest. The neighboring ratios suffice by monotonicity. In the low case $q=1/(2\cdot.720\cdot.725)=.957854406\ldots$ and in the high case $q=1/(2\cdot.720^2)=.964506173\ldots$. After dividing all $a_n$ by the maximum, the sum of their nonwinning $2s$ powers is $O(q^{2s})$, by geometric tails on the two sides. Equation (8) differs from the ideal unit phase by at most $\epsilon_s=Cq^{2s}$ uniformly.

Every one-particle energy form changes by at most $2J\epsilon_s$ in operator norm since each site has two incident hops. The full form difference is bounded in absolute value by this number times total occupation. This is a multiplication bound at each shape. It uses neither derivatives of mobile eigenstates nor commutation with radial motion. Compare by min-max with ideal rings whose diagonals have been shifted by $\pm2J\epsilon_s$. These still separate from the scalar geometry. For $L^2\epsilon_s/x=o(1)$ the negative shift uses at most half the unshifted minimum for large $N$. The mean occupation of either comparison ring is $O(L^2/x)$ uniformly in twist. Bound each Bose factor by inverse frequency and sum using the distances of momenta to the nearest multiple of $2\pi$. The nearest mode costs $O(L^2/x)$, the rest cost $O(L^2)\sum_{j\ge1}j^{-2}$.

Integrating in the diagonal shift bounds the absolute log trace ratio by $C L^2\epsilon_s/x$ per ring. It also works for simultaneous rings sharing moving coordinates by the same form inequality. Consequently

* $L^2 q^{2s}/x\to0$ suffices for the one-ring normalized positive losses, with a centered even ensemble.
* $L^2 q^{2s}/x^2\to0$ suffices on a fixed spatial graph at fixed elapsed time. There are $O(1/x)$ rings and the integrated strip has uniform multiplicative error tending to zero. The positive-kernel domination argument of [the earlier comparison](PRIMITIVE_CLOCK_DYNAMICS.md) gives the same transfer limit.

For example $s=50N$ in the low family and $s=60N$ in the high family suffice for the full comparison. These are conservative sufficient choices. The one-ring slopes for $s/N$ strictly above which the first estimate succeeds are 24.3723 and 29.0394 respectively. The full strip estimate doubles those thresholds. No optimal full-graph threshold is claimed.

### A sharp single-ring control

Freeze the low family at $A=C=.720,B=.725$ with all $\lambda=0$ and $t$ in its allowed band. Center the twist as before. On two out of five hops the amplitude ratio to the next component is exactly $q=.957854406\ldots$, with the other components strictly smaller. Expanding (8) for real positive $w$ gives the attenuation
$$
 1-B_s=\tfrac12(1-q)^2q^{2s}+o(q^{2s}).
$$
The denominator contributes $(1+q^2)q^{2s}/2$ and the numerator $q^{2s+1}$. The other contacts have strictly smaller ratios. Hence the mean attenuation is $\bar\ell=(1-q)^2 q^{2s}/5+o(q^{2s})$.

For completeness let $r_i=J|B_{s,i}|$, and let $H(\theta)$ be the one-particle matrix on the ring of length $L$ with diagonal one. All phases except the total twist can be moved to one edge. In the determinant the only terms carrying twist are the two oriented full cycles. It follows that
$$
 \det H(\theta)=2\prod r_i\,(\cosh\alpha_*- \cos\theta),\qquad
 \cosh\alpha_*-1=\det H(0)/(2\prod r_i).
$$
For $s$ large all weights are nonzero. The nonsingular thermal factors change the normalized first coefficient by $o(x)$ uniformly. To see this, expand $f(z)=\log[(1-e^{-z})/z]$ about 1 on a disk of radius 2, using the removable value at zero. The series is analytic there. The operator $H-I$ has norm at most one. Traces of powers of length below $L$ have no winding and are independent of $\theta$. Cauchy bounds on the remaining series give $O(L2^{-L})=o(x)$ in the log. The two-hand singular determinant has normalized first coefficient $1/\cosh\alpha_*$ by direct Fourier integration.

Write $H(0)$ as the weighted cycle Laplacian plus the diagonal $d_i=1-r_i-r_{i-1}$. Expanding its determinant by Cauchy-Binet on weighted incidence columns and the diagonal square-root columns gives a sum over spanning forests. Each cycle gives dependent columns. Each tree must have one diagonal column, its root, for full rank. The unweighted rooted determinant has absolute value one by deleting leaves. Summing over roots gives the product of tree sums of $d_i$ times the product of retained edge weights.

After division by $2\prod r_i$ the trees contribute $(\sum_i1/r_i)(\sum_i d_i)/2$. Terms deleting $k\ge2$ edges total at most $(L\sum_i d_i/\min r_i)^k/(2k!)$ at each $k$. Thus whenever $x+L^2\bar\ell\to0$ and $s\to\infty$,
$$
 \cosh\alpha_*-1=\alpha^2/2+L^2\bar\ell+o(x+L^2\bar\ell).
$$
The lower tree term alone always gives at least $L^2\bar\ell$. Along sequences where $s\to\infty$ and $b=L^2 q^{2s}/x$ is bounded, the resulting prediction is
$$
 -\log|\lambda_1|/x=g^2/2+(1-q)^2 b/5+o(1).
 \tag{9}
$$
If $b\to\infty$ the lower tree term implies divergence, since the first-coefficient error is $o(x)$. Together with the fixed-depth argument this proves necessity of $b\to0$ for this frozen family member. Necessity has not been proved for the integrated moving ensemble.

The program computes the weighted ring determinant by a second route, multiplying the five recurrence matrices with rows $(1/r_i,-1/r_i)$ and $(r_i,0)$ and taking the power $L/5$ through the half-trace. It repeats the singular determinant calculation at 92 and 125 decimal digits. It does not discretize an unbounded Fock space. At $N=12$, $L=480$ the following values include the unshifted finite-step electric energy, about 0.34445114.

| $s$ | Predicted unit energy from the determinant | Excess from attenuation |
|---:|---:|---:|
| 289 | 80.42079536 | 80.07634422 |
| 433 | 0.34478057 | 0.00032943 |
| 600 | 0.34445114 | $1.87\,10^{-10}$ |

The exact flat regions of (5) avoid this accumulated loss **in the specified bands**. This comparison separates a property of the contact implementation from a property of the arithmetic chain.

## 7 · Verification and scope

* The [order proof](UnifiedTheory/Audit/ForceContact.lean), [two sets of inequalities](UnifiedTheory/Audit/ContactBands.lean) and [readout algebra](UnifiedTheory/Audit/ContactReadout.lean) have 9, 8 and 11 checked declarations respectively. The checks are [here](scripts/CheckForceContact.lean), [here](scripts/CheckContactBands.lean) and [here](scripts/CheckContactReadout.lean).
* The [mirror and loop proof](experiments/clock_flux/ContactStep.lean) adds 14 declarations. Its [runner](experiments/clock_flux/check_step.sh) checks the upstream source digest and compiles the chain in an isolated temporary directory before loading it. The two projects use separate versions of Lean.
* The 42 declarations cover component results. The differential calculation, heat trace bounds, weighted determinant and transfer limit are written arguments. The rational corner calculations and floating-point experiments have separate scopes. Both films and the other workstream's source files were left unchanged.

**Physical boundary.** The common center can be recovered in this class of paths. The step signal can survive without any edge reading order zero. What remains unexplained is why a physical system would prepare the repeated reference shapes and radial bands, and why its interaction would implement a particular angular response rule. The switch measurement in §4 can distinguish those choices even when the limiting square gap agrees.
