# Adjoint screening estimates under the Wilson measure

23 December 2026 · Research proof for review · [Gemini Route C, Wave 22](mass_gap_swarm_20261221/route_c_crossover/WAVE22_BROWNIAN_SLICE_CUTOFF_AND_NONABELIAN_CYT.md) · [Finite checks](scripts/wilson_covariant.py) · [192-bit record](data/wilson_covariant.json) · [Wilson trace test](WILSON_SMALL_EXIT.md)

## 1. Result and scope

Consider the periodic four-dimensional $SU(2)$ Wilson measure at $b\ge0$. At one spatial slice with links $U$ form the three-dimensional adjoint covariant Laplacian $K$ by the energy
$$
      \langle f,K f\rangle
            =\sum_{xy}\left| f_x-\operatorname{Ad}_{U_{xy}} f_y\right|^2 ,
$$
counting each positive link once, on three real color components. Denote its eigenvalues including multiplicities by $\lambda_i$ and set
$$
    \omega(u)=2\operatorname{arsinh}(\sqrt u/2),\qquad
    H_{\rm cov}(U;s)=2\sum_i\log\coth(s\omega(\lambda_i)/2).             \tag{1}
$$
This is exactly the Gaussian diagnostic in [Route C's script, module 2B](mass_gap_swarm_20261221/route_c_crossover/verify_wave22_brownian_slice_cutoff.py), with a variable background. The multiplier two is for the two copies used there. All modes are included. The slice can be drawn from the **actual Wilson law**. All the other links outside this spatial slice may be fixed arbitrarily.

Write $M$ for the spatial volume, and suppose each side is a multiple of three and at least six. Set $A=1+3b$. For $0<u\le 1/200$, $x=s\omega(u)$, $0<\theta<9$, we obtain
$$
 \boxed{\displaystyle
 \log\mathbb E e^{\theta H_{\rm cov}}
 \ \le\ \frac{12\theta M e^{-x}}{1-e^{-2x}}
             +\frac{M}{27}\frac{\theta}{9-\theta}\,A(6 A u)^{27}.}     \tag{2}
$$
The same bound holds conditionally on the exterior, including any changes of law depending only on exterior links. Single-link external linear fields of norm at most $h$ on the tested slice can be included by increasing $A$ to $1+3b+h/2$. More generally it suffices to have the stated tilt bound on a specified set of non-tree edges in each cube. This does not allow arbitrary hard pinning of every spatial link in that slice.

For $M=N^3,s=N/2$ the [Arb replay](scripts/wilson_covariant.py) gives the following strict upper bounds on $\log\mathbb E e^{H_{\rm cov}}$ and hence also on $\mathbb E H_{\rm cov}$, through the indicated $b$. These bounds use the analytic estimates below.

| $N$ | $b$ through | $10^6u$ | Upper bound |
|---:|---:|---:|---:|
| 720 | 3 | 5000 | 0.039642 |
| 840 | 5 | 4383 | 0.009105 |
| 1200 | 8 | 2533 | 0.002497 |
| 1524 | 2.30 | 4192 | $3.063\cdot10^{-11}$ |
| 1524 | 3 | 3678 | $6.776\cdot10^{-10}$ |
| 1524 | 8 | 2123 | $3.972\cdot10^{-5}$ |
| 1524 | 16 | 1359 | 0.040890 |
| 3072 | 16 | 790 | $1.121\cdot10^{-7}$ |

For example, at $s=N/2$, $b=O(\log N)$, take $u=(128\log N/N)^2$ for all sufficiently large $N$. Then $\omega(u)/\sqrt u\to1$, the first term at $\theta=1$ is $O(N^{-57})$, and the second is $O(N^{-51}(\log N)^{82})$. Thus the diagnostic goes to zero along this class of refinements. The actual transfer quantity in [the Wilson test](WILSON_SMALL_EXIT.md#1-a-test-with-no-fitted-effective-action) is $2\log Z_s-\log Z_{2s}$. **No inequality identifying or bounding it by (2) has been proved here.** In particular the numbers in the table do not certify a Wilson transfer gap at the tabulated couplings.

The proof uses only the conditional one-link law, a spectral comparison on small cubes and integration over auxiliary color directions. A second result in §§6–7 gives averaged Green function decay in both three and four dimensions. In the four-dimensional estimate every spatial link can be fixed, including both of the observed slices in the Brownian experiment.

## 2. A tilt estimate for one rotated direction

Let $U$ be a unit quaternion with Haar density proportional to $e^{H\cdot U}$ for $H\in\mathbb R^4$, $r=|H|$. For **any** fixed unit color directions $v,w\in S^2$, put $z=|v-\operatorname{Ad}_U w|^2/4$. Then
$$
            \mathbb P(z\le t)\le(1+r/2)t\quad(t\ge0),\qquad
            \mathbb E e^{-a z}\le(1+r/2)/a\quad(a>0).                 \tag{3}
$$
Indeed rotate the two directions separately by left and right multiplication of $U$ to make both directions $\mathbf i$. This is an orthogonal change of the four components of $H$. Then $z$ is the squared length of the projection onto the $\mathbf j,\mathbf k$ plane. Under Haar this is uniform on $[0,1]$ with independent uniform circle coordinates in the two planes conditional on $z$. Write $r_1,r_2$ for the lengths of the two parts of $H$, the second in the projection plane. The tilted density of $z$ is proportional to
$$
            I_0(r_1\sqrt{1-z})\,I_0(r_2\sqrt z).
$$
Dropping the second factor can only increase every lower-tail probability, since that factor is nondecreasing. This follows by comparing the averages on opposite sides of the threshold. Write $g(y)=I_0(r_1\sqrt y)$. It is increasing and $y g'(y)\le (r_1/2)g(y)$ by differentiating the circular integral. Therefore
$$
        g(1)=\int_0^1(g(y)+y g'(y))\,dy
                                 \le (1+r_1/2)\int_0^1 g(y)\,dy .
$$
The remaining normalized density is at most $1+r/2$. This proves the first inequality. For the second integrate the distribution function against $a e^{-at}dt$ on $[0,\infty)$.

Conditional on all other links, any ordinary four-dimensional Wilson link has just this law with $r\le6b$, since six plaquettes contribute orthogonal transforms of unit quaternions to its linear field. We assume periods at least three in this argument. The estimate is **uniform in the conditioning**. In particular if a finite collection of functions, one of each distinct link, has a uniform conditional bound on the expectation of each nonnegative factor given all the other links, its product expectation is bounded by the product of those bounds. Condition on all but one link and repeat. Joint independence is unnecessary. All applications below can also be made with the remaining exterior held fixed.

## 3. A conditional low-eigenvalue estimate on a $3^3$ cube

Keep only the internal links of a cube of side three in vertices, with no wraparound edges. This is a Neumann restriction. It has $n=27$ vertices, $E=54$ edges and $q=28$ edges outside a spanning tree. Denote the least eigenvalue by $\lambda$. We claim that even conditional on **all links except the $q$ non-tree edges**,
$$
                   \boxed{\mathbb P(\lambda\le u)
                                      \le A(6 A u)^{27},\qquad
                              0<u\le1/200.}                           \tag{4}
$$

### 3.1 Scalar amplitudes

Suppose a real unit eigenvector $f$ has energy at most $u$, and put $a_x=|f_x|$. By the reverse triangle inequality its scalar Neumann energy is at most $u$. The scalar Laplacian on the three-vertex path has eigenvalues $0,1,3$, so the product cube has first positive eigenvalue one. Thus for the mean $\bar a$ one has $n\bar a^2\ge1-u$. For every $x$,
$$
                    |a_x-\bar a|^2\le G_{xx} u ,
$$
where $G$ is the scalar Green matrix on the mean-zero subspace, by Cauchy–Schwarz in its eigenbasis. For a path endpoint the squared components of the three normalized eigenvectors are $(1/3,1/2,1/6)$ and in the middle they are $(1/3,0,2/3)$. The product formula gives $G_{xx}$ by summing products of weights divided by the sum of eigenvalues, omitting the all-zero term. It is largest at a corner, since changing a middle to an endpoint moves mass from 3 to 1. The corner sum is $29231/68040<1/2$, also checked by exact fractions in the script. In particular
$$
             \sqrt n\,a_x\ge\sqrt{1-u}-\sqrt{27u/2}>7/10=:a_* .
$$
All directions $v_x=f_x/a_x$ are defined. The exact identity
$$
  |f_x-R f_y|^2=(a_x-a_y)^2+a_x a_y|v_x-R v_y|^2
$$
for a rotation $R$ implies
$$
         S(v):=\sum_{xy} |v_x-\operatorname{Ad}_{U_{xy}}v_y|^2/4
                                      \le n u/(4a_*^2).               \tag{5}
$$

### 3.2 Integrating over directions

For $t>0$ consider the auxiliary integral
$$
       Z_t(U)=\int_{(S^2)^n}e^{-t S(w)}\prod_x d\sigma(w_x),
$$
using probability area. For fixed directions apply (3) successively to each non-tree bond. Only its own factor depends on the corresponding remaining Wilson link. The tree factors are left unaltered. Integrating the directions from the leaves to the root then costs exactly $(1-e^{-t})/t$ per tree edge, since the squared chord divided by four is uniform for a uniform sphere direction. Thus
$$
                 \mathbb E(Z_t\mid\text{exterior and tree})
                  \le(A/t)^q\,t^{-(n-1)}.                            \tag{6}
$$
The tree part in this calculation avoids a power of $A$ at each vertex.

We also need a lower bound whenever (5) holds. Take independent trial directions $w_x$ with density proportional to $\exp(-t d_x z_x)$ about $v_x$, where $d_x$ is the internal degree and $z_x=|w_x-v_x|^2/4$. Their means are $(1-2\mathbb E z_x)v_x$ with multiplier in $[0,1]$. On each edge the expected squared chord divided by four is at most the corresponding value for $v$ plus $\mathbb E z_x+\mathbb E z_y$ by expanding the scalar product. In particular the trial mean of $S$ is at most $S(v)+\sum_x d_x\mathbb E z_x$. Rewrite the integral in these trial probabilities and apply Jensen to the exponential. The added terms cancel, giving
$$
   Z_t(U)\ge e^{-t S(v)}\prod_x\frac{1-e^{-td_x}}{td_x}
       \ge e^{-tnu/(4a_*^2)}(1+4t)^{-n}.                              \tag{7}
$$
Here $(1-e^{-y})/y\ge1/(1+y)$ and the mean internal degree is four, so the last step follows by the arithmetic-geometric mean inequality.

Take $t=4a_*^2/u\ge392$. On the event in (4), (7) and (6) imply
$$
 \mathbb P(\lambda\le u\mid\text{exterior and tree})
   \le A^{28}e^{27}(4+1/t)^{27}t^{-27}
   \le A(6 A u)^{27}.
$$
Indeed $e(4+1/392)/(4a_*^2)<6$. This proves (4) and proves strict positivity almost surely on each such cube.

## 4. From conditional probabilities to the trace

There are at most three eigenvalues below $1/162$ on a cube, deterministically. Impose $f=0$ at one corner, a restriction of codimension three. Transport from that corner along paths of length at most six. Each $|f_x|^2$ is at most six times the total energy by Cauchy–Schwarz. Sum over the 27 vertices and apply the variational principle. This separates all but three modes even for a flat connection.

Delete the edges between disjoint $3^3$ cubes covering the slice. Deletion lowers the operator as a quadratic form. Ordered eigenvalue comparison and the decreasing trace function in (1) show that the sum of the separate cube diagnostics dominates $H_{\rm cov}$. For one cube all but at most three eigenvalues exceed $u$. For $0<z<u$ we have
$$
 \frac{\coth(s\omega(z)/2)}{\coth(s\omega(u)/2)}
          \le \frac{\omega(u)}{\omega(z)}\le\sqrt{u/z}.
$$
The first inequality uses monotonicity of $r\coth r$ and the second uses concavity of $\operatorname{arsinh}$ on the positive axis. Consequently the exponential of $\theta$ times the cube diagnostic is bounded by
$$
         \coth(x/2)^{6n\theta}\max(1,(u/\lambda)^{3\theta}).
$$
Integrate the distribution function in (4) to obtain, still conditionally,
$$
  \mathbb E\max(1,(u/\lambda)^{3\theta})
   \le 1+A(6Au)^{27}\int_1^\infty z^{-9/\theta}\,dz
   =1+\frac{\theta}{9-\theta} A(6 A u)^{27}.                          \tag{8}
$$
Iterate this expectation over the disjoint sets of non-tree edges of the cubes. Other cube diagnostics depend only on their own internal edges, so they are measurable at each conditioning step. No independence between cube restrictions is required. Take logs, use $\log(1+y)\le y$ and
$\log\coth(x/2)=2\operatorname{artanh}(e^{-x})\le2 e^{-x}/(1-e^{-2x})$.
This proves (2). The numeric bounds in §1 result from the rational choices of $u$ in the table and outward interval evaluation. The unpinned low eigenvalue fluctuations are included through (8).

## 5. Why a uniform spectral floor would be too much to ask

On an arbitrarily large lattice at fixed finite $b$, nearly flat patches occur. On a spatial cube of side $l$ the conditional probability that every internal link has chord to identity at most $1/l$ is at least
$$
              \exp[-C l^3(1+b+\log l)] .
$$
Indeed the one-link density relative to Haar is at least $e^{-12 b}$, a chordal ball of radius $r\le1$ has Haar volume at least $c r^3$, and one can apply the bounds successively. For the unmodified slice law this holds conditional on its entire exterior. A scalar Dirichlet sine mode on the patch times a fixed color vector, zero outside, has Rayleigh quotient at most $C'/l^2$ on this event. For the internal links use $\|I-\operatorname{Ad}U\|\le2|U-1|$ and the scalar difference, and for the boundary links one endpoint is zero. The scalar Dirichlet eigenvalue is $6(1-\cos(\pi/(l+1)))$.

Take disjoint patches with at least one intervening empty layer. At fixed $l$ the probability that all trials fail is at most $(1-p_l)^k$ for $k$ trials and the displayed lower bound $p_l$. This follows by conditioning, as in (8). Thus the least eigenvalue goes to zero in probability as the sides grow at fixed $b$. With any infinite-volume Wilson Gibbs law the same argument on infinitely many disjoint patches, followed by the countable intersection over $l$, gives bottom zero almost surely. In particular the typical gap in a spatially constant model cannot serve as a volume-uniform lower bound on the least eigenvalue of this random operator. The integrated estimate (2) asks a different question.

## 6. Local positivity with all spatial links fixed

We now work either in three dimensions as before or in **four** dimensions with arbitrary fixed spatial links at any or every time. Denote the dimension by $d$, with all sides multiples of three and at least six. For $d=4$ use the full four-dimensional $K$ and average only over the Wilson temporal links. We prove a bound on its inverse that also applies to the spatial operator of §1. No extra linear fields are needed in this part, though the same replacement of $A$ is allowed.

Partition into $3^d$ cubes. Keep the full internal Neumann energy in each cube and let $\lambda_C$ be the corresponding lowest eigenvalue. To test low energy choose an internal spanning tree and $q$ further internal edges as follows.

* In $d=3$ use all $q=28$ non-tree edges.
* In $d=4$ use a spatial spanning tree in each of the three time layers, and the two temporal edges joining the spatial roots. This gives an internal spanning tree on 81 sites. Use the $q=52$ other temporal links as the tested edges. The remaining spatial edges need not be averaged.

Write $n=3^d$. For both cubes the scalar Neumann gap is one, and the largest scalar diagonal Green value is below $1/2$ by the same product calculation as in §3.1. For a real unit vector of internal energy at most $u\le1/20000$, the amplitude at any chosen root obeys
$$
                  \sqrt n\, |f_{\rm root}|
              \ge \sqrt{1-u}-\sqrt{nu/2}\ \ge\ 1/\sqrt2 .
$$
Choose a corner root and monotone shortest tree paths, of length at most $2d$ from the root. In four dimensions use the same spatial corner in every layer. For each tested edge let $R_i$ be the adjoint rotation on its loop closed back to the root by the tree. Its length is at most $4d+1$. Parallel transport along this path bounds the discrepancy by the sum of the individual edge errors with multiplicity. A tree edge may be visited twice. The sum of the squared multiplicities is therefore at most $2(4d+1)$. By Cauchy–Schwarz and $|f_{\rm root}|^2\ge1/(2n)$, the single common root direction $v=f_{\rm root}/|f_{\rm root}|$ obeys
$$
                      |(I-R_i)v|^2\le 4n(4d+1)u .                    \tag{9}
$$
This argument uses the full internal energies regardless of which spatial links were fixed.

Write $h_i$ for the quaternion holonomy with rotation $R_i$ and $a_i=\operatorname{Im} h_i$. Put
$$
  w=\min_{|v|=1}\sum_i |(I-R_i)v|^2
     =4\left(S-\lambda_{\max}\Big(\sum_i a_i a_i^\top\Big)\right),
                     \qquad S=\sum_i |a_i|^2 .
$$
Suppose $w\le t$. There is a pivot $i$ such that with $v_i=a_i/|a_i|$ one has
$$
                \sum_{k\ne i} |(I-R_k)v_i|^2/4\le t/2.                \tag{10}
$$
Indeed among the nonzero $a_i$ take one having minimum squared sine to a maximizing eigenvector. That squared sine is at most $w/(4S)$ by the weighted mean. The quadratic form in this direction is at least $(S-w/4)(1-w/(4S))$. Subtract from $S$. The zero case $S=0$ allows any default pivot direction. This proves (10).

With the tree fixed, the pivot depends just on its own non-tree edge when its index is specified in advance. The other rotations each depend on exactly one further tested link. Fix the pivot, including its value. For each of the remaining variables $z_k=|(I-R_k)v_i|^2/4$, the conditional tail is bounded by $A z$ at argument $z\ge0$ by (3), since the tree transports are fixed rotations. The probability of their sum being at most $s$ is at most $(A s)^{q-1}/(q-1)!$. In detail the expectation of any nonnegative decreasing test of a single $z_k$ is at most $A$ times its Lebesgue integral on the positive half-line by the distribution bound and level sets. Iterate this bound on the simplex indicator. Measurability with respect to the remaining links suffices even when the conditional laws vary with those links. The union over pivot indices, (9) and (10) give
$$
  \mathbb P(\lambda_C\le u\mid\text{all except tested links})
     \le \frac q{(q-1)!}\{2(4d+1)qn A u\}^{q-1},
                              \quad 0<u\le1/20000 .                   \tag{11}
$$
In particular with $u_*=1/(20000 A)$ the right side is below $10^{-18}$ for both cubes by [exact rational checks](scripts/wilson_covariant.py). For every $0<r<q-1$, integration of the same bound below $u_*$ gives
$$
              \mathbb E \lambda_C^{-r}
                \le u_*^{-r}\left(1+\frac{r\,10^{-18}}{q-1-r}\right). \tag{12}
$$
Both assertions remain conditional on all the spatial links in four dimensions. The stronger probability estimate (4) is more useful for the numerical trace.

## 7. Exponential decay in the distance between sites

Allow a scalar complex boundary twist across an entire coordinate seam of the torus, multiplying the transport by a unit phase and its reverse by the conjugate, and any number of seam twists in the same direction. Write $K_\phi$ for the resulting complex Hermitian operator. The twist is removable on each open cube by a scalar gauge transformation. In particular every bound on $\lambda_C$ is simultaneous in the twists. For the lattice graph distance $d(x,y)$, $0<r<(q-1)/2$, we obtain
$$
 \boxed{\displaystyle
   \mathbb E\!\left[\sup_{\phi,\,\operatorname{Re}z\ge0}
        \|(K_\phi+z I)^{-1}(x,y)\|^r\right]
          \le C_r A^r e^{-c_r d(x,y)/\sqrt A}.}                      \tag{13}
$$
In dimension four this holds with the same constants for **every prescribed collection of spatial links**, including the matching cut fields of a [slice reveal](WILSON_SLICE_REVEAL.md). The random variables in the supremum are ordinary finite-dimensional kernels. The constants need not be numerically favorable at modest distances.

Call a cube bad if $\lambda_C<u_*$. By iterating (11), any specified $k$ distinct cubes are all bad with conditional probability at most $10^{-18k}$. Work on the coarse graph of cubes, taking one step for passage to a neighboring cube. A path has cost one on a step joining two good cubes and zero otherwise. Write $D(C,C')$ for the minimum total cost and $l$ for the ordinary graph distance of the cubes. Then
$$
                \mathbb P(D(C,C')<l/2)\le C e^{-c l}.                 \tag{14}
$$
Indeed a shortest-cost path can be chosen simple by removing loops. For length $k\ge l$, if its cost is below $l/2$ then at least $k/4$ vertices are bad since each bad vertex touches at most two path edges. For $l\ge1$ sum $(2d)^k 2^{k+1} (10^{-18})^{k/4}$ over such lengths. This is a convergent geometric series. For $l=0$ the event is empty.

Let $C_x$ be the cube of $x$. Set $\eta=\sqrt{u_*/(4d)}$ and $\psi(x)=\eta D(C_x,C_y)$. Across any edge the weight change is at most $\eta$, and is zero unless both endpoint cubes are good. Denote by $R_{xz}$ a twisted unitary parallel transport on this edge. For $g=(K_\phi+z I)^{-1}(\cdot,y)v$, $|v|=1$, put $h=e^\psi g$. The energy identity obtained by expanding each edge square is
$$
 \begin{split}
    \langle h,K_\phi h\rangle+\operatorname{Re} z\,\|h\|^2
     &=\operatorname{Re}\langle h_y,v\rangle\\
     &\quad+\sum_{\{x,x'\}}2(\cosh(\psi(x)-\psi(x'))-1)
                            \operatorname{Re}\langle h_x,R_{xx'}h_{x'}\rangle .
 \end{split}
$$
The second line is bounded above by $2d(\cosh\eta-1)\sum_{\rm good}|h_x|^2$, at most $(u_*/2)\sum_{\rm good}|h_x|^2$ because $\eta\le1$. Dropping edges between cubes gives $\langle h,K_\phi h\rangle\ge\sum_x\lambda_{C_x}|h_x|^2$, with all these eigenvalues strictly positive almost surely by (11). Consequently $\sum_x\lambda_{C_x}|h_x|^2\le2|h_y|$. This yields the simultaneous deterministic estimate
$$
        \|(K_\phi+z I)^{-1}(x,y)\|
               \le 2 e^{-\eta D(C_x,C_y)}
                         (\lambda_{C_x}\lambda_{C_y})^{-1/2}.         \tag{15}
$$
Take the $r$th power and apply Cauchy–Schwarz once to the exponential and the eigenvalue factors, and once between the two eigenvalue factors. Use (12) at $2r$ and (14). The ordinary cube distance is at least $(d(x,y)-2d)/3$ by comparing the corners of the cubes. This proves (13). The use of a supremum is legitimate because the same right side of (15) controls every twist and regulator simultaneously.

## 8. Time-dependent fields and a winding determinant

In dimension four take a spatial torus of volume $M$ and time period $s$, all sides multiples of three and at least six. Allow arbitrary time dependence of the background. Let $K_s(U)$ be the periodic covariant Laplacian, and let $K_{2s}(U,U)$ use the **same field repeated twice**. For $\nu\ge0$ put
$$
       \mathcal W_\nu(U)
         =\log\det(K_{2s}(U,U)+\nu I)
                              -2\log\det(K_s(U)+\nu I).
$$
Then under the Wilson law, uniformly even conditional on the entire spatial history,
$$
           \boxed{\displaystyle
       \mathbb E \sup_{\nu\ge0}|\mathcal W_\nu(U)|
                     \le C M^2 A^2 e^{-c s/\sqrt A}.}                 \tag{16}
$$
For static spatial links, all temporal transports identity and $\nu=0$, the functional $\mathcal W_0$ reduces precisely to (1) whenever the spatial operator is strictly positive. Indeed for a spatial eigenvalue $\lambda$ the time determinant is $2(\cosh(s\omega(\lambda))-\cos\phi)$ at twist $\phi$. This follows by factoring each dispersion value as $e^\omega |1-e^{-\omega+i(2\pi k+\phi)/s}|^2$ and multiplying over $k$. Thus (16) treats the corresponding dynamical-background diagnostic, with a different kind of expectation bound from (2).

For the proof, diagonalize translation by one period on the double cover. Its two subspaces give twists $0,\pi$ on the single period. Write $F(\phi)=\log\det(K_\phi+\nu I)$ using the complexification of the three colors. Then $\mathcal W_\nu=F(\pi)-F(0)$. Put independent twists $\alpha,\beta$ on temporal seams between layers $0,1$ and layers $\lfloor s/2\rfloor,\lfloor s/2\rfloor+1$. A scalar phase change on the intervening slab shows that the log determinant is $F(\alpha+\beta)$. The matrices $J_1,J_2$ of its operator derivatives at the two seams have one nonzero block of norm one in each incident block row, on at most $2M$ sites per seam. Mixed operator derivative is zero. Thus, writing $G$ for the inverse with both twists,
$$
                      F''(\alpha+\beta)=-\operatorname{Tr}(G J_1 G J_2).
$$
Each trace summand uses two Green entries crossing at least $\lfloor s/2\rfloor-1$ steps. Take absolute values, the simultaneous bound (13) and Cauchy–Schwarz at order two. The finite sum of at most $4M^2$ block traces with three colors gives the right side of (16) for the expected supremum of $|F''|$, with a change of constants. Complex conjugation gives $F(-\phi)=F(\phi)$, hence $F'(0)=0$. Twice integrating up to $\pi$ proves (16).

This formula uses the doubled **background** as specified. For the interacting ratio the period-$2s$ Wilson integral has its own entire history, with no repetition constraint. In particular (16) alone gives neither an exponential moment estimate on $\mathcal W$ nor a comparison of the two Wilson partition functions. It does prove suppression of this winding diagnostic for $b=O(\log N)$ on $N^3\times(N/2)$ with $N$ divisible by six.

## 9. What is still required

These estimates use the fact that fixing a color direction at one vertex and sampling a full $SU(2)$ link randomizes the transported direction in two dimensions. For an abelian connected group the adjoint direction is fixed, and (3) fails. The estimates do not postulate a color mass or the absence of rare weak-curvature regions. They directly allow arbitrary exterior fields in the indicated conditional laws.

The operators treated in (1) and (16) are covariant scalar Laplacians on adjoint vectors. The full gauge-field quadratic form has an additional spin coupling to curvature, as the explicit calculation in [the Wilson background formula](WILSON_SYM27_RATE.md#51-the-two-components-in-the-flux-plane) illustrates. It need not be bounded below by this Laplacian. In addition, the Wilson covariance of two observed links involves a nonlinear integral and the transfer problem involves the complete physical Hilbert space. Any use of (2) or (16) for a physical gap must supply a further comparison that survives these differences. Even a box satisfying the numerical Wilson test would still require a nontrivial continuum construction along the same trajectory.
