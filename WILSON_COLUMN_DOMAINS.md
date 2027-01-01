# A slow electric state with an area exponent on a short Wilson circle

25 December 2026 AST · Proof for review · [Local pressure estimate](WILSON_COLUMN_PRESSURE.md) · [Earlier inverse-area estimate](WILSON_WINDING_INFRARED.md)

## 1. Statement for the ordinary Wilson transfer

Use the assumptions and notation $b,m,n,V_m,\tau_m,H_m$ of [the column pressure proof](WILSON_COLUMN_PRESSURE.md#1-scope-and-statement). The spatial lattice is a torus of size $m\times N\times N$. Normalize the **ordinary** gauge-invariant Wilson time transfer by its Perron eigenvalue. Write $\lambda_{100}$ for the largest normalized eigenvalue in the sector odd under the electric center flip around the $m$ direction, even under the other two flips. Its energy in ticks is $E_{100}=-\log\lambda_{100}$. Let
$$
                  r=n\left\lceil m\sqrt b/n\right\rceil,\qquad N=r s
$$
with even integer $s\ge4$. In particular $r\sim m\sqrt b$ uniformly. For every $\eta>0$, for sufficiently large $b$ and $2\le m\le b^{1/100}$,
$$
 \boxed{\displaystyle
       -\log\tanh(b N^2)\ \le\ E_{100}\
               \le\exp(-(1-\eta)\tau_m N^2) .}                           \tag{1}
$$
No upper bound on $s$ is needed. Both estimates concern the actual transfer spectrum. The left side is elementary. The right side replaces the inverse area of [the winding argument](WILSON_WINDING_INFRARED.md) by an exponential in area in the shorter range (1).

In particular for $m\to\infty$ within this range,
$$
             \liminf\frac{m^2}{\sqrt b N^2}\log(1/E_{100})
                       \ge \frac{\pi^2}3\sqrt{\frac23}.                 \tag{2}
$$
This uses (12) of the pressure calculation. The coefficient is a **one-sided** bound. The argument extracts it from an oriented flux across an interface, without counting the microscopic patterns along that interface.

At fixed sufficiently large $b$ and admissible fixed $m$, (1) gives exponential scale in $N^2$ in both directions along the indicated transverse sizes. This puts an obstruction on a bound covering spatial shapes with a short circle. There is no contradiction with a positive mass in infinite four-dimensional space, where all three spatial lengths must go to infinity. No lower bound in that regime follows here.

## 2. A cost for one or more mixed blocks

Introduce a periodic time $T=r t$ with $t\ge4$ even, to be chosen exponentially large. The three axes transverse to the length-$m$ direction have lengths $N,N,T$. Write $p_x=\cos\theta_x$ and $h_x=H_m(\theta_x)$. Divide these axes into cubes of $r^3$ sites. We call a cube or a pair of face-neighbor cubes a box $D$, and use a bar for its average. For every fixed $0<\lambda<1$ and every collection of $k$ disjoint such boxes we have, for all sufficiently large $b$,
$$
             \Pr\{1-|\bar p_D|\ge\lambda\text{ on each box}\}
                                \le e^{-c_\lambda b^{3/2}k}.           \tag{3}
$$
Only the localized errors in (4) of [the pressure estimate](WILSON_COLUMN_PRESSURE.md#1-scope-and-statement) are used. Enlarging these boxes by $2n$ costs at most $C k r^3$ sites.

Indeed let $P$ remove each box mean, with all fields now restricted to their union. On the event in (3),
$$
            \sum_x(1-p_x^2)+\|Pp\|^2
                         =\sum_D |D|(1-\bar p_D^2)\ge\lambda k r^3 .
$$
If the first sum is at least half this bound, use $V_m(\theta)\ge c(1-p^2)/m^3$ and the first inequality of (4) there. The cost is at least $c_\lambda k r^3/m^3$ in negative log probability.

For the second sum use internal oriented differences $d$ on the disjoint boxes and $S=d(d^*d)^+$, with $+$ zero on constants. We need
$$
 d^*S=P,\qquad \|S\|\le Cr,\qquad
 \operatorname{Tr}(S^*S)\le C k r^3,\qquad
 \|\operatorname{row}_e S\|_2\le C,\qquad
 \|S\|_{\infty\to\infty}\le Cr .                                    \tag{4}
$$
The first four follow from the free box cosine modes as in [the dynamical estimate](WILSON_DYNAMIC_ISLANDS.md#4-small-sources-suffice-for-an-exponential-estimate). In detail the positive eigenvalues are comparable to $|j|^2/r^2$ with a three-component index $j$. An edge difference of a normalized eigenfunction is at most $C\sqrt{\ell_j/r^3}$ where $\ell_j$ is the eigenvalue. Summing $\ell_j^{-1}$ gives $O(r^3)$ and bounds the row norm squared. The last estimate follows by integrating $d e^{-v d^*d}$ over $v\ge0$. The heat kernels in the other two coordinates have row sum one. In the difference direction, on a path of length $r$ or $2r$ the row one-norm is at most $C(1+v)^{-1/2}$ up to $r^2$, and at most $C r^{-1}e^{-cv/r^2}$ thereafter. For the latter use the cosine series and bound the $j$th term after summation in the target by $(Cj/r)e^{-c v j^2/r^2}$. For the former extend the target function evenly across the endpoint bonds and periodically to $\mathbb Z$. The heat solution is the restriction of convolution on the line. Its kernel is symmetric decreasing from zero, so the one-norm of its first difference is twice its value at zero, bounded by the frequency integral of $e^{-2v(1-\cos k)}$. To see monotonicity, the differences $p_v(j)-p_v(j+1)$ for $j\ge0$ evolve by the heat equation with first row $d_1-3d_0$ and nonnegative initial values. The bounded generator has nonnegative off-diagonals and becomes entrywise nonnegative on adding $3I$. Integration gives the last estimate.

Put $a=\xi/m^3$ for sufficiently small fixed $\xi>0$ and use an independent standard Gaussian $Z$ on the sites of the boxes. Set $J=\sqrt{2a}\,SZ$, zero on omitted edges. Restrict its three-component source at every site to norm at most $C_0\sqrt b/m^2$ for a fixed $C_0>0$, calling the event $\mathcal A$. For each $p$ with $|p_x|\le1$ the usual Gaussian shift gives
$$
       \mathbb E_Z \mathbf1_{\mathcal A} e^{(J,dp)}
            =e^{a\|Pp\|^2}\Pr\{Z+\sqrt{2a}Pp\in\mathcal A\}
            \ge 2^{-k} e^{a\|Pp\|^2}.
$$
Indeed the shifted source mean per component is at most $C a r$ by (4), less than a quarter of the allowed site norm for small $\xi$. The variance is at most $C a$ per component. A union bound within each box costs $C r^3 e^{-c b/m}$ in failure probability. The Gaussian sources are independent across boxes. This accounts for the factor $2^{-k}$ without any bound on the total number of boxes.

Apply the second inequality of (4) in the pressure proof and then drop the Gaussian restriction in the upper estimate. With $\beta=m/(b(1-1/n)^2)$,
$$
  \mathbb E e^{a\|Pp\|^2}
       \le 2^k e^{C\epsilon_b k r^3/m^3}
                   \det(I-2a\beta S^*S)^{-1/2}.
$$
Here $2a\beta\|S\|^2\le C\xi$ can be made at most $1/2$ and the log determinant cost is $O(a\beta k r^3)=o(k r^3/m^3)$. Exponential Markov on the second sum proves (3), since $r^3/m^3\sim b^{3/2}$.

## 3. Components of a change of sign

On the coarse torus $\mathcal C$ of periods $s,s,t$ put $P_z=\bar p_{D_z}$, $H_z=\bar h_{D_z}$ for its single cubes. Let $l_z=0$ for $P_z\ge0$, $l_z=1$ otherwise. The regularity and endpoint values of $H_m$ give
$$
                    |H_z-l_z|\le C(1-|P_z|).                         \tag{5}
$$
Indeed $H_m(\theta)\le C(1-\cos\theta)$ and $1-H_m(\theta)\le C(1+\cos\theta)$ by its derivative bound.

Call an unoriented edge a change if the two labels differ. Use the positive coordinate orientation when taking differences. A given set of $k$ edges are all changes with probability at most
$$
                             \exp(-c_* b^{3/2} k) .                    \tag{6}
$$
Each such edge has a two-cube mean of absolute value at most $1/2$. Successively select disjoint edges, losing at most eleven edges per selection. Apply (3) with $\lambda=1/2$.

Fix an integer $L\ge2$ independent of $b,s,t$, to be chosen. Group changes into components $K$ using adjacency whenever the minimum sup distance of their endpoints is at most $2L+2$. In particular all changes around a common elementary square are in one component. The integer one-form $\beta_K=\mathbf1_K d l$ is closed on squares because $d l$ is. Its integral along the time circle is therefore the same integer $j_K$ on every vertical line. In particular
$$
             \sum_z \beta_K(z,z+\hat t)=s^2 j_K ,\qquad
                           |K|\ge s^2 |j_K| .                         \tag{7}
$$
A component of $k$ edges through a specified edge has at most $C_L^k$ possible shapes by a tree traversal in a graph of bounded degree. Its endpoint set has diameter at most $C L k$.

Only components with $|K|\le B s^2$ will require a sharp estimate, where $B$ is a fixed large constant. Consider first those with $j_K=0$. Suppose $t$ is sufficiently large compared to $L B s^2$. The endpoint set is confined to a time interval of length at most $C L k$ by lifting along a spanning tree, enlarging the constant if necessary. The two horizontal periods of $\beta_K$ vanish by evaluating on a time slice outside that interval. Thus $\beta_K$ is an exact gradient on the torus. This follows by path integration since elementary square boundaries and the three periods generate all closed walks (commute successive coordinate steps on the cover).

If the primitive of $\beta_K$ differs at two specified sites, one must be in the interval, since its complement is connected. If also $s>C' L k$ with a sufficiently large constant, the endpoint set fits inside a rectangular box of side at most $C L k$ on all axes. The complement of that box is connected, so one specified site belongs to the box. In either case there are at most $C_L(1+k)^3$ possible starting edges for such a component. In the first case when $s\le C' L k$ use the $s^2$ possible horizontal locations. Together with (6) this bounds the probability of any such component distinguishing the two sites by $C_L e^{-c b^{3/2}}$ for large $b$, uniformly in $s,t$. This step avoids multiplying the small local defect probability by the long time volume.

## 4. The cost of a nonzero period

Put $D=\tau_m N^2$, so $c b^{3/2}s^2\le D\le C b^{3/2}s^2$. Fix $0<\delta<1/20$. Choose $B$ so large that $c_* b^{3/2}B s^2\ge 10D$. Once $L$ is fixed and $b$ sufficiently large, (6) and the shape count bound the probability of any component larger than $B s^2$ by $C s^2 t e^{-4D}$.

For a specified shape $K$ of size $k\le B s^2$ with $j_K\ne0$ on the event in question, use the time direction alone. On each vertical line of coarse edges let $w_z$ be one at the vertical changes of $K$ and taper linearly to zero within $L$ steps, using the maximum of the tents and zero if none. The array is determined by $K$. Then $0\le w_z\le1$, $|w_z-w_{z-\hat t}|\le1/L$, and its support together with its one-step enlargement uses at most $(2L+3) k$ cubes. On the component event all other vertical changes have zero weight. Equation (7) gives
$$
 \left|\sum_z w_z(H_{z+\hat t}-H_z)-s^2 j_K\right|
                       \le\frac1L\sum_{z\text{ in enlargement}} |H_z-l_z|.   \tag{8}
$$
We claim the right side is at most $\delta s^2$ except on an event of probability at most $e^{-3D}$. Choose $\lambda>0$ so small that the contribution from $1-|P_z|<\lambda$ is at most $\delta s^2/2$ by (5) and $k\le Bs^2$. This choice needs only $\delta,B$. Otherwise at least $\delta Ls^2/2$ single cubes violate that condition. By (3) the probability is at most
$$
                     2^{(2L+3)B s^2}
                         \exp(-c_\lambda b^{3/2}\delta Ls^2/2).
$$
Choose $L$ large depending on $\lambda,\delta$ and the uniform upper constant for $D/(b^{3/2}s^2)$. Then take $b$ sufficiently large. This proves the claim. The estimate is unconditional for the specified shape, without conditioning the law on that shape.

On the remaining event the absolute weighted sum on the left before subtracting $s^2 j_K$ is at least $(1-\delta)s^2$. There is an exact fine-lattice representation
$$
       r^2\sum_z w_z(H_{z+\hat t}-H_z)
                      =\sum_x f_x\cdot\nabla h_x,\qquad |f_x|\le1 .
$$
Indeed for each $x$ in a coarse cube telescope from $x$ to $x+r\hat t$, with coefficient $w_z/r$. At most $r$ such paths cover a single fine time edge. No spatial components are needed. The enlarged source support in (3) of the pressure proof has size at most $C L k r^3$. Applying the last inequality of (4) there with both possible signs gives an upper bound
$$
         2\exp\big(-(1-1/n)(1-\delta)D
                          + C\epsilon_b L B s^2 r^3/m^3\big)
                            \le 2e^{-(1-2\delta)D} .
$$
This proves the required sharp estimate per shape together with the $e^{-3D}$ exception. The sum over the shapes uses at most $C s^2 t (1+B s^2)C_L^{B s^2}$ choices. Absorbing the subleading factors, the probability of any nonzero period or any component larger than $B s^2$ is at most
$$
                              t\,e^{-(1-3\delta)D}                    \tag{9}
$$
for sufficiently large $b$ uniformly in $s$.

## 5. Correlation out to an exponential time

Take $t$ the largest even integer at most $\exp((1-4\delta)D)$. It satisfies the length requirement of §3. If the labels at two specified sites differ, some component must distinguish them by its primitive unless a nonzero period or a large component occurs. Indeed the restricted gradients sum to $d l$. By §§3–4 the two labels agree with probability tending to one uniformly. At each endpoint (3) also gives $|P_z|\ge 9/10$ with probability tending to one. Hence
$$
                         \mathbb E P_z P_{z+(t/2)\hat t}\ge1/2           \tag{10}
$$
for large $b$. Expanding the two block averages, some two individual windings have correlation at least $1/2$, with time separation $u$ satisfying $|u-T/2|\le r$.

Let $K$ be the normalized ordinary transfer on $m\times N\times N$ and $P,Q$ the multiplications by these two single windings, translated to the time-zero slice. Let $\Pi$ project to even parity under both flips of the length-$N$ directions. Then
$$
    \operatorname{Tr}(\Pi K^{T-u}P K^u Q)
                           \ge \tfrac18\operatorname{Tr}K^T\ge1/8 .       \tag{11}
$$
Here the projection is important for identifying the sector. Expand $\Pi$ as the average of the four possible flip insertions on the closing time cut. Each is a center twist of plaquettes in the time and long spatial directions only. In the periodic integral these are weights with the corresponding signs on that plaquette sheet, constant in the $m$ direction. They can equivalently be obtained by changing the closing spatial fields by the flip, since a spatial center flip preserves the slice weight. Use the $m$ axis as transfer direction. All the twisted weights are now real positive multiplication factors on a transverse slice. The unprojected transfer is positive semidefinite by the Gaussian kernel, and commutes with transverse site gauge transformations. The two winding insertions are traces of two fundamental representations on the closing site rotations, each divided by two. Their integral is the trace on the enlarged space against the Haar projection onto invariants with those two representation factors. Explicitly, tensor the unprojected transfer with the identity on the two color factors and replace each joint rotation $R_g$ by $R_g\otimes g_x\otimes g_y$ at the two sites, using the consistent orientation of the closing links. Haar averaging gives an orthogonal projection. The trace is nonnegative. This proves nonnegativity also for the three nonempty twists. Keeping the untwisted term gives (11) by (10).

In the range of $\Pi$ the two multiplications have norm at most one and switch the parity in the short direction. In a transfer eigenbasis one member of each contributing pair is in sector $100$. Thus
$$
           1/8\le (\operatorname{Tr}K^2)^2\,
                         \exp[-(\min(u,T-u)-2) E_{100}].
$$
For a crude bound use the unnormalized kernel with all weights $e^{-b(1-\Re U_p)}\le1$ and Haar probability. It is bounded by one after site averaging. Its Perron eigenvalue is at least $e^{-C b mN^2}$ by the constant trial vector and the number of faces. Thus $\log\operatorname{Tr}K^2\le C b mN^2$. It follows that
$$
                 E_{100}\le C(1+b mN^2)/T
                                 \le e^{-(1-5\delta)D}
$$
for sufficiently large $b$ uniformly in $s$. Take $5\delta<\eta$.

## 6. Elementary lower bound

For a flip $z$ around the short circle, the raw one-step kernel at $U,V$ and $U,zV$ differs by a factor between $e^{-2bN^2}$ and $e^{2bN^2}$ before as well as after gauge averaging. Only $N^2$ kinetic terms change, with no magnetic change. For a function odd under $z$, pair the two integration variables $V,zV$. Positivity and the ratio bound give $|K f|\le\tanh(b N^2)K|f|$. Taking norms proves the other inequality in (1). This estimate leaves a large dependence on the coupling and circumference between the two exponents. In particular the calculation has not yet justified equality in (2).
