# The influence of a distant slice in the four-dimensional Wilson sweep

31 December 2026 · Proof for review · [Ray identities](WILSON_SHIFT_RAYS.md) · [Angular criterion](WILSON_SHIFT_COLUMNS.md#7-a-deterministic-test-in-order-d-sweeps) · [Checks](scripts/check_wilson_ray_corrections.py) · [Record](data/wilson_ray_corrections.json)

## 1. A change of behavior at a logarithmic time

Use the ordinary isotropic periodic four-dimensional $SU(2)$ Wilson law with coefficient $\beta$ multiplying each plaquette half-trace. Include every electric sector. Write $L=PD$ for the even side. Assume
$$
                0<b_0\le\beta/\log L\le b_1<\infty .
$$
Estimate (3) below requires $b_0>1/4$, which includes the illustrative slope $11/(3\pi^2)$. These are assumptions about the bare coupling.

Use exactly the [ordered ray update](WILSON_SHIFT_RAYS.md#1-an-exact-update-on-the-four-dimensional-field). Leave time links fixed. Alternate even and odd time batches starting with even, performing the same four spatial colors in order in each batch. Two batches make one sweep. The first color $I$ consists of $3L^2/4$ entire straight winding rows, each of $L$ spatial links. Indeed the [color rule](WILSON_LOG_STRIP.md#1-what-can-be-discarded) for an edge depends on the parities of its two transverse spatial coordinates. No plaquette contains two members of $I$ at one time.

Take a time $t$ active at batch $m\ge1$, with $2m<L$. Use a common temporal frame on $[t-m,t+m]$ based at $t$. Let $\mathcal C$ retain all initial data **except** the first color at time $t+m$, the last slice able to influence this output. This includes all time links. For every row use the same starting vertex and positive spatial direction for the following products.

* $U$ is its ordered winding holonomy at time $t$ after batch $m$.
* $V$ is the corresponding product obtained by dropping every spatial rotation $\Delta$ in [the second line of (3)](WILSON_SHIFT_RAYS.md#the-rotations-along-a-trajectory), on the very same interacting initial field. Thus in place of the final link one uses
$$
       x_{t-m}^{(0)}
                \prod_{j=1}^m b_{t-m+2j-1}^{(0)},\qquad
           b_i^{(0)}=(x_i^{(0)})^{-1}x_{i+1}^{(0)} .
$$
Both are covariant at the base vertex. Their real parts are gauge invariant. Write $\mathbf U,\mathbf V$ for the whole vector of such rows and $\mathsf H$ for probability Haar. Vector products and inverses act coordinatewise.

**Omitting the rotations.** For every fixed $A>0$, uniformly for the indicated $m,t$,
$$
 \boxed{\displaystyle
   \mathbb E_0\sup_{\mathbf R}
    \left\|\mathcal L_0(\mathbf U^{-1}\mathbf R\mathbf V\mid\mathcal C)
                        -\mathsf H^{\otimes 3L^2/4}\right\|_{\rm TV}
                 =O_A(L^{-A}) .}                                      \tag{1}
$$
Here $\mathbf R$ ranges over all fixed unit quaternions in each row at the specified exterior. Total variation is half the $L^1$ distance for densities. In particular on each row
$$
            \mathbb E_0(\Re U-\Re V)^2=\tfrac12+O_A(L^{-A}).
$$
Thus an order-one error persists for a macroscopic **gauge-invariant** reading. This holds after a single batch and after $m$ of order $D$ when the open interval fits.

**The actual output.** Put $z_m=L/(\beta\,9^m)$. For one row, whenever $z_m\ge1$,
$$
   \boxed{\displaystyle
     \mathbb E_0\left\|\mathcal L_0(U\mid\mathcal C)-\mathsf H\right\|_{\rm TV}
          \le C e^{-c z_m}+O_A(L^{-A}).}                              \tag{2}
$$
For the joint vector one may multiply the exponential term by $3L^2/4$. In particular when $m\le(1-\delta)\log_9(L/\beta)$ for fixed $\delta>0$, the entire vector loses dependence on the initial slice at $t$ in total variation. This applies to arbitrary bounded readings of all those winding loops together.

In the other direction, if $b_0>1/4$, for some $\epsilon>0$ one has for a single row
$$
 \boxed{\displaystyle
       \mathbb E_0 |U-\mathbb E_0[U\mid\mathcal C]|^2
               \le C(z_m+L^{-\epsilon}).}                             \tag{3}
$$
For every fixed $K$ there is also a lower bound $1-e^{-c_K z_m}-O_A(L^{-A})$ for this variance when $m\le K\log L$. In particular it is of order $\min(1,z_m)$ throughout $m\le(1+\delta)\log_9(L/\beta)$ for sufficiently small fixed $\delta>0$ when $b_0>1/4$. For $z_m\to0$ the same resampling of the first color at $t+m$ has vanishing effect. For $z_m\to\infty$ the left side tends to one by (2). The location of this change is $\log_9(L/\beta)$ **batches** up to a bounded transition window. No limiting profile at fixed positive $z_m$ is claimed.

The short-time result is a stationary dynamical decorrelation for a large family of bare spatial readings. The long-time estimate in (3) concerns only the sensitivity to the last slice. Other variables still enter the output. Section 7 details the implications for the angular mass test.

## 2. An exact dependence on one initial link

For one spatial edge of $I$, suppress its spatial index. The update in the common frame is
$$
 H=l+r+B,\qquad s=H/|H|,\qquad
 x'=l x^{-1}\big(2(s\cdot l)s-l\big),
$$
where $l,r$ are the earlier and later neighbors and $B$ is the sum of the four spatial staples. At $H=0$ the expression in parentheses is defined to be $r$. Each color update preserves the Wilson law by the orthogonal conditional symmetry in [the ray calculation](WILSON_SHIFT_RAYS.md#1-an-exact-update-on-the-four-dimensional-field).

Let $u=x_{t+m}^{(0)}$ be the hidden link and set $r_0=u$. At batch $i=1,\ldots,m$ follow the link at time $t+m-i$ and call its output $r_i$. At fixed $\mathcal C$ it satisfies
$$
 r_i=\Phi_i(r_{i-1}),\quad
 \Phi_i(r)=a_i(2(s\cdot l_i)s-l_i),\qquad
 s=\frac{h_i+r}{|h_i+r|},\qquad h_i=l_i+B_i,                        \tag{4}
$$
where the unit quaternion $a_i=l_i x^{-1}$, $l_i,B_i$ are all known. In particular $G(u)=r_m$ is the actual output at this edge. The output with all rotations dropped has the form $V_e(u)=d_e u$ for another known unit quaternion $d_e$.

Every link at a time active in the $i$th batch depends only on initial times within $i$ steps. Operations at that time within a batch cannot increase the temporal radius since the neighboring times are inactive. At the **first** color operation the current spatial staples and the old link were last processed at most at batch $i-2$, or are initial. They do not reach $t+m$. The earlier time has upper endpoint at most $t+m-2$. The only remaining input from that last slice is the later neighbor at the very same spatial edge, from batch $i-1$ or the initial field. This proves (4) inductively. No winding ambiguity occurs by $2m<L$. The first-color condition matters.

Given $\mathcal C$, the inputs $u_e$ are independent over the whole color, each with density proportional to $\exp(\beta H_{0,e}\cdot u_e)$ with respect to Haar. Here $H_{0,e}$ denotes the six-staple vector at the hidden initial link and is known. Thus all pairs $(G_e(u_e),d_e u_e)$ are conditionally independent. There is no assumption of independence among temporal plaquettes.

### A comparison valid for arbitrary alternative inputs

At an actual input $r$ in (4) with $H=h_i+r\ne0$ and any other unit input $\tilde r$,
$$
    |\Phi_i(r)-\Phi_i(\tilde r)|\le \frac{2}{|H|}|r-\tilde r| .      \tag{5}
$$
Indeed the difference of the two projections onto the lines of $H,\tilde H$ has norm equal to the sine of their angle. Projecting $H-\tilde H$ perpendicular to $\tilde H$ bounds that sine by $|r-\tilde r|/|H|$. At $\tilde H=0$ the right hand side is two. Consequently along any actual path with nonzero fields put
$$
       H_i=h_i+r_{i-1},\qquad
       \Lambda_i=\prod_{j=1}^i\frac{2}{|H_j|}.
$$
For a change from $u$ to any $\tilde u$ one has $|r_i-\tilde r_i|\le\Lambda_i|u-\tilde u|$. All these norms are chord distances. The estimates allow finite changes of the initial data.

## 3. Uniform estimates on rows

For a link in the initial hidden color at index $i=0$, or at an actual update on its diagonal at index $i=1,\ldots,m$, put
$$
       D_i=6-x\cdot H_i .
$$
This is the sum of six incident face prices at that instant and $6-|H_i|\le D_i$. At a fixed index $i$ all edges of the row use the same field just before the first color, or the initial field. Its law is ordinary by stationarity. The incident faces are disjoint across these edges and have a common spatial direction. Thus for any specified set $S$ of edges in that row the [common-direction face bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) gives
$$
   \mathbb E_0\exp\left(\lambda\beta\sum_{e\in S}D_{i,e}\right)
                          \le (1-\lambda)^{-9|S|}\quad(0<\lambda<1).
                                                                    \tag{6}
$$
No such estimate across different batches is used.

A second bound, with an absolute constant, is
$$
     \Pr_0(|H_i|<r)\le C(1+\beta)^{3/2}r^3\qquad (0<r\le1).           \tag{7}
$$
In the ordinary field condition on all but one spatial link opposite the central link in an incident spatial plaquette. That link occurs in exactly one of the six staples. Its conditional law is a tilt of Haar with field length at most $6\beta$, and its map into the staple is an isometry. The Haar measure of a ball of radius $r$ intersected with $S^3$ is at most $Cr^3$. The supremum of the tilted density is at most $C(1+\beta)^{3/2}$ by integrating within angular radius $(1+\beta)^{-1/2}$ of the maximizing direction. This proves (7). One may use the original coordinates here since the norm of $H_i$ is frame invariant.

Fix a small constant $d\in(0,1)$, adjustable below. Outside an event of probability $O_A(L^{-A})$, the following hold simultaneously at all these indices, in every row.

* At most $\lceil L/(\log L)^3\rceil$ edges per row and index have $D_i>d$.
* The sum of $D_i$ over a row is at most $C L/\beta$ at every index.
* Every $|H_i|$ is at least $L^{-B}$ for a fixed $B=B(A)$.

Indeed by (6) at $\lambda=1/2$ the probability of at least $k$ violations of the first threshold is at most
$\binom Lk(2^9 e^{-\beta d/2})^k$.
At the given $k$ this decays faster than every power by $\beta\ge b_0\log L$. For the sum use (6) on the full row with a sufficiently large absolute $C$. For the third bound use (7) and choose $3B>A+6$. All union bounds here are over at most $O(L^4)$ instances.

Use an exterior $\mathcal C$ for which this simultaneous event of success has positive conditional probability. The set of excluded exteriors has probability $O_A(L^{-A})$. Fix any one successful completion as a witness. In arguments about the conditional distribution the fresh inputs still have their **unrestricted** independent tilted laws. The witness will only show that certain deterministic maps at this exterior have useful properties.

### Long products of the variation bounds

On a witnessing path put $g_i=(\log(5/|H_i|))_+$ for $i\ge1$. It vanishes when $D_i\le d$, and is at most $O_A(\log L)$ otherwise. Hence for each row
$$
       \sum_{e\ \mathrm{in\ row}}\sum_{i=1}^m \frac{g_{i,e}}i
                \le C_A\,\frac{L}{\log L}.
$$
If any prefix average of $g_i$ exceeds $\log(10/9)$ then the weighted sum on that edge also exceeds this number. Thus on all but $o(L)$ edges per row one has simultaneously
$$
       |H_0|\ge5,\qquad
       \Lambda_i\le q^i,\qquad q=4/9,\quad 1\le i\le m .              \tag{8}
$$
The initial condition follows by excluding the $D_0>d$ edges.

For any alternative input the field at step $i$ has length at least
$|H_i|-2\Lambda_{i-1}=|H_i|(1-\Lambda_i)$, with $\Lambda_0=1$, by (5). Compare now any two alternative inputs, using this lower bound in (5). On each edge in (8), $G$ is smooth on $S^3$ and
$$
   \mathrm{Lip}(G)\le\frac{q^m}{\prod_{i=1}^m(1-q^i)}
         \le\frac45(36/65)^{m-1}\le\frac45 .                        \tag{9}
$$
This estimate holds for the whole input sphere even though (8) was checked on one sample.

## 4. Mixing of products of random rotations

Use angular balls on $S^3=SU(2)$. Let $B_\alpha$ be convolution by normalized Haar restricted to the ball of angular radius $0<\alpha\le1$ about the identity. Consider a sequence of independent random left and right multiplications, so a state $R$ is sent to $aRb$ with a fresh pair $(a,b)$ independent of the state. The two elements of a pair may be dependent. Suppose at $k$ of the steps the transition law at **every** $R$ dominates $p$ times the uniform ball of radius $\alpha$ about $a_0 R b_0$, for fixed unit $a_0,b_0$ of that step and common $p>0$. Then from any starting point the final distance in total variation to Haar is bounded by
$$
                              C\exp(-c k p\alpha^2).                 \tag{10}
$$
Constants are absolute.

To see this, every transition preserves Haar and commutes with $B_\alpha$, by the bi-invariance of distance. Split each indicated kernel into $p$ times the stated ball step plus $(1-p)$ times its residual kernel. The residual also preserves Haar and commutes with $B_\alpha$ by subtraction. In the expansion the number $J$ of ball steps is binomial $(k,p)$ and the $J$ convolutions can be moved to the end. The other factors are Markov kernels. It suffices to bound the distance of $B_\alpha^j$ from Haar by $C e^{-c j\alpha^2}$ for a point start, then average over $J$.

For completeness the scalar of one central convolution in dimension $l\ge2$ is
$$
   u_l=\frac{\int_0^\alpha \frac{\sin(l\theta)}{l\sin\theta}
                                      \sin^2\theta\,d\theta}
                  {\int_0^\alpha\sin^2\theta\,d\theta}.
$$
This is the $SU(2)$ character formula as in [the convolution computation](WILSON_FACE_LAPLACE_ORDER.md#2-order-of-a-convolution-and-its-use-in-a-trace). Direct integration of the absolute bound gives $|u_l|\le C_0/(l\alpha)$. Fix $K>2C_0+2$. If $l\alpha\le K$, restrict to $\alpha/(2K)\le\theta\le\alpha/K$. This interval has a fixed positive fraction of the ball mass. The normalized character is the average of $\cos((l-1-2j)\theta)$ for $0\le j<l$. There all arguments have magnitude at most one, the average is positive, and its deficit from one is at least $c l^2\theta^2$ by the mean square $(l^2-1)/3$ of the frequencies. Thus $|u_l|\le 1-c_K l^2\alpha^2$ in this range.

By orthogonality of the characters, or of the sines against Lebesgue measure after multiplying by $\sin\theta$, the squared $L^2$ distance to Haar is $\sum_{l\ge2}l^2 |u_l|^{2j}$. When $j\alpha^2\ge2$ the low part is bounded by $C e^{-c j\alpha^2}$ by a Gaussian sum. Above $K/\alpha$, keep four powers of $C_0/(l\alpha)$ and use $1/2$ for each remaining power, giving $C\alpha^{-3}4^{-j}$, also bounded by $C e^{-c j\alpha^2}$. Cauchy–Schwarz bounds total variation. For $j\alpha^2<2$ use distance at most one. The binomial average now proves (10).

## 5. Applying the product estimate to (1) and (2)

### Actual and omitted rotations together

At fixed $\mathcal C$ along a single row, form the relative product recursively by
$$
                  R\longmapsto G_e(u_e)^{-1}\,R\,d_e u_e .
$$
Starting at $R_0$, the answer is $U^{-1}R_0V$. By §2 this is a sequence of independent random left and right multiplications. At each edge in (8) the map of the input $u$ to the displayed value for fixed $R$ is bi-Lipschitz with lower and upper chord factors $1/5$ and $9/5$, by (9) and the triangle inequalities. It is onto. Indeed solving for target $y$ is equivalent to the contraction equation
$u=d_e^{-1}R^{-1}G_e(u)y$ on the complete sphere.

Let $\nu=H_0/|H_0|$. The conditional input density is at least $c\beta^{3/2}$ on the angular ball of radius $\beta^{-1/2}$ about $\nu$. This follows from $5\le|H_0|\le6$ and the normalizing integral
$\int e^{a\nu\cdot u}du\asymp e^a(1+a)^{-3/2}$, by integration against $\sin^2\theta\,d\theta$. The image contains a ball of radius $c_1/\sqrt\beta$ about $G_e(\nu)^{-1}R d_e\nu$ by the lower Lipschitz factor and comparability of angular and chord distances. By the upper Lipschitz factor the volume Jacobian is at most $(9/5)^3$. The image law therefore dominates a fixed positive multiple of the uniform law on that ball.

Use (10) with at least $L/2$ such edges to get $C e^{-c L/\beta}$ per row. Conditional independence between rows permits summing these distances for the joint law. The estimate is uniform in the starting points. The total variation supremum in (1) is measurable, for instance by using a countable dense set of continuous tests on the compact group and then a countable dense set of starting points by continuity for each such test. Including the excluded exteriors proves (1).

Here is why the real-part error follows. The expected real-linear map on quaternions $R\mapsto\mathbb E_0[U^{-1}RV]$ is $O_A(L^{-A})$ on the four coordinate unit quaternions by (1). The trace of $R\mapsto U^{-1}RV$ is $4\Re U\,\Re V$, by the quaternion multiplication table. Thus the real parts have negligible cross moment. The law of $V$ is itself within $O_A(L^{-A})$ of Haar by (10) applied to the products of $d_e u_e$, using $|H_{0,e}|\ge5$ on at least half the row. By stationarity $U$ has the ordinary winding law, which has the same estimate by applying this last argument to a row of the initial field with $d_e=1$ at time $t+m$, then using time translation. Haar has real second moment $1/4$, proving the asserted error.

### The actual holonomy alone

Assume $m\le K\log L$ for a fixed $K$, which covers $z_m\ge1$ with $K=1$. On a witnessing completion from §3, at least half the edges of every row satisfy
$$
       D_i\le d\quad(0\le i\le m),\qquad
                 \sum_{i=0}^m D_i\le C_1                                \tag{11}
$$
for a fixed $C_1$. Indeed the union of the exceptional edge sets has size $o(L)$ and the sum over the row is at most $CL(m+1)/\beta=O(L)$. Choose $d$ sufficiently small below. We claim that on the angular cap of radius $\beta^{-1/2}$ about $\nu$ the actual map $G$ obeys
$$
          c\,3^{-m}|z-z'|\le |G(z)-G(z')|
                              \le C\,3^{-m}|z-z'|.                     \tag{12}
$$

To check this claim write $r_i(z)$ for the evolving inputs and outputs and use $r_i$ for the witness. At each step every actual staple is within $C\sqrt{D_i}$ of $s_i=H_i/|H_i|$, since the six squared chord distances from $x$ sum to $2D_i$ and $|x-s_i|^2\le 2D_i/|H_i|$. Similarly $|u-\nu|\le C\sqrt{D_0}$. By (5) the incoming errors at step $i$ are bounded on the whole cap by
$$
      |r_{i-1}(z)-r_{i-1}|
        \le E_i=(2/(6-d))^{i-1}(C\sqrt{D_0}+\beta^{-1/2}).
$$
Put $b_i=D_i+E_i^2$ in this paragraph. Then $\sum b_i\le C(C_1+1)$, and $\max b_i$ can be made small by the choice of $d$ and sufficiently large $\beta$. Projecting the six unit vectors of the new field on $s_i$ shows $|H_i(z)|\ge6-Cb_i$, since the **squared** deviations of all six from $s_i$ sum to $O(b_i)$. Also $s_i(z)=H_i(z)/|H_i(z)|$ is within $C\sqrt{b_i}$ of each of $l_i,r_{i-1}(z),r_{i-1}(z')$.

The upper factor at this step is at most $(1+Cb_i)/3$ by (5). For the lower factor let $v=r_{i-1}(z)-r_{i-1}(z')$, $s=s_i(z)$ and $s'=s_i(z')$. Since $v$ is perpendicular to the average of the two unit inputs, $|v\cdot s|\le C\sqrt{b_i}|v|$. Projecting $v=H_i(z)-H_i(z')$ perpendicular to $s$ gives
$$
       (1-Cb_i)|v|\le |(1-ss^\top)v|\le 6|s-s'|.
$$
With $a=s\cdot l_i$ and $a'=s'\cdot l_i$ one has $a,a'\ge1-Cb_i$ and
$|as-a's'|^2=(a-a')^2+aa'|s-s'|^2$.
Thus the lower factor in (4) is at least $(1-Cb_i)/3$, after increasing the absolute constant. Take $d$ sufficiently small that each $Cb_i\le1/2$. Multiplication using the uniform sum bound proves (12).

The smooth map $G$ is injective on this cap with nonsingular differential by (12). Its image contains a ball of angular radius $c 3^{-m}\beta^{-1/2}$ about $G(\nu)$. Indeed the image of the open cap is open by the inverse function theorem, and its boundary can only come from the boundary of the compact closed cap, at the stated minimum distance. The volume Jacobian is at most $C3^{-3m}$. As for (1), the conditional output density therefore dominates a **fixed** positive multiple of the uniform ball law at this radius. Apply (10) to $R\mapsto R G_e(u_e)$ along the row. The exponent is at least $c L/(\beta\,9^m)$. This proves (2) including its joint version, by the same conditioning argument.

For the variance lower bound one can use the quaternion mean directly. The norm of the mean of uniform measure on an angular ball of radius $\alpha\le1$ is at most $1-c\alpha^2$, by the radial density or the estimate on $u_2$ in §4. The minorization just proved gives $\left|\mathbb E_0[G_e(u_e)\mid\mathcal C]\right|\le1-c_K3^{-2m}/\beta$ on the selected edges. Multiply the means in spatial order by conditional independence. Their product has norm at most $e^{-c_K z_m}$ after adjusting the constant. The conditional variance of the unit quaternion $U$ equals one minus the squared norm of this mean. Integrating gives the stated lower bound.

The number $9$ comes from squaring the local factor $2/6$ at an aligned six-staple field. The accumulated distortion in (12) is controlled by a sum of squared deviations. Accumulating only first powers of the angles would not give the stated bounded window.

## 6. Above the transition

For this part $b_0>1/4$. Choose constants $0<\lambda'<\lambda<1$ with $4\lambda' b_0>1$. At any one diagonal step let
$$
       Y_i=\log(6/|H_i|),\qquad a=\log3,\qquad Z_i=\min(Y_i,a).
$$
Almost surely $Y_i$ is finite by (7). Since $D_i\ge6-|H_i|$, (6) gives
$$
       \Pr_0(Y_i>y)\le (1-\lambda)^{-9}
                  e^{-6\lambda\beta(1-e^{-y})}.
$$
For $0\le y\le a$, concavity gives $6(1-e^{-y})\ge 4y/a$. For $y>a$ take the minimum of the above tail and the bound $C(1+\beta)^{3/2}e^{-3y}$ from (7), valid with an enlarged constant for $6e^{-y}>1$. Integrating up to $2\beta$ and then using the latter bound for the remaining tail gives
$$
       \beta\,\mathbb E_0(Y_i-a)_+\le C e^{-4\lambda'\beta}.         \tag{13}
$$
In particular the event that the **average** excess over the $m$ steps exceeds $1/\beta$ has probability at most $C e^{-4\lambda'\beta}$, with no factor for $m$.

Take $\delta>0$ small and $q'>1$ close enough to one that $q'(1+\delta)<4\lambda b_0$. Set
$$
      m'=\min\big(m,\lfloor (1+\delta)\log_9(L/\beta)\rfloor\big),
       \qquad \bar Z=m^{-1}\sum_{i=1}^m Z_i .
$$
The bounded-interval tail just proved and $2q'm'\le q'(1+\delta)\beta/(a b_0)$ show
$$
    \mathbb E_0 e^{2q'm'\bar Z}
       \le \frac1m\sum_i\mathbb E_0 e^{2q'm' Z_i}\le C.             \tag{14}
$$
The first inequality is Jensen. For the second, integrate the exponential against the tail, using the strict fixed margin in the exponent.

Now redraw just $u$ with its true conditional law given $\mathcal C$, independently of its original value and the other hidden inputs. Call the result $\tilde u$. By (5),
$$
        |G(u)-G(\tilde u)|\le\Lambda_m|u-\tilde u|,\qquad
        \Lambda_m=\exp\!\left(\sum_{i=1}^m(Y_i-a)\right).
$$
On the event of small average excess, if $\bar Z+1/\beta\le a$ we have
$\Lambda_m\le e^{m'(\bar Z+1/\beta-a)}$.
If $\bar Z+1/\beta>a$, this inference with $m'$ would be invalid. In this case $\sum (Y_i-a)$ can be positive. We instead discard this additional event using (14) when $m$ is large, as follows.

For $m=m'$ no truncation of the time in the exponent is needed. When $m>m'$ the probability of $\bar Z>a-1/\beta$ is at most
$$
       C e^{-2q'm'(a-1/\beta)}
        \le C(L/\beta)^{-q'(1+\delta)}.                            \tag{15}
$$
On either discarded event use squared distance at most four. For the remaining samples, with $p'=q'/(q'-1)$, one has
$$
 \begin{aligned}
  \mathbb E_0|G(u)-G(\tilde u)|^2
   &\le e^{2m'/\beta}\,9^{-m'}
          \big(\mathbb E_0|u-\tilde u|^{2p'}\big)^{1/p'}
          \big(\mathbb E_0 e^{2q'm'\bar Z}\big)^{1/q'}\\
   &\quad + C e^{-4\lambda'\beta}
      + C(L/\beta)^{-q'(1+\delta)} .
 \end{aligned}
$$
The first moment factor is at most $C/\beta$. Indeed both the original and redrawn fields have the ordinary law. Compare each link to the **same** incident staple, unchanged by this redraw. The squared distance to the staple is twice a face price, so the fixed moments follow from (6). This argument does not condition on the diagonal event when estimating these moments. The exponential prefactor $e^{2m'/\beta}$ is bounded.

Conditional variance tensorizes as an upper bound over the independent inputs in the row. Replacing one input in $U$ changes only its corresponding output factor in (4), and the chord distance is preserved by the surrounding products. Therefore
$$
 \mathbb E_0 |U-\mathbb E_0[U\mid\mathcal C]|^2
         \le C L\big(9^{-m'}/\beta + e^{-4\lambda'\beta}
                         +(L/\beta)^{-q'(1+\delta)}\big).
$$
If $m>m'$ the first term including $L$ is at most $C(L/\beta)^{-\delta}$. The last two terms including $L$ decay by fixed powers. This proves (3), without independence between batches. If $m=m'$, take $\delta$ additionally smaller than $4\lambda' b_0-1$. Then $z_m\ge (L/\beta)^{-\delta}$ dominates both error terms, giving the stated two-sided order after using §5 and the trivial upper bound one.

## 7. What independent noise proves for the angular test

Let $F$ be the paired sum at spacing one of [the column test](WILSON_SHIFT_COLUMNS.md#2-the-two-moving-ends), and let $\widehat F=F/\|F\|_0$. Under its one-shift assumptions and a finite selected mass, on all sufficiently large retained periods and then sufficiently late meshes,
$$
    \|\widehat F-\mathbb E_0[\widehat F\mid\mathcal C]\|_2
               \le \|F_-\|_0/\|F\|_0=O(D^{-1}).
$$
Indeed $\mathcal C$ contains the complement of a time parity of spatial links. Use the conditional variance equality for that parity from [§7 there](WILSON_SHIFT_COLUMNS.md#7-a-deterministic-test-in-order-d-sweeps). The implied constant follows from the finite-mass bound on $-\log\rho$ and the two norms there.

Consequently if a real reading $f$ of the vector of winding holonomies has $|f|\le1$ and zero product-Haar mean, then for $m\le(1-\delta)\log_9(L/\beta)$
$$
      |\mathbb E_0[\widehat F(U_0) f(\mathbf U)]|
                            \le O(D^{-1})+O_A(L^{-A}) .              \tag{16}
$$
Here $U_0$ denotes the whole initial field. Subtract the conditional mean of $\widehat F$, then apply Cauchy–Schwarz to the two conditional means using (2) for the vector, boundedness of $f$, and arbitrary polynomial accuracy. The same conclusion holds for $f(\mathbf U^{-1}\mathbf R\mathbf V)$ for fixed $\mathbf R$ at **all** the indicated batch counts, by (1). Thus large responses of this joint family to the independent noise can coexist with negligible overlap with the normalized shift score. Neither estimate controls arbitrary readings of all the interacting slices or reads the normalized score from winding data.

For $m$ of order $D$ and logarithmic coupling with $b_0>1/4$, (3) also rules out transmission of an order-one variation of a single winding holonomy from the **last** slice alone. In contrast the omitted-rotation prediction $V$ is nearly Haar given that same exterior. Many other initial variables may still jointly influence the true prediction. A lower bound on the loss of $F$ itself after order $D$ sweeps remains open. No positive physical mass follows here.

### Checks

~~~sh
python3 -B -W error scripts/check_wilson_ray_corrections.py | diff -u data/wilson_ray_corrections.json -
~~~

The diagnostics vary the last-slice color in four-dimensional arrays and check the resulting dependence, the rotation and metric identities, the quaternion trace formula and finite cap spectra. They also integrate a separate control with independent inputs of tilt $6\beta$ toward the identity and all known factors in (4) aligned there. In this control one input angle $\theta$ is sent to $2\arctan(\sin\theta/(5+\cos\theta))$ at each step. If $q$ is the expected cosine after $m$ steps, the control variance for $L$ edges is $1-q^{2L}$. The finite checks use seeded inputs and do not sample the equilibrium Wilson law.
