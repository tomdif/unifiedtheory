# A stronger neutral covariance test for the defining SU(2) Wilson family

Analytic proof for review · [Continuum report](wilson_swarm/results/continuum-20270101T005802735922Z.md) · [Transfer report](wilson_swarm/results/transfer-20270101T004559925917Z.md) · [Subsequent enlargement](WILSON_COUPLED_CORNERS.md)

## 1. Result and status

Fix the ordinary isotropic four-dimensional defining $SU(2)$ Wilson law. On a spatial cube of sides $2N$, take **any even** $N\ge8192$, time period $N$, and $m=N/2$. Let $Q$ be the positive gauge-projected transfer divided by its own Perron root. Let $z(s)=\operatorname{Tr}Q^s$ and let $Z(s)$ be the ordinary unnormalized partition with these spatial sides and time period $s$. All sectors enter both quantities. Let $a_0$ be the supremum of $\operatorname{Cov}(f(X_0),f(X_m))$ over real measurable readings $|f|\le1$ of the spatial cut invariant under vertex gauge, all three center seams and all even spatial translations.

The following **finite sufficient test** enlarges the connected-case tolerances in the continuum report and gives a second version involving only ordinary finite-ring quantities.
$$
 \boxed{\quad a_0\le .105,\qquad
 \left[z(m)\le1.85\quad\text{or}\quad Z(N)/Z(m)^2\ge .36\right].\quad}       \tag{1}
$$
Put $M=2\lceil11N/16\rceil$. Then in the cube of spatial sides $2M$ at the same bare coefficient,
$$
                   \operatorname{Tr}Q_{\rm new}^M-1<.140.                \tag{2}
$$
The main improvement is a simultaneous Gaussian test for a whole set of neutral levels. The proof of (2) uses the transfer report's twist recursion with a smaller enlargement factor and new directed arithmetic below. The second alternative in (1) permits a larger covariance than the transfer report's test A, at the expense of increasing its purity threshold from .35 to .36.

Using the mathematical propagation and reconstruction implications specified in §5, success at bounded physical scale $N\le RD$ implies a selected energy gap at least $1/(4R)$. Neither branch of (1) is established on the refining Wilson family. The derivation below is **not a Lean proof**. The general disconnected-group extension in the continuum report is outside this argument.

## 2. Simultaneous neutral readings

Use real orthonormal transfer eigenfunctions $h_i$ with respect to product Haar $dx$. Write $t_i=\lambda_i^m$ for their eigenvalues at the half clock, $t_0=1$ for the Perron state, $r=\sum_{i>0}t_i$, $u=\sum_{i>0}t_i^2$. For any finite set $I$ of neutral excited eigenfunctions invariant under even translations, put $x=\sum_I t_i$, $w=\sum_I t_i^2$. Then
$$
              (1+u)a_0\ \ge\ \frac{8}{\pi}\frac{w}{1+w+2x}.              \tag{3}
$$
This holds for the whole invariant excited list by increasing limits. All tests are on one ordinary ring, with no further observations of winding.

Indeed the opposite density in Haar coordinates is $Q^m(X,Y)^2/(1+u)$. Thus for each admissible $f$, with $\bar f$ its ordinary ring mean,
$$
 (1+u)\operatorname{Cov}(f(X_0),f(X_m))=
 \sum_{i,j}t_it_j\left|\int(f-\bar f)h_i h_j\,dx\right|^2 .
$$
Hilbert–Schmidt approximation justifies the identity. Assume $w>0$, discard zero weights, and set $D=h_0^2-w^{-1}\sum_I t_i^2h_i^2$. Keep the diagonal terms on $I\cup\{0\}$ and the cross terms with the Perron state. Jensen over $I$ and minimization over the common centering constant give
$$
 (1+u)a_0\ge \frac{w}{1+w}\left(\int fD\right)^2
                         +2\sum_I t_i\left(\int fh_0h_i\right)^2.
$$
Let $G_0,(G_i)_{i\in I}$ be independent standard real normals. Use as $f$ the sign of
$$
       Y=G_0D+\frac{2h_0}{\sqrt w}\sum_I t_i G_i h_i .
$$
Every realization is admissible. Weighted Cauchy–Schwarz and expectation over the normals give
$$
  \left(\mathbf E\int |Y|\right)^2
       \le (1+u)a_0\,\frac{1+w+2x}{w}.
$$
At each cut configuration, the standard deviation of $Y$ is exactly $h_0^2+w^{-1}\sum_I t_i^2h_i^2$. The left side therefore equals $8/\pi$. This proves (3).

## 3. Allocation between neutral, moving and charged states

Let $u_0,u_c$ be the neutral excited and charged parts of $u$. We prove from (1) that
$$
                     u_0/.137+u_c/.264\le1.                              \tag{4}
$$
For any clock the charged traces of one specified character of weight one, two or three are $X,Y,Z$ respectively. The traces with one, two and three temporal twists decrease in that order. To erase one twist, use the spatial direction of that twist as time. The other twists become static spatial multipliers and the erased twist is a commuting unitary in a positive power trace. The Fourier formulas in §4 give $Z\le X$, $2Y\le X+Z$. Thus if the charged half-clock sum is $r_c$, then each charged half-clock eigenvalue is at most $r_c/3$, giving $u_c\le r_c^2/3$. In the neutral subspace, every momentum outside $\{0,N\}^3$ has signed permutation orbit of size at least six. Hence the moving neutral half-clock sum $y$ contributes at most $y^2/6$ to $u_0$. The remaining neutral list is exactly the even-translation invariant one of §2.

First $r<1$. This is immediate under the trace branch. Under the purity branch,
$$
              \frac{1+u}{(1+r)^2}\ge .36,\quad u\le r,\quad r<2.
$$
If $1\le r<2$ and all weights are at most $r/3$, the purity is at most $(1+r^2/3)/(1+r)^2\le1/3$. Otherwise the largest weight $t>r/3$ is neutral and invariant. By (3) on a singleton and $u\le rt$,
$$
             a_0\ge\frac8\pi\frac{t^2}{(1+t)^2(1+rt)} .
$$
This increases in $t\le1$ for fixed $r$. At $t=r/3$ it increases for $r^3<9$ and at $r=1$ exceeds $.119$. This contradicts (1).

If (4) fails, multiply each excited half-clock weight by a common factor $\alpha\in(0,1)$ to reach equality. This changes only the scalar lists. Purity increases under scaling down, and the lower bound (3) divided by $1+u$ decreases. Indeed the derivative in $\alpha$ of $\alpha^2/[(1+\alpha^2u)(1+2\alpha x+\alpha^2w)]$ has sign $1+\alpha x-\alpha^3u(x+\alpha w)>0$ since $u,w<1$. The multiplicity bounds are homogeneous.

Write the resulting $u_c=.264\theta^2$, $U=u_0=.137(1-\theta^2)$ and $z=1+u=1.137+.127\theta^2$, $0\le\theta\le1$. As $r_c\ge\sqrt{.792}\,\theta\ge .889\theta$, the neutral half-clock sum obeys
$$
 x+y\le\begin{cases}
 .85-.889\theta&\text{under the trace branch},\\
 .778+.100\theta^2-.889\theta&\text{under the purity branch}.
 \end{cases}
$$
For the second inequality square $1.778+.100\theta^2\ge\sqrt{z/.36}$. Each upper bound is convex and lies strictly below the concave $\sqrt U$ at $\theta=.635$ and at $1$. Since $x+y\ge\sqrt U$, we have $\theta<.635$. Both bounds are then at most $B=.85-.889\theta$.

Now $w\le x^2$ and $w\ge W=U-(B-x)^2/6$. We must have $x>.285$. On $0\le\theta\le.635$, $0\le x\le.285$ the function $W-x^2$ is concave and positive at all four corners, with minimum above $.00053$. Finally
$$
           \frac{28}{11}W-.105z(1+2x+W)>0\qquad (.285\le x\le B).         \tag{5}
$$
Indeed for fixed $\theta$ the expression is concave in $x$. At $.285$ use $W\ge .08175$ by endpoint comparison and $z\le1.189$. At $B$ use $W=U$. This expression is concave in $\theta$, since the second derivative of $z(1+2B+U)$ exceeds $-2$ on the stated interval by expansion. Both endpoint values of (5) at $x=B$ exceed $.001$. Now $8/\pi>28/11$ and $w\ge W$ contradict (3). This proves (4). All exclusion steps have strict slack, so joint limiting versions of (1) work as well by taking limits of the bounded scalar lists in this contradiction.

## 4. Spatial enlargement and exact check

Here are the mathematical inputs to the arithmetic so the change of clock is explicit. Follow [the transfer report §§2–4](wilson_swarm/results/transfer-20270101T004559925917Z.md) with $d=M/N\in[d_0,d_0+1/4096]$, $d_0=11/8$. Keep the clock at $N$ while enlarging each side from $2N$ to $2M$. At the original cube, $P=1+u_0$. In the notation of §3 at clock $N$, the four temporal-twist traces in Perron units are
$$
 (W_0,W_1,W_2,W_3)=(P+3X+3Y+Z,\ P+X-Y-Z,\ P-X-Y+Z,\ P-3X+3Y-Z).
$$
At later corners $W_j$ uses only the unexpanded sides. In the new clock along the side being changed, the two quantities $(W_j\pm W_{j+1})/2$ before normalization are traces on electric subspaces in a common static background, without an extra prefactor. Raising their individual spectral lists to $d$ gives, for $C=\ell_{\rm old}^{M}/\ell_{\rm new}^{N}$,
$$
 W'_j/C\le G_d(W_j,W_{j+1}),\qquad
 G_d(a,b)=((a+b)/2)^d+((a-b)/2)^d .
$$
Here $G_d$ is jointly convex and increasing in both coordinates on $0\le b\le a$. The code bounds it by $G_{d_0}(a,b)+a^{d_0}(a-1)_+/4096$, since $s^{d-d_0}\le1+(s-1)/4096$ for $s\ge1$ and $G_{d_0}\le a^{d_0}$.

At change $q=1,2,3$, $b_i$ is the new excited trace at $N$ for one specified pattern of parity with $i$ odd labels on the $q$ enlarged axes. Put $r'=1-1/C$ and $z_i=b_i/C$. Infinite-time pressure monotonicity gives $C\ge1$. The half-period shift exchange of [coupled corners §2](WILSON_COUPLED_CORNERS.md#2-changing-one-side) and ordinary clock interchange give
$$
 z_i-z_{i+1}=\mathbf1_{i=0}r'+s_i,\quad
 2r'=(r')^2+\sum_{\rm new}(v/C)^2-\sum_{\rm old}v^{2d},
 \qquad v=\lambda^N
$$
where sums exclude the Perron state. Here $s_i$ is the old signed $d$-power sum for that spectator pattern, signed by translation through $N$ on the changed axis. These identities use a unimodular change of generators replacing $(0,2M)$ by $(2N,0)$ in the presence of $(N,M)$, and subtracting full periods in any shifted spectators. A negative sign costs an additional reflection pair since $N$ is even. Likewise $M$ is even, so each new parity pattern has multiplicity at least $2^i$.

Use rows $(m_i,A_j)$ whose common probability average dominates $(b_i^-,W_j)$ before the change. At the start use the vacuum, a pure neutral row of mass $.137$ and four charged rows of mass $.264$ on the rays $(X,Y,Z)\propto (1,0,0),(1,0,1),(2,1,0),(1,1,1)$. These generate the nonnegative cone $Z\le X$, $2Y\le X+Z$ by slicing at $X=1$. Equation (4) gives the required mixture, with exact initial twist values. Bound the first $|s_0|$ by $T$ in row average, using the sum of $d_0$ powers of the individual character masses, by convexity. On later rows use the signed endpoints in the code from the stated multiplicities, valid since every $m_i\le1$. For each coordinate split all rows using its common fractional position between the two averaged endpoints. This produces sign vertices with actual means $s_i$.

For each vertex use $P_j$ bounding $G_d(A_j,A_{j+1})$ and $H_i$ as in the code. Solving the differences with $\sum_i\binom qi z_i\le r'+\mathbf E P_0-1$ yields
$z_i\le\mathbf E H_i+\mathbf1_{i=0}r'$ and $W'_j/C\le\mathbf E P_j$. As $C^2\le W'_0\le C\mathbf E P_0$ and $\mathbf E P_0<2$, $r'<1/2$. Discarding the old negative term gives
$$
 2r'\le F(r',\mathbf E H),\qquad
 F(a,H)=a^2+(a+H_0)^2+\sum_{i>0}\binom qi H_i^2/2^i.
$$
For each vertex the code checks $F(R,H)\le2R$ and $F(1/2,H)<1$. Joint convexity gives $r'\le\mathbf E R$ by the barrier on $(\mathbf E R,1/2]$. Weight the output rows by the old probabilities times $(1-R)/(1-\mathbf E R)$ to dominate both lists simultaneously. The last clock change follows by multiplicity and Jensen as in the final line of the test routine.

The following independent arithmetic recheck adapts the transfer report's certificate. Every power is rounded upward, with the quadratic tested again after rounding. In the order shown, the upper bounds multiplied by $10^9$ and rounded up are $1,139175574,135317148,81922964,83894302,56781988$. This proves (2) subject to the stated ordinary transfer identities.

~~~python
from fractions import Fraction as F
from math import comb as B, isqrt, ceil
from itertools import product
D = 10**14
def up(x): return F(ceil(D*x),D)
def root(x): return F(isqrt(int(x*D*D)),D)
def power(x):
    assert x >= 0
    return F(isqrt(isqrt(isqrt(int(x**11*D**8))))+1,D) if x else F(0)
def G(x,y):
    assert x >= y >= 0
    return power((x+y)/2)+power((x-y)/2)+power(x)*max(F(0),x-1)/4096
def test(v,A,T):
    rows = [([v],A)]
    for q in (1,2,3):
        out = []
        for m,A in rows:
            assert max(m)<1
            assert power(A[0])*(1+max(F(0),A[0]-1)/4096)<2
            P = [G(x,y) for x,y in zip(A,A[1:])]
            assert 1 <= P[0] < 2
            I = [(-T,T)] if q==1 else [
                (-2**(i+1)*power(x/2**(i+1)),
                   2**i*power(x/2**i)) for i,x in enumerate(m)]
            for s in product(*I):
                g = [sum(s[i:],F(0)) for i in range(q+1)]
                w = (P[0]-1-sum(B(q,i)*x for i,x in enumerate(g)))/2**q
                H = [max(F(0),up(x+w)) for x in g]
                f = sum(B(q,i)*x*x/2**i for i,x in enumerate(H))
                b = 1-H[0]
                assert f+H[0] < F(1,2)
                R = up((b-root(b*b-2*f))/2)
                assert 0 <= R < F(1,2)
                assert 2*R*R-2*b*R+f <= 0
                H[0] += R
                out.append(([up(x/(1-R)) for x in H],
                            [up(x/(1-R)) for x in P]))
        rows = out
        assert max(max(m) for m,A in rows)<1
    return ceil(10**9*max(sum(B(3,i)*2**i*power(x/2**i)
               for i,x in enumerate(m)) for m,A in rows))
for v in (F(0),F('.137')):
    print(test(v,[1+v]*4,power(v)))
for x,y,z in [(1,0,0),(1,0,1),(2,1,0),(1,1,1)]:
    h = F('.264')
    a = h/(3*x+3*y+z)
    X,Y,Z = a*x,a*y,a*z
    print(test(h,[1+h,1+X-Y-Z,1-X-Y+Z,1-3*X+3*Y-Z],
               3*power(X)+3*power(Y)+power(Z)))
~~~

## 5. Which scale matters

By [coupled corners (1)](WILSON_COUPLED_CORNERS.md#1-result), the $.140$ row at $M$ gives $U_L(L,L,L)\le\exp(-.345L/M)$ for $L\ge164M$. Throughout this step hold the bare coefficient of the **actual** reference pair $(D,P_{\rm phys})$ fixed, with $L=P_{\rm phys}D$. In particular $M/N\le5633/4096$ implies
$$
          .345\,L/M\ \ge\ .345\,\frac{4096}{5633}
                       \frac{P_{\rm phys}}{R}>\frac{P_{\rm phys}}{4R}
                  \qquad\text{when } N\le RD .
$$
The clock threshold $164M$ is automatic for sufficiently large physical periods. The full trace controls both the thermal error and the largest non-Perron eigenvalue since $\lambda_2^L\le U_L$. Apply [the separated smeared reconstruction argument](WILSON_CONTINUUM_BRIDGE.md#3-one-time-inequality-from-separated-tests) on the same retained hierarchy. Arbitrarily large retained periods with arbitrarily late retained meshes suffice. For the particular upstream construction carrying the stronger full-mesh receipt, `YM/R2I/Campaign/Accepted.lean`, `Broad.refine` includes ordered convergence for the same table with the **full mesh sequence** and retained periods. Thus initial period selection can follow raw successes at infinitely many periods, with the meshes chosen independently for each, for that construction. A general `Spec.Final` by itself only supplies its specified mesh sequence.

The subphysical obstruction in the continuum report applies to (1) too. Infinitely many increasing successful raw periods, each with arbitrarily late meshes and $N\le D/j$ at period number $j$, would allow the same full-mesh extraction to give arbitrarily large rates, contradicting a nonzero bounded positive-energy packet for that same selected actor. This explains why a purely microscopic success cannot be the missing estimate.

The unresolved Wilson problem in the second branch is to bound the ordinary rectangular purity and the supremum over **all** bounded invariant cut readings on the same physical witnesses. The latter may depend on the entire spatial cut and the mesh. Fixed smooth local correlations and a calculation for a finite list of classifiers give no such upper bound. The Gaussian construction proves a lower bound on that supremum when neutral weight persists. It has no reverse implication supplying the required upper bound. The separate [local Lean thermal reconstruction](WILSON_THERMAL_OS_GAP.md) does not certify this new pressure recursion or either premise.

