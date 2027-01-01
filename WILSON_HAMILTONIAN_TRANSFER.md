# From the spatial Hamiltonian estimates to finite Wilson transfer steps

29 December 2026 · Proof for review · [Earlier norm bounds](WILSON_SPIN_RESOLVENT.md) · [Averaged generator](WILSON_AVERAGED_CLOCK.md) · [Periodic argument](WILSON_PERIODIC_CORRECTION.md) · [Checks](scripts/wilson_periodic_clock_checks.py) · [Finite deductions](UnifiedTheory/Audit/WilsonPeriodicClockBounds.lean)

## 1. Bounds on the actual transfer

Use real temporal and spatial Wilson coefficients $b,s$, with the unit quaternion half trace convention on the four-dimensional $SU(2)$ lattice. Write $d=bs$ and let $\gamma$ be the gap per time step of the physical transfer on an arbitrary periodic spatial cube of side at least six. The [Hamiltonian proof](WILSON_SPIN_RESOLVENT.md) supplies comparison functions on these same spatial lattices. The conclusion here is for the discrete Wilson kernel, including all the spatial plaquettes.

In each row, whenever $b\ge b_0$ and $0\le d\le d_0$ we obtain $b\gamma\ge g$. The last column is a lower bound on $\liminf_{b\to\infty}b\gamma$, uniform over the same spatial cubes and interval of $d$. The two auxiliary columns are used in the proof.

| $d_0$ | $b_0$ | $u_*$ | $r/(3-S)$ | $g$ | Limiting lower bound |
|---:|---:|---:|---:|---:|---:|
| 0.4040 | 1000 | 0.202 | 0.29 | 1.232 | 1.872224 |
| 0.4183 | 2000 | 0.286 | 0.43 | 0.651 | 1.239873 |
| 0.4250 | 5000 | 0.355 | 0.47 | 0.404 | 0.806639 |
| 0.4300 | 100000 | 0.455 | 0.32 | 0.163 | 0.242553 |
| 0.4305 | 200000 | 0.470 | 0.45 | 0.088 | 0.161182 |

The large lower thresholds on $b$ reflect uniform error estimates on **all** spins. The [direct comparison](WILSON_UNEQUAL_COUPLING_GAP.md) has more useful thresholds at smaller $b$. At the last row we can take $bs=0.4305$ and refine the time spacing $1/b$ at fixed spatial spacing. At equal Wilson coefficients the product would instead be $b^2$. That trajectory eventually violates all five rows.

## 2. Verification of the periodic correction

For each row put
$$
       x=\tfrac23d_0,\qquad a=161/208,\qquad y=a x^2,\qquad
       c=1-2(x+y),\qquad S=6(x+y+c u_*) .
$$
Then the [earlier network bound, §7](WILSON_SPIN_RESOLVENT.md#7-passage-to-a-gap-and-replay) gives a real centered symmetric solution $f_0$ of
$$
         (C/2)f_0=dV+\tfrac12 Q\Gamma(f_0,f_0),
              \qquad S(f_0)\le S<3 .
$$
The notation is that of [the averaged clock](WILSON_AVERAGED_CLOCK.md), with $C$ the sum of the link Casimirs. In particular the norm for the earlier estimate has been multiplied by six. The same proof gives
$$
              S(f_0-f_1)\le S-6x,\qquad f_1=dV/6,                 \tag{1}
$$
because the bound on the second term is $6y$ and that on the remaining terms is $6c u_*$. Both statements use majorants at $d_0$ also when $d<d_0$.

Use (1) of [the periodic correction](WILSON_PERIODIC_CORRECTION.md#1-a-norm-test) with $r$ as in the table. For a rational verification set $u=w+r$ and use
$$
   \exp u\le \sum_{j=0}^{31}\frac{u^j}{j!}
                    +\frac{u^{32}}{32!}\frac1{1-u/33},\quad 0\le u\le3.
$$
At $b=b_0$ the [replay](scripts/wilson_periodic_clock_checks.py) checks both inequalities, with more than $10^{-6}$ slack in the second. Increasing $b$ increases $\alpha$ and decreases the error terms and $w$. For the subtracted term in that test use $P(u)-HS^2/6=H(u^2-S^2)/6+J(u)$, which is nonincreasing as well. This proves the test for the full indicated interval. In particular the exact Perron trajectory of centered logarithms satisfies $\sup_t S(f(t))\le u$. In addition to (1),
$$
                      \sup_t S(f(t)-f_1)\le u-6x .                  \tag{2}
$$
This follows directly from the size of the sawtooth $\sigma V$, the size $r$ of the periodic correction and the bound on $f_0-f_1$.

## 3. Recovering the Hamiltonian lower bounds

Use the excited ratio $v(t)$ of [the period argument §4](WILSON_PERIODIC_CORRECTION.md#4-ratio-of-eigenvectors). Measure it by
$$
                 \mathcal E=\sum_{\mathbf n\ne0}
                        \frac{W(\mathbf n)}{2A(\mathbf n)}
                                               \|v_{\mathbf n}\|_A .
$$
Here $A(\mathbf n)$ is the **averaged positive rate**, and $\|\cdot\|_A$ the network projective cost. Write $l,h$ for the parts of $\|v\|_W$ on fundamental square labels and on all other nonconstant labels. Square labels have $W=12$, all other nonconstant labels have $W\ge18$. Indeed a support has no degree-one vertex, a cycle of length four must be a square and there are no five-cycles. A fifth support edge cannot be a chord of a square. In the case of just four edges all labels must coincide by bivalent invariance, and a label at least two gives $W\ge64/3$. Thus
$$
                \mathcal E\le l/(24\alpha)+h/(36\alpha).
$$
The linear contributions to its upper derivative are exactly $-(l+h)/2$. All nonlinear terms together cost at most $P'(u)(l+h)/(2\alpha)$ by the averaged comparison and (2). We now improve the portion charged to the quadratic derivative with $f_1$ and the square part $v_l$.

In the previous bound this portion can be assigned $H x l/\alpha$. Indeed the quadratic derivative has coefficient $H/3$ before the weight, $S(f_1)$ is assigned $6x$, and (2) bounds the rest. Instead, the heat calculation [at (6)](WILSON_SPIN_GRADIENT.md#4-the-first-two-orders-and-a-three-link-saving) gives
$$
        \sum_{\mathbf n\ne0}\frac{W(\mathbf n)}{C(\mathbf n)}
                       \|\Gamma(f_1,v_l)_{\mathbf n}\|_A\le a x l .
$$
Every input link label in this calculation is zero or one. At a contact the difference of the averaged quadratic insertion from the heat one costs at most $2w_1^2/b$ by [the comparison (5)](WILSON_AVERAGED_CLOCK.md#2-cost-of-replacing-the-generator-by-the-heat-generator). Summing gives at most $12 x l/b$ before any weight. On the output all link labels are at most two. Thus $2A(\mathbf n)\ge(1-1/b)C(\mathbf n)$ by (3) of the same comparison. Using also $W\le C$, the replacement price is at most $(a+12/b)x l/(1-1/b)$. Since $H/\alpha\ge1$, set
$$
        \eta=x\left[1-\frac{a+12/b}{1-1/b}\right]>0,
                       \qquad \Delta=\alpha-P'(u)>0.
$$
It follows that
$$
       D^+\mathcal E\le-\frac{\Delta}{2\alpha}(l+h)-\eta l .
$$
Integration and the periodic endpoint ratio now give
$$
                 \boxed{\displaystyle b\gamma\ge
                     \min(18\Delta,12\Delta+24\alpha\eta).}          \tag{3}
$$
This is the finite test used in the table. Its two arguments are nondecreasing for $b\ge b_0$ at fixed comparison data.

For the limiting column, take any sufficiently small **fixed** $r>0$. As $b\to\infty$, the two strict conditions in the periodic correction hold because $S<3$, $(S+r)/6<1/2$ and $((S+r)^2-S^2)/12<r/2$. Apply (3) first with this fixed $r$, then take $r\downarrow0$. This gives
$$
       \liminf b\gamma\ge\min(18\epsilon,\ 12\epsilon+12(1-a)x),
                      \qquad \epsilon=c(1/2-u_*).
$$
These are the same lower bounds as for the [spatial Hamiltonian](WILSON_SPIN_RESOLVENT.md), now for sequences of discrete transfers even with arbitrarily increasing spatial volume. This does not assert convergence of every energy level, nor a uniform estimate as the spatial cutoff is removed at physical coupling.

The table relies on the analytic spin-network argument of the earlier estimate and its finite upper-tail certificates. The [new check](scripts/wilson_periodic_clock_checks.py) verifies the additional inequalities. It is separate from the [original replay](scripts/wilson_spin_resolvent.py) and [cubic contacts](scripts/wilson_spin_cubic.py), which check the data supplying $u_*$.
