# A corner obstruction for rectangular Wilson heat baths

1 January 2027 · Analytic finite proof · [Three-cylinder response](WILSON_CYLINDER_WARD.md)

Use the ordinary periodic four-dimensional defining $SU(2)$ Wilson law with probability Haar and coefficient $\beta>0$ multiplying the scalar part of each plaquette. A rectangular block $B$ updates the positive links whose **initial** vertex lies in the block. Let $P_B$ be this exact Gibbs conditional expectation, freezing all other links. These blocks partition all links when their vertex sets tile. The construction also works for updates of just the links with both endpoints inside, but those updates alone leave edges between blocks.

Two uniform estimates fail even on gauge-invariant readings.

* On a tiling by boxes of side $m\ge2$ with at least two boxes per axis, the ordinary whole-block total-variation influence matrix has spectral radius greater than one for $\beta\ge 2/3$. For **every** fixed $\beta>0$, its lower bound tends to at least four as $m$ grows. Each witness can be read by plaquettes. This concerns variation of the full conditional output, including the boundary.
* For $\beta\ge512$, the heat bath on any one such box increases the Lipschitz seminorm of a fully symmetric, vacuum-centered observable by a factor at least $\beta/216$. The metric is the sum of round link distances, also after taking the gauge quotient. The result holds at every block size and requires no long-distance behavior of the measure.

The estimates use worst exterior fields. They leave open averages over the actual exterior law, overlapping updates followed by a restriction to the interior, and estimates on a particular posterior rather than the whole symmetric class.

## 1. An extra Haar degree of freedom at a corner

Take $B=\{0,\ldots,m-1\}^4$. First take its lower corner $x=0$. Write $U_i$ for its four outgoing links. Incoming links are frozen. At $x$, every face with two outgoing edges is invariant under $U_i\mapsto gU_i$ simultaneously, by cyclicity. A face between an outgoing direction $i$ and a negative direction $-j$, $j\ne i$, has only one updated edge. Its contribution to the scalar action is
$$
                           U_i\cdot a_{ij},
$$
with a unit quaternion $a_{ij}$ specified by the three frozen edges. The two incoming directions of an entirely external face do not enter the conditional law.

**Independent controls.** Set the crossing links to identity. The parallel exterior link from $x-e_j$ to $x-e_j+e_i$ specifies $a_{ij}$ freely. It occurs in no other face containing an updated edge, since reaching the block from this link requires the positive $j$ shift. The twelve assignments are independent. In particular we can choose each triple $a_{ij}$, $j\ne i$, to have sum zero. The conditional law then has a fresh independent left Haar action at $x$, even though the exterior is fixed. This is an exact invariance of the conditional density.

More generally if only the sum for one $i$ is changed to $H$, the conditional law relative to the zero-sum one is proportional to $e^{\beta U_i\cdot H}$. Under the zero-sum law $U_i$ is Haar and independent of the entire invariant data at $x$, including $U_i^{-1}U_l$ for all $l\ne i$. This follows by averaging over the left action. Thus under the tilt only this Haar coordinate changes. The other invariant data retain their joint law. External factors containing only frozen links cancel.

## 2. Total variation, with amplification along a block edge

Fix a negative neighbor $B-e_j m$ of $B$. Choose different directions $i,j,k,l$. In row $i$ choose $a_{ik}=1,a_{il}=-1$ and vary $a_{ij}$ from $1$ to $-1$, leaving the other rows at sum zero. The varied edge lies in this one neighbor. The same test in both boundary fields is the scalar part of the $(i,-k)$ face, namely $z=\operatorname{Re}U_i$. Its law is proportional to
$$
                       e^{\pm\beta z}\sqrt{1-z^2}\,dz,\qquad -1<z<1 .
$$
In particular the total-variation influence from that neighbor is at least
$$
 \tau(\beta)=
 \frac{\int_0^1\sinh(\beta z)\sqrt{1-z^2}\,dz}
      {\int_0^1\cosh(\beta z)\sqrt{1-z^2}\,dz}.
$$
Indeed the event $z>0$ witnesses the difference. The function is increasing, since its derivative is the covariance of sign and coordinate under the positive tilt. Using $\sinh(\beta z)\ge\beta z$ and $\cosh(\beta z)\le 1+z^2(\cosh\beta-1)$ gives
$$
 \tau(\beta)\ge \frac{4\beta}{3\pi[1+(\cosh\beta-1)/4]} .
$$
At $\beta=2/3$ this exceeds $1/4$, since $\cosh(2/3)<5/4$ by its series. Apply this to each of the four predecessor directions. Every row sum is at least $4\tau$, hence the spectral radius is at least $4\tau$ by iteration on the constant vector. Arbitrary positive scalar block weights cannot restore the Dobrushin condition.

For a stronger bound take centers $x=t e_i$ with $t$ odd and $1\le t\le m-2$. There are $q=\lfloor(m-1)/2\rfloor$ such centers. The updated incident directions now include **both** $\pm i$. Orient them outwards, inverting the incoming link. They each have three frozen staples. Each other updated incident direction has two frozen staples, and these two may be chosen antipodal. Every pair of updated incident directions in a face again respects the local gauge action. Every frozen staple still has its own exterior parallel control, using the tail $x-e_i-e_j$ for the $-i,-j$ face. Controls are distinct since no centers are adjacent. The crossing edges are kept at identity. The simultaneous left gauges at all the centers therefore supply independent Haar coordinates $U_{+i}(x)$ before tilting. Change the $+i,-j$ controls together, all within the same predecessor block. The $q$ observed scalar plaquettes have exactly the product of the preceding tilted laws.

Writing $Z_1(\beta)=\int_{S^3}e^{\beta\operatorname{Re}u}\,du$, the affinity of the two product laws is $Z_1(\beta)^{-q}$. Total variation is at least one minus affinity. As $Z_1(\beta)\ge1+\beta^2/8$, the spectral radius is at least
$$
                 4\big[1-(1+\beta^2/8)^{-q}\big].                        \tag{1}
$$
The plaquette witnesses use an unchanged exterior return path. They survive gauge identification with that exterior pinned. A quotient discarding all cross-boundary plaquettes would lose these witnesses and is a different comparison. The argument also applies to essential suprema, since the conditional integrals vary continuously and every open set of exterior link values has positive Wilson measure.

## 3. Symmetry and vacuum centering do not control the worst gradient

Consider
$$
       F(U)=\sum_f(\operatorname{Re}U_f)^2-\mathrm{constant},
$$
choosing any vacuum or finite-measure centering. This is invariant under translations, signed coordinate permutations, gauge and center transformations. It has linkwise Lipschitz constant at most six, since a link occurs in six faces and $|d(\cos^2 t)/dt|\le1$. Equivalently $\mathrm{Lip}(F)\le6$ in the sum of round distances. The bound descends to the infimum over gauge representatives. The heat bath also preserves gauge invariance by a Haar change of variables.

Return to the corner of §1. In row $i$ take three equilateral vectors in a two-plane $E\subset\mathbb R^4$. In each of the other three rows independently choose a uniformly rotated equilateral triple. These choices are only a device to find a deterministic exterior. At zero sum the conditional law of the updated fields is independent of all these choices by the independent-controls observation. Change just one vector $a$ of row $i$ to $a'=a\cos\delta+v\sin\delta$, where $v$ is a unit normal to $E$ and $\delta=2\arcsin(4/\beta)$. The change is realized on its one parallel exterior link. Now $H=a'-a$ and $\beta|H|=8$. The distribution of $U_i$ is the spherical tilt of strength eight toward $w=H/|H|$, with $|\mathrm{proj}_E w|=4/\beta$.

The sum of the three **original** squared readings in row $i$ is $\tfrac32|\mathrm{proj}_E U_i|^2$, with initial mean $3/4$. For the tilted spin each transverse second moment is $M(8)/8\le1/8$, where $M$ is the mean along the tilt. Indeed integration by parts in the density $e^{8z}\sqrt{1-z^2}$ gives $8\mathbb E(1-z^2)=3\mathbb E z$. The longitudinal second moment is at most one. Thus the new mean of the original row is at most $3/8+24/\beta^2$.

Every face not involving the altered exterior link or a single updated corner edge has unchanged mean, by invariance under the corner gauge and §1. The other three single-edge rows each average to a constant over their random triples, since each marginal vector is uniform and the conditional law is independent of those triples before and after the tilt. Finally replacing $a$ in the observable itself costs at most $6\delta$ across all faces of the varied exterior link, including the changed face already counted using its original vector. Consequently for some fixed choices of the other triples the decrease in $P_BF$ is at least
$$
                  3/8-24/\beta^2-6\delta>1/4\qquad (\beta\ge512),
$$
using $\delta\le9/\beta$. The two exteriors differ by round distance $\delta$ on just one link and their quotient distance is no larger. Hence
$$
                \mathrm{Lip}(P_BF)\ge\beta/36
                        \ge(\beta/216)\,\mathrm{Lip}(F).               \tag{2}
$$
On the unquotiented space the same lower bound is attained as a derivative lower bound somewhere along that single-link arc by the mean value theorem.

Equations (1) and (2) concern different norms. Neither precludes contraction on typical boundaries or a multiscale coupling with separately controlled exceptional sets. The [cylinder test](WILSON_CYLINDER_WARD.md) asks for an average conditional variance of a specific predictor. A worst-boundary derivative estimate over all symmetric readings would be a strictly different input.

## 4. Exact threshold for the single-link test

For one link, each of its 18 neighboring links belongs to one of its six incident faces, and contributes to just one staple. Take all periods at least four. For $0\le\beta\le 2/15$ the exact worst total-variation influence of **each** neighbor is $\tau(\beta)$ from §2. Consequently the threshold of the single-link Dobrushin test improves from $1/9$ to
$$
        \boxed{18\tau(\beta_*)=1,\qquad .13103<\beta_*<.13104 .}       \tag{3}
$$
For the bracket use $I_j=\int_0^1 z^j\sqrt{1-z^2}\,dz$, $I_0=\pi/4$, $I_1=1/3$, $I_{j+2}=I_j(j+1)/(j+4)$. Expand numerator and denominator through degree seven with absolute remainder at most $e^{2/15}(2/15)^8/8!<4\cdot10^{-12}$ in each. At $.13103$ the resulting $18\tau-1$ lies between $-6$ and $-5$ times $10^{-6}$, at $.13104$ between $70$ and $71$ times $10^{-6}$. Strict monotonicity was proved in §2.

For the lower bound choose the other five unit staples to sum to zero, for example an antipodal pair and an equilateral triple. They use disjoint links outside the updated edge. Vary the specified neighbor to switch the remaining staple between antipodes. The same gauge-invariant scalar plaquette test as in §2 works using the fixed positive member of the antipodal pair. This lower bound holds at **all** couplings and by itself prohibits the test for every $\beta\ge\beta_*$.

### Upper bound on the tilted sphere

Let $U$ be uniform on $S^3$, $Z(v)=\mathbb E e^{v\cdot U}$, $L(v)=\log Z(v)$. The two conditional fields have norms at most $6\beta$ and difference of norm $2d\le2\beta$. After orthogonal coordinates, interchanging the two fields if needed, they are
$$
                 v_\pm=(m\pm d,h,0,0),\quad m,h\ge0 .
$$
The case $d=0$ is immediate. Throughout the ball $|v|\le4/5$,
$$
     \frac5{22}I\le \nabla^2 L(v),\qquad
     \frac5{22}\le\frac{L'(r)}r\le\frac14\quad(r=|v|),                   \tag{4}
$$
using radial notation and a continuous value at zero.

Indeed $\cosh z\le1+8z^2/15$ there by geometric domination of its series after the constant, so $Z(v)\le1+(8/15)r^2/4<11/10$. Write $X$ for the coordinate along $v$. Then $L'(r)\ge r/(4Z(v))$ by the sinh series. Integration by parts gives $L'(r)/r=(1-\mathbb E_r X^2)/3$ under the tilt. The difference $\mathbb E_r X^2-1/4$ equals $\operatorname{Cov}(X^2,\cosh(rX))/Z(v)$ with the untilted covariance. It is at least $r^2/(32 Z(v))$ by the quadratic term, $\mathbb E X^4=1/8$, and monotonicity of all other even powers in $X^2$. This proves the transverse estimates. The radial eigenvalue satisfies
$$
 L''(r)=\mathbb E_r X^2-L'(r)^2
       \ge 1/4+(5/176-1/16)r^2\ge5/22 .
$$

Put $t=(L(v_+)-L(v_-))/(2d)$. Integrating the radial derivative in the squared radius gives $5m/22\le t\le m/4$. Write $x,y$ for the first two coordinates of $U$. The total variation is exactly
$$
     \frac{N}{\sqrt{Z(v_+)Z(v_-)}},\qquad
     N=\mathbb E\left[e^{mx+hy}|\sinh(d(x-t))|\right].
$$
The denominator is at least $Z_1(d)[1+(5/44)(m^2+h^2)]$ by (4), Taylor's inequality from the two fields $(\pm d,0,0,0)$ and cancellation of the linear terms. To bound the numerator put $A=\mathbb E\sinh(d|x|)$, $k=\mathbb E|x|=4/(3\pi)$. Then $dk\le A\le(251/250)dk$, using $\sinh z/z\le e^{z^2/6}$ from the series. Split the absolute value using the sign of $x$, correcting it on $0<x<t$. This gives
$$
 \begin{aligned}
 N={}&\cosh(dt)\mathbb E[e^{mx+hy}\sinh(d|x|)]\\
     &-\sinh(dt)\mathbb E[e^{mx+hy}\operatorname{sgn}(x)\cosh(dx)]\\
     &+2\mathbb E[\mathbf1_{0<x<t}e^{mx+hy}\sinh(d(t-x))].
 \end{aligned}
$$
The following bounds are after division by $A$.

* The first term is at most
  $$
    (1+(8/15)m^2/900)
    \left(1+\frac8{15}\frac{251}{250}\frac{2m^2+h^2}{5}\right)
    \le 1+.215m^2+.108h^2 .
  $$
  Simultaneous sign symmetry replaces $e^{mx+hy}$ by its cosh. Use $\mathbb E|x|x^2=2k/5$, $\mathbb E|x|y^2=k/5$, vanishing cross term, $dt\le m/30$, and $m^2+h^2\le16/25$.
* The second term is at most $-(5/22)(250/251)m^2\le-.226m^2$. Indeed the expectation there is at least $mk$ by separate sign symmetry.
* At fixed $x$, $\mathbb E[e^{hy}\mid x]=\sinh(h\sqrt{1-x^2})/(h\sqrt{1-x^2})$, by uniformity on the remaining two-sphere. On $[0,t]$ this times $e^{mx}$ is at most $e^{m^2/4+h^2/6}\le6/5$. The density of $x$ is at most $2/\pi$. Hence the last term costs at most $(3/2)(6/5)(251/250)m^2/16\le .113m^2$.

Thus $N/A\le1+.108(m^2+h^2)$. This loses less than the denominator gains, since $.108<5/44$. Total variation is at most $A/Z_1(d)=\tau(d)\le\tau(\beta)$. This proves (3) with the exact conditional influence. The comparison in this section does not require the many-edge conditional cancellations of §1.

## 5. Explicit three-cylinder consequence below the threshold

Set $L=PD\ge 6$ ticks, $a=18\tau(\beta)<1$, and $n_j=L+2Dj$ for $j=0,1,2$. At fixed spatial sides $L$ put $F_j(b)=\log Z_b(n_j)$ in the ordinary probability Haar convention. Then
$$
   0\le 1-e^{-(F_0-2F_1+F_2)(\beta)}
   \le (F_0-2F_1+F_2)(\beta)
   \le 96\beta L^3(L+2D) a^{L/2-2}.                                      \tag{5}
$$
Here $P$ is a positive multiple of four. At any $0\le b\le\beta$ compare each outer ring with the middle one. Freeze the exterior of all links with tail times $[-r,r]$ in both, $r=L/2-2$. Their interior update rules coincide. Couple random-scan single-link updates by maximal coupling of the two conditional densities. There is a stationary coupling for each frozen pair of exteriors. Indeed the common part uses the minimum of the two continuous densities, with the remaining parts drawn independently after normalization. The resulting kernel is Feller, including where the residual mass tends to zero. Average iterates of the product of the conditional laws on the compact space and take a limit. Both marginals remain the correct conditional laws.

At stationarity the probability of disagreement at an interior edge equals the expected disagreement upon updating it. By §4 it is at most $a$ times the maximum disagreement probability at a neighboring edge, with exterior probabilities bounded by one. Each step to a neighbor changes the time index by at most one. Every edge of a face based at time zero therefore has disagreement probability at most $a^r$. A plaquette expectation changes by at most $8a^r$ by the four-edge union bound and the range of its scalar part. This is uniform over the frozen data.

Differentiate in $b$. Each $F'_j$ is $6L^3n_j$ times the orientation-averaged expectation of the plaquette scalar part minus one. Subtract the same middle expectation in all three terms using $n_0+n_2=2n_1$, then integrate from zero. This gives (5), with nonnegativity by the transfer Gram identity. The bound yields a rate only in the indicated small-coefficient range. The actual defining family has $\beta\sim(11/(3\pi^2))\log D$ and eventually leaves it. The block obstructions above explain why simply increasing the size in the same worst-case comparison cannot repair that loss.
