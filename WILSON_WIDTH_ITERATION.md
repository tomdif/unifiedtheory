# From a fractional power of the logarithm to spectral separation

24 December 2026 AST · Conditional theorem for review · [Linear shifted comparison](WILSON_DIRECTIONAL_GROWTH.md) · [Pressures](WILSON_PRESSURE_DYNAMICS.md) · [Transport](WILSON_SCALE_CLOSURE.md)

## 1. Claim and missing input

Use exactly the common rectangular Wilson hypotheses of [the directional comparison, §1](WILSON_DIRECTIONAL_GROWTH.md#1-statement). In particular there is a physical extraction with the reference bound A6, common bulk subtraction, ordinary and diagonal positive Wilson transfers on compatible meshes, and the positive integer-multiplicity readings K1344 for all real periods above a threshold. For $L=L_0e^u$ use
$$
  c(u)=L^4 p_3(L,L,L)=Lh(L,L,L),\qquad a(u)=L^4 p_1(L),
                    \qquad W(u)=Z(L,L,L,L).
$$
Here the subscript of the excess pressure counts finite periods. The largest bulk-subtracted clock exponent on the spatial triple $X$ is $h(X)$. We use $0\le a\le c$. These functions refer to one family at the same bare coefficient on every auxiliary rectangle at a given cutoff.

**Theorem for review.** The two conditions
$$
      c(u)=O(u^{-\nu})\quad\text{for some }\nu>2/3,\qquad
                  \int_0^U a(u)\,du=o(\log U)                    \tag{1}
$$
suffice for separation above finitely many levels. In particular they give the conclusion [K1346](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md#1-assumptions-and-conclusion) on all large comparable rectangles. The [additional field and ordered-limit hypotheses](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md#4-what-this-gives-for-local-fields) are still required for the corresponding reconstructed spectral statement. The result allows a finite cluster at zero. We have **no derivation of (1) from the weak-coupling Wilson action**.

For example the hypothesis on $c$ permits an upper bound $C(\log L)^{-3/4}$ at arbitrary $C$ when the thermal integral obeys (1). The [triangular pressure inequality](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison) also allows $L^4p_2(L,L)$ in place of $c$ in the first hypothesis, by integrating $(L^2c)' \le 6L^5p_2(L,L)$ with respect to $L$.

The point is to bound the growth of the cube trace on a finite interval. Write
$$
 B(u)=\max_{0\le r\le u}W(r),\qquad b(u)=\log B(u).
$$
For each $0<\lambda<1$ there are finite constants $H,C,p_0>0$ for which the following estimate holds. Put $I=[U,V]$, $I^+=[U-H,V+H]$ and assume $U$ sufficiently large, $0<p\le p_0$, and $c\le p$ on $I^+$. Then
$$
 \boxed{\displaystyle
 b(V)-b(U)\le C\left(1+\int_{I^+}a+
                     p^{\lambda/2}\left[1+\int_{I^+}c\right]\right).}       \tag{2}
$$
The loss of an arbitrary small power in $p^{1/2}$ comes from a geometric series and the mass near the origin of a two-dimensional translation grid. We prove (2) before using (1).

## 2. Averages without taking a scale limit

We use the abbreviations
$$
 A=1+\int_{I^+}c,\qquad Q=1+\int_{I^+}a,\qquad E=Q+A p^{\lambda/2}.
$$
Define at shape $\mathbf t$ with four positive sides
$$
 z(u,\mathbf t)=Z(L\mathbf t)/B(u),\qquad
 w(u)=z(u,\mathbf1),\qquad
 F(\mathbf t)=\int_I[z(u,\mathbf t)-w(u)]\,du .
$$
There is no division by $A$. For a specified clock $s$ of $F$ use
$$
 S(s;X)=F(s,X)-s\partial_s F(s,X).
$$
The quantities below may have either sign.

**Constants.** Fix $\lambda$ first. The integer parameters $K,J,v$ for the affine comparison will be fixed later in that order up to interchanging $J,v$. Absolute constants and constants marked $C_\lambda$ in front of a term to be absorbed are independent of the grid, the side multipliers, the interval and $p$. Constants marked $C_*$ may depend on all the fixed choices, including the grid and its divisibility multipliers, but never on the interval, $p$, or the varying width. They may increase from line to line. The fixed padding $H$ covers the bounded changes in $u$ below. For example if $s_0=1/(KJ)$ then one may take $H=10+4\log(KJv)$.

Here and below all fixed-size boxes in the argument have their smallest side at least $1/8$ in dimensionless units before applying the shifted comparison. The finitely many smaller clock values in the shifted comparison are at least $s_0$. For every fixed positive lower side $d\le1$ in use, and $\prod t_i\le C_*/p$, the [top exponent bound K1347](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md#2-small-cube-excess-gives-a-uniform-preliminary-plateau) gives
$$
 z(u,\mathbf t)\le w(u+\log d)
   \exp\left((\prod t_i/d^4-1)c(u+\log d)\right)\le C_* .           \tag{3}
$$
The running denominator at $u$ is at least that at $u+\log d$. We use this estimate also after bounded negative translations of $I$, allowing for one more fixed factor in the padding. Integrating gives $F(\mathbf t)\le C_* A\prod t_i$, since translates of $0\le w\le1$ telescope on the interval and $e^x-1\le C_*x$ for bounded $x\ge0$.

For $x,y\ge1$, $p x y\le C_*$, and fixed bounded $s$ bounded away from zero, we will use
$$
 |F(s,1,x,y)|\le C_* A x y,\qquad
 \int_I B^{-1}\sum_j |D_j| e^{-sD_j}\,du\le C_* A x y,\qquad
                         D_j=-L\eta_j(L,Lx,Ly).                 \tag{4}
$$
For the lower bound on a fixed compact box, bound the value zero of $F$ at the unit cube from above by separate convex interpolation with one target corner and opposite endpoints in a larger fixed box. The target weight is bounded away from zero. To extend first $x$ and then $y$ beyond one, bound the secant to the right of one from below by the secant on $[1/2,1]$, using the upper bound at $1/2$ and the lower bound at one. This gives the stated product. The signed first moment follows from secants in $s$. The negative-energy contribution in absolute value at each $u$ costs at most $xy c(u)z$ by K1347, which proves (4). We need the moment estimate only for clocks near $1/2$ and $1$, with the earlier secants still above $1/8$.

Each $F$ is symmetric and separately convex, with continuous first partials by the positive clock sums and local secant bounds. Differentiation uses only compact intervals at any fixed parameters. The identity
$$
 \mathcal D F:=\sum_i t_i\partial_iF
       = z(V,\mathbf t)-z(U,\mathbf t)+\int_I b'(u)z(u,\mathbf t)\,du
       \ge -C_*                                                  \tag{5}
$$
holds whenever (3) applies. Indeed $b$ is locally absolutely continuous, nondecreasing and increases only at $w=1$. At the cube,
$$
       4\partial_1F(\mathbf1)=w(V)-w(U)+b(V)-b(U).                \tag{6}
$$
For $0<r\le1$ fixed, a useful one-sided estimate is
$$
     F(r\mathbf t)\le F(\mathbf t)+C_* .                          \tag{7}
$$
Use $z(u,r\mathbf t)\le z(u+\log r,\mathbf t)$ and the two endpoint intervals in (3). Both integrals subtract exactly the same $w(u)$.

## 3. A change of length that keeps the earlier clock exact

For fixed $N\ge1$, $1\le t\le N$, $x\ge N$, $y\ge1$ and $p x y\le C_*$ put
$$
                 r=\frac12+\frac{x-1/2}{t}.
$$
We claim
$$
   S(t;1,x,y)\le S(1;1,r,y)+ C_* A p (xy)^2.                     \tag{8}
$$
The additive $1/2$ in the definition of $r$ matters. Dropping it introduces an error that becomes large compared with the conclusion of (2).

At fixed $u$ and rank $j$ put $D(l)=-L\eta_j(L,Ll,Ly)$ for $r\le l\le x$. The [individual-level transport inequality (7)](WILSON_SCALE_CLOSURE.md#3-transport-when-all-three-spatial-lengths-vary) with earlier length $L/2$ gives almost everywhere
$$
 |D'(l)|\le 2y c(u)+\frac{D(l)+C y c(u-\log 2)}{l-1/2}.
$$
Here the planar slope in units $L^2$ is at most $y c(u)$ by first evaluating at side one, and K1347 bounds the earlier exponent. Each ordered rank is locally absolutely continuous and the list length is constant on the segment. With $q=Cxy[c(u)+c(u-\log2)]$ large enough, $D(l)+q\ge0$ and $(l-1/2)(D(l)+q)$ is nondecreasing. Hence
$$
                 tD(x)\ge D(r)-(t-1)q .
$$

The insertion in $S$ is $g(a)=(1+a)e^{-a}$, whose derivative vanishes at zero. For $d=D(r)$,
$$
 g(tD(x))-g(d)\le C_*\big[q |d|+q^2\big]e^{-d/2}.                \tag{9}
$$
For $d\le 2Nq$ use $-q\le d$, the global maximum $g(0)=1$ and Taylor's inequality on a bounded interval. For $d>2Nq$ both arguments are at least $d/2$, and any gain comes from the interval of length at most $Nq$ to the left of $d$. Integrate $|g'(a)|=|a|e^{-a}$ there. Now sum over ranks, divide by $B$ and integrate. For the first term of (9) use $\sup q\le C pxy$ and (4). For the second use (3) and $\int_I q^2\le C (xy)^2 p A$. This proves (8).

The identity
$$
 \frac{F(v,1,x,y)}{v}=\frac{F(N,1,x,y)}{N}
                        +\int_v^N S(t;1,x,y)\frac{dt}{t^2}         \tag{10}
$$
will be applied twice. It is simply the derivative of a quotient.


## 4. From a single long side to two

Set
$$
 \Phi(x)=F(1,1,1,x),\quad D(x,y)=F(1,1,x,y),\quad
 d(X,Y)=\frac{D(X,Y)_+}{XY},\qquad t_+=\max(t,0).
$$
For $X,Y\ge12$, $pXY\le C_*$ we claim
$$
  \frac{\Phi(X)_+}{X}\le4d(X,Y)+C_*(1+A p X),                    \tag{11}
$$
and likewise with $X,Y$ exchanged.

Use (8)–(10) with $v=1,N=12,x=X,y=1$. At shape $(1,1,1,r)$ the three equal derivatives and (5) give
$$
   S(1;1,r,1)\le\Phi(r)+r\Phi'(r)/3+C_* .
$$
Changing variables to $r=1/2+(X-1/2)/t$ cancels the whole $t^{-2}$ weight. With $r_0=1/2+(X-1/2)/12$ the contribution apart from errors is at most
$$
 \frac{ X\Phi(X)-r_0\Phi(r_0)+2\int_{r_0}^X\Phi(r)\,dr}{3(X-1/2)}
 \le\frac23\Phi(X)_+ + C X.
$$
Indeed $\Phi(1)=0$, $\Phi'(1)\ge-1/4$ by (6), and the chord through $1,X$ bounds the integral above by $(X-1)\Phi(X)_+/2$. Convexity gives $D(X,12)\le\Phi(X)_++(12/Y)D(X,Y)_+$. The total coefficient on $\Phi(X)_+$ is $2/3+1/12=3/4$. Taking the positive part and absorbing proves (11).

Two consequences will be useful. For $1\le x\le X$, $1\le y\le Y$,
$$
\begin{aligned}
 \Phi(x)_+/x &\le4d(X,Y)+C_*(1+A p X),\\
 D(x,y) &\le 9xy\,d(X,Y)+C_*xy(1+A p\max(X,Y)).                   \tag{12}
\end{aligned}
$$
The first follows by interpolation to $X$. For the second interpolate on $[1,X]\times[1,Y]$. The four corner values are zero, $\Phi(X),\Phi(Y),D(X,Y)$ and the weights at the far endpoints are bounded by $x/X,y/Y$. This gives the sharper version
$$
 D(x,y)\le \alpha\beta D(X,Y)+(4d(X,Y)+C_*(1+A p\max(X,Y)))(x+y),
 \quad \alpha=\frac{x-1}{X-1},\quad \beta=\frac{y-1}{Y-1}.          \tag{13}
$$

## 5. Controlling rectangles with three long sides

Take the positive integers $C_1,C_2$ of the [two-displacement comparison, §5](WILSON_DIRECTIONAL_GROWTH.md#5-translated-traces-give-a-linear-inequality) at $K,J,v$. They may be arbitrarily large. Write $X_m=C_1m,\ Y_m=C_2m$. Choose a fixed integer $M_0\ge12$, to be increased for finitely many fixed shapes. Take $p$ sufficiently small. Define
$$
 P=\max_{M_0\le m\le p^{-1/2},\ m\ {\rm integer}}
                       \frac{d(X_m,Y_m)}{m^\lambda}.             \tag{14}
$$
A crude bound $d(X_m,Y_m)\le C_* A$ holds by (3). The target is $P\le C_* E$. A term $A p m^2$ at any width in (14) can always be charged to $E m^\lambda$, since $p m^2\le(p m^2)^{\lambda/2}$. In (12) all main terms can thus use $4P m^\lambda$ or $9P m^\lambda$ respectively, and all error terms after division by length or area are bounded by $C_* E m^\lambda$.

Here is the key upper bound. Suppose $m$ is in the range (14), and
$$
           1\le b_0\le \min(x,y),\quad x\le X_m,\quad y\le Y_m,
           \qquad x,y\ge c_* m,
$$
where $b_0$ is any fixed constant in a finite range, $c_*>0$ is fixed and $p m^2 b_0\le1$. Then
$$
        \frac{F(b_0,1,x,y)}{xy}
                        \le (C_\lambda P+C_*E)m^\lambda .        \tag{15}
$$
The leading $C_\lambda$ is independent of $b_0,c_*,C_1,C_2$. Thus a large fixed terminal clock can be used in (10).

To prove it, take $h=1,2,4,\ldots,h_*$ up to the last power of two with $p m^2 b_0 h^3\le1$. In particular $hm\le p^{-1/2}$ and every resulting volume is at most $C_1 C_2/p$. Set
$$
         G_h=\frac{F(1,hb_0,hx,hy)_+}{h^3 b_0 x y}.
$$
Interpolate each of the last three sides $l$ between $1$ and $2l$. Its upper endpoint weight is $(l-1)/(2l-1)\le1/2$. The corner with all three sides doubled therefore contributes at most $G_{2h}$. Each other nonzero corner has one or two long sides. By (12) at width $2hm$, after division by its own product of lengths this costs at most $(9P+C_*E)(2hm)^\lambda$. The two lengths of any pair fit into $X_{2hm},Y_{2hm}$ up to permutation, because $b_0\le x,y$. In $G_h$ each such corner has at least one omitted factor of size $\ge hb_0$. The retained factors have doubled, with weights at most one half each. Consequently
$$
  G_h\le G_{2h}+ \frac{6(9P+C_*E)(2hm)^\lambda}{h b_0}
                                               \quad (h<h_*).    \tag{16}
$$

At $h=h_*$ integrate the upper bound on the clock derivative from $1$ to $hb_0$. With $P_j$ denoting the scaled pressure $L^4p_j$ at arguments multiplied by $L$, [the triangular comparison](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison) gives
$$
 P_3(1,hx,hy)\le P_2(1,hy)+(hx)^{-2}c(u)
                 \le a(u)+[(hx)^{-2}+(hy)^{-2}]c(u).
$$
Thus (3) bounds the derivative by $(hx)(hy)$ times $C_*$ times the integral of this pressure. The initial value is $D(hx,hy)$. This proves
$$
 G_h\le \frac{(9P+C_*E)(hm)^\lambda}{hb_0}
                         + C_*\left(Q+\frac{A}{(hm)^2}\right).
$$
Since $h_*>(p m^2 b_0)^{-1/3}/2$, the last error $A/(hm)^2$ is at most $C_* A p^{2/3}m^{-2/3}\le C_* E$. Sum (16) using $\sum_{i\ge0}2^{i(\lambda-1)}<\infty$, then multiply by $b_0$. This proves (15). In particular the pressure term with two residual powers of width is charged **only at the last scale**. Charging it at the first scale would lose a power of $p$.

## 6. One short clock and two long directions

Now let $w_0\ge1$ be fixed. Assume the hypotheses for (15) at $b_0=w_0^2$, with $2x\le X_m,\ 2y\le Y_m$. We prove
$$
     \frac{F(w_0,1,x,y)}{xy}
                 \le (C_\lambda P+C_*E)\frac{m^\lambda}{w_0}.    \tag{17}
$$
At $(1,1,r,y)$ the two equal partials, (5) and the right secants to $2r,2y$ give
$$
 S(1;1,r,y)\le\frac12[D(2r,y)+D(r,2y)]+C_* .
$$
In fact the two terms $-D(r,y)/2$ in the secants cancel the initial $D(r,y)$. For $1\le t\le w_0^2$ the length $r$ of (8) satisfies $1\le r\le 2x/t$. Apply (12) at $m$ and (8) to obtain
$$
     S(t;1,x,y)/(xy)
          \le 36P m^\lambda/t+C_* E m^\lambda.
$$
Here $A p x y\le C_*E m^\lambda$. In (10) use $v=w_0,N=w_0^2$, applying (15) at the endpoint. The integral of $t^{-3}$ from $w_0$ to infinity is $1/(2w_0^2)$. This proves (17), allowing the error constant to depend on $w_0$.

For use in the grid fix an integer $M$ and write $X=X_M,\ Y=Y_M$. Every pair of wide sides considered below satisfies
$$
           c_* M\le x\le4X,\qquad c_* M\le y\le4Y.
$$
For any of the fixed clocks $t>0$ in the comparison use $d=\min(t,1)$. If $t<1$, apply (7) to replace $(t,1,x,y)$ by $(1,1/t,x/t,y/t)$ from above, up to $C_*$. Apply (17) with
$$
           w_0=\max(t,1/t),\quad
           m=\lceil 8M/d\rceil,\quad (x',y')=(x/d,y/d).
$$
Take $M_0$ large enough and a fixed $\epsilon_*>0$ small enough that all the conditions of (17) hold simultaneously whenever $M_0\le M\le\epsilon_* p^{-1/2}$. There are only finitely many ratios, each positive and fixed before $p$ goes to zero. As $m\le9M/d$, the conclusion is
$$
 \boxed{\displaystyle
 \frac{F(t,1,x,y)}{xy}\le
       C_\lambda P M^\lambda \frac{1}{t\,\min(t,1)^\lambda}
                                       +C_* E M^\lambda .}       \tag{18}
$$
In particular the cost of a small $t$ is $t^{-1-\lambda}$ in the main term. This exponent is essential for averaging the two shifts.


## 7. Closing the bound at a maximizing width

Choose an integer $M$ attaining (14). If $M>\epsilon_* p^{-1/2}$, the crude estimate gives $P\le C_* A p^{\lambda/2}\le C_* E$. Assume henceforth that $M\le\epsilon_* p^{-1/2}$ and $P>0$. In particular
$$
                 D(X,Y)=XY P M^\lambda .
$$

Use the [affine shifted inequality](WILSON_DIRECTIONAL_GROWTH.md#5-translated-traces-give-a-linear-inequality) at sides $1,2X,2Y$ with clocks $s=1/(KJ),1,v$ where $K\ge16,\ J\ge2,\ v\ge2$ are integers. For clarity, translations have independent coordinates $s(I_i-I'_i)$ with the four indices independent uniform on $0,\ldots,J-1$. Averaging the character gives a nonnegative squared modulus. Thus before any substitutions the mean shifted partition function at one is at most the convex combination of the means at $s,v$, with weights $(v-1)/(v-s),(1-s)/(v-s)$. Use the same finite-cutoff period changes, earlier diagonal return and affine tangent as in that comparison. These express a lower bound on the middle mean and an upper bound on the two others by ordinary rectangular combinations, each with total coefficient one. First take the rectangular mesh limit at each fixed $u$. Division by $B(u)$, subtraction of $w(u)$ and integration then give the same inequality for $F$. No shifted limits are used. In this proof the integer $2M$ in the side multipliers is held fixed during this entire operation.

Divide the inequality by $4XY$. We give details of the three estimates to keep track of the constants.

* **Middle.** The final shape after the two displacements are removed has $1-2/K\le t\le1$ and $X\le x\le2X,\ Y\le y\le2Y$. At the upper corner $(x,y)$ of (13) use (11) and (12) to get
$$
    \frac{D(x,y)}{xy}\ \ge\ \frac19 P M^\lambda-C_* E M^\lambda .   \tag{19}
$$
Indeed if $D(x,y)>0$ apply (12) with target $(X,Y)$ and upper corner $(x,y)$. Otherwise (13) has a nonpositive first term with coefficient at least $XY/(4xy)$, and its error after division by $XY$ is at most $C_* E M^\lambda$. In that case $P\le C_* E$ already, so we may stop. For the final clock use convexity
$$
    F(t,1,x,y)\ge(2-t)D(x,y)-(1-t)F(2,1,x,y).
$$
The last term divided by $xy$ costs at most $(C_\lambda/K)P M^\lambda+C_* E M^\lambda$ by (18). The positive multiplier of this shape is between $1$ and $(1+5/K)^2$, and $xy/(4XY)\ge1/4$. The earlier terms have total absolute coefficient at most $(1+5/K)^2-1\le12/K$, clocks in $[1/5,1/4]$ and wide sides in the range of (18). The whole middle expression is therefore at least
$$
         \left(\frac1{36}-\frac{C_\lambda}{K}\right) P M^\lambda
                                               - C_* E M^\lambda .
$$
* **Late.** Dropping the translation and applying (18) at $v$ costs at most $C_\lambda P M^\lambda/v^2+C_*E M^\lambda$ after multiplication by the weight $\le1/v$.
* **Early.** Put $j=\max_i|I_i-I'_i|$ and $k=\max(1,j)$. The clock exchange followed by dropping translations gives time $k s$ and product of wide sides $4XY/k$ (at zero use the ordinary shape). Hence (18) bounds each contribution by
$$
     C_\lambda P M^\lambda s^{-1-\lambda} k^{-2-\lambda}
                                                     +C_* E M^\lambda .
$$
There are $8j$ points on shell $j>0$ and one point at zero. Each point has probability at most $1/J^2$. Use $\sum_{j\ge1}j^{-1-\lambda}\le 1+1/\lambda$. The total cost, also after the early weight, is at most
$$
          C_\lambda P M^\lambda K^{1+\lambda} J^{\lambda-1}
                                                     +C_* E M^\lambda .
$$

Combining the three estimates yields
$$
   \frac{P}{36}\le C_\lambda
        \left(\frac1K+\frac1{v^2}+K^{1+\lambda}J^{\lambda-1}\right)P
                                                       +C_* E .   \tag{20}
$$
Choose $K$ and $v$ first sufficiently large, and next $J$ sufficiently large, so the coefficient on the right is below $1/72$. All three are now fixed. Only after these choices fix $C_2,C_1$, the padding $H$, the base width $M_0$, the terminal fraction $\epsilon_*$ and finally $p_0$. In particular no upper bound on the common multiples $C_1,C_2$ is needed. We have proved $P\le C_* E$.

To finish (2), use $\Phi'(1)\le\Phi(X_{M_0})/(X_{M_0}-1)$, then (11) at $X_{M_0},Y_{M_0}$ and (6). The fixed factor $M_0^\lambda$ goes into the constant. This proves (2).

## 8. From intervals to the cluster

Choose $\lambda<1$ sufficiently close to one that $\nu(1+\lambda/2)>1$. If necessary decrease $\nu$ to a number below one still satisfying this inequality. Fix $q>1$ sufficiently close to one that
$$
                    q(1-\nu)<\nu\lambda/2 .
$$
Cover the tail of the $u$ axis by successive intervals $[U,U^q]$, truncating the last one at the endpoint $V$ of interest. On each padded interval $p=C U^{-\nu}$ suffices by (1). Then
$$
             p^{\lambda/2} A
                 \le C U^{-\nu\lambda/2}(1+U^{q(1-\nu)})=o(1).
$$
The number of intervals up to $V$ is $O(1+\log\log V)$. The padded intervals have bounded overlap, so their thermal costs sum to $o(\log V)$ by (1). Thus (2) gives
$$
          b(V)=o(\log V),\qquad W(V)\le V^{o(1)},\qquad
                              c(V) W(V)\longrightarrow0 .
$$
At any point of nonnegative cube derivative, the signed first moment shows the distance of $W$ from an integer is at most $(2+e)cW$, as in [the integer crossing argument](WILSON_DIRECTIONAL_GROWTH.md#7-the-gap-implication). Indeed the total positive energy times its Boltzmann weight is at most $cW$ there. Count the energies at most one, bound their deficits below one and the tail above one by this moment, and use $-D_j\le c$ for the excess of the negative energies. Thus sufficiently late first upward crossings of half-integers are impossible. This bounds $W$. With $c\to0$, K1345–46 give an integer $k\ge1$ and a $\mu>0$ such that on all sufficiently large triples with $r=\min X,\ \max X\le4r$,
$$
      \max_{j\le k}r|\eta_j(X)|\le e^{-\mu r},\qquad
                                 \eta_{k+1}(X)\le-\mu .
$$
This concludes the conditional argument. An absent next exponent means $-\infty$.


## 9. An explicit choice and checks

For a check of the order of quantifiers, take $\lambda=1-1/k$ with integer $k\ge2$. In (15) the main coefficient can be $9+216k$, since $2^{\lambda-1}\le 1-1/(2k)$ by convexity. In (18) take $D_*=9(9+216k+18)$. The factor 18 comes from integrating the 36 in §6. In (20) a valid coefficient multiplying $P$ is then
$$
 D_*\left(\frac{602}{K}+\frac1{v^2}
                +(9+8/\lambda)K^{1+\lambda}J^{\lambda-1}\right).
$$
The earlier returns cost at most $12\cdot 2\cdot25$ times $D_*/K$, since $xy/(4XY)\le2$ for those rectangles. The loss from the middle clock costs at most $2D_*/K$. The other two coefficients follow directly from §7. Taking these parameters very large is legitimate because the mesh is removed first at fixed shapes. There is no practical claim about the sizes of the resulting boxes.

The [rational checks](scripts/wilson_width_iteration.py) and [record](data/wilson_width_iteration.json) give seven sample choices of the three powers of two, each with coefficient below $1/144$. They also cover 1,728 corner weights, 2,496 choices of final scale, and the clock integration identity on 180 polynomial tests. The [Lean file](UnifiedTheory/Audit/WilsonWidthIteration.lean) verifies 25 deductions including the adjusted length, Euler cancellations, dyadic recursion and maximizing-width argument. Its [axiom checks](scripts/CheckWilsonWidthIteration.lean) use only the standard axioms. Neither these computations nor the Lean lemmas establish the analytic estimates or the dynamical input in (1).

