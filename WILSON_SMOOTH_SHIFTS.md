# Smooth translations and the maximum momentum at finite energy

26 December 2026 · Proof for review given the trace hypotheses · [Integer labels](WILSON_SHIFTED_TRACE_LIMIT.md) · [Short clocks](WILSON_RADIAL_SHORT_BOXES.md) · [Consecutive shifts](WILSON_DYADIC_MOMENTUM.md#4-eliminating-all-nonzero-multiples) · [Target for a gap reduction](WILSON_MOMENTUM_RETURN.md)

## 1. Statement

Take the limiting ordinary Wilson list on real positive spatial periods $X$. Write $k_i\in\mathbb Z^3$, $E_i=\eta_0-\eta_i$ and take the full bulk subtraction. Use the first two links as hypotheses, and the positive diagonal and axial transfers of the isotropic Wilson integral. Uniformly over compact positive spatial shapes and compact sets of the running parameter, we obtain
$$
 \boxed{\displaystyle
       \log(2+\|k_i\|_\infty)\le C(1+E_i)^{3/4}.}                    \tag{1}
$$
In particular, for every real clock $t>0$ the joint translation trace is $C^\infty$ as a function of the three translation fractions. All momentum moments converge absolutely. For each fixed compact family including the clock, all angular derivatives of total order $n$ are bounded by $\exp(C(1+n)^4)$. The proof gives no finite analytic radius in the angles. It uses only ordinary rectangular pressure estimates in addition to the transfer geometry and spectral extraction. The count of states alone would allow arbitrary sparseness of their labels.

The fourth link's sufficient hypothesis $\log(2+M(E))=o(E^{1/10})$ is **not** attained by (1).

## 2. Real estimates used in the proof

Suppress two spectator lengths in a fixed compact positive interval. Write $Z(t,x;\theta)$ for time $t$, tested width $x$, and one translation by a fraction $\theta$ of $x$. Drop $\theta$ for the unshifted case and put $f=Z(t,x;\theta)/Z(t,x)$. Write the tested component of $k_i$ as $p_i$. We use reflection in this coordinate and
$$
  0\le f(t,x;\theta)
     =\sum_i \frac{e^{t\eta_i(x)}}{Z(t,x)}\cos(2\pi p_i\theta)\le1 .
$$
The lower bound comes from the real lattice integral. By the short-clock hypothesis and the bounded vacuum on compact triples,
$$
           0\le\log Z(s,x)\le C s^{-3}
              \quad (0<s\le1,\ x\text{ in a fixed positive compact}).
                                                                    \tag{2}
$$
We also use $0\le\log Z(s,s,s,s)\le C(1+s^{-1})$ on bounded positive lengths tending to zero, an immediate weak version of the short-cube estimate (restoring a fixed bulk normalization adds a term proportional to volume). In fact (2) alone suffices with a slightly worse exponent in §3 by pressure monotonicity.

The following facts for the limiting crossings follow by first taking compatible, sufficiently divisible periods for each fixed rational calculation. For irrational lengths use one rounded common tick unit for the active lengths in each rational-ratio calculation, then continuity of the traces. The spectators need no change. Only fixed ratios and fractions are needed before passing to the limit. We never assign a positive transfer to a renormalized action.

## 3. A pointwise estimate at a balanced clock

For $y$ bounded above and positive there is a polynomial cost in $1/y$ such that
$$
   \frac{e^{y\eta_i(y)}}{Z(y,y)}
          (1+|p_i|)^{1/8}\le C(1+y^{-1})^C .                        \tag{3}
$$
Here the two active sides have length $y$, the spectators are fixed as above, and the width and clock use the same physical unit. We give the details because (3) is needed even for a rare label.

At comparable sides $u,v\asymp y$ and at $u\asymp y/l$, $v\asymp ly$, $l\ge1$, the ordinary log is at most $W l^5$ with $W=C(1+y^{-1})^C$. Indeed the pressure per volume is bounded by that on a cube of side $c y/l$ by monotonicity in all four sides. Multiply back by the actual volume, at most $C y^2$, and use the short-cube estimate. This verifies the geometric bounds of [the consecutive-shift argument](WILSON_DYADIC_MOMENTUM.md#4-eliminating-all-nonzero-multiples) with exponent 5, independently of any small-vacuum assumption in the application there.

For clarity, take even $D$ and put $J=\lfloor(D/100)^{1/7}\rfloor$. Let $F(j)=f(y,y;j/D)$. Then on $4\le j<J$,
$$
                       F(j+1)\ge F(j)-C W/j .                       \tag{4}
$$
Here are the inputs to this use of the consecutive-shift argument. Write
$D/2=(j+1)^2 i+j(j+1)+j^2 h$ with $0\le i<j^2$, $h\ge0$, using the congruence modulo $j^2$ and $D\ge100j^7$. Beginning at width $y$ and displacement $(j+1)y/D$, make $i$ crossings of ratio one, one of ratio $(j+1)/j$, and $h$ of ratio one. A crossing of ratio $\rho=\ell/l$ takes $(x,a)$ to $(\rho x-2a,a/\rho)$, with input and output clocks $\rho x-a,x-a/\rho$. The last width is exactly $y$, with displacement $jy/D$. All widths are comparable to $y$ and the accumulated changes of axial clocks, including the joins, cost $O(y/j)$ in length. The change of the normalized ratio per unit clock at fixed width and fraction is at most $C W/y$ by the spectral derivative and the secant bound for the ordinary log.

The crossing uses the same diagonal closing while changing its clock from $x/(2l)$ to $x/(2l)-a/\ell$. The diagonal period along $(1,-1)$ has length $l(\rho x-a)$ in diagonal units. The [positive kernel bound A3](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#2-closing-with-a-shift) compares the larger-clock trace from below to a power $1+O(a/y)$ of the smaller one with the cost of an earlier unshifted trace. At earlier diagonal clock $(\rho x-a)/(8\ell)$ the unshifted trace is at most the ordinary one at that clock and twice the diagonal spatial period by dropping an axial closing. This costs at most $W l^5$ in the log. The ordinary normalization changes by $O(W a/y)$ after exchanging the axes. Hence the one-sided loss for a normalized crossing is at most $C W l^5 a/y$, using $u^{1+s}\ge u-s/e$ on $[0,1]$. At the exceptional crossing this costs $O(Wj^6/D)$, and at the ratio-one crossings altogether $O(W/j)$. This proves (4).

It follows that the total variation on $|j|\le J$ is $O(W\log(2J))$ for $J\ge2$, since the sum of decreases is bounded and the range is in $[0,1]$. Apply the same estimate after multiplying by $(1-|j|/J)_+$, extending by zero. For an individual nonzero $p_i$ take $D=2|p_i|$. The sum of the tapered coefficients against $(-1)^j$ is at least $J e^{y\eta_i(y)}/Z(y,y)$ by nonnegativity of the Fejér kernel, since this particular phase is $1/2$ modulo one. It is at most half the total variation by shifting one index. Thus the desired probability is at most $C W\log(2D)D^{-1/7}$, absorbing the finitely many small $D$. This proves (3).

## 4. Exchanging a short clock with the spatial length

For $v\ge2y$ in a bounded range, (3) gives
$$
      \sum_i e^{v\eta_i(y)}(1+|p_i|)^{1/8}
          \le C(1+y^{-1})^C Z(y,y) Z(v-y,y).                       \tag{5}
$$
When $v$ is in a fixed positive compact and $y$ is small, this is at most $\exp(C y^{-3})$. To see this for the first factor $Z(y,y)$ use the bound at total volume $O(y^2)$ and the short cube. For the second exchange the axes to apply (2). This is a bound for the **sum**, obtained by using the pointwise probability bound for one clock segment and summing the rest.

Now keep $x$ in a fixed positive compact, choose a large integer $m$ and put $t=x/m$. Use $0<a\le t/8$ with $a/x$ rational. The crossing at ratio $1/m$ gives
$$
    \left|Z(t-a,x;a/x)
       - Z\left(x-ma,t-2a;\frac{ma}{t-2a}\right)\right|
                                       \le a\exp(C/t^3).            \tag{6}
$$
The clock derivative only needs an absolute estimate here. The two tori generated by $(t-a,a),(0,x)$ and $(t-2a,0),(-ma,x-ma)$ have the same diagonal spatial period $m(t-a)(1,-1)$ and the same closing. Their diagonal clocks are $t/2$ and $t/2-a$, respectively. The earlier clock $(t-a)/8$ divides the diagonal spatial length with quotient $8m$, hence its unshifted trace is at most $Z((t-a)/8,2m(t-a))$. The second length remains in a fixed positive compact. For the derivative bound use also the later diagonal clock $t-a$ with quotient $m$, so both ordinary majorants have log at most $C/t^3$. In a spectral sum $\sum_i c_i e^{s\mu_i}$ with $|c_i|\le1$, a gap of at least $ct$ to the earlier and later clocks bounds the absolute derivative by $C/t$ times the sum of their unshifted traces, by separating the signs of $\mu_i$. This proves (6), absorbing the polynomial factor. The argument can be made on the fine grids before taking limits. It requires no limiting momentum result for the diagonal transfer.

The ordinary traces at the two sets of lengths in (6) differ by at most $a\exp(C/t^3)$ by axial exchange and the same spectral estimate on ordinary clocks. Indeed for the long clock derivative with the short width, the two bounding traces are estimated after exchange. Changing the first clock to $t$ on the original box, with or without a translation, costs the same bound. Put $y=t-2a$, $v=x-ma$. In (5) the new translation fraction has magnitude at most $C a/t^2$. Using $1-\cos(2\pi u)\le C|u|^{1/8}$ there gives
$$
       0\le Z(t,x)- Z(t,x;a/x)\le \exp(C/t^3) a^{1/8}.              \tag{7}
$$
All constants are independent of $m$. This is the reason for using reciprocal **integer** ratios in (6). The unshifted diagonal bound has a spatial period of order $x$, even as the input clock decreases.

## 5. Growth and smoothness

If $|p_i|\ge4m$, take $a=x/(2|p_i|)\le t/8$ in (7). The loss on this one term is $2e^{t\eta_i(x)}$. The other losses are nonnegative. Therefore, since the top exponent is nonnegative,
$$
                 \log(2+|p_i|)\le C(1+tE_i+t^{-3}).
$$
For $|p_i|<4m$ the same bound is immediate. Choose $m$ comparable to $(1+E_i)^{1/4}$ with its minimum large enough for §4. Apply the argument in each direction to obtain (1).

For the derivative assertion, put half the clock into summability and maximize $C n(1+E)^{3/4}-tE/2$ in $E\ge0$. This gives the stated $\exp(C_t(1+n)^4)$ bound and permits termwise differentiation with uniform convergence. Equivalently at each positive time the weights are summable even after inserting
$$
                 \exp\!\left(c_t[\log(2+\|k\|_\infty)]^{4/3}\right)
$$
for sufficiently small $c_t>0$. The estimates concern the limiting list. They do not compare a divergent-energy sequence on a finite grid with an unwrapped momentum outside its principal zone.

