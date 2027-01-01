# A two-dimensional shift test for the residual pressure

[Residual pressure](WILSON_PRESSURE_DYNAMICS.md#4-the-residual-at-faster-thermal-decay) · [Clock test](WILSON_LOCAL_CLOCK.md#7-size-of-the-outstanding-estimate) · [Finite checks](scripts/wilson_residual_test.py) · [Record](data/wilson_residual_test.json)

If the residual $\kappa$ is positive, a particular combination of **shifted log traces** must be strictly negative on the scale of the transverse area. This uses Wilson's positive diagonal transfer as well as ordinary transfers. Only two clocks are needed. Section 4 gives a sufficient sign test on the momentum distribution, and §5 explains why positivity of an ordinary transfer does not establish that sign.

## 1. Setup and result

Assume the [common physical extraction](WILSON_PRESSURE_DYNAMICS.md#1-same-coefficient-pressures), including A6 and A76, and
$$
 \int^\infty t^3 p_1(t)\,dt<\infty .
$$
Use all sectors and the actual common isotropic Wilson coefficient on every auxiliary box at one cutoff. Write $L=L_j=2^{j-1}L_1$ for the physical side. In particular
$$
 L^4 p_2(aL,bL)\longrightarrow\frac{\kappa}{a^2 b^2},
 \qquad L^4p_1(aL)\longrightarrow0
 \quad(a,b>0\text{ fixed})
$$
by [the residual theorem](WILSON_PRESSURE_DYNAMICS.md#4-the-residual-at-faster-thermal-decay). These assumptions are conditional.

Use spatial sides $(L,ML,ML)$, with $M=M_j$ specified below. At time $uL$ close by a translation $(0,xL,yL)$. Let $Z_u(x,y)$ denote the finite mesh partition and $\rho$ the top eigenvalue of the ordinary one-tick transfer on these same spatial sides. For $n$ ticks in $L$ put
$$
 f_u(x,y)=M^{-2}\log[Z_u(x,y)/\rho^{un}].
$$
The integrals are strictly positive. The shifts are physical displacements in units of $L$, **not** fractions of $ML$. The expression is unchanged by bulk subtraction.

Fix $N=2^{16}$ and $s=1/(128N)$. Independently draw $x$ and $y$ as $s(I-I')$ with $I,I'$ independent uniform on $\{0,\ldots,N-1\}$. In each expectation the argument is a log trace at a deterministic shift. Define
$$
 \mathcal S=\mathbb E f_s(x,y)-\mathbb E f_1(x,0)
                  -\mathbb E f_1(0,y)+ f_1(0,0).
$$
Take $M_j=Cj^2$ for a fixed positive integer $C$ divisible enough for the following conditions at each positive grid difference $d$,
$$
 M/d,\qquad m=M/(1+d),\qquad md/(1-d),\qquad 4m/(1-d)
      \quad\text{are integers}.
$$
Such a $C$ exists by clearing finitely many rational denominators. The constants here are large. At each fixed $j$ take mesh lengths $n$ divisible enough that all indicated rational coordinates and transfer readings, including even clock requirements, are exact. Rounding $n$ to such multiples retains the ordinary limits by the rectangular comparison. Take the mesh limit first on the common extraction. The result is
$$
 \boxed{\displaystyle
 \limsup_j\limsup_{\rm mesh}\mathcal S
    \le \left(\frac{137}{512}-\frac{71}{127}\right)\kappa
    \le -\frac{\kappa}{4}.}                                      \tag{1}
$$
The proof needs no nonzero limiting shifted partition. In particular a nonnegative upper limit of $\mathcal S$, even just on a subsequence, rules out a positive residual on this extraction. This sign has not been established for Wilson. The conclusion $\kappa=0$ alone supplies no logarithmic decay rate for the gap test.

## 2. Ordinary and shifted upper bounds

For fixed positive $a,b,c,d$, the extracted bulk-subtracted log partition on sides $L(a,b,cM,dM)$ divided by $M^2$ tends to
$$
                         \kappa cd/(ab).                           \tag{2}
$$
Indeed write $P$ for $L^4$ times pressure in units of $L$. Then $P(a,b,cM)=P(a,b)+O(M^{-2})$ by A76 at a fixed smaller side and boundedness of $L'^4p_3(L',L',L')$ at $L'$ a fixed fraction of $L$. The log on a cube of this smaller side is $O(j)$ by the [cube increment estimate](WILSON_PRESSURE_DYNAMICS.md#3-cost-of-the-finite-clock-and-sharp-area-coefficient). Lengthening to $(a,b,cM,r)$ at a fixed small $r$ costs $O(M)$ by the same slope bound with spectators bounded below. Lengthening the last side to $dM$ now costs at most $ab cM(dM-r)P(a,b,cM)$. The lower bound uses $P(a,b,cM,dM)\ge P(a,b)$. This proves (2). Also $P(1,M,M)=P(1)+O(M^{-2})=o(1)$ by A76 twice. Thus the bulk-subtracted Perron logarithm on the original shape divided by $M^2$ is $uP(1,M,M)=o(1)$, using the [infinite-clock identification](WILSON_PRESSURE_DYNAMICS.md#1-same-coefficient-pressures).

For $d=\max(|x|,|y|)>0$ put $q=M/d$. By reflections and exchange of the two wide axes take $x=d$. In the clock and wide axes the generators are $(u,d,y),(0,M,0),(0,0,M)$. Use the first, $q$ times the first minus the second, and the third instead. Read the $x$ axis as time and drop the unitary closing on its skew spatial quotient. The original clock reading now has period $qu$, ordinary wide sides $d,M$ and a shift $qy$ in the last side. Drop it too. These are the [two ordinary transfer bounds](WILSON_BULK_TRACE.md#4-momentum-residues-at-the-same-clock). All four-volumes agree. Apply (2) on $(d,1,(u/d)M,M)$ or drop the original shift directly. Hence, using ordered upper limits,
$$
 \overline f_u(x,y)\le\kappa\min(1/u,u/d^2),\qquad
 f_u(0,0)\longrightarrow\kappa/u .                              \tag{3}
$$
For $u=s$ each grid point has probability at most $N^{-2}$, and shell $d=ks$ contains $8k$ points. The upper limit of $\mathbb E f_s$ is at most
$$
 \frac{\kappa}{sN^2}\left(1+8\sum_{k=1}^{N-1}\frac1k\right)
 \le \frac{137}{512}\kappa .                                      \tag{4}
$$
Each dyadic shell in the harmonic sum costs at most one. The bound 17 used here includes slack.

## 3. A lower bound for one shift

The two-dimensional set of shifts in (4) requires lower estimates on only the two axes at the longer clock. For $0<d\le1/128$ among the grid differences, use the plane of time and the shifted axis. In units of $L$ put $p=(1,d)$ and $v=(0,M)$. The alternative spatial generator $mp-v=m(1,-1)$ is obtained by a unimodular change. In the diagonal transfer $p$ has clock $U=(1+d)/2$ and closing displacement $V=(1-d)/2$ along $(1,-1)$. Keep this closing and shorten the clock to $V$. Now the first generator is $(1-d,0)$ and the second is $m(1,-1)$. Since $m/(1-d)=m+md/(1-d)$ is integral this is an ordinary rectangle with sides $1-d,m$.

Let $Q$ denote the diagonal trace with this fixed closing, and $Z_+$ its unshifted version. Use bulk subtraction throughout, linear in this clock. The [positive-kernel comparison A3 and the diagonal factorization A4–5](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md) give
$$
 \log Q(U)\ge (1+\epsilon)\log Q(V)-\epsilon\log Z_+(V/2),
 \qquad \epsilon=\frac{U-V}{V-V/2}=\frac{4d}{1-d}.
$$
At $r=V/2$, subtract $(m/r)$ copies of $r(1,1)$ from $m(1,-1)$ and drop the axial closing shift. Thus $Z_+(r)$ is at most the ordinary partition on sides $r,2m$ in this plane. The remaining sides in both comparisons are $1,M$. Apply (2) to the two ordinary shapes. Their limiting normalized log values are $\kappa/(1-d^2)$ and $8\kappa/(1-d^2)$ respectively. The original Perron correction vanishes by §2. This proves
$$
 \underline f_1(d,0)\ge
   \frac{\kappa}{1-d^2}\left(1-\frac{28d}{1-d}\right)
     \ge\frac{99}{127}\kappa .                                    \tag{5}
$$
The same bound holds at zero by (2), on reflection, and on the other wide axis. Combining (4)–(5) proves (1).

## 4. What sign would suffice

Use the finite subgroup generated by shifts of $sL$ in the two wide directions, with order $Q=M/s$ in each direction. The ordinary transfer and the translations commute. If $\pi_u$ is the probability law of the two momentum residues in the thermal weights at $un$ ticks, then
$$
 M^2 f_u(ks,ls)=\log z_u+
    \log\sum_{a,b}\pi_u(a,b)e^{2\pi i(ak+bl)/Q}
$$
where $z_u$ is the unshifted Perron-normalized trace. The characteristic function is strictly positive by the original Wilson integral. Write $\widehat f_u$ for coefficients in Fourier series on this group, including the constant coefficient. With $A_a=|N^{-1}\sum_{h=0}^{N-1}e^{2\pi i ah/Q}|^2$ in $[0,1]$, one has exactly
$$
 \mathcal S=\sum_{a,b}\left[
 A_a A_b(\widehat f_s-\widehat f_1)(a,b)
 +(1-A_a)(1-A_b)\widehat f_1(a,b)\right].                       \tag{6}
$$
For example it suffices that the total negative part of the two weighted contributions tends to zero on a subsequence. In particular nonnegative Fourier coefficients of both $f_s-f_1$ and $f_1$ suffice. Only their aggregate in (6) needs a lower bound. Conversely a positive residual forces at least $\kappa/4$ in the lower limit of that weighted negative part, after area normalization. No sign for a Fourier coefficient of the logarithm follows merely from the positive spectral multiplicities in the trace.

## 5. Control and checks

For the last distinction take a symmetric two-state stochastic transfer with eigenvalues $1,r$, $0<r<1$, with the generator of the first cyclic group acting by exchange of the states. The second generator acts trivially. Then $M^2 f_u(ks,ls)=\log(1+(-1)^k r^{un})$. Half the differences are odd. Thus $M^2\mathcal S=\tfrac12\log[(1-r^{2sn})/(1-r^{2n})]<0$. Independent products with order $M^2$ copies retain a negative normalized value. They are controls for the sign inference only and supply no four-axis Wilson geometry.

Run `python3 -B scripts/wilson_residual_test.py` for the [record](data/wilson_residual_test.json). It checks exact shell bounds, generator arithmetic and the Fourier identity on a small group. It does not estimate a Wilson partition function.
