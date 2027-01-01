# Five doubling bounds imply a Wilson heat seed

[Coupled corners](WILSON_COUPLED_CORNERS.md) · [Phase transfer](WILSON_PHASE_TRANSFER.md) · [Compact Maxwell control](WILSON_MAXWELL_OBSTRUCTION.md)

This is a finite analytic comparison for review. All boxes use the same bare coefficient and all sectors. The estimates below do not certify the numerical premises along a refining Wilson sequence.

## 1. A simultaneous threshold of 0.29

In ticks write $L(s;c)=\log Z(s,c_1,c_2,c_3)$ for the ordinary periodic isotropic $SU(2)$ integral, $L_n=L(n;n,n,n)$ and
$$
 \Delta_n=16L_n-L_{2n}.
$$
Let $N$ be a multiple of 8 with $N/2$ at least 8192. Then
$$
 \boxed{\displaystyle
 \max_{m\in\{3N/8,3N/4,N,2N,4N\}}\Delta_m\le .29
 \ \Longrightarrow\
 \min_{m\in\{N/2,N,2N,4N\}} U_m(2m,2m,2m)\le .14315 .}       \tag{1}
$$
Here $U_s(c)=\operatorname{Tr}Q_c^s-1$ for the Perron-normalized transfer. This improves the allowable doubling constant from .24729 when one has several simultaneous sizes. It uses the excitations at the shared cube between successive scales. A separate weighted test below uses a dyadic string.

Write $F(s;c)=\log(1+U_s(c))$, $X_n=F(n;n,n,n)$ and $A_n=F(n;2n,2n,2n)$. Define
$$
 Y(s;c)=2L(s;c)-L(2s;c)=2F(s;c)-F(2s;c)\ge F(s;c)\ge0 .
$$
Doubling each clock in turn gives the exact identity
$$
 \Delta_n=8Y(n;n,n,n)+4Y(n;2n,n,n)
             +2Y(n;2n,2n,n)+Y(n;2n,2n,2n).                       \tag{2}
$$
In particular the last summand is $2A_n-X_{2n}$. If all candidate seeds fail, $2A_n> b=2\log(1+a)>.267575$ with $a=.14315$. On each such size the last summand also exceeds
$d=b-\log(1+a^2)>.24729$. Indeed for $u=U_n(2n,2n,2n)\le1$ use $U_{2n}\le u^2$ and monotonicity of $2\log(1+u)-\log(1+u^2)$ up to one. For $u\ge1$ use $Y\ge F\ge\log 2$.

As a first consequence on any dyadic string $n_j=2^j n_0$, with all its seeds failing,
$$
 \sum_{j=0}^k8^{-j}\Delta_{n_j}>
 b\sum_{j=0}^{k-1}8^{-j}+8^{-k}d+8X_{n_0}.
$$
Use $\Delta_n\ge8X_n+2A_n-X_{2n}$ up to the penultimate size and $\Delta_{n_k}>8X_{n_k}+d$. Thus the weighted average alone can approach the threshold $b$.

For (1), assume all four seeds fail. On $n=N,2N,4N$ one has $0\le X_n<(.29-.24729)/8<.00534$. Since $U_{2n}(n,n,n)\le(e^{X_n}-1)^2$,
$$
 8Y(n;n,n,n)\ge16X_n-8(e^{X_n}-1)^2\ge15.95X_n .
$$
Here $e^x-1\le x/(1-x)$ suffices. By (2),
$$
 X_{2N}<(.022425+.00534)/15.95<.001742,\qquad
 X_N<(.022425+.001742)/15.95<.001516.                             \tag{3}
$$

Put $r=3N/8$, $\lambda=N/r=8/3$. Pressure per site decreases on increasing any period by the monotonicity of transfer power norms in that direction. Since $r<N<4r$, this gives
$$
\begin{aligned}
 F(r;N,N,N)-X_N/\lambda
 &=L(r;N,N,N)-L_N/\lambda\\
 &\le\lambda^3\left(L_r-L_{4r}/256\right)
 =\lambda^3(\Delta_r/16+\Delta_{2r}/256).
\end{aligned}                                                       \tag{4}
$$
The upper bound on $F(r;N,N,N)$ is therefore less than $.366$, so $U_r(N,N,N)<.442$. On this **same spatial box** the sum over all eigenvalues except the Perron eigenvalue is log convex. Since $N/2=(4/5)r+(1/5)N$, failure at $N/2$ implies
$$
 X_N>\log\!\left(1+a(a/.442)^4\right)>.00157 .
$$
This contradicts (3). The scalar margins can be checked with rational operations. For the two lower log bounds use the first ten terms of the alternating $\log(1+x)$ series at $a$ and the first nine for the upper bound at $a^2$. For $e^x$ at $.366$ and $.00157$ sum through degree eight and bound the remaining terms by $(x^9/9!)/(1-x/10)$. In particular $1+a(a/.442)^4$ exceeds that upper bound for $e^{.00157}$.

An absolute pressure consequence follows on finite families too. Let $p_\infty$ be the common bulk pressure per site, the infimum over all rectangular pressures at this coefficient, and $R_m=L_m-m^4 p_\infty\ge0$. If the four candidate seeds fail, some premise size $m$ has $\Delta_m>.29$. If the seeds at twice and four times each premise size also fail, then at this $m$,
$$
 R_m\ge \Delta_m/16+\Delta_{2m}/256+\Delta_{4m}/4096
 > .29/16+.24729(1/256+1/4096)>.019151 .
$$
This follows by iterating $R_m=(\Delta_m+R_{2m})/16$. The lower bound is for at least one of the five sizes.

## 2. Consequences for the five clocks

Use the finite heat propagation of [coupled corners §1](WILSON_COUPLED_CORNERS.md#1-result) as an input. By (1), for spatial sides at least $8N$ the transfer gap per tick is at least $.017/(4N)$. For a measurement cube of physical period $P$ and $D$ ticks per unit choose $t=2\lfloor P/2\rfloor$, $v=2P-t$. Use physical clocks $Z(s)=Z(sD,PD,PD,PD)$ at integer $P$. Let $z(s)$ denote this trace divided by the Perron factor. If $tD\ge3962\cdot4N$ and $PD\le 2tD$, then
$$
 z(t)-1\le e^{-.017tD/(4N)}.
$$
For $h=1-Z(t+1)/\sqrt{Z(t)Z(t+2)}$ and $f=Z(P)/\sqrt{Z(t)Z(v)}$,
$$
 h\le 1-1/z(t),\quad f^{-2}\le z(t),\qquad
 \boxed{\displaystyle h/f^2\le e^{-.017tD/(4N)}.}                 \tag{5}
$$
This follows from $z(t)\ge z(t+1)\ge z(t+2)\ge1$ and $z(v)\le z(P)$. Thus an upper bound $N/D\le L$ independent of the reference and simultaneous (1) on the needed witnesses provide a physical rate $.017/(4L)$. The fit to the ordered readings and four-insertion control in [phase transfer](WILSON_PHASE_TRANSFER.md) are separate. The heat theorem itself is an analytic input here. A seed obtained only with $N/D\to\infty$ does not give a fixed rate by (5).

## 3. What mere boundedness gives

A useful direct finite inequality avoids an exponential loss in bounding the local curvature. Set $G_c(r)=Z(c-r)Z(c+r)/Z(c)^2$. For $r\ge1$ with valid clocks,
$$
 1-G_c(1)^{-1/2}
 \le 1-\operatorname{sech}\!\left(\frac{\operatorname{arcosh}\sqrt{G_c(r)}}r\right)
 \le \frac{\operatorname{arcosh}^2\sqrt{G_c(r)}}{2r^2}.             \tag{6}
$$
In the thermal distribution at $c$, let $X$ be the log eigenvalue for a unit clock. Shift $X$ by a constant so $\mathbb E e^{rX}=\mathbb E e^{-rX}=\sqrt{G_c(r)}$. By AM–GM $\sqrt{G_c(1)}\le\mathbb E\cosh X$. The map $y\mapsto\cosh(\operatorname{arcosh}(y)/r)$ is concave on $y\ge1$ since its derivative at $\cosh u$ is $\sinh(u/r)/(r\sinh u)$, decreasing by monotonicity of $u\coth u$. Apply Jensen and $1-\operatorname{sech} x\le x^2/2$ (integrate the derivative). The first bound is sharp for equal thermal masses at two energies.

For integer $t<P$ and $0<u<t$ choose $r=t+1-u$. Then $\log G_{t+1}(r)\le \log z(u)-\log z(P)$ by monotonicity. Also $f^{-2}\le z(t)/z(P)$. Put $\lambda=P/u$, $J=\lceil\log_2\lambda\rceil$, with $uD$ integral and at least two. As in (4), both logs are bounded above by
$$
 B=\lambda^3\sum_{j=0}^{J-1}16^{-j-1}\Delta_{2^juD}.
$$
For $t=P$ use $r=P-1-u\ge1$ and $G_{P+1}(r)\le G_P(P-u)$ by log convexity. Indeed both intervals have the same right endpoint and each of the omitted two unit increments is no larger than the increment at the center. Here $f=1$. In either case
$$
 h/f^2\le e^B(\log 2+B/2)^2/(2r^2).                                \tag{7}
$$
If $\Delta_m\le C$ simultaneously on the requisite ladder, $B\le C\lambda^3/15$. For instance take $\lambda$ asymptotic to $\eta(\log P)^{1/3}$ by choosing $u=\lfloor P/(\eta(\log P)^{1/3})\rfloor$ and $t=2u$, where $\eta>0$ satisfies $C\eta^3/15<1/2$. For all large $P$, (7) yields
$$
 \max_{2\le t\le P,\ t\ {\rm even}}
 -t^{-1}\log(h/f^2)\ \gtrsim_C\ (\log P)^{4/3}/P .                 \tag{8}
$$
Use $+\infty$ at zero. This scale tends to zero.

## 4. Sharpness for the structural inputs

For the [compact Maxwell lattice integral, equation (6)](WILSON_MAXWELL_OBSTRUCTION.md#3-the-transfer-and-cancellation-at-the-zero-mode), fix $\beta=1/(2\pi)$. Its ordinary positive transfers have bounded $\Delta_n$ uniformly. Indeed in (2) the normalized logs are uniformly bounded by the six theta logs at arguments bounded below and the oscillator logs summed over nonzero spatial momenta. For representatives $|k_i|\le c_i/2$, $c_i\in[n,2n]$, the lattice dispersion obeys $n\omega_k\ge c|k|$ by the sine chord and the positive minimum of $\operatorname{arsinh}(x)/x$ on $[0,\sqrt3]$. This gives a summable bound. The six flux factors on spatial side $2n$ alone give $U_n(2n,2n,2n)\ge12e^{-\pi/2}$.

On spatial side $P$ the physical energies obey $c|k|/P\le E_k\le2\pi|k|/P$. Choose $k=(\max(1,\lfloor P/(2t)\rfloor),0,0)$ for $2\le t\le P$. For $t\le s\le t+2$ one has $sE_k\le4\pi$. A single oscillator contributes
$$
 \frac{E_k^2}{4\sinh^2(sE_k/2)}\ge c_1/s^2
$$
to $(\log Z)''(s)$, with all other factors convex in the log after discarding the linear Perron term. Integrating over $s=t+x+y$ for $x,y\in[0,1]$ gives $h\ge c_2/t^2$. For $P/t$ sufficiently large, take a shell $\epsilon P/t\le|k|\le2\epsilon P/t$ with fixed small $\epsilon>0$. Each of at least $c_3(P/t)^3$ modes contributes a fixed positive amount to $\log(f^{-2})$, since
$$
 \log\frac{(1-e^{-PE_k})^2}{(1-e^{-tE_k})(1-e^{-vE_k})}
$$
has numerator tending uniformly to one inside the log ratio and denominator at most $1-e^{-4\pi\epsilon}<1$. All other contributions are nonnegative. Thus a positive slope requires $(P/t)^3=O(\log P)$ and then it is at most $O((\log P)^{4/3}/P)$. This matches (8) over all choices of short clock.

The comparison model has a different group and action. It rules out a fixed positive slope from bounded doubling, ordinary positive clock spectra and rectangular pressure monotonicity alone. The quantitative Wilson improvement in (1) still requires genuine smallness on the indicated sizes.
