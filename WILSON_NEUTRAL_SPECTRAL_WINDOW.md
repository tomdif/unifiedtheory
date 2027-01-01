# Neutral scalar spectra from the unsmeared Wilson energy

29 December 2026 · Proof for review · [Local comparison](WILSON_NEUTRAL_WINDOW_PRODUCTS.md) · [Spectra of smeared curvature](WILSON_MAXWELL_WINDOW.md#5-a-positive-joint-energy-and-momentum-measure)

## 1. Slice and slab observables

Take the stationary time limit of the isotropic four-dimensional periodic $SU(2)$ Wilson law at each $b$ and finite even spatial periods at least $C_* S\log(2b)$, $S=\lfloor b^{1/3}\rfloor$. The local estimates for expectations hold by first sending the even time period to infinity. This uses the positive transfer with simple Perron eigenvalue in finite spatial volume. Write $X_{\mu\nu}(j,y)$ for $b(1-\operatorname{Re}U_f)$ at a positive plaquette based at time $j$, spatial site $y$, with time direction 4. At $(0,0)$ use either of the following two observables, subtracting its ordinary mean in each case,
$$
 \begin{aligned}
     A_{12}&=X_{12}(0,0),\\
     A_{\rm sc}&=\sum_{1\le i<j\le3}X_{ij}(0,0)
                  +\tfrac12\sum_{i=1}^3
                          (X_{i4}(-1,0)+X_{i4}(0,0)).
 \end{aligned}                                                       \tag{1}
$$
We use the subscript sc for the scalar continuum limit. Both are even under time reflection at zero. The trace removes the reversal of orientation. The average on temporal faces makes this exact at finite mesh.

For $A=A_{12}$ take its centered vector on the time-zero slice and set $d_A=0$. For $A=A_{\rm sc}$ take its centered conditional expectation on the spatial slice at time 1 and set $d_A=2$. Reflection gives the same function on the opposite boundary. The Markov property on cuts and integration over the internal links of each slab give a positive finite joint spectral measure $\nu_A$ with
$$
       \mathbb E[A\,\tau_{k+d_A,l} A]
                  =\int e^{-k\lambda+i l\cdot q}\,d\nu_A(\lambda,q),
           \quad k=0,1,\ldots,\quad l\in\mathbb Z^3.              \tag{2}
$$
Indeed after conditioning on the two facing boundaries the inner product is that of these vectors with $k$ powers of the stationary transfer and a spatial translation between them. This includes $k=0$, with one common boundary. The arguments of [the positive transfer construction](WILSON_MAXWELL_WINDOW.md#5-a-positive-joint-energy-and-momentum-measure) apply. There is no zero eigenvalue of the one-step transfer on the gauge-invariant space for finite $b>0$. We use $\lambda$ in lattice units and $q$ in $[-\pi,\pi)^3$, choosing the sign for the convention of (2). Both vectors are gauge invariant and neutral under electric center twists.

## 2. The measured limit

For $n\to\infty$ with $n=o(b^{1/3})$ put
$$
        \mu_{A,n}=n^8\big((\lambda,q)\mapsto(n\lambda,nq)\big)_*
                                  \nu_A .
$$
Then $\mu_{A,n}$ converge vaguely, and after multiplication by $e^{-aE}$ for **every** $a>0$ they converge weakly as finite measures. With $s=E^2-|p|^2$, $z=p_1^2+p_2^2$, the limiting densities relative to $dE\,d^3p$ are
$$
   \boxed{\begin{aligned}
       \rho_{\rm sc}(E,p)&=\frac{3}{512\pi^5}s^2\,
                                     {\bf1}_{E>|p|},\\
       \rho_{12}(E,p)&=\frac{1}{2560\pi^5}(s^2+sz+z^2)
                                      \,{\bf1}_{E>|p|}.
   \end{aligned}}                                                    \tag{3}
$$
The cone carries no atom. In contrast to a square taken **after** curvature smearing, the operators here use the original elementary plaquettes. The factor $1/2$ in the local price compared with $|F|^2$ reduces the single-orientation spectral density by a factor four. Without the exponential multiplier the limiting measures have infinite total mass.

In fact for $k/n\to t>0,\ l/n\to x$, [the pair formula and continuum kernel (4)–(5)](WILSON_NEUTRAL_WINDOW_PRODUCTS.md#4-distinct-continuum-points) give the transform limits of (2) multiplied by $n^8$,
$$
      C_{\rm sc}(t,x)=\frac{9}{\pi^4(t^2+|x|^2)^4},\qquad
      C_{12}(t,x)=\tfrac32 P_{12,12}(t,x)^2.                       \tag{4}
$$
For the first use orthogonality of the six-by-six matrix $\bigwedge^2 I$ in (5) there, whose squared entry sum is six. The one-step offsets disappear since $t>0$. The same convergence holds uniformly for rescaled arguments in compact subsets of $t>0$ by testing arbitrary converging sequences.

For tightness, first tilt by $e^{-a_nE}$ with $a_n=\lfloor an\rfloor/n$. At $k=\lfloor an\rfloor$ the mass is bounded by (4) and the energy tail is uniformly exponentially small by (4) at $a/2$. At this same $k$, average the real transform over integer shifts $|l_j|\le\lfloor\delta n\rfloor$. On $|p|_\infty>C/\delta$ the multiplier has absolute value at most $1/2$ by the geometric series on the rescaled Brillouin zone. Elsewhere the real part is at most one. Twice the loss from the mass therefore bounds that momentum tail. The limiting loss tends to zero with $\delta$ by continuity of (4). This proves tightness. The tilt may be changed to the fixed $a$ by the energy tail estimate. On subsequential limits the transforms agree by (4), using tightness to replace discrete shifts by continuous ones. Fourier uniqueness and polynomial approximation in $e^{-E}$ give uniqueness. Removing the tilt on compact sets gives the claimed vague convergence.

## 3. Checking the inversion

Put $R=t^2+|x|^2$ and $w=x_1^2+x_2^2$. For $t>0$ the transform of $\mathbf 1_{E>|p|}$ is $8\pi R^{-2}$. Integrate first in $E$ to get $e^{-t|p|}/t$, then use spherical coordinates in $p$ and the imaginary part of $(t-i|x|)^{-2}$, taking continuity at zero. The multipliers $s,z$ correspond respectively to
$$
       D=\partial_t^2+\Delta_x,\qquad H=-\partial_1^2-\partial_2^2 .
$$
Differentiation under this transform is justified by the exponential factor. Direct differentiation gives
$$
      D^2 R^{-2}=192 R^{-4},\qquad
      (D^2+D H+H^2) R^{-2}
                          =480 R^{-4}(1-2w/R)^2.
$$
For example $D R^{-j}=4j(j-1)R^{-j-1}$ and
$H R^{-j}=4j R^{-j-1}-4j(j+1)w R^{-j-2}$. Since $P_{12,12}=(1-2w/R)/(\pi^2 R^2)$, (3) has exactly the transforms (4).

## 4. How far down the spectrum this reaches

At $x=0$ in (4) the coefficients of $t^{-8}$ are $c_{\rm sc}=9/\pi^4$ and $c_{12}=3/(2\pi^4)$. The limiting energy densities are $c_A E^7/7!$. In particular for any $\epsilon_b\downarrow0$ with $b^{1/3}\epsilon_b\to\infty$,
$$
     \boxed{\displaystyle
          \nu_A\{0\le\lambda\le\epsilon_b\}
              =\left(\frac{c_A}{8!}+o(1)\right)\epsilon_b^8.}        \tag{5}
$$
Use $n=1/\epsilon_b$ and the tilted weak convergence on this energy interval, whose boundary is null. Integer rounding is harmless. This also gives the corresponding asymptotics on every band with fixed endpoints in the rescaled positive energy variable.

At all energies $0\le\epsilon\le1$ we have the one-sided estimate
$$
          \nu_A\{0\le\lambda\le\epsilon\}
                           \le C(\epsilon+S^{-1})^8.                \tag{6}
$$
Indeed take $k$ a small fixed multiple of $(\epsilon+S^{-1})^{-1}$ rounded down. The integrand in (2) at $l=0$ is bounded below by a positive constant in the indicated interval. Equations (1) and (4) of [the lattice comparison](WILSON_NEUTRAL_WINDOW_PRODUCTS.md) bound the correlation by $C(1+k)^{-8}$, with bounded $k$ covered by single-face moments. The constants are uniform in the allowed spatial sizes.

For example (5) implies an upper bound $C/S$ on the bottom of the positive spectrum seen by either vector for sufficiently large $b$, uniformly in the sizes. Otherwise along a sequence with bottom $\lambda_*$ satisfying $S\lambda_*\to\infty$, choose $\epsilon_b=S^{-1}\sqrt{\min(S,S\lambda_*)}$, passing to a decreasing subsequence as needed. Eventually $\epsilon_b<\lambda_*$, contradicting (5) and centering. This reasoning gives no explicit constant.

The additive floor in (6) is essential to the scope of the result. A positive weight far below $1/S$ can obey every estimate here. At exponentially small lattice spacing $a_{\rm lat}$ the resolved energies $\lambda\gg 1/S$ have $\lambda/a_{\rm lat}\to\infty$. To prove a physical gap one needs support control in the opposite direction, in a theory with the required continuum limit.

