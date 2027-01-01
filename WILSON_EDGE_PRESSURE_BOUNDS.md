# Excitation weight at the limiting edge

29 December 2026 (New York) · Proof for review · [Box comparison](WILSON_THERMODYNAMIC_EDGE.md) · [Counting measure](WILSON_LOW_ENERGY_COUNTING_MEASURE.md) · [Checks](scripts/wilson_thermal_edge_checks.py)

## 1. Bounds

Keep the hypothesis and units of [the box theorem](WILSON_THERMODYNAMIC_EDGE.md#1-result), with $m<\infty$. Use the per-volume measure $\nu$ below $2m$ and the pressure $P(t)$ of the [counting proof](WILSON_LOW_ENERGY_COUNTING_MEASURE.md#1-a-local-counting-law-and-its-limitations). For all small $u>0$ and all large integer clocks $t$ we obtain
$$
 \boxed{\begin{aligned}
     \nu([m,m+u])&\ge c\, u^{3/2}/\log^3(1/u),\\
 \frac{c\,e^{-mt}}{t^{3/2}\log^3 t}&\le P(t)\le C e^{-mt}.
 \end{aligned}}                                                     \tag{1}
$$
In particular the first edge in the finite-volume limit agrees with the lowest support point of $\nu$ and with the exponential rate of the infinite-volume thermal pressure. The constants can be taken uniformly for $12\le m\le B<\infty$ in the chosen units. There is no assertion here that the lower bound is an asymptotic formula, or that $\nu$ is a local two-point spectral measure.

## 2. Long moments of two positive measures

Take a spatial cube of integer side $L$ in units of $h$, denote its counting measure by $\nu_L$ and put
$$
       b=\min(m,g_L),\qquad T=\lfloor L/(10B)\rfloor ,
       \qquad x(E)=e^{b-E},\qquad \mu=\nu|_{[m,m+4]} .
$$
Both measures live on $0<x\le1$. By [(2) of the box proof](WILSON_THERMODYNAMIC_EDGE.md#1-result) applied with cap $B+1$,
$$
                 0\le g_L-b\le C_B(\log L/L)^2.                    \tag{2}
$$
For $T\le j\le 2T$ an integer, we have
$$
 \left|\int x^j\left(\frac{d\nu_L}{L^3}-d\mu\right)\right|
                                                     \le e^{-T}.   \tag{3}
$$
Here are the estimates, including uniformity. By the [pressure approximation (9)](WILSON_LOW_ENERGY_COUNTING_MEASURE.md#4-reading-the-low-temperature-pressure) use $\chi$ equal to one through $m+4$ and zero above $m+5$, with a fixed smooth transition. The region is below $2m$. The constants of the approximation at $H'=m+3$ can be chosen uniformly, by taking $\eta$ small in terms of $B$ in its proof. The total measure up to $m+5$ is uniformly bounded as well. Indeed use a smooth majorant through $m+5$ supported below $m+6$ with a common derivative bound and (2) of the counting proof with fixed $N=1$. On a large fixed cube depending only on $B$, the higher powers in that test vanish by the uniform box estimate. The count up to $B+6$ there is bounded by the excited trace at one fixed earlier dyadic time and the exponential weight of that endpoint. Thus
$$
             P(j)=\int e^{-jE}\,d\mu(E)+O_B(e^{-(m+3)j}).
$$
By the counting proof (4), replacement of $P(j)$ by $Y_L(j)/L^3$ costs $O(e^{-L}/L^3)$. By the same short-clock bound as for (5) of the box proof, replacement of $Y_L(j)$ by $U_L(j)$ costs $O(L^{4B}e^{-2bj})$. Multiply the three errors by $e^{bj}$, including division by the volume for the last one. Use $b\le B$, $b\ge11$ for large $L$ and $2BT\le L/5$. This proves (3).

## 3. A polynomial near the endpoint

Put $D=\lfloor T/8\rfloor$, $p=\lceil10\log L\rceil$ and $k=\lfloor D/p\rfloor$. We may take $L$ large enough that $k\ge2$. On the circle use angular coordinate $\theta\in[-\pi,\pi]$, with
$$
                    x=(1+\cos\theta)/2 .
$$
The nonnegative trigonometric polynomial
$$
         J(\theta)=\left| k^{-1}\sum_{r=0}^{k-1}e^{ir\theta}\right|^{2p}
$$
has degree at most $D$. Its integral against normalized angular measure is at least $1/(2\pi k p)$. On $|\theta|\le1/(kp)$ the real part before taking the absolute power is at least $1-1/(2p^2)$, so the powered integrand is at least $1-1/p\ge1/2$. For $|\theta|\ge 4\pi/k$, the geometric sum has modulus at most $\pi/(k|\theta|)\le1/4$ after division by $k$. Hence the normalized $J$ has mass at most $2\pi kp\,4^{-2p}\le L^{-8}$ outside that central interval.

Fix $w=C'_B\log L/L$ large enough that $w\ge4\pi/k$ and the angle at $g_L$ is at most $w$. The latter follows from (2) since $1-x=\sin^2(\theta/2)\ge\theta^2/\pi^2$. In particular $3w<\pi/2$ eventually. Convolve the indicator of $|\theta|\le2w$ with the normalized $J$. The result is even and is thus a polynomial $Q(x)$ of degree at most $D$. It satisfies
$$
   0\le Q\le1,\qquad Q\ge1-L^{-8}\quad (|\theta|\le w),
                \qquad Q\le L^{-8}\quad (|\theta|\ge3w).            \tag{4}
$$
Its cosine coefficients are at most two in absolute value, so the sum of its absolute monomial coefficients is at most $3\cdot 7^D$ by the recurrence for $\mathcal T_j(2x-1)$.

## 4. Keeping a single finite level

Apply (3) with $x^T Q(x)$. The cost is at most $3\cdot 7^D e^{-T}$, below $L^{-8}$ eventually. The single term $g_L$ on the box side contributes at least
$$
        L^{-3} e^{-T(g_L-b)}(1-L^{-8})\ge \tfrac12 L^{-3}
$$
by (2), and all other contributions are nonnegative. On the limiting side the region $|\theta|\ge3w$ contributes at most $O_B(L^{-8})$. When $|\theta|<3w$, we have $E-b=-\log x\le2(1-x)\le 9w^2/2$ and $b\le m$. This proves
$$
           \nu([m,m+C''_B(\log L/L)^2])\ge \tfrac14 L^{-3}.
$$
For each sufficiently small $u$ choose $L=\lceil C'''_B u^{-1/2}\log(1/u)\rceil$ with a large fixed coefficient. Then $C''_B(\log L/L)^2\le u$, proving the first assertion of (1). Use $u=1/t$ in the approximation to $P(t)$ above to prove the lower pressure bound. The upper one follows from the total mass bound.

At arbitrary fixed tick spacing the pressure rate statement also follows for all large clock lengths that are integer ticks, by monotonicity of the log trace in Perron units and sandwiching between consecutive whole units. The powers in (1) are those of the three-dimensional spatial volume and the square of the angular width in (4). We made no assumption on a dispersion relation or multiplicity near its bottom.

