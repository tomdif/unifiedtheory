# A finite neutral test with an explicit minimum side

25 December 2026 AST · Proof for review · [Neutral disc](WILSON_NEUTRAL_DISC.md) · [Earlier grid estimate](WILSON_EFFECTIVE_NEUTRAL.md) · [Scalar checks](scripts/wilson_integer_disc.py)

## 1. Statement

In the notation of [the neutral disc argument](WILSON_NEUTRAL_DISC.md#1-one-input-uniform-in-the-coupling), on the periodic isotropic four-dimensional $SU(2)$ Wilson lattice, the following holds at any fixed $b\ge0$ on all the boxes in the comparison. For $L=2s$ **even**, let $N(t)$ count the spectrum with all three electric center bits zero on the spatial cube of side $L$. Then
$$
 \boxed{\quad L\ge 2^{1024},\qquad
        1-N(2s)/N(s)^2\le2^{-224}\quad\Longrightarrow\quad
        \gamma^0(M)\ge 0.86/L\quad(M\ge L).\quad}                 \tag{1}
$$
In addition $z^0_M(t)-1\le\exp(-0.86t/L)$ for $M\ge 2\lceil0.91 L\rceil$ and $t\ge M/2$. These are lattice units. An explicit size permits an implication at a specified mesh, although the size here is still very large. The physical input on a refining family and the construction of a continuum theory remain open.

The issue is that powers of the transfer operator give holomorphy in **one** variable at a time, with the other on an integer mesh. We replace the compactness step by one holomorphic function constructed from this mesh. Only boundary estimates and the value at the center of a disc are needed. A pair of positive spectra is especially useful since a real estimate at time one then raises to a large power at complex time.

## 2. Functions on the grid

Use (3) and (4) of [the two readings](WILSON_NEUTRAL_DISC.md#2-two-readings-of-a-neutral-partition), **before** any subsequence has been taken. Suppress $L$ in $A_L$, $c_{i,L}$ and $b_{i,L}$. All the estimates below concern the original lattice. Put
$$
 \xi=(2^{224}-1)^{-1},\qquad B=8(1+\xi),\qquad
 \sigma=(\xi/B)^2=2^{-454},\qquad
 G(q,r)=\frac{A(q,r)^2-A(2q,r)}{2B^{2q}} .
$$
When $r\ge1/2$ is on the grid $L^{-1}\mathbb Z$ and $\Re q\ge1$ use
$$
             G(q,r)=\sum_{i<j}(c_i(r)c_j(r)/B^2)^q.
$$
In particular $|G(q,r)|\le G(1,r)^{\Re q}\le1$. When $q\ge1$ is on the grid and $\Re r\ge1/2$, use the two transverse readings $A(q,r)=\tfrac14\sum b_i(q)^r$ and likewise at $2q$. These give $|G(q,r)|\le1$ by $A(q,1/2)\le B^q$ and $b_i(q)\le1$. The two definitions agree on the grid. Bounds at half-plane edges use summable majorants, and zero terms are omitted.

On the grid near $r=1$ we have
$$
     0\le G(1,r)\le \sigma(1+2^{-19})=:S
                          \qquad (|r-1|\le2^{-253}).              \tag{2}
$$
In fact $G(1,1)\le\sigma(1+\xi^2/2)$ by the tail after the vacuum. The transverse Taylor series at 1 has remainder after degree one bounded by $8v^2$ at $1+v$, $|v|\le1/4$, by Cauchy on the half-unit disc. Use nonnegativity at $1\pm u$ with $2^{-229}\le u\le2^{-228}$ on the grid. This bounds the absolute first derivative by $G(1,1)/u+8u\le2^{-221}$. Substitution gives (2).

## 3. An interpolation bound with localization on the real line

Here are all the parameters for the two coordinates. For a coordinate $x$, let $a$ denote its left endpoint and use $u=\log(x-a)$ in the right half-plane. The target region is $|\Re u|\le D$, $|\Im u|\le\pi/2-\delta$. Write $h=2^{-j}$, $\alpha=2^\ell$, $R=2^{j+6}$ and $K=M/h$ for this section.

| $x$ | $a$ | $D$ | $\delta$ | $j$ | $\ell$ | $M$ |
|---|---:|---:|---:|---:|---:|---:|
| $q$ | $1$ | $134$ | $2^{-90}$ | 320 | 216 | 384 |
| $r$ | $1/2$ | $17$ | $2^{-24}$ | 760 | 726 | 128 |

For either row define an operator $I_x$ on real grid data as follows. At $a+\exp(kh)$ for $|k|\le K$, first use degree $2R$ polynomial interpolation on the nearest grid point and its $R$ neighbors on each side. Ties may be resolved in either direction. Denote the result by $f_k$. Then set
$$
 I_x f(x)=\sum_{|k|\le K} f_k
       \frac{\sin(\pi(u/h-k))}{\pi(u/h-k)}
       \exp\{-\alpha[\cosh((u-kh)/3)-1]\}.                         \tag{3}
$$
Use the removable value at zero. This is a finite sum of analytic functions on the right half-plane in $x-a$.

We will use three facts.

1. At real points the sum of absolute coefficients of the grid data is at most $(2K+1)(2R+1)$, less than $2^{660}$ for $q$ and $2^{1540}$ for $r$. For $r$ the part with $|u-kh|\ge2^{-258}$ has the extra factor $\exp(-2^{205})$.
2. If $f$ is bounded by one and holomorphic on $\Re x>a$, then throughout the target region
$$
                          |I_x f(x)-f(x)|\le\exp(-2^{210}).        \tag{4}
$$
3. At a real $r$ with $|r-1|\le2^{-263}$, every underlying mesh point for $|u-kh|<2^{-258}$ satisfies (2).

For the first fact, in units of the grid let the target of the polynomial interpolation be at displacement $|\theta|\le1/2$ from its central node. Its central coefficient is $\prod_{l=1}^R(1-\theta^2/l^2)\le1$. The magnitude of the coefficient at $n\ne0$ relative to that one is
$$
     \frac{|\theta|}{|\theta-n|}\frac{(R!)^2}{(R+n)!(R-n)!}\le1 .
$$
At real $u$ the sine factor is bounded by one and the exponential by $\exp(-\alpha(u-kh)^2/18)$. This proves the stated bounds. For the third fact the mesh displacement in $r$ is at most $(R+1)/L\le2^{-257}$, and the change from the logarithmic displacement is at most $2\cdot 2^{-258}$.

To prove (4), first use the exact data $f(a+e^{kh})$. Write $F(w)=f(a+e^w)$. Integrate
$$
 \frac{F(w)}{w-u}\,
 \frac{\sin(\pi u/h)}{\sin(\pi w/h)}
 \exp\{-\alpha[\cosh((u-w)/3)-1]\}
$$
around the rectangle with real sides $\Re w=\pm(M+h/2)$ and horizontal sides $\Im w=\pm(\pi/2-\delta/2)$. The integral divided by $2\pi i$ is the error by residues, including the limit at a node. On the horizontal edges the ratio of sines has modulus at most $4\exp[-\pi\delta/(2h)]$ and the last exponential at most $e^\alpha$ since $|\Im(u-w)|\le\pi$. On vertical edges the sine denominator is at least one and the integrand after removing $F(w)/(w-u)$ is bounded by
$$
       \exp\!\left(\frac{\pi^2}{2h}+\alpha
                         -\frac{\alpha}{2}\cosh((M-D)/3)\right).
$$
The perimeter and reciprocal distance together cost less than $2^{104}$. In each row both exponents are below $-2^{214}$. For instance the leftmost horizontal saving in the $q$ row is at least $2^{230}$ before paying $2^{216}$, and $\cosh(250/3)>2^{119}$.

For the polynomial step, at each sample point $x_*=a+e^{kh}$ use the circle of radius $\rho=e^{kh}/2$. The mesh displacement $b_*=(R+1)/L$ obeys $b_*<\rho/8$, since $e^{-384}>2^{-555}$ and $e^{-128}>2^{-185}$. In particular all nodes are in the open half-plane. The Cauchy interpolation remainder at the center is bounded by
$$
                  [b_*/(\rho-b_*)]^{2R+1}\le e^{-2R}.
$$
This follows by inserting the ratio of the monic node polynomial at the center to its value on the circle in Cauchy's formula. In (3) the cost per sample is bounded by $\exp(\pi^2/(2h)+\alpha)$ using the integral of the cosine for the entire sine quotient. Summing over $2K+1$ indices and adding the rectangle error gives (4).

## 4. A bounded disc

For any grid $t\in[2.49,5]$ set
$$
 T=2^{34},\qquad \eta=2^{-20},\qquad m=2^{156},\quad n=2^{20},
 \quad p=\tfrac12+2^{-22},\qquad Y=2^{135}.
$$
Put $g_l(v)=(l+1)v/(l+v)$, $d_*=(1-p)/(t-p)$,
$$
 d=\frac{n d_*}{n+1-d_*},\qquad a_*=\sqrt{1-d^2}.
$$
Thus $g_n(d)=d_*$ exactly. Write $w=(1+z)/(1-z)$ and use square roots positive on the real diameter. The two holomorphic coordinates of the unit disc are
$$
 \begin{split}
 P&=\sqrt{a_*^2+d^2w^2},\qquad
 Q=\sqrt{d^2+a_*^2/w^2},\\
 q&=T[\eta+(1-\eta)g_m(P)],\qquad
 r=p+(t-p)g_n(Q).
 \end{split}                                                       \tag{5}
$$
They are continuous on the closed disc by the limits of $g_l$ at infinity. The center is $(T,t)$. On the circle $w=iy$ the $r$ coordinate is real for $|y|\ge a_*/d$ and the $q$ coordinate is real on the complement.

To check the target regions of §3 use $|g_l(v)|\le l+1$ and $\Re g_l(v)\ge |g_l(v)|^2/(l+1)$ for $\Re v\ge0$. If $X=A+Cg_l(v)$ with $A,C>0$, then $|X|\ge A$ and
$$
       |X|\le \Re X+\sqrt{C(l+1)\Re X},\qquad
       |X|/\Re X\le1+\sqrt{C(l+1)/A}.
$$
Apply this first with $X=q-1$, $A=T\eta-1$, $C=T(1-\eta)$, then $X=r-1/2$, $A=p-1/2$, $C=t-p$. This gives $1\le |q-1|<2^{192}$ and $2^{-22}\le |r-1/2|<2^{24}$ and $\Re X/|X|$ at least the corresponding $\delta$ in each case. Hence the principal logarithms are inside the required regions.

On the arc $J=\{|y|\ge Y\}$, $0.1<d<1$ and
$$
        0\le 1-r\le(t-p)(1+1/n)\frac{a_*^2}{d y^2}<2^{-263}.
$$
In normalized angular measure $\nu$ we also have
$$
 \int_J \frac{\Re q}{T}\,d\nu\ \ge\ \frac{1}{2t-1}-5\cdot2^{-20}.    \tag{6}
$$
Indeed $\Re g_m(P)$ has mean one. Where $P$ is real its contribution is bounded by
$$
     (1+1/m)\frac1\pi\int_{-a_*/d}^{a_*/d}
                    \frac{\sqrt{a_*^2-d^2y^2}}{1+y^2}\,dy
      =(1+1/m)(1-d)
$$
by the substitution $y=(a_*/d)\sin\theta$. Where $P$ is imaginary but $|y|<Y$, its real image is at most $2y^2/m$, costing at most $4Y/m$ in the mean. Finally $1/(2t-1)-d\le2^{-22}+1/n$. The total loss is at most this difference plus $\eta+1/m+4Y/m$, giving (6).

## 5. A single analytic function on the disc

Apply the tensor product $W=I_q I_r G$ to the real grid values, using (3). The operators commute by finite summation. On the boundary of (5), if $r$ is real, first interpolate in $q$ on each real $r$ sample. By (4) this gives the exact axial reading on that sample to error $\varepsilon=\exp(-2^{210})$, even when $q$ is complex. The remaining real coefficients cost at most $2^{1540}$. If $q$ is real, reverse the roles. Thus
$$
  |W|\le2^{1600}\quad\text{on the circle},\qquad
  |W|\le2^{1600} S^{\Re q}\quad\text{on } J .                       \tag{7}
$$
For the second bound, use the near samples in §3 and (2) raised to $\Re q$. The far samples have total coefficient at most $2^{1540}\exp(-2^{205})$. Both the latter exponential and $\varepsilon$ are smaller than $S^{\Re q}$ because $\Re q<2^{192}$ and $-\log S<320$. At the grid center
$$
       |W(T,t)-G(T,t)|\le(2^{1540}+1)\varepsilon.
$$
Here one uses the $q$ comparison and then the $r$ comparison at the real grid value $T$.

The logarithmic mean inequality applied to the holomorphic function $W(q(z),r(z))$ gives
$$
    |W(T,t)|\le 2^{1600}
           S^{T[d_0-5\cdot2^{-20}]},\qquad d_0=1/(2t-1).
$$
The same bound holds for $G(T,t)$ with $2^{1601}$ instead, since the additive error is below $S^T$. Retain the leading pair in the axial reading of $G(T,t)$. Taking roots gives the **finite** estimate
$$
 \sqrt{c_1(t)c_2(t)}
       \le 1.001\,B^{1-d_0}\xi^{d_0}=:\widehat V_t .                \tag{8}
$$
In fact the additional log cost is bounded by
$$
  \frac{1601\log2}{2T}+5\cdot2^{-20}(227\log 2)
       +\tfrac12\log(1+2^{-19}) <0.0008<\log(1.001).
$$
This argument does not require regions of simultaneous holomorphy for the two physical readings.

## 6. Rounding and the remaining comparisons

Use the real transverse function $p(r)=A(1,r)$ and the rescaled $z_i$, $S_r$, $\bar p(r)$ and $e=4\xi^2$ of [the scalar comparison](WILSON_NEUTRAL_DISC.md#4-a-scalar-power-comparison). For each of its six pairs $r,t$ take $r'=\lceil rL\rceil/L$ and $t'=\lfloor tL\rfloor/L$. Thus $2.49\le t'\le t\le5$ and $1<a'=t'/r'\le a=t/r<2$, with $a-a'\le 2/L$. Both $J_t=4^{t-1}(1+\xi)^t$ and $\widehat V_t$ are increasing. By (8) on the grid and the two lower estimates of that comparison, using the enlarged $\widehat V_t$, we have
$$
      c_1(t')>0.249,\qquad p(t')-c_1(t')\le
                                      J_t\widehat V_t/\sqrt{0.249}.
$$
As $p$ decreases, $p(t)\le p(t')$ and the spatial power comparison gives
$$
       c_1(t')\le p(r')^{a'}\le p(r)^{a'}\le p(r)^a+2/L.
$$
For the last bound use $|x^v\log x|\le1$ for $0<x\le1$, $v\ge1$, and direct monotonicity for $x\ge1$. Also $p(r)-\bar p(r)\le re/4$ and $p(r)\le1+e/4<3/2$. Hence
$$
 \begin{split}
  D(r,t)&=1+S_t-4\bar p(r)^a\\
        &\le4J_t\widehat V_t/\sqrt{0.249}+\tfrac32 te+8/L
         \le 4J_t\widehat V_t/\sqrt{0.249}+2te .
 \end{split}
$$
The [Arb check](scripts/wilson_integer_disc.py) verifies all six rows with this enlarged coefficient. In particular the first right side after rounding up is still below $0.00042$. This allows [§§5–8 of the original proof](WILSON_NEUTRAL_DISC.md#5-the-first-comparison-at-aspect-five) to be applied to the actual lists. In §7 retain the original labels of the ordinary electric terms throughout and omit the limiting extraction and last contradiction step. The smaller symmetric trace excess on this cube is below $0.000006$. Propagation gives (1).

The checks use integer exponents, two precisions of real ball arithmetic and the [saved record](data/wilson_integer_disc.json). The interpolation sums in the proof are never constructed in that computation. They are finite mathematical witnesses. The Wilson spectra, analytic inequalities and the infinite-volume conclusions are outside the arithmetic verification.

[Twenty Lean deductions](UnifiedTheory/Audit/WilsonNeutralDisc.lean) include the two-point derivative estimate, a finite tail estimate from the pair bound, the five successive numerical comparisons with the margins above, the two twist branches and the final numerical implications. The [axiom check](scripts/CheckWilsonNeutralDisc.lean) is for these statements alone.
