# A support inequality for mixed moments on a slit disk

29 December 2026 · Proof for review · [Transfer application](WILSON_CROSS_CLOCK_SPECTRUM.md) · [Dispersion bound](WILSON_LATTICE_DISPERSION.md)

## 1. Moment hypothesis and conclusion

Let $\mu$ be a finite **positive** measure on the closed unit disk and $\sigma$ a finite complex measure on $[0,r]\times\mathbb T$, with $\mathbb T$ the unit circle and $0<r\le1$. Assume
$$
        \int z^m\bar z^{\,n}\,d\mu(z)
                  =\int x^m w^n\,d\sigma(x,w),\qquad m,n\ge0 .      \tag{1}
$$
Then every nonzero point in the support of $\mu$ satisfies
$$
        \boxed{\displaystyle
        \frac{|1+z|^2}{4|z|}
                       \ge \frac{1+r}{2\sqrt r}.}                  \tag{2}
$$
Thus for $z=e^{-E+ip}$, $r=e^{-a}$,
$$
           \cosh E+\cos p\ge2\cosh(a/2),\qquad
           \sinh^2(E/2)\ge \sin^2(p/2)+2\sinh^2(a/4).               \tag{3}
$$
If $r=0$, (1) with $m=n=1$ gives support only at zero.

Indeed a polynomial $P$ gives, with $P^\#(w)=\overline{P(\bar w)}$,
$$
    \int |P(z)|^2\,d\mu
      =\int P(x)P^\#(w)\,d\sigma,\qquad
       \sup_{\operatorname{supp}\mu}|P|^2
          \le\|P\|_{[0,r]}\|P\|_{\overline{\mathbb D}} .           \tag{4}
$$
Use powers $P^j$, total variation of $\sigma$, and $j$-th roots. A continuous function on the support has supremum equal to its essential supremum. If the measure is zero the claim is void. The inequality extends to every function analytic on a neighborhood of the closed disk by uniform Taylor approximation. No estimate on how the total variation compares to the mass of $\mu$ is necessary.

## 2. A first proof for the full interval

For $r=1$ and $0<d<1$, use the analytic tests
$$
             P_T(z)=\cos\left(T\log\frac{1+\sqrt{dz}}{1-\sqrt{dz}}\right),
                                  \qquad T>0 .
$$
The principal logarithm in the right half-plane changes sign on changing the square root, so the even function is single valued and analytic through zero. The interval norm is one and the disk norm is at most $e^{\pi T/2}$. At any fixed $z$, $|\cos(T(u+iv))|\ge |\sinh(Tv)|$. It follows from (4) that the absolute value of the argument of the displayed ratio cannot exceed $\pi/4$ on the support. Multiplication by $1-\overline{\sqrt{dz}}$ in numerator and denominator gives $2|\operatorname{Im}\sqrt{dz}|\le 1-d|z|$. Letting $d\uparrow1$ gives $\sinh(E/2)\ge|\sin(p/2)|$, precisely (3) for $a=0$.

## 3. A shorter interval

Suppose $0<r<1$. On the open disk cut along $[0,r]$ use a primitive
$$
           F(z)=\int_r^z \frac{d\zeta}
                   {\sqrt{\zeta(\zeta-r)(1-r\zeta)}} ,
           \qquad N=F(1)>0.                                       \tag{5}
$$
Take the branch positive just to the right of $r$ and zero integration constant at $r$. The square root is single valued off the slit up to radius $1/r$, because a loop enclosing it encircles two zeros. The primitive can have an imaginary period. Write
$$
              L=\int_0^r \frac{dx}{\sqrt{x(r-x)(1-rx)}} .
$$
Both endpoint singularities are integrable. On the two banks the integral from $r$ is purely imaginary with respective endpoint values $iL,-iL$ at zero. A loop around the slit has period $\pm 2iL$, by shrinking it to the banks. Hence $\Re F$ is single valued and zero on the slit. On the outer circle it is $N$, since for $z=e^{i\theta}$
$$
                 z(z-r)(1-rz)=z^2 |1-rz|^2,
$$
so the differential on that circle is imaginary. By the maximum principle $h=\Re F/N$ lies in $(0,1)$ on the cut disk.

For positive integers $j$ put $T_j=j\pi/L$. Then
$$
                         P_j(z)=\cosh(T_j F(z))
$$
is single valued and analytic through the slit, including the endpoints. Indeed continuation across a bank changes the local branch of the integral by a sign and possibly an integer multiple of $2iL$. At $r$ it has an odd expansion in $\sqrt{z-r}$ and at zero the expansion is $\pm iL$ plus odd powers of $\sqrt z$, up to periods. The chosen cosh removes both changes. The functions are analytic on a neighborhood of the closed disk. Their interval norm is at most one and their disk norm at most $e^{T_j N}$. Using $|\cosh(x+iy)|\ge|\sinh x|$ in (4) gives
$$
                    h(z)\le1/2
$$
at every support point off the slit. This argument also excludes any support on the outer circle.

## 4. Identifying the half-level without computing the integral

The map
$$
                 y=\frac{(1+z)^2}{4z}
$$
takes the open slit disk conformally to the plane cut along $[0,1]$ and $[c^2,\infty)$, with $c=(1+r)/(2\sqrt r)>1$. Indeed the two roots in $z$ are reciprocal, the unit circle maps to $[0,1]$, and on the positive radius from zero to $r$ the image decreases from infinity to $c^2$. Thus $h$ in this plane has boundary values one on $[0,1]$ and zero on the other cut, including at infinity.

The anticonformal involution $y\mapsto c^2/\bar y$ exchanges these cuts, so by harmonic uniqueness the two corresponding values of $h$ sum to one. In particular $h=1/2$ on $|y|=c$. Apply the maximum principle on the piece inside this circle, with the first cut removed. There $h>1/2$. Thus every support point off the slit must have $|y|\ge c$. The same inequality holds directly on the slit except at zero, where (2) was not required. This proves (2) and (3).

## 5. A localized version

The identity (1) can also be supplied after integration against every trigonometric polynomial of some common spectator angles. By uniform approximation the same identity holds against every continuous function of those angles, and by uniqueness of finite complex measures against an indicator of any Borel set there. Restrict both measures to such a set before projecting out those angles. Whenever the second measure on that set has $x\le r$, (2) holds for the first. This permits bounds depending continuously on spectator momentum by first using countably many open sets and taking limits. A complex measure on the second side need not be positive even after this localization.

