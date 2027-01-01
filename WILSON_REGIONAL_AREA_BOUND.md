# Near-surface cost for resampling a four-cube

27 December 2026 (New York) · Conditional proof for review · [Interface estimate](WILSON_REGIONAL_INTERFACES.md) · [Previous volume estimate](WILSON_REGIONAL_RESAMPLING.md) · [Checks](WILSON_REGIONAL_AREA_CHECKS.md)

## 1. The estimate

Retain precisely the hypotheses and notation of [the regional result](WILSON_REGIONAL_RESAMPLING.md). Then for any fixed $a>0$, $\epsilon>0$ and $t\ge1$, for every real $|f|\le1$ on the original Wilson fields,
$$
 \boxed{\displaystyle
     E(Q_R(0),f)\le
       \exp[C((1+R)^3+t)^{1+\epsilon}]
                    \sum_{x\in G} E(Q_a(x),f)+e^{-t}.}             \tag{1}
$$
Here $G=a\mathbb Z^4\cap Q_{R+2a}(0)$ and $P\ge100(1+R+a)$. The finite constant depends on $a,\epsilon$ and the fixed history data. In four dimensions the exponent of $R$ in the log cost can thus be taken arbitrarily close to three. This bound is for a conditional variance comparison. It says nothing directly about an area law for the expectation of a Wilson loop.

## 2. Putting large cells inside the cube

Write $\mathcal B_p$ for the assertion with power $p$ in place of three, for **every** outer allowance $\epsilon>0$. The volume result is $\mathcal B_4$. We show that for $3<p\le4$,
$$
                 \mathcal B_p\quad\Longrightarrow\quad
                 \mathcal B_{p'},\qquad p'=\frac{4p}{p+1}.            \tag{2}
$$
Use $u=4/(p+1)$, so $0<u<1$ and $4-u=up=p'$. It suffices to handle large $R$ at fixed $a,p$, since bounded $R$ are covered by the volume result.

Set $r=\lfloor R/a\rfloor$, $m=\lfloor r^{1-u}\rfloor$ and $k=\lfloor r/m\rfloor$. On each axis divide $[-ra,ra]$ into $m$ intervals of half-length $ka$ or $(k+1)a$, using $r-mk$ of the latter. All endpoints and centers lie in $a\mathbb Z$. Form the $m^4$ product cells with centers $z_i$. Use a cube of common radius $s=(k-1)a$ in each cell. Their pairwise separation is at least $2a$. Moreover,
$$
         |z_i|_\infty+s\le ra-a,\qquad
         (z_i+a\mathbb Z^4)\cap Q_{s+2a}(z_i)\subset G.             \tag{3}
$$
The first expression in the second inclusion denotes the translated grid. The same grid in translated coordinates can be used in the regional estimate with center $z_i$.

Use for $J$ all members of $G$ having at least one coordinate within $4a$ of an interval endpoint on that axis, including the outer endpoints. Its size is at most $C_a(m+1)(1+R)^3\le C_{a,p}(1+R)^{p'}$. Check condition (1) in [the interface estimate](WILSON_REGIONAL_INTERFACES.md). A point in $Q_{R+18\tau}$ can be rounded within $a/2$ to a member of $G$. If it is outside $[-ra,ra]^4$, one coordinate is less than $a+18\tau$ from an outer endpoint, so that member belongs to $J$. The same is true inside when some coordinate is at distance at most $3a$ from a cut. In the remaining case the point lies in a cell and is within $(k+1)a-3a=(k-2)a$ of its center in maximum distance, hence in $Q_{s-2\tau}(z_i)$. This proves the covering condition for large $r$.

## 3. Paying the intermediate errors

Put $Y=(1+R)^{p'}+t$ and $D(f)=\sum_{x\in G}E(Q_a(x),f)$. For the desired $\epsilon>0$ choose $\nu>0$ so that $(1+\nu)^2<1+\epsilon$. Apply the interface estimate with allowance $\nu$ and error parameter $t+\log 2$ to obtain
$$
         E(Q_R(0),f)
            \le e^M\left(D(f)+\sum_i E(Q_s(z_i),f)\right)
                      +\tfrac12 e^{-t},\qquad M=C_0Y^{1+\nu}.
$$
Now use $\mathcal B_p$ with allowance $\nu$ on **each** of the $m^4$ large cubes, at
$$
                             t'=t+\log(2m^4)+M .
$$
All use precisely the original law, with the same mesh and period. The smaller period requirement follows from $s\le R$. Their small sums are at most $D(f)$ by (3). Because $(1+s)^p\le C(1+R)^{up}$, each child's log cost is at most
$$
                    C_1((1+s)^p+t')^{1+\nu}
                       \le C_2 Y^{(1+\nu)^2}.
$$
The sum of all their errors **after weighting** is at most $e^M m^4 e^{-t'}=e^{-t}/2$. Adding the coefficients gives log cost bounded by $C_3Y^{1+\epsilon}$. This proves (2). In particular no cutoff is chosen anew in the underlying law for a smaller cube.

## 4. Reaching the boundary exponent

The iterates from four satisfy
$$
                      p'-3=(p-3)/(p+1)<(p-3)/4.
$$
For any final $\epsilon>0$ take a finite number of iterations making $p/3<1+\epsilon$, then use an outer allowance $\nu>0$ satisfying $(p/3)(1+\nu)\le1+\epsilon$. Since $t\ge1$,
$$
       \big((1+R)^p+t\big)^{1+\nu}
                       \le C_\epsilon\big((1+R)^3+t\big)^{1+\epsilon}.
$$
This proves (1). The iteration count depends on the desired exponent only. Thus this proof does not establish a uniform constant at $\epsilon=0$.

As a consequence [the rate estimates](WILSON_REGIONAL_CONSEQUENCES.md) hold with the scale threshold $\log T\ge C(1+R)^{3/\alpha}$ in (2) and (3) there. At fixed $0<\alpha<1$ and difference order $p\ge5$ the corresponding upper bound in (4) there becomes
$$
                          C_\alpha\frac{\log\log T}{(\log T)^{\alpha/3}}.
$$
Use $R=c_0(\log T)^{\alpha/3}$ before taking the ordered limits. The estimates still allow spectra approaching zero.
