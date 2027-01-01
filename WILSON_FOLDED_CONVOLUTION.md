# Recovering an averaged midpoint bound from one convolution value

28 December 2026 · Proof for review · [Application to a reflected Wilson trace](WILSON_ODD_FOLD_TUBES.md) · [Sufficient spread conditions](WILSON_TRANSVERSE_SPREAD.md)

## 1. A positive integral

Let $G$ be a compact abelian group with probability Haar measure. For bounded nonnegative measurable functions use probability convolution, write $f^{*j}$ for $j$ factors, and put $\bar f=\int f$. Suppose
$$
                 b(x)^2\le a(x)c(x)\quad\text{a.e.}
$$
For an integer $k\ge1$ assume $b^{*k}\ge\delta>0$ a.e. For $n=2k+1$, **at any single closing** $w\in G$,
$$
 \boxed{\quad
 \sqrt{a^{*n}(w)c^{*n}(w)}-b^{*n}(w)
      \ \ge\ \delta^2\big(\sqrt{\bar a\,\bar c}-\bar b\big).
       \quad}                                                     \tag{1}
$$
This is an inequality between absolute defects. It requires no signs on Fourier coefficients. The normalization matters. Both sides have degree $n$ under simultaneous scaling if the floor is scaled with $b^{*k}$. Constant functions with $b^2=ac$ attain equality. The coefficient of $\delta^2$ in (1) is not asserted to be optimal.

Put $A=a^{*k}, B=b^{*k}, C=c^{*k}$. Cauchy–Schwarz on the $k$ summands at fixed sum gives $B^2\le AC$. In particular $A,C$ have positive essential lower bounds since each is bounded and $AC\ge\delta^2$. For $z,x\in G$ put $y=w-z-x$. For any scalar $l>0$ the following integrand is nonnegative by the two geometric mean bounds:
$$
       l\,a(z)A(x)A(y)+l^{-1}c(z)C(x)C(y)-2b(z)B(x)B(y).
$$
Write it as $B(x)B(y)$ times its quotient by those factors. Replace just the multiplier by $\delta^2$. Let $R=A/B,\ S=C/B$. For each $z$, invariance of Haar and Jensen give
$$
  \int R(x)R(w-z-x)\,dx\ge e^{2\int\log R}=r,\qquad
  \int S(x)S(w-z-x)\,dx\ge e^{2\int\log S}\ge r^{-1}.
$$
All logarithms here are essentially bounded. This removes the dependence of the two lower bounds on $z$. Integrating the original inequality in $x,z$ now gives
$$
 \begin{split}
   l\,a^{*n}(w)+l^{-1}c^{*n}(w)-2b^{*n}(w)
    &\ge\delta^2\big(l r\,\bar a+(l r)^{-1}\bar c-2\bar b\big)\\
    &\ge2\delta^2\big(\sqrt{\bar a\,\bar c}-\bar b\big).
 \end{split}                                                      \tag{2}
$$
Minimize over $l$. Convolutions involving two bounded factors use their continuous representatives, so the assertion at a specified $w$ is valid.

## 2. Two different groups of factors

The same proof works with any two triples $(A_i,B_i,C_i)$ of bounded nonnegative functions satisfying $A_i C_i\ge B_i^2$, $B_i\ge\delta_i>0$, $i=1,2$. Replace each $f^{*n}$ in (1) by $f*F_1*F_2$ for the corresponding functions and replace $\delta^2$ by $\delta_1\delta_2$. Indeed the geometric mean used in (2) becomes $\exp(\int\log(A_1/B_1)+\int\log(A_2/B_2))$. This permits unequal clock splits.

A quantitative corollary is useful. Suppose the three convolution values in order $a,b,c$ differ from
$$
                D e^{-v},\quad D,\quad D e^v,\qquad D\ge0,
$$
by at most $\epsilon_-,\epsilon_0,\epsilon_+$ in absolute value. Use $l=e^v$ in (2) to obtain
$$
 0\le\sqrt{\bar a\,\bar c}-\bar b
       \le\frac{e^v\epsilon_-+2\epsilon_0+e^{-v}\epsilon_+}
                  {2\delta_1\delta_2}.                              \tag{3}
$$
There is no division by $D$. If $D$ is also estimated from below the result still uses only absolute errors.

## 3. Why the support matters

For $G=\mathbb R/\mathbb Z$ take $b$ the indicator of the interval of radius $1/(4n)$ about $1/2$, $a=b,\ c=4b$ and $n$ odd. Then $a,b,c$ are a positive sum of geometric sequences at each position (use the two outer values and their midpoint to solve for two nonnegative weights, or use the moment pair in the next sentence). For example a positive measure of total mass one on the nodes $1/2,7$ with mean one has second moment four. Multiply it by $b(x)$. All three $n$-fold convolutions vanish at $0$, yet $\sqrt{\bar a\,\bar c}-\bar b=\bar b>0$. Replacing the indicator by a continuous nonzero bump on the same interval has the same effect. This example concerns (1) as an abstract recovery problem. It does not realize all the Wilson spectral identities.

The positive integral is designed for a reflection. At an isolated momentum with reflection sign $\sigma=\pm1$, an odd number of copies preserves $\sigma$ exactly. The defect at zero can then be estimated in another transfer direction, while the defect on the right uses the **average** over closing translations. See [the tube calculation](WILSON_ODD_FOLD_TUBES.md).

