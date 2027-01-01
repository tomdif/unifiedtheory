# Extrapolating a reflection-positive clock near zero frequency

29 December 2026 · Proof for review · [Bulk application](WILSON_BULK_NEUTRAL_RATES.md) · [Clock representation](WILSON_BULK_COVARIANCE.md#3-what-the-two-signs-of-reflection-give)

## 1. Three comparison angles

Consider a spectral density $F$ of an even mark of width zero or one step, or an odd mark of width one step, at a fixed typical transverse frequency of a reflection-positive clock as in [the two clock signs](WILSON_BULK_COVARIANCE.md#3-what-the-two-signs-of-reflection-give). Write $\sigma=+1$ for even, $-1$ for odd. The variable in this note is
$$
            t=2-2\cos\theta=4\sin^2(\theta/2).
$$
A possible atom at angle zero is excluded from the density. In this variable a width-zero even mark is a positive mixture of
$$
             \frac{1-r^2}{(1-r)^2+rt},\qquad 0\le r<1,
$$
and a width-one mark has a constant contact plus $\sigma$ times a positive mixture of
$$
             \frac{2(1-r)-t}{(1-r)^2+rt},\qquad 0\le r<1.          \tag{1}
$$
A possible $r=1$ contribution away from zero is constant. These assertions follow by summing the two-sided clock covariances as in the cited proof. For any distinct positive nodes and any $k\ge2$,
$$
                \sigma(-1)^k [t_0,\ldots,t_k]F\ \ge0,              \tag{2}
$$
where brackets are divided differences. In fact for $0<r<1$ expression (1) is $-1/r+(1-r^2)/(r[(1-r)^2+rt])$. The divided difference of the reciprocal affine denominator is $(-r)^k$ divided by the product of the denominators at the nodes. This follows by subtracting two successive expressions or direct induction. At $r=0$ both kernels are affine or constant. One can take the divided differences before integrating, so the separated $1/r$ terms never require separate integrability.

Let $a>0$ be small and put $t_i=i a^2$ for $1\le i\le4$. Suppose $D(t)$ is $C^3$ on $[0,4a^2]$ with $|D'''|\le C a^{-2}$. For $R(t)=F(t)-D(t)$ suppose
$$
                  |R(t_i)|\le C a^4,\qquad 1\le i\le4.             \tag{3}
$$
Then for $0<t\le a^2/2$,
$$
  \boxed{\begin{array}{ll}
            R(t)\le C' a^6/t&(\text{even}),\\[2pt]
            R(t)\le C' a^4  &(\text{odd}).
  \end{array}}                                                      \tag{4}
$$
No derivative bound on $F$ at zero is needed. For the even case one also has
$$
         R(t)\le (R(h))_+ + C'a^4 \qquad(0<h<t\le a^2/2).          \tag{5}
$$

## 2. Proof

Let $P$ interpolate $F$ at $t_1,t_2,t_3$ by a polynomial of degree at most two. Its difference from $D$ at $t\in[0,a^2/2]$ is $O(a^4)$ by (3), bounded Lagrange coefficients and the third-derivative remainder for $D$. Now
$$
        F(t)-P(t)=[t,t_1,t_2,t_3]F\prod_{i=1}^3(t-t_i).
$$
By (2) this is nonpositive for the odd sign. For the even sign its magnitude is bounded using
$$
         |[t,t_1,t_2,t_3]F|\le (t_4/t)|[t_1,t_2,t_3,t_4]F| .
$$
Indeed for each reciprocal kernel the ratio is $((1-r)^2+rt_4)/((1-r)^2+rt)$ and all signs agree. The divided difference on the right is $O(a^{-2})$, by (3) and the derivative bound on $D$. This proves (4).

For (5) interpolate the even $F$ at $t,t_2,t_3$, evaluating the result at $h<t$. The error has positive sign by (2). The coefficient of $F(t)$ is
$$
              L=\frac{(t_2-h)(t_3-h)}{(t_2-t)(t_3-t)}\ge1 .
$$
All coefficients are bounded uniformly, since the three interpolation nodes are separated by at least $a^2$. Subtracting the analogous interpolation for $D$ gives $R(h)\ge L R(t)-C'a^4$, which proves (5). In particular one can approach zero even if the density there has no specified value.

## 3. Bounds for a clock polynomial

The applications use an even trigonometric polynomial in $\theta$ with derivatives through order six bounded by $Ca^{-2}$, uniformly in the other momenta. This implies the required third-derivative bound in $t$. Indeed extend to an even function of $v=2\sin(\theta/2)$ by composing with $2\arcsin(v/2)$ near zero. The same derivative bounds hold. On even functions $f$, differentiation in $v^2$ is
$$
               \frac{f'(v)}{2v}=\tfrac12\int_0^1 f''(uv)\,du.
$$
Iterating three times gives a constant multiple bound by the sixth derivative, including at zero. This argument also works for the folded polynomial of a diagonal clock. All clock inequalities may use the continuous representative on positive small angles at typical transverse frequencies. Alternatively choose separated comparison nodes in small fixed relative neighborhoods of the four indicated nodes.

