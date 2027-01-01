# Growth of a kinetic variance under doubling the Wilson coefficient

29 December 2026 · Analytic estimate for review · [Unit-quaternion input](WILSON_GLN_QUATERNIONS.md) · [Bridge application](WILSON_KINETIC_BRIDGE_RATIO.md)

## 1. The comparison

Use $SU(2)$ with Haar probability and the normalized kinetic kernel proportional to $\exp(b\operatorname{Re}(xy^{-1}))$ at $b>0$. The central Fourier multiplier in degree $n$ is
$$
     \lambda_n(b)=I_{n+1}(b)/I_1(b)=\prod_{j=1}^n r_j(b),\qquad
          r_j(b)=I_{j+1}(b)/I_j(b).
$$
This is the [character calculation](WILSON_GLN_QUATERNIONS.md#2-the-wilson-operator). With the series
$I_j(b)=\sum_{\ell\ge0}(b/2)^{2\ell+j}/(\ell!(\ell+j)!)$, the character integral divided by dimension equals $2I_{n+1}(b)/b$ before normalization. This follows as well by expanding $\exp(b\cos\theta)$ in its two exponential variables, then integrating the difference of cosines from $\sin\theta\sin((n+1)\theta)$.

Let
$$
                c_b=\tfrac12\left(\frac{2b+6}{2b+3}\right)^{1/3},
                    \qquad S_b=\frac b{b+3}.
$$
For **every** $j\ge1$ we have
$$
       0<r_j(b)^2\le S_b,\qquad
       \boxed{\displaystyle 1-r_j(2b)^2\ \ge\
                                     c_b(1-r_j(b)^2).}             \tag{1}
$$
In particular $c_b>1/2$ and $c_b=1/2+1/(4b)+O(b^{-2})$ at large $b$. The uniformity in $j$ will allow all spin labels at once.

## 2. A differential comparison

Fix $j$, set $p=2j+1\ge3$, and write $r=r_j$. The series gives $I_j'=I_{j+1}+j I_j/b$ and $I_{j+1}'=I_j-(j+1)I_{j+1}/b$ by coefficient comparison. Thus
$$
        r'=1-pr/b-r^2,\qquad
        r=\frac b{2(j+1)}
              \left(1-\frac{b^2}{4(j+1)(j+2)}+O_j(b^4)\right).
$$
The positive solution stays below one, since its derivative at a first contact would be negative. Set $s=r^2$, $u=br'/r$, and use dots for differentiation in $\log b$. Then
$$
       \dot s=2su,\qquad
       \dot u=(p+u)\left(1-\frac{1+s}{1-s}u\right).                \tag{2}
$$
Indeed $p+u=b(1-s)/r$. The expansion gives $0<u<1$ near zero and (2) points strictly inward on both boundaries. Thus $r$ increases and $b(1-s)\ge p r\ge p s$, giving $s\le b/(b+p)$.

Use the barrier
$$
               U(s)=\frac{(1-s)(2+s)}{6s}.
$$
For $0<s\le1/4$ we have $U(s)>1$. At a contact $u=U(s)$ with $1/4\le s<1$, the derivative $\dot U-\dot u$ is increasing in $p$ because
$$
             \frac{1+s}{1-s}U(s)-1=\frac{(1-s)(2-s)}{6s}>0 .
$$
At $p=3$ it is exactly
$$
              \frac{(1-s)^2(s^2+24s-4)}{36s^2}>0 .
$$
Consequently $u\le U(s)$ everywhere by the first contact argument. For $F(b)=b(1-s)$ this proves
$$
       \frac{d\log F}{d\log b}
               =1-\frac{2su}{1-s}\ge\frac{1-s}{3}
                            \ge\frac p{3(b+p)}\ge\frac1{b+3}.       \tag{3}
$$
Integrating from $b$ to $2b$ gives (1). More generally for $a\ge1$ the factor for $1-r_j(ab)^2$ relative to $1-r_j(b)^2$ is at least $a^{-1}[a(b+3)/(ab+3)]^{1/3}$.

## 3. The gain on a list of factors

Suppose $m\ge1$ and $0\le s_i\le S<1$, $0<c<1$. Then
$$
      \frac{1-\prod_{i=1}^m(1-c+c s_i)}
           {1-\prod_{i=1}^m s_i}
             \ \ge\ L_m(c,S):=
           \frac{1-(1-c+cS)^m}{1-S^m}.                             \tag{4}
$$
Indeed let $A=\prod_{j\ne i}s_j$, $B=\prod_{j\ne i}(1-c+cs_j)$. The derivative of the ratio in $s_i$ has sign given by $A-(c+(1-c)A)B$. This is nonpositive since
$$
         (1-c+cs)(c+(1-c)s)-s=c(1-c)(1-s)^2,\qquad
         \prod_{j\ne i}(c+(1-c)s_j)\le c+(1-c)A.
$$
For the product inequality multiply in one factor at a time, using the difference $c(1-c)(1-x)(1-y)\ge0$ between the right side for $xy$ and the product of the right sides for $x,y$. Thus replacing every $s_i$ by $S$ proves (4).

The function $L_m$ is nondecreasing in $m$. For $S>0$ divide the geometric sums to write it as the $S^j$-weighted mean of $c((1-c+cS)/S)^j$ over $0\le j<m$. For $S=0$ use the formula directly. In particular
$$
 L_m(c_b,S_b)\ge c_b,\qquad
 L_m(c_b,S_b)=\frac12+\frac{3m-1}{8b}+O_m(b^{-2})                 \tag{5}
$$
for fixed $m$ in the expansion. To check the coefficient use $1-S_b=3/b+O(b^{-2})$ and expand the ratio as $c+(m-1)c(1-c)(1-S)/2+O_m((1-S)^2)$.

For any label list $(n_e)$ of total degree $m=\sum_e n_e\ge1$, apply (1) to its $m$ factors with multiplicity and use (4). We obtain
$$
    1-\prod_e\lambda_{n_e}(2b)^2
       \ \ge\ L_m(c_b,S_b)\left(1-\prod_e\lambda_{n_e}(b)^2\right). \tag{6}
$$
No estimate on the maximum total degree, or on the number of labels equal to zero, is needed.
