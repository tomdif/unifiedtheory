# A single translated value detects dispersion of product moments

29 December 2026 · Finite lemma · [Adding a pair](WILSON_TRIANGLE_INSERTION.md) · [Application](WILSON_SELECTED_SCREW.md)

## 1. Statement

Use probability convolution on a finite abelian group $G$. Let $\mu_\alpha$ be positive measures on $[0,1]$, symmetric in $\alpha\mapsto-\alpha$, with
$$
       \mu_\alpha([0,r])\le\sqrt r\qquad (0\le r\le1).
$$
Write $f_i(\alpha)=\int z^i\,d\mu_\alpha$ and use a bar for group average. Fix $k\ge1$, $n=2k+3$, $0<q\le1/100$ and any $a\in G$. Suppose
$$
 \bar f_0\ge q,\quad f_0^{*3}(a)\ge q,\qquad
 \left| f_i^{*n}(a)-\sum_{\ell=1}^k c_\ell x_\ell^i\right|
       \le q^{1200k^2}\quad(0\le i\le 2k),                         \tag{1}
$$
where $x_\ell\in[0,1]$, $c_\ell\ge0$, and $0^0=1$. Then
$$
       \boxed{0\le\bar f_0\bar f_2-\bar f_1^2\le q^6.}             \tag{2}
$$
The comparison rates may coincide or all be less than one. The group may change with $k,q$. The power of $q$ in the accuracy hypothesis is deliberately conservative.

## 2. Identifying a common triple of bins

Let $\Lambda$ be the measure of $Z=\prod_{j=1}^n z_j$ with independent factors of law $\mu_{\alpha_j}$ averaged with the uniform law on $\sum\alpha_j=a$. These are unnormalized products. The $i$-th moment is $f_i^{*n}(a)$. Apply (1) to the polynomial $\prod_{\ell=1}^k(Z-x_\ell)^2$. Its absolute coefficient sum is at most $4^k$, giving
$$
                \int\prod_{\ell=1}^k(Z-x_\ell)^2\,d\Lambda
                     \le4^k q^{1200k^2}\le q^{1199k^2}.             \tag{3}
$$

Remove the region below $q^{20}$, of mass at most $q^{10}$ at each point. Partition $[q^{20},1]$ into at most $q^{-101k}$ bins of length at most $q^{100k}$, assigning boundary values just once. Write $m_I(\alpha)=\mu_\alpha(I)$, with upper endpoint $r_I$. The cost of removal in the triple convolution is at most $3q^{10}$ by telescoping. Among the triples of bins there is one with
$$
 P(a)=(m_{I_1}*m_{I_2}*m_{I_3})(a)\ge q^{305k},\qquad
                     W=r_{I_1}r_{I_2}r_{I_3}\ge q^{60}.           \tag{4}
$$
Use these same three bins throughout. Call a bin retained when $\bar m_I\ge q^{110k}$. The discarded *average* mass, including the original removal, is at most $q^{10}+q^{9k}\le2q^9$. There is at least one retained bin.

## 3. A progression of $k+1$ products

For any nonnegative $g$, write $\tilde g(u)=g(-u)$. The [pair insertion inequality](WILSON_TRIANGLE_INSERTION.md#1-inequality), translating the middle member of (4) to evaluate at $a$, gives
$$
          (P*g*\tilde g)(a)\ge [P(a)\bar g]^2 .                   \tag{5}
$$
Indeed the outside functions are at most one and the middle one has mean at most one. Translating the middle member makes this valid without $2a=0$.

Assume two retained upper endpoints satisfy $s>r$ and $s-r\ge q^6$. For $0\le j\le k$ take $g$ to be the convolution of $j$ copies of the bin of $s$ and $k-j$ of the bin of $r$. Since the bin functions are even, (5) puts mass at least
$$
                  q^{610k+220k^2}\ge q^{830k^2}
$$
in the product interval within $(2k+3)q^{100k}$ of
$$
                    W r^{2(k-j)}s^{2j}.
$$
The radius follows by telescoping on $[0,1]$. Consecutive centers differ by at least $W r^{2k-1}(s-r)\ge q^{40k+46}\ge q^{86k}$. One center is therefore at distance at least $q^{86k}/3$ from all $k$ comparison nodes. Even after the radius loss the distance is at least $q^{90k}$. The corresponding contribution to (3) is at least $q^{1010k^2}$, a contradiction.

Hence all retained values lie in a common interval of diameter at most $q^6+q^{100k}\le2q^6$. With $\bar\mu$ the group-average measure,
$$
 \bar f_0\bar f_2-\bar f_1^2
      =\tfrac12\iint(z-w)^2\,d\bar\mu(z)d\bar\mu(w)
      \le 2q^{12}+2q^9\le q^6 .
$$
This proves (2). The half-power lower-tail condition is supplied by evaluating the same positive transfer at half the initial spatial length. It excludes a second cluster hidden at the zero product.

