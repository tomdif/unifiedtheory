# An estimate for moving a cut against a small reading

27 December 2026 (New York) · Proof for review · [One-arc length change](WILSON_ARC_SCORE.md) · [Unweighted calculation](WILSON_CUT_VELOCITY.md) · [Application](WILSON_FOUR_CUT_ALLOWANCE.md)

## 1. Rare readings

Use the law and notation of [the one-cut calculation](WILSON_CUT_VELOCITY.md#1-small-tests-cost-less) with $b\ge1$ and increase each of the three lower bounds on lengths to $100B$. Thus $Z$ can contain the entire complementary arc. Take $|f|\le1$ real, put
$$
       p=\max_{v=a,a+1}\mathbb E_s |f(X_v,Z)|,\qquad
       L(p)=\log(e/p),\qquad A=\sqrt M/b+M/P
$$
and set
$$
       W(p)= p\sqrt{L(p)(M+L(p))}
                    +\sqrt A\,p^{3/4}\sqrt{L(p)},\qquad W(0)=0 .
$$
Both terms are nondecreasing on $[0,1]$. We have
$$
 \boxed{\displaystyle
        D\,|\mathbb E_s[f(X_{a+1},Z)-f(X_a,Z)]|
                  \le C W(p)+o_D(1) .}                            \tag{1}
$$
The remainder is uniform in all readings and allowed lags at fixed $P,b,M$. The gain over the unweighted bound is the first power of the absolute mean in the term carrying $\sqrt M$, with a logarithmic factor. In particular at $M\le C_b P^3$ the other power term is at most $C_b P\,p^{3/4}\sqrt{L(p)}$.

Use positive and negative parts, so it suffices to prove (1) for $0\le f\le1$. In [the insertion identity (2)](WILSON_CUT_VELOCITY.md#2-one-averaged-insertion) take the first parenthesis, at fixed $j$ and averaged over $i=8B,\ldots,10B-1$. We reproduce the measures to specify the orientation. With $A_0=a-i,\ C_0=c-1-j,\ T=A_0+C_0$ and $x=X_0,\ w=X_{a+c}$, let $V$ be the bridge mean of $f$ between $y,z$ with lengths $A_0,C_0$ and fixed exterior $Z$. Let $V'$ be the same formula with $y'$ in place of $y$. Including the identical exterior from $w$ through $x$, the densities are proportional to
$$
 \begin{aligned}
   \alpha &: K_i(x,y')K_1(y',y)K_T(y,z)K_j(z,w),\\
   \beta &: K_{i+1}(x,y)K_1(y,y')K_{T+1}(y',z)K_j(z,w).
 \end{aligned}
$$
Their normalizations use $z(s)$ and $z(s+2)$ respectively. Write $\alpha^*$ for $\alpha$ after exchanging $y,y'$. The first parenthesis is $\mathbb E_\alpha(V-V')$. By that exchange, factoring two differences of squares and applying Cauchy–Schwarz,
$$
 |\mathbb E_\alpha(V-V')|
       \le 2 \left(\mathbb E_\alpha(\sqrt V-\sqrt {V'})^2\right)^{1/2}
              \left(\int V(\sqrt\alpha-\sqrt{\alpha^*})^2\right)^{1/2}.
                                                                    \tag{2}
$$
Indeed write the expectation as the integral of $(V-V')(\alpha-\alpha^*)/2$. The first squared factor inside Schwarz uses $(\sqrt\alpha+\sqrt{\alpha^*})^2\le2(\alpha+\alpha^*)$ and the second uses $(\sqrt V+\sqrt{V'})^2\le2(V+V')$.

## 2. Paying for the first factor with entropy

As in [the reveal proof](WILSON_CUT_VELOCITY.md#3-retaining-the-norm-in-the-telescoping-sum), fix the exterior, $z$ at time $a+c-j$ and reveal from the left. For the true target $F=f(X_{a+1},Z)$, the successive means at $i,i+1$ are $V_+$ and $V$, where $V_+$ uses $y'$ with $A_0+1,C_0$. With $p_0=\mathbb E_s F$ we have
$$
 \sum_i \mathbb E_\alpha(\sqrt V-\sqrt {V_+})^2
     \le\sum_i\mathbb E_\alpha(V\log V - V_+\log V_+)
     \le p_0\log(1/p_0).
$$
This is the conditional inequality $(\sqrt v-\sqrt u)^2\le v\log(v/u)-v+u$ with the zero conventions, followed by Jensen. The correction satisfies
$$
                 \mathbb E_\alpha(\sqrt {V_+}-\sqrt {V'})^2
                                      \le C_M/B^2 .
$$
Indeed the root of the conditional mean is the norm of $\sqrt f$ times the normalized conditional root density. Use the reverse triangle inequality, $f\le1$, and the integrated conditional root estimate in [§4 here](WILSON_BRIDGE_GRADIENT.md#4-error-from-the-one-step-change-of-a-conditional-mean). This uses the actual marginal with gap $A_0+1$. Consequently the sum of the first squared expectations in (2) is at most $C pL(p)+C_M/B$.

## 3. The weighted entropy telescopes on the same path

For the second squared factor the comparison between $\alpha^*$ and $\beta$ from [the unweighted proof](WILSON_CUT_VELOCITY.md#2-one-averaged-insertion) costs $C_M/B^2$ since $V\le1$. For the remaining comparison,
$$
     \int V(\sqrt\alpha-\sqrt\beta)^2
             \le \mathbb E_\alpha[V\log(\alpha/\beta)]
                                 +\mathbb E_\beta V-\mathbb E_\alpha V .
                                                                    \tag{3}
$$
**The last two terms cannot be discarded.** Integrate out $y'$ in the two laws with weight $V$. This gives the same kernel $K_{i+1}(x,y)$ on the left. The arc from $y$ to $z$ has length $T$ under $\alpha$ and $T+2$ under $\beta$. Given these two cuts the rest has the same law, and $V$ is unchanged. Both $T,s-T\ge80B$. The [one-arc estimate (1)](WILSON_ARC_SCORE.md#1-a-length-derivative-from-a-motion-derivative) and $\mathbb E_\alpha V^2\le p$ thus give
$$
       D\,|\mathbb E_\beta V-\mathbb E_\alpha V|
                              \le C A\sqrt p+o_D(1) .               \tag{4}
$$

For the log term we may replace $V$ by the *actual target* $F$ under the original path law, since all factors in the ratio are measurable on the revealed variables. Write $q(u)=K_{2B}(u,u)/z(2B)$, a probability density on a single cut. Use
$$
          k_v(u,v')= K_v(u,v')/\sqrt{q(u)q(v')}.
$$
The ratio $\alpha/\beta$ is unaffected by using these kernels throughout the displayed variable factors. For any lag $l$ with $l,s-l\ge 2B$,
$$
       k_l\le z(2B),\qquad
       \Pr_s\{\log k_l(X_0,X_l)<-u\}\le \min(1,e^{M-u}).
$$
The first inequality follows by Cauchy–Schwarz on $K_B K_{l-2B}K_B$ and the operator contraction. The second follows from the two-cut density $k_l k_{s-l}/z(s)$ against the product $q\otimes q$. Integrating this tail against the cap $p$ shows that
$$
          \mathbb E_s F\,|\log k_l(X_v,X_{v+l})|
                                  \le C p(M+L(p))                 \tag{5}
$$
for any starting point $v$, without independence.

Put $r=a+c-j$ and $D_i'=\log k_i(x,X_i)-\log k_{r-i}(X_i,X_r)$. The log ratio under $\alpha$, with all variables taken on their true path, is
$$
                  D_i'-D_{i+1}'+\log z(s+2)-\log z(s) .
$$
In particular $T=r-i-1$. **The weight on every summand is the same $F$.** The last scalar is nonpositive. The sum of the expectations of the weighted log ratios is at most $C p(M+L(p))$ by cancellation and (5). This is a bound on the sum, not a claim that each of these weighted expectations is positive.

Since $B\le bD$, the sum of the second squared factors in (2) is therefore at most
$$
                     C p(M+L(p))+C b A\sqrt p+o_D(1).
$$
Use Schwarz on the sum of (2), multiply by $D/(2B)$, use $b\ge1$ and then the first-factor bound. This gives $C W(p)+o_D(1)$. All small remainders are absolute at the fixed period. The calculation for the other parenthesis reveals in reverse from $w$ at fixed $i$, with the target $f(X_a,Z)$. The ratio and its sum use the same argument in the opposite orientation. Taking the joint average gives (1).
