# A fivefold reduction in the sufficient one-step sign record

30 December 2026 (New York) · Finite argument for review · [Original observation rule](WILSON_ONE_STEP_SIGN_RECORD.md) · [Larger initial interval](WILSON_DYADIC_RECORDS.md) · [Stopping](WILSON_LATE_RECORD_BOUND.md) · [Plaquette test](WILSON_SEAM_CONTRAST.md) · [Checks](scripts/check_wilson_spatial_tokens.py) · [Record](data/wilson_spatial_tokens.json) · [Lean](UnifiedTheory/Audit/WilsonSpatialTokens.lean)

## 1. Same observations, shorter lists

Use the [one-step Wilson test](WILSON_ONE_STEP_SIGN_RECORD.md#1-the-shorter-experiment) at bare coefficient $b>0$. On each of the two separated steps in the ordinary periodic four-dimensional $SU(2)$ integral there are $6S$ spatial and $S$ temporal links with $S=(2N)^3$. A trial gives a uniform one of their $d=28S$ real quaternion coordinates, with replacement, and a private sign of mean half that coordinate. Include all the designs. The two list channels use independent private randomness. The short ring has time length $N$, divisible by four, $N\ge16$, with steps $[0,1]$ and $[N/2-1,N/2]$. Keep all electric sectors.

The earlier proof used $n_{\rm old}=\lceil d(4096b+1024\log N)\rceil$ trials per list. The same affinity ceiling holds at
$$
 \boxed{\begin{aligned}
        n_5&=\left\lceil d\,\frac{4096b+1024\log N}{5}\right\rceil
                         =\left\lceil n_{\rm old}/5\right\rceil,\\
      \mathcal A(p_{n_5},q)&\le z(N)^{-1/2}+2\sqrt{\epsilon_5},
                  \qquad \epsilon_5=224 N^{-15}.
 \end{aligned}}                                                     \tag{1}
$$
Here $p_n$ is the short joint law, $q$ is **any product law** on the two lists, and $z(t)=\operatorname{Tr}Q^t$ uses the gauge-projected transfer in Perron units at spatial lengths $2N$. An alternative with larger, still vanishing, error is
$$
      n_4=\lceil d(768b+84\log N)\rceil,\qquad
                \epsilon_4=224 N^{-1}.                              \tag{2}
$$
Substitute these for $n_5,\epsilon_5$ in (1). The finite statements do not use any bound on the earlier trace. The same proof works with the other step placements of [the terminal comparison](WILSON_ONE_STEP_SIGN_RECORD.md#5-what-can-be-removed-at-the-upper-endpoint), with at least one unmarked step between the two chosen crossings in each direction.

The input signs and the ordering of the forecasts are unchanged. The algorithm below is a randomized function of each finished list, used for the proof of sufficiency. A temporal link is used by six spatial edges, while each spatial link is used by one. We spend several spatial answers to choose **one signed spatial coordinate** before using a single temporal answer. The spatial choice can depend on previous answers. We bound the resulting random consumption explicitly.

## 2. Choosing a signed coordinate

Fix an oriented spatial link with quaternion $X$. For reversed orientation negate the answers for the three imaginary coordinates. For now suppose we have infinite independent queues of signs given the field. Fix $0<a\le2/11$. Each attempt chooses $i\in\{0,1,2,3\}$ uniformly. Use only slot $i$ of this link in that attempt. An output consists of $i$ and a sign. Upon rejection start a fresh attempt including a fresh $i$.

1. Read two signs. Reject if they differ. Otherwise write $\sigma$ for the common sign. With probability $1-11a/2$ return $\sigma$ now. In the remaining case read a third sign.
2. If the third equals $\sigma$, return $\sigma$ with probability $10/11$. Otherwise read up to three more signs, returning $\sigma$ on the first disagreement. If all six agreed, return $-\sigma$.
3. If the third differs from $\sigma$, reject with probability $8/11$. Otherwise read a fourth sign. If it agrees with $\sigma$, return $\sigma$. If it differs, read a fifth and return that fifth sign.

All auxiliary coins are independent. The reversal on the sixfold agreement is needed to remove a cubic term.

Set $m=X_i/2$, $p=(1+m)/2$, $q=(1-m)/2$ just in this calculation and put $u=m^2$. The probabilities of rejection at readings two and three are $(1-u)/2$ and $a(1-u)$. Thus the acceptance probability and the expected output sign with zero for rejection, at fixed $i$, are
$$
  \begin{aligned}
  A_i&=(1+u)/2-a(1-u),\\
  B_i&=p^2-q^2-4a(p^2q-q^2p)
             -a(p^6-q^6)-3a(p^2q^3-q^2p^3)\\
     &=(1-a)m .
  \end{aligned}                                                     \tag{3}
$$
Indeed start with the first agreement, subtract the rejections at three, then subtract twice the signed mass on the two branches that reverse the first sign. These branches are the sixfold agreement and the last branch in step 3 when the fifth sign is opposite.

Since $\sum_i (X_i/2)^2=1/4$, the acceptance probability before choosing $i$ is independent of the link. Write $I,Z$ for the selected coordinate and returned sign upon the first success. Summing the geometric series of repeated attempts gives
$$
        w=\tfrac14\sum_i A_i=17/32-15a/16,\qquad
        \mathbb E[Z\mathbf1_{\{I=i\}}\mid X]
                            =\frac{(1-a)X_i}{8w}.                  \tag{4}
$$
In particular $w>0$. The distribution of $I$ need not be uniform.

Let $T$ be the temporal quaternion in a two-link product. For an independently prescribed output slot $k$, use the unique $j$ with $e_I e_j=\tau e_k$, $\tau=\pm1$, in the quaternion basis. Take **one** sign $V$ on $T_j$ and use $D_k=\tau Z V$. For the reversed product use $e_j e_I$ instead. Equation (4) gives
$$
      \mathbb E[D_k\mid X,T,k]=\rho (XT)_k,\qquad
                        \rho=\frac{1-a}{16w} .                     \tag{5}
$$
The other order gives $\rho(TX)_k$. For every fixed $I$ the mapping $k\mapsto j$ is a permutation. This fact will control the temporal queues even though $I$ is biased.

## 3. Exact separation with unlimited queues

Orient each spatial edge from an even vertex $i$ to an odd vertex $j$. With spatial links $X_e,Y_e$ on the two slices and temporal links $T_i,T_j$, set $x_e=X_eT_j$, $y_e=T_iY_e$. These are the paths of [the one-step calculation §2](WILSON_ONE_STEP_SIGN_RECORD.md#2-a-product-of-two-signs-measures-a-two-link-path). Their dot product is the temporal plaquette half-trace.

Give each edge independently a Poisson number of proposals of mean $c b$ where $c=8/\rho^2$. For each proposal use independent spatial choices (4) on its two links. Draw one uniform $k$ independently, use it on both sides in (5) with fresh temporal answers, and retain a count in slot $(e,k,\sigma)$ when the two path signs agree at $\sigma$. Discard the rest of the auxiliary data. Conditional on the field, successive unused queue entries are independent with their original laws even with the stopping decisions above. This follows by conditioning on each finite consumed prefix and the independent auxiliary coins. The stopping times are finite almost surely. Thus proposals are independent given the field and their assigned edges. Within a proposal the signs are independent conditional also on $k$.

By Poisson splitting the retained counts are independent given the field, with respective means
$$
           \lambda_{e,k,\sigma}=\frac{cb}{16}
                      (1+\sigma\rho x_{e,k})(1+\sigma\rho y_{e,k}).
                                                                    \tag{6}
$$
Relative to the product reference counts of mean $cb/16$ the exponential normalizer is $\exp(-b\sum_e x_e\cdot y_e)$ since $c\rho^2/8=1$. It cancels the kinetic interaction exactly. The remaining factors are $F_l(x)F_l(y)$ for $F_l(U)=\prod_{e,k,\sigma}(1+\sigma\rho U_{e,k})^{l_{e,k,\sigma}}$.

For clarity, integration of odd temporal links affects only $x$ and of even temporal links only $y$. The unmarked neighboring steps project both outside ends onto the spatial gauge-invariant subspace. Consequently the two projected factors are identical as functions of their respective spatial cuts. By [the projected factorization (7)–(8)](WILSON_ONE_STEP_SIGN_RECORD.md#the-gauge-projection-on-the-two-sides), the resulting operator $A$ from label to cut space satisfies $AA^*=Q$. Write $H=A^*A$. If the two starts are $k_*$ ticks apart, the density of the two count arrays with respect to two copies of the reference count law is
$$
        H^{k_*}(l,l')H^{N-k_*}(l,l')/z(N).
$$
The square roots of any product density are two unit vectors in the label spaces. Cauchy–Schwarz against the two nonnegative kernels and $\|H\|=1$ bound the affinity by $z(N)^{-1/2}$. The proof requires an upper bound on the probability that the real queues run out. It never conditions the ideal proposal law on having enough observations.

## 4. Queue sizes with stopping

For an individual real coordinate let $C$ denote the number of answers available in a list of length $n$ and $R$ the number requested by the unlimited algorithm. In a coupling draw infinite independent queues conditional on the field, then draw the independent uniform design and give the observed answers by taking its requested prefixes. The algorithm uses its own ordering within the queues. Its demands use no design information in the unlimited version. Thus conditional on the field $C\sim{\rm Bin}(n,1/d)$ is independent of $R$. For $r>1$,
$$
            \Pr(R>C\mid\text{field})\le
               \mathbb E[r^R\mid\text{field}]\,
                     \exp\big(-(1-1/r)n/d\big).                    \tag{7}
$$
Dependence among different queue demands is allowed.

**Temporal slots.** A proposal uses a given incident temporal link exactly once, and its coordinate is uniform by the permutation observation after (5). Six incident spatial edges send independent Poisson proposals given the field. Hence $\log\mathbb E r^R=(3/2)c b(r-1)$ for this slot.

**Spatial slots.** One spatial link is used on one edge on one of the two sides. Fix its slot $i$ and keep $u=(X_i/2)^2\in[0,1/4]$. Write $K$ for the number of readings in a single attempt conditional on selecting $i$. The tail probabilities are
$$
 \begin{array}{c|cccc}
     k&3&4&5&6\\ \hline
     \Pr(K\ge k\mid i)&
       (11a/4)(1+u)&a/2&a(1+u^2)/4&a(1+10u+5u^2)/32 .
 \end{array}                                                        \tag{8}
$$
For example the fourth reading is reached with probability $(a/2)(p^3+q^3+3p^2q+3q^2p)$. At the fifth the expression is $(a/2)(p^4+q^4+6p^2q^2)$. The sixth requires five equal signs and the continuation coin.

Let $f$ be $\mathbb E[r^K-1\mid i]$ and $g$ the same expectation with the rejection indicator inside. By (8) and the two rejection cases,
$$
 \begin{aligned}
    f(u)&=r^2-1+(r-1)\left[
       r^2(11a/4)(1+u)+r^3 a/2
          +r^4 a(1+u^2)/4+r^5 a(1+10u+5u^2)/32\right],\\
    g(u)&=(r^2-1)(1-u)/2+(r^3-1)a(1-u).
 \end{aligned}                                                       \tag{9}
$$
In an attempt with its coordinate still random the slot incurs no cost unless selected, with probability $1/4$. The generating masses for acceptance and rejection at this slot are $w+(f-g)/4$ and $1-w+g/4$. For $g<4w$ the latter is below one, so the cost generating function $M$ through the first acceptance satisfies
$$
             M=\frac{w+(f-g)/4}{w-g/4},\qquad
             \log\mathbb E r^R=c b(M-1)
                                 =cb\,\frac{f(u)}{4w-g(u)} .        \tag{10}
$$
The second equality is the compound Poisson formula, since the proposal count is drawn independently of the unlimited sign streams. Equations (7)–(10) are uniform in the full raw field.

### Rational certificates

Use $n=\lceil d(D b+L\log N)\rceil$. The following choices give failure probability at most $N^{-k}$ per coordinate.

| Choice | $a$ | $r$ | $\rho$ | $c$ | $D$ | $L$ | $k$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| One fifth | $3/35$ | $512/467$ | $64/505$ | $255025/512$ | $4096/5$ | $1024/5$ | $18$ |
| Shorter list | $1/10$ | $21/20$ | $9/70$ | $39200/81$ | $768$ | $84$ | $4$ |
| Exactly double the path mean | $1/14$ | $17/16$ | $1/8$ | $512$ | $816$ | $306$ | $18$ |

Here is what needs to be checked. Put $Q_0=(1-1/r)D$. In each row,
$$
 \begin{gathered}
 (1-1/r)L=k,\qquad (3/2)c(r-1)\le Q_0,\qquad
  4w-g(u)>0,\\
          c f(u)\le Q_0(4w-g(u))
                        \qquad (u=0,\ 1/4).
 \end{gathered}                                                       \tag{11}
$$
These are rational inequalities with (4), (5) and (9) substituted. They are also checked in the [Lean file](UnifiedTheory/Audit/WilsonSpatialTokens.lean). Since $g$ is affine and $f$ is convex in $u$, the two endpoint checks suffice throughout the interval. In the first row the required temporal coefficient is $765075/934<4096/5$ and the larger spatial coefficient is less than $818.12$. Equations (7) and (11) now give the claimed slot bound.

Take the union over $28S=224N^3$ slots per list. Stop the actual algorithm and return the zero array on any shortage. Otherwise its count array equals the ideal output in this coupling. Thus the probability of a discrepancy in one list is at most $\epsilon=224 N^{3-k}$, conditional on any field. Applying independent randomized maps to the observed lists can only increase the affinity, and sends a product to a product. On the short side the joint count law differs from the ideal by TV at most $2\epsilon$. Changing its density square root therefore costs at most $2\sqrt\epsilon$ in affinity. Section 3 proves (1) and (2).

## 5. The remaining interval in the physical test

At $b\asymp\log N$ both new list lengths are still of order $N^3\log N$. The first retains the original polynomial error bound. The second is smaller and its $O(N^{-1/2})$ affinity error also vanishes. For either choice let $n$ denote the new terminal count. Under $Y(N/4)=\log z(N/4)=O(1)$ the proof of [the terminal estimate (10)–(12)](WILSON_ONE_STEP_SIGN_RECORD.md#5-what-can-be-removed-at-the-upper-endpoint) applies verbatim with the corresponding $\epsilon$. In particular with $v_n$ the independent long marginals,
$$
  1-\mathcal A(p_n,v_n)=1-z(N)^{-1/2}
                             +O(N^{-1}+\sqrt\epsilon)              \tag{12}
$$
on the one-step placement. Using a [separate erasure symbol](WILSON_LATE_RECORD_BOUND.md#2-the-two-estimates-that-give-the-rate) improves the error here to $O(N^{-1}+\epsilon)$ since $z(N)$ is bounded. The extra loss from any further extension on the same two steps is $o(1)$. This is the increment of the full deficit, with the earlier product of affinities retained in its sequential representation.

The [larger prefix](WILSON_DYADIC_RECORDS.md#1-range-and-hypotheses) applies without any change of design because (1) concerns a map of the finished raw lists. For example take its bounded-curvature assumptions and $s=1$. One sufficient open estimate at a fixed physical length $P$ is now
$$
 \boxed{\begin{gathered}
    j=\left\lfloor N^{95/36}/b^{1/24}\right\rfloor,\qquad
    n=\left\lceil28(2N)^3(768b+84\log N)\right\rceil,\\
        \limsup_{\rm mesh}\mathbb E_J
            \left[1-\prod_{2j<t\le2n}a_t\right]\le 0.04540 .
 \end{gathered}}                                                     \tag{13}
$$
Here $J$ uses [the short forecast on both histories and the long forecast on its own list](WILSON_ONE_STEP_SIGN_RECORD.md#6-the-remaining-loss-on-the-shorter-interval). It draws each sign proportionally to the geometric mean of the forecasts, and $a_t$ is their binary affinity. Keep the first $j$ rounds in all subsequent histories. We have changed neither the private signs nor those forecasts. The auxiliary coordinate selections are used only in the proof of the terminal ceiling.

Under the [common-coefficient, sector and reconstruction assumptions](WILSON_SHIFTED_SECTORS.md#5-what-this-changes-for-the-sign-test) condition (13) at every sufficiently large fixed reference index would give selected mass at least $0.02726/P$. The upper bound on the expectation in (13) and continuum existence remain unproved.

## 6. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_spatial_tokens.py | diff -u data/wilson_spatial_tokens.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_spatial_tokens.py --lean
~~~

The Python replay enumerates all 64 six-sign strings including unused suffixes, checks the signed, acceptance and queue moments with rational arithmetic, and tests 9,600 two-link output coordinates across the three choices. It also checks the two endpoint certificates in each case. Lean checks the polynomial identities, renewal equation, interpolation inequality and all three rational calibrations. The coupling, the operator input and the limiting application remain mathematical arguments.
