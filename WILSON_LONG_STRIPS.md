# Higher moments across a long Wilson strip

25 December 2026 AST · Research proof for review · [One-step moments](WILSON_SLICE_CURVATURE.md) · [Open-path comparison](WILSON_OPEN_PATHS.md) · [Weak steps](WILSON_WEAK_PURITY.md)

## 1. The strip estimate

Consider the finite four-dimensional $SU(2)$ Wilson law on any rectangular torus. Choose **one spatial direction** of period $p\ge2$ as clock. Suppose the nonnegative coefficients are invariant in that direction and bounded by $b\ge1$. They may vary arbitrarily in the other directions. This includes two weakened temporal steps. Use only transverse slots with crossing coefficient $b$ for the reading below. The transfer uses the full action, including the other slots.

For a real polynomial component $F(X)$ of the transverse links, let $S_0$ be a set of sites such that $F$ is invariant under gauge at every site outside $S_0$. Require this for its polynomial extension to quaternion coordinates. For one open path, or a linear combination of paths with the same endpoints, take just the endpoints. Define
$$
 \sigma=\sup_{j\ge1} b^{-j/2}
     \left(\sum_{i_1,\ldots,i_j}
        \|\partial_{i_1}\cdots\partial_{i_j}F\|_\infty^2\right)^{1/2}. \tag{1}
$$
The indices are **real ambient coordinates**. Take each supremum separately on the product of unit spheres. Only finitely many $j$ contribute. Put $H=C(1+b)^3$ with a sufficiently large absolute $C$.

**Claim.** For fixed integer $d\ge1$, period $p\ge\log H$ and $1\le k<p$, fix temporal gauge in this clock on the $k$ consecutive steps between $X_0$ and $X_k$. Then
$$
   \boxed{\displaystyle
    \|F(X_0)-F(X_k)\|_{2d}
        \le C_d\, \sigma\sqrt{k}\ H^{|S_0|k/(2dp)} .}             \tag{2}
$$
The remaining gauge integration at the closing is retained. For a quaternion path product combine the four bounds. Its norm difference before gauge fixing compares the two words after bringing their endpoints together along the $k$ steps. For a gauge-invariant polynomial the factor involving $H$ is one. In particular with a bounded number of endpoints and $k\le p/\log H$ the estimate is of square-root order with no volume factor.

For a path of length $r$ with bounded multiplicity of each link, $r\le c b$ with a sufficiently small fixed $c$, one has $\sigma\le C\sqrt{r/b}$. Section 7 gives a **perimeter estimate up to any fixed power loss** for spatial rectangles, in all fixed moments even with arbitrary weakened temporal steps. For homogeneous second moments only, the [perimeter times one logarithm](WILSON_OPEN_PATHS.md) allows larger rectangles and needs no logarithmic margin in the period. The reason for proving (2) is to control products of curvature readings and moving frames in the actual inhomogeneous Wilson law.

## 2. Removing just the necessary gauge averages

Write $U$ for the unprojected one-step operator. Its kernel has the form
$$
           U(X,Y)=M(X) M(Y)\prod_i \exp(-b_i|X_i-Y_i|^2/2)
$$
with positive static half weights $M$ and indices here denoting quaternion slots. Scalar normalizations cancel. Let $P_S$ average all vertex gauges except those in $S$, $U_S=P_S U P_S$. The operator $U$ is positive and trace class by the Gaussian Gram kernel and compactness. It commutes with the projections. The ordinary trace is $Z=\operatorname{Tr}(P_\varnothing U^p)$. Use $\|\cdot\|_{\mathcal S_p}$ for the Schatten norm of order $p$. We have
$$
       \|U_S\|_{\mathcal S_p}
             \le W_S:=H^{|S|/p} Z^{1/p}.                           \tag{3}
$$
For a direct proof expand the trace of $P_S U^p$ in the closing gauges. Restoring each missing average restricted to chord distance $1/(1+b)$ about identity costs at most a factor $C_0(1+b)^3$ in inverse probability area. At most six crossing slots meet a site, and changing the gauge by that chord changes the log crossing weight by at most one per incidence. This remains true with all other gauges fixed. Thus (3) holds, for example with $C=100 e^6$. For the area bound use the sphere chart $(\sqrt{1-|v|^2},v)$ with $|v|\le1/[2(1+b)]$ and probability area at least $d^3v/(2\pi^2)$. This comparison has no dependence on the static weights or the total number of sites.

Let $\delta A=F A-A F$, with $F$ here acting by multiplication. For $S\supset S_0$ this multiplication commutes with $P_S$. The next step is a bound on
$$
         a_j=\max_{S\supset S_0}
                       \|\delta^j U_S\|_{\mathcal S_p}/W_S .
$$
In particular $a_0\le1$. If $\sigma=0$ the reading is constant by connectedness. We henceforth take $\sigma>0$.

## 3. One-sided estimates of high derivatives

Fix an **even** integer $N\ge4$. With
$$
      V_S(t)=e^{itF}U_S e^{-itF},
$$
we claim there is a self-adjoint $E_S(t)$ satisfying
$$
 V_S^{(N)}(t)+E_S(t)\succeq0,\qquad
 \|E_S(t)\|_{\mathcal S_p}
       \le C_N W_S\sum_{j=0}^{N-2}\sigma^{N-j} a_j.                 \tag{4}
$$
In proving it we cannot bound the norm of the signed kernel by testing a single positive state.

First take $t=0$ before projecting. Isolate the Gaussian kernel on the slots used by $F$, retaining all other factors by their Gram representation. Use the coherent vectors and [normal ordering of the one-step proof](WILSON_SLICE_CURVATURE.md#2-a-sign-in-the-even-moments-of-a-kernel). With $A_i$ the lowering operators normalized by $[A_i,A_j^*]=\delta_{ij}/b$, the kernel symbol of $L=F(A^*)-F(A)$ between these coherent vectors is $F(X)-F(Y)$ times their inner product. Since $L$ is formally skew, $(iL)^N$ gives a positive form, the squared norm of $(iL)^{N/2}$ on this domain. This identity holds on finite coherent sums, since polynomial operators preserve the domain with factorial tails there. Thus the resulting kernel, also multiplied by the other Gram factors, is positive. The uncontracted part is exactly $i^N\delta^N U$. Normal ordering produces the other terms as follows.

For $l\ge1$ choose $l$ ordered pairs of distinct copies among $N$, always from a $Y$ in an earlier copy to an $X$ in a later one. Differentiate at both ends in the same coordinate and sum, with multiplier $b^{-l}/l!$. This is the iterated product rule for the exponential of the mixed derivatives. A copy with no incidence keeps its entire difference $F(X)-F(Y)$. Every touched copy gives a derivative in $X$ alone or in $Y$ alone, or zero if both sorts hit it. If $j$ copies are untouched there are at least two touched, so $j\le N-2$.

For fixed paired indices let $S'$ add to $S$ the endpoints of every differentiated slot, at most $2l$ sites. Each derivative multiplier is invariant outside $S'$ by differentiating the gauge identity at vertices which do not act on the differentiated coordinates. Consequently after compression on both sides by $P_S$, one can insert $P_{S'}$ on both sides of $\delta^j U$. The norm of the compressed term is at most
$$
       W_S H^{2l/p}a_j
          \prod_{v\ {\rm touched}}\|\partial^{I_v}F\|_\infty,        \tag{5}
$$
where $I_v$ is the ordered list at vertex $v$ of the contraction graph. In particular the only price from gauge projection is exponential in the **number of pairs**, not in the length of a word.

Summing these products over all paired coordinates costs at most $b^l\sigma^{N-j}$. For clarity, attach the array of absolute derivative bounds to each vertex, with one index for each incident edge. The sum of the contracted network of nonnegative arrays is at most the product of their Euclidean norms. To see it merge two vertices connected by one or more edges, contracting **all** their common indices. The Frobenius norm of the new array is at most the product of the two original norms by Cauchy. Iterate on each component. There are no loops at one vertex in the initial graph. Apply (1) since the total degree is $2l$.

Now $H^{2l/p}\le e^{2l}$ and at most $(N^2)^l$ lists occur. Their costs with $1/l!$ are summable, uniformly in the degree of the polynomial. This proves the bound for the sum $E_S(0)$ of correction terms. It is self-adjoint since the combined positive kernel and leading part are self-adjoint. Compressing preserves positivity. Conjugate by $e^{itF}$ to prove (4).

## 4. Converting one sign to absolute norm bounds

Here is the real-variable observation used for this step. Suppose a smooth self-adjoint operator-valued function $V$ on $[-2h,2h]$ obeys
$$
    \|V(t)\|_{\mathcal S_p}\le W,\qquad V^{(N)}+E\succeq0,\qquad
                        \|E(t)\|_{\mathcal S_p}\le B .
$$
For $0\le j<N$, with constants independent of $p\ge1$,
$$
       \|V^{(j)}(0)\|_{\mathcal S_p}
             \le C_N\big(h^{-j}W+h^{N-j} B\big).                   \tag{6}
$$
It suffices to use $h=1$ by rescaling. Write $Q=V^{(N)}+E$, choose $0\le\chi\in C_c^\infty(-2,2)$ equal to one on $[-1,1]$. Integration by parts bounds the norm of the positive operator $\int\chi Q$ by $C_N(W+B)$. Thus for every real bounded kernel $\rho$ supported in $[-1,1]$ the norm of $\int\rho Q$ is bounded by $2C_N\|\rho\|_\infty (W+B)$. Split into the positive and negative parts of $\rho$ and use eigenvalue monotonicity of positive operators. The same bound up to constants holds for $V^{(N)}$ by subtracting $E$. Taylor expansion about zero with integral remainder at $N$ distinct fixed points of $[-1,1]$ now bounds the remainder and inversion of the fixed Vandermonde matrix gives (6). All integrals used here exist in Schatten norm for (4).

Apply (6) with $h=\epsilon/\sigma$. Put $A=\max_{0\le j<N} a_j/\sigma^j$. For $1\le j<N$, (4) gives
$$
         a_j/\sigma^j\le C_N(\epsilon^{-j}
                               +N\epsilon^{N-j}A).
$$
Choose $\epsilon\in(0,1)$ small enough depending only on $N$ to absorb the last term. Each finite-volume maximum was finite before absorption. We have obtained
$$
             \boxed{\displaystyle
      \|\delta^j U_S\|_{\mathcal S_p}\le C_N W_S \sigma^j
                 \quad(0\le j<N,\ S\supset S_0).}                  \tag{7}
$$
This use of the positive high derivative plus a correction avoids treating the correction as an entrywise relative bound.

## 5. A quadratic bound for a skew perturbation

If $T\succeq0$, $D^*=-D$, $p\ge2$ and $W\ge\|T\|_{\mathcal S_p}$ is positive, then
$$
        \boxed{\displaystyle
     \|T+D\|_{\mathcal S_p}\le W+2\|D\|_{\mathcal S_p}^2/W.}         \tag{8}
$$
Here $p$ need not be an integer. The constant does not grow with $p$. For a proof let $a_i>0$ be the singular values of $T+D$, mapping right unit vectors $v_i$ to $a_i u_i$. Put $h_i=(u_i+v_i)/2$, $g_i=(u_i-v_i)/2$. The $h_i$ form a Bessel family with bound one by the norm bound on the half-sum of the two isometries. Put $A=\|T+D\|_{\mathcal S_p}>0$, omitting the trivial case, and $\omega=A^{-p}\sum_i a_i^p\|g_i\|^2\in[0,1]$. Taking real parts,
$$
          a_i\le \langle h_i,T h_i\rangle
                         +2\|g_i\|\,\|D h_i\|.
$$
Indeed the other diagonal term of $T$ is nonpositive and the two diagonal terms of $D$ have zero real part. Multiply by $a_i^{p-1}$ and sum. By scalar Jensen on the spectral measure of $T$ in $h_i$, followed by Hölder,
$$
  \sum_i a_i^{p-1}\langle h_i,T h_i\rangle
   \le \left(\sum_i a_i^p\|h_i\|^2\right)^{1-1/p}
                    \left(\sum_i\langle h_i,T^p h_i\rangle\right)^{1/p}
   \le A^{p-1}(1-\omega)^{1-1/p} W .
$$
Use $\|h_i\|^2+\|g_i\|^2=1$. For the other term Cauchy gives an upper bound
$$
   2\sqrt{\omega}\, A^{p/2}
             \left(\sum_i a_i^{p-2}\|D h_i\|^2\right)^{1/2}
          \le 2\sqrt{\omega}\, A^{p-1}\|D\|_{\mathcal S_p}.
$$
The last step uses Hölder and $\sum_i\|D h_i\|^p\le\operatorname{Tr}|D|^p$, again by Jensen and the Bessel bound. It includes $p=2$. Divide by $A^{p-1}$, use $(1-\omega)^{1-1/p}\le 1-\omega/2$ and complete the square. This proves (8).

## 6. Composing steps and closing the trace

Use (7) with $N=2d+2$ and the polynomial
$$
            B(z)=\sum_{j=0}^{2d}\frac{z^j}{j!}\delta^j U_S .
$$
On $|z|\sigma\le1$ we have
$$
          \|B(z)\|_{\mathcal S_p}\le W_S(1+C_d |z|^2\sigma^2).        \tag{9}
$$
To prove this write $z=x+it$ with real $x,t$. Compare $B(z)$ to
$$
        e^{itF}(U_S+x\delta U_S)e^{-itF}.
$$
Their difference in Schatten norm is at most $C_d W_S |z|^2\sigma^2$. For the polynomial drop terms of order two or more using (7). For the conjugated expression use the real Taylor formula through the linear term of the first summand and through the constant of the second. The remainders cost $(t^2/2+|xt|)\|\delta^2 U_S\|_{\mathcal S_p}$ by unitarity. Now $\delta U_S$ is skew and (8) applies with $W=W_S$. This proves (9) without expanding a positive exponential at large real arguments.

On $|z|=1/(\sigma\sqrt{k})$, Hölder for Schatten classes and (9) give
$$
                   \|B(z)^k\|_{\mathcal S_{p/k}}
                      \le e^{C_d} W_S^k .
$$
The coefficient at $z^{2d}$ is $\delta^{2d}(U_S^k)/(2d)!$ by the Leibniz rule. Cauchy's coefficient formula gives
$$
        \|\delta^{2d}(U_S^k)\|_{\mathcal S_{p/k}}
                \le C_d (\sigma\sqrt{k})^{2d} W_S^k.               \tag{10}
$$
The constant can change at each use and depends only on the fixed moment.

The actual unnormalized moment after fixing the $k$ steps to identity is
$$
          \operatorname{Tr}\big(\delta^{2d}(U^k)
                              P_\varnothing U^{p-k}\big) .
$$
Indeed the kernel commutator multiplies by $F(X)-F(Y)$ between the two cuts. Fixing the $k$ steps is allowed because $k<p$, and the independent gauges at the ends are absorbed by the other interval. Equivalently define the observable before fixing by transporting the ending array into the starting frame along the $k$ steps. Insert $P_{S_0}$ on both sides of the first factor, which does not change the trace. Since it commutes with $F,U$, the compressed expression is $\delta^{2d}(U_{S_0}^k)$. Apply (10) and
$$
      \|P_\varnothing U^{p-k}\|_{\mathcal S_{p/(p-k)}}=Z^{1-k/p}.
$$
Divide by $Z$, take the $2d$th root and use (3). This proves (2). The case $\sigma=0$ is immediate.

## 7. Higher moments of a rectangle at a weak boundary

Assume now that all spatial plaquettes have coefficient $b$ and the temporal plaquettes at each time step have a common coefficient in $[0,b]$, depending only on time. Write $P_{\min}$ for the smallest spatial period. Let the two sides of a coordinate rectangle have lengths $r\ge k\ge1$, not necessarily assigned to the directions in that order. Require
$$
       r\le\sqrt b,\qquad 2r\log H\le P_{\min}.
$$
If one side is temporal, require its whole interval to use coefficient $b$ and have length less than the temporal period. For every fixed $1\le q<\infty$ and $\epsilon>0$ we have
$$
    \boxed{\displaystyle
           \|1-U_{\rm rect}\|_q\ \le\
                C_{q,\epsilon}\sqrt{r/b}\ k^\epsilon .}           \tag{11}
$$
In particular the order in which a short root path traverses the axes can be changed at this cost for each pair of segments interchanged. Higher moments are useful here since the error of a frame change multiplies the curvature in that frame.

### A family of open paths with small squared edge usage

Take a spatial side as the clock $t$ of (2), of length $a$ in the rectangle. Write $x$ for the other axis, of length $l$. A third axis $y$ can be taken spatial. Thus $\{l,a\}=\{r,k\}$ as a multiset, and $x$ may be temporal. Work on the transverse slice. Average paths from $(0,0)$ to $(l,0)$ in the $xy$ plane. Fix $w=2^h\le k/8$, $h\ge0$, and $v$ uniform on $[0,1)$, setting $y_i=\lfloor 2^i v\rfloor$ for $0\le i\le h$. At the left endpoint choose $x_0=0$ and $x_i$ uniformly in the integer interval $[2^{i-1},2^i-1]$ for $1\le i\le h$, independently of $v$. Starting at $(0,0)$ go horizontally at $y_{i-1}$ to $x_i$ and then vertically to $y_i$. At the right endpoint use the reflected construction from $(l,0)$ with the same $v$ and its own pivot positions. Join the ends by a horizontal path at $y_h$, reversing the right staircase. If $h=0$ this is the straight path. All paths have length at most $l+2w$, no link repetition and the required crossing coefficients.

Let $p_e$ be the probability that the path uses edge $e$. Then
$$
          \sum_e p_e^2\le C(l/w+\log(2w)).                         \tag{12}
$$
For a horizontal run before pivot $i$, the maximum probability at an edge is $2^{1-i}$ and the sum of probabilities is at most $2^i$. Only two consecutive pivot ranges can contain a given horizontal position on a given end. The central run adds at most $l/w$ to the sum of squares before combining the runs. For the vertical correction the maximum probability at an edge is at most $2^{1-i}$ by the random pivot, and its mean length is at most $2^i$. Vertical pivot ranges are disjoint. Adding these bounds, using bounded overlap, gives (12). Randomizing the vertical pivot as well as the height prevents a cost proportional to $w$.

Let $F$ now denote the average quaternion product on these paths. For each real component the $j=1$ term of (1) is bounded by $2(\sum_e p_e^2/b)^{1/2}$. A specified derivative of any one path has norm at most one, with at most $[4(l+2w)]^j$ ordered coordinate choices. Thus the $j$th term of (1) is at most $[4(l+2w)/b]^{j/2}$ by the Euclidean triangle inequality, uniformly for $j\ge2$. Since $l\le\sqrt b$, for sufficiently large $b$ the supremum over $j\ge2$ is $O(b^{-1/2})$. Combining (2) and (12) for an even moment at least $q$ gives
$$
           \|F(X_0)-F(X_a)\|_q
                    \le C_q\sqrt{a(l/w+\log(2w))/b}.               \tag{13}
$$
Here and in the rest of the proof use the gauge on the $a$ steps of the $t$ clock. The factor from the two endpoints in (2) is bounded by hypothesis.

### The comparison with the straight path

Write $P$ for the straight path. For each realization of the random path, commute the vertical runs at the left successively to the left endpoint, in order from the smallest to largest pivot. At pivot $i$ the preceding horizontal segment has length $x_i$ and the height change is $y_i-y_{i-1}$. The error in chord is exactly that of a rectangle with both sides at most $2^i$ since the other multipliers are unitary. Apply the same procedure at the right. The resulting path goes up at the left, follows a straight line at $y_h$ and returns at the right. Its difference from $P$ is a rectangle of sides $l,y_h$. Zero-height rectangles cost zero. All these comparisons retain the required strong steps and fit in the period margins. They hold in either slice separately. In particular
$$
 \|1-U_{\rm rect}\|_q=\|P(X_0)-P(X_a)\|_q
       \le \|F(X_0)-F(X_a)\|_q
                         +2\|P-F\|_q ,                            \tag{14}
$$
where the last norm is in one slice and is the same on the other by translation in the spatial clock.

To prove (11) induct on the shorter length $k$ with a constant $A$ to be chosen. Fix a large integer $M\ge8$ depending on $\epsilon$. For $k<M$ apply (2) directly to $P$ and use $al=rk$. When $k\ge M$ take the largest dyadic $w\le k/M$. The contribution of (13) to (14) is at most $C_{q,M,\epsilon}\sqrt{r/b}\, k^\epsilon$ since $k/w<2M$. The induction bound on the two path errors gives at most
$$
       \frac{2A}{\sqrt b}\left(\sqrt l\,w^\epsilon+
                         2\sum_{i=1}^h (2^i)^{1/2+\epsilon}\right)
             \le C A M^{-\epsilon}\sqrt{r/b}\, k^\epsilon
$$
with $C$ independent of $M$. Take $M$ so large that the last coefficient is at most $A/2$, then $A$ large enough for (13) and the base cases. Bounded $b$ is included by enlarging $A$ and using the bound two. This proves (11).

## 8. Checks

The [finite verifier](scripts/wilson_long_strips.py) checks the number-basis multiplication against normal ordering through degree ten for a nonlinear reading, the power coefficients in §6 through order eight, and exact path loads through width 512, with independent enumeration of the small cases. It also runs 2,744 numerical stress tests of (8) at integer and noninteger exponents on complex matrices. The numerical tests form a separate control. The [record](data/wilson_long_strips.json) stores their count and the exact edge loads.

    python3 -B scripts/wilson_long_strips.py --check

The [Lean module](UnifiedTheory/Audit/WilsonLongStrips.lean) checks 17 deductions, including the contraction of two arrays over arbitrary common indices, scalar estimates for (8) and the path load. Lean 4.28.0 and the [checker](scripts/CheckWilsonLongStrips.lean) reported only propext, Classical.choice and Quot.sound. The full operator and transfer arguments are external. The estimates control fluctuations on scales short compared with the period. They do not supply a lower mass bound.

## 9. Keeping the first marked link at every derivative order

The conclusion (11) in §7 holds also with $r\le b/16$ in place of $r\le\sqrt b$, retaining the other conditions. This extension concerns the same possibly inhomogeneous law. Let $l,w$ and $F$ be as in that proof. For a list $I$ of $j$ ambient coordinate derivatives at distinct links put $p_I$ equal to the probability the path uses all the listed links. Take $p_I=0$ for repeated links since the path uses a link at most once and is linear in each quaternion. Each derivative in the component of the average is at most $p_I$ on unit links. With the **first** coordinate fixed on link $e$ we have
$$
    p_I\le p_e,\qquad
     \sum_{i_2,\ldots,i_j}p_I\le p_e [4(l+2w)]^{j-1}.
$$
For the second estimate count ordered choices given that the path contains $e$, allowing all four real coordinates on the other occurrences. Consequently
$$
       b^{-j}\sum_I p_I^2
              \le \frac4b\sum_e p_e^2
                           \left(\frac{4(l+2w)}b\right)^{j-1}.
$$
Since $w\le k/8$ and $l\le b/16$, $4(l+2w)/b\le5/16$. This proves (13) without a separate upper bound on the quadratic derivative sum. The straight path in the base case satisfies the same estimate with $w=0$, and the comparison rectangles in the induction retain the extended size condition. This proves the assertion.

For later use, in a homogeneous torus with periods at least $100R$, $R\asymp B^{15/14}$ and $B=\sqrt b$, every coordinate rectangle in the embedded region with longer side $d\le C R$ has
$$
                       \||1-U_{\rm rect}|\|_q\le C_q d^{13/25}/B .
$$
For $d\le B$ take $\epsilon=1/100$ in (11), since $2B\log H$ fits. For $d>B$ tile at $\lfloor R/(2\log H)\rfloor$. Now (11) in the **extended range** applies and there are at most $C\log^2 H$ pieces for fixed $C$. Each costs at most $C_q d^{51/100}/B$, and $\log^2 H\le C d^{1/100}$ for $d>B$. Chord errors add by successive cuts with conjugation. The result applies for any fixed polynomial $R$ between $B^{1+c}$ and $B^{2-c}$ for a fixed $c>0$ under the same embedding assumptions.

