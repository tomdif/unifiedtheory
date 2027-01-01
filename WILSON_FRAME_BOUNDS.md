# A square-sum estimate for Wilson curvature in a growing box

25 December 2026 AST · Proof for review · [Cyclic bound and notation](WILSON_CURVATURE_AVERAGES.md) · [Strip moments](WILSON_LONG_STRIPS.md) · [First local replacement](WILSON_LONG_WARD.md)

## 1. Statement

Let $B=\sqrt b$, $b\ge1$, $H=100 e^6(1+b)^3$. Take the $SU(2)$ Wilson law in four dimensions. Spatial strength is $b$. Temporal strengths are constant in space, in $[0,b]$. Work on an ordinary patch with an ordinary collar of radius $C R$, allowing an endpoint at a free boundary or a temporal seam of strength bounded by one. In the latter case the collar extends inward, with the other end separated by at least $C R$ ordinary ticks. The same arguments work with an absolute bound on the weak strength, changing constants. Require even spatial periods of minimum $p_{\min}$ with
$$
             1\le R\le B^{13/25},\qquad
             p_{\min}\ge C_0 R^3\log H.                             \tag{1}
$$
The constants in the collar and period hypotheses can be enlarged for any fixed geometric enlargement of the patches. In particular the estimates apply to [the two weak steps](WILSON_WEAK_PURITY.md) at $L\ge C_0 R^3\log H$. With coordinate tree based in the patch and time last, write $Z_f=B\operatorname{Im}\widehat U_f$ in the root frame. For deterministic real weights of size at most $R^{-4}$ supported in the patch of radius $O(R)$, and all fixed finite $q\ge1$,
$$
           \boxed{\displaystyle
            \left\|\sum_f a_f Z_f\right\|_q\le C_q R^{-2}.}         \tag{2}
$$
Terms may use different orientations. Sums folded back from a reflection at the ordinary boundary are included. For bounded $B$ increase the constants using the single-face estimate. We use $R$ for an arbitrary scale satisfying (1), so the conclusion holds on smaller scales too.

There are two issues with [the first four-direction proof](WILSON_CURVATURE_AVERAGES.md). At its largest scale, summing differentiated frames absolutely loses the small factor from the sum over their slots. Also the frame symmetric in the two layers differs from the actual frame. We keep the signed sum once inside the cyclic product, and estimate the change of frame by a local integration by parts. The latter uses only the **previous** local replacement on patches of radius at most $B^{1/2}$.

## 2. Extra gauge freedom inside one operator estimate

Use the spatial clock $\mu$ and unprojected transfer $U$ of [the cyclic calculation](WILSON_CURVATURE_AVERAGES.md#2-a-moment-bound-for-a-skew-insertion-in-a-transfer), with period $p$. Write $Z$ for the partition function, $P_S$ for imposing gauge invariance except at $S$, $W_S=H^{|S|/p} Z^{1/p}$. Recall $\|P_SU\|_{\mathcal S_p}\le W_S$. Take $S$ to contain **all endpoints of all transverse slots in the patch**, so $|S|\le C R^3$ and
$$
                W_S\le C Z^{1/p}.                                 \tag{3}
$$
All crossing slots used below have coefficient $b$. Any reading of these slots commutes in its decorated kernel with $P_S$, since the crossing kernel is invariant under simultaneous gauge and all slot endpoints are free.

Use the positive cyclic measure on $p$ steps with closing gauge averaged outside $S$, divided by $W_S^p$. For a real function $J$ of one step use the notation
$$
              [J]=\left(\int\prod_{i=1}^p |J(X_i,X_{i+1})|
                                                  \right)^{1/p}
$$
in this measure, including the closing transform on the last step. Its mass is at most one. Hölder gives $[\prod_j J_j]\le\prod_j[|J_j|^{k_j}]^{1/k_j}$ if $\sum 1/k_j\le1$. If $J$ is symmetric then
$$
           [J]=\|P_S U[|J|]\|_{\mathcal S_p}/W_S ,
$$
where the brackets on the operator indicate pointwise insertion. Thus on symmetric functions the bracket obeys the triangle inequality, by domination of the even trace and the norm triangle inequality. We will use symmetric majorants if a summand is asymmetric. We do **not** assume a triangle inequality on arbitrary two-variable functions.

Here and below $[ (B|Y_e-X_e|)^k]\le C_k$ for fixed $k\ge1$, by the [Gaussian widening argument](WILSON_CURVATURE_AVERAGES.md#2-a-moment-bound-for-a-skew-insertion-in-a-transfer). For symmetric nonnegative sums one also has
$$
       \left[\left(\sum J_j\right)^k\right]^{1/k}
                  \le \sum [J_j^k]^{1/k}\qquad(k\ \text{a positive integer}),
                                                                    \tag{4}
$$
by expansion, the triangle inequality and Hölder. Products of absolute values of asymmetric factors will be dominated by symmetric majorants before applying the triangle inequality.

## 3. Crude signed estimates with free endpoints

Consider a real skew symbol of the form
$$
   F(X,Y)=\tfrac B2\sum_e a_e(f_e(X)+f_e(Y))\cdot(Y_e-X_e).
$$
Here $f_e$ is vector-valued polynomial, bounded by a constant, depending on $\le C R$ slots. Require all ordered derivatives of order $l$ in specified ambient coordinates to be bounded by $C^{l+1}$ on unit links. We also use this derivative bound on the product of closed unit balls for a first-difference estimate. The coordinate frames
$f_e(X)=B_e(X)^{-1} u B_e(X)X_e$ with quaternion conjugation in place of inverse satisfy this, as do their derivatives after division by a constant to the power one plus their order. In fact bounded multiplicity gives at most $C^l$ choices of places to hit.

Put $\lambda=\sqrt R/B$. We will need
$$
            [|F|^{60}]^{1/60}\le C(\|a\|_2+\lambda\|a\|_1).          \tag{5}
$$
Here are details of the extension of [the normal-ordering proof](WILSON_CURVATURE_AVERAGES.md#3-the-normal-ordering-correction). Increase $C_0$ so $p\ge132$. Take $N=66$, $\alpha=N(p-1)/p$, $C_j=P_SU[F^j]$ on the compressed space, and
$$
                M^{N(p-1)}=W_S^{-p}\operatorname{Tr}(C_N^{p-1} C_0).
$$
Omitting one step cyclically gives $[|F|^\alpha]\le M^\alpha$. As before, $C_N\preceq E$ for minus the sum of the nonempty contractions, since $N/2$ is odd. Pairing with $C_0$ after the odd power gives $M^N\le\|E\|_{\mathcal S_p}/W_S$. For a contraction touching $s$ copies, keep $N-s$ intact and dominate the differences on touched copies symmetrically by $B|Y_e-X_e|$ when unhit. There are at most $N$ such factors, so one may use Hölder with exponent $4N^2$ for each, since
$$
               (N-2)/\alpha+1/(4N)\le1 .
$$
The remaining counting uses just the specified derivative bounds and $\le C R$ slots for a fixed label. In particular an arrow from a hit difference to a coefficient costs $1/B$ and allows $\le C R$ tail labels given the head. Delete leaves by Cauchy, then count the directed cycles by the absolute weight sum. Each remaining touched vertex with no outgoing arrow and no pair of two differences gets one $\lambda$ from an incoming removed arrow or its incidence on a pair of coefficients. Two-difference pairs use the square sum. This gives $C^l(\|a\|_2+\lambda\|a\|_1)^s$ for $l$ pairs, as detailed in the cited proof. Summing the ordered patterns with $1/l!$ and absorbing yields (5).

For the **one-sided** symbol $G=B\sum_e a_e f_e(X)\cdot(Y_e-X_e)$ there exists a symmetric nonnegative majorant $J$ of $|G|$ satisfying
$$
            [J^{60}]^{1/60}\le C(\|a\|_2+(R/B)\|a\|_1).             \tag{6}
$$
Indeed use $|F|$ plus a bound for $|G-F|$. With $D_i=B|Y_i-X_i|$ on slots, this latter bound can be taken to be
$$
               C B^{-1}\sum_e |a_e| D_e
                                      \sum_{i\in\operatorname{supp} f_e} D_i .
$$
Use (4), Hölder with two exponents and the widening estimate. This also works with $Y$ in place of $X$. The cost $R/B$ is sufficient **inside** a differentiated coefficient.


## 4. Keeping the signed sum after differentiation

Under (1) the following bounds hold for the skew symbol of §3 with at most $C R^3$ slot labels,
$$
      \|P_S U[F^j]\|_{\mathcal S_p}\le C W_S\|a\|_2^j,\qquad j=1,2 . \tag{7}
$$
Return to $N=6$ and define $M,\alpha$ as in §3. The normal-ordering correction is bounded by
$$
          \|E\|_{\mathcal S_p}\le
                           C W_S\sum_{s=2}^6 M^{6-s}\|a\|_2^s.       \tag{8}
$$
We give the tensor estimate proving this assertion.

For a touched vertex with $l\ge1$ incident contractions, divide its differentiated symbol by $B^l$, one inverse $B$ per incidence. Use an array indexed by the list $I$ of contracted coordinates at this vertex. The differentiation types $X,Y$ have already been specified. For each entry choose a symmetric nonnegative majorant $J_I$ for the absolute value, and put $d_I=[J_I^{60}]^{1/60}$. We claim that the majorants can be chosen with
$$
                         \|d\|_{\ell^2(I)}\le C^{l+1}\|a\|_2 .       \tag{9}
$$

If the difference is hit once, choose which incidence hits it. That coordinate determines the label $e$. The derivative bounds on the remaining coefficient give the constant majorant $C^{l+1} B^{1-l}|a_e|$. The remaining coordinates each have at most $C R$ possible indices for the fixed $e$. Thus the array norm for this choice is at most $C^{l+1}\lambda^{l-1}\|a\|_2$. There is no term in which the difference is hit twice.

If the difference is unhit, all derivatives are in the same layer or the term is zero. Let $a_I$ keep only labels for which all the indicated coordinates belong to the support of the coefficient. Apply (6) to the differentiated polynomial divided by $C^{l+1}$ with a sufficiently large $C$. Thus
$$
 \begin{split}
       d_I&\le C^{l+1} B^{-l}
                        (\|a_I\|_2+(R/B)\|a_I\|_1),\\
       \sum_I\|a_I\|_2^2&\le(C R)^l\|a\|_2^2,\qquad
                      \|a_I\|_1\le C R^{3/2}\|a_I\|_2 .
 \end{split}
$$
The resulting norm is at most $C^{l+1}\lambda^l(1+R^{5/2}/B)\|a\|_2$. Since $\lambda\le1$ and $R^3/B^2\le1$, this proves (9) for these terms too. Add the majorants using (4), absorbing the number of choices into the exponential constant. The signed sum in (6) precedes any application of an absolute value to the individual labels.

For each contraction pattern, at fixed contracted indices dominate by the untouched $|F|^{6-s}$ and these symmetric majorants. The bracket of the product is bounded by $M^{6-s}\prod d_I$ by Hölder since $4/\alpha+6/60\le1$. The sum of these products of arrays, identifying indices as prescribed by the pattern, is at most the product of the array norms in (9). Each index connects two different vertices. One can merge two incident arrays along **all** common edges, using Cauchy–Schwarz and summation over the free indices for the squared norm of the result. This never produces a loop at a merged vertex. Disconnected components factor. We obtain (8) by summing with the factorial of the number of pairs in the denominator, just as in §3. Odd-power comparison and absorption give $M\le C\|a\|_2$ and hence (7). The proof also bounds the true $L^q$ norm of a single skew reading by $C_q\|a\|_2$, with the following minor change for large $q$.

For that last assertion, take $N\equiv2\bmod4$, $N\ge\max(6,q)$, increase the exponent $60$ in the majorants to $4N^2$, and in §3 use an integer $N'\equiv 2\bmod4$ larger than $4N^2+2$ for the crude bound. For sufficiently large $B$ in the applications $p\ge2N'$. Alternatively for periods below that constant, $R$ is bounded by (1) and the assertion follows from the single-face bounds for the frame readings used below. In the actual one-step marginal insert $P_S U[|F|^q]$ and use Schatten Hölder against the remaining projected steps with (3), taking $N>q+2$ so $q\le N(p-1)/p$.

For clarity the last calculation refers to a reading in a single clock step with that step put in temporal gauge. For sums over many steps we now restrict $f_e$ to the stated path frames with one common root per layer. They give three signed color components. Compress (7) further to the projection omitting just the common root. The skew and quadratic norms are bounded by $C Z^{1/p}\|a\|_2^j$. On this smaller space the empty step has norm at most $H^{1/p} Z^{1/p}$. In particular [the positive quadratic polynomial argument](WILSON_CURVATURE_AVERAGES.md#4-adding-many-layers) gives
$$
          \left\|\sum_i F_i\right\|_q
                     \le C_q\left(\sum_i\|a_i\|_2^2\right)^{1/2}     \tag{10}
$$
on at most $p/\log H$ consecutive layers. Here $a_i$ is the array of weights on layer $i$. In using the polynomial one applies the skew perturbation inequality to the empty step with the **one-root** upper bound, as a bound for the norm, and uses the further-compressed version of (7) for both insertions. The change in (3) enters the coefficient of the quadratic cost only. For each individual $F_i$ on the full window use the gauge-invariant norm of its three components and the preceding one-step estimate. This proves (10) with no accumulated price from the extra endpoints. For the weights of (2) the right side is at most $C_q R^{-2}$.


## 5. A small change of frame in a four-dimensional sum

Fix a face orientation and a spatial axis $\mu$ of that face. Use as parent the coordinate tree with $\mu$ first, the other relative orders unchanged and time last. Two changes of path will be used, one at a time.

* Go first along $\mu$ to the **next** layer, then along the transverse legs and finally back one $\mu$ link to the base of the face.
* Change the parent order to the given coordinate order, with time still last.

Let $Q_f$ be the transporter on the alternative path times the inverse parent transporter to the same endpoint. Put $A_f=\operatorname{Ad} Q_f-I$ and $\alpha_0=11/20$. In either case the chord of $Q_f$ and of every corresponding **partial** path comparison has norm
$$
                 \le C_k R^{\alpha_0}/B\quad\text{in }L^k.          \tag{11}
$$
For the first alternative, until the last step the partial paths are parent paths. The remaining comparison is the single gauged link, with norm $O_k(\sqrt R/B)$ for its chord from one. For the second alternative move the $\mu$ leg through at most two spatial legs in each partial comparison, fixing the same endpoint. Use [the long strip estimate for rectangles](WILSON_LONG_STRIPS.md#7-higher-moments-of-a-rectangle-at-a-weak-boundary) with exponent $1/20$. Both side lengths are $O(R)$ and at most $B$ for sufficiently large $B$. A partial path ending at either endpoint of a negatively used link obeys the same estimate.

Write $D_e=B^{-1}\nabla_e$ in the original variables. For a root color $a$, $u_e^a$ is that unit transported by the parent into the left multiplication frame at $e$. Each derivative of $A_f$ has size $\le C/B$ on its path support, zero elsewhere. The support is contained in a fixed number of straight segments. Moreover for each output component $c$,
$$
      \left\|\sum_a (u_e^a\cdot D_e)(A_f)_{ca}\right\|_k
                                 \le C_k R^{\alpha_0}/B^2 .         \tag{12}
$$
In fact a path derivative inserts the signed infinitesimal color in the conjugation. For the alternative path the input color is carried to the root by a prefix ending at the tail of $e$, also for a negative traversal using the prefix including that traversal. It equals $a$ up to the error of (11). Differentiating the inverse parent gives a term with that color on the other side of $Q_f$. At all comparison matrices equal to identity the generator of conjugation in direction $a$ kills $a$. Multilinearity and (11) give (12), with boundedly many occurrences of each link. This cancellation is needed for the derivative of a matrix multiplying the face vector.

Apply [the earlier linear identity (9)–(10)](WILSON_LONG_WARD.md#3-re-rooting-and-three-substitutions) to $Z_f$ in the parent frame, at dyadic size $R_0$ comparable to $\min(R,B^{1/2})$. We recall the bounds needed here. With $\delta$ denoting the adjoint of $D$ for the **actual** law, they are
$$
 \begin{split}
 Z_f^a&=\sum_e \delta_e V_e^a(f)+r_f^a,\qquad
        \|V_e^a(f)\|_k\le C_k K_3(f,e),\\
 \|r_f\|_k&\le C_k(R_0^{-2}\log(2R_0)+R_0/B),\\
 \sum_{e\in\mathcal L}
       \|V_e^a(f)-\beta_e(f)u_e^a\|_k &\le C_k \sqrt R/B .           \tag{13}
 \end{split}
$$
Here $K_j(f,e)=(1+\operatorname{dist}(f,e))^{-j}$, $|\beta_e(f)|\le C K_3(f,e)$, $\mathcal L$ is any fixed number of straight segments. The differentiation indices have support within $O(R_0)$ of $f$.

To justify the ranges in (13), the earlier proof solves at $f$ in a fresh coordinate tree at size $R_0$. Its only use of the more distant parent is in returning to the parent frame. A link $e$ at distance $d$ from $f$ has a comparison cost $C_k(1+d)\sqrt R/B$ by summing the parent gauged links along a coordinate path. The individual parent link estimate still holds at distance $O(R)$ since it is just the one-step bent strip bound. Multiply this comparison by $K_3$, and sum $K_2$ along the segments, as in the earlier proof. The return derivative costs $O(1/B)$ there. This proves the estimates for the strong adjoint. For an actual weak endpoint the additional derivative of the weak log weight is uniformly $O(1/B)$ per link even without integrating the seam. Summing the vector norms costs $C R_0$. This gives (13). In an ordinary interior there is no weak derivative. This use of the earlier identity does not require (2).

Set $E=\sum_f a_f(A_f Z_f)^c$ for the weights of (2). From (13) and the product rule,
$$
             E=\sum_e\delta_e W_e+r,\qquad
                 \sup_e\|W_e\|_k\le C_k R^{\alpha_0-3}/B .           \tag{14}
$$
Indeed the sum of $K_3$ over the face ball at fixed $e$ is $O(R)$ in dimension four. The derivative on $A_f$ against the leading vector uses (12) and summability of $K_3$ on the paths. Against its error use (13). Consequently
$$
    \|r\|_k\le C_k\left[
     \frac{R^{\alpha_0}}B(R_0^{-2}\log(2R_0)+R_0/B)
                     +\frac{R^{\alpha_0}}{B^2}\right]\le C'_k R^{-2}.
                                                                    \tag{15}
$$
For the bound note $B\ge R^{25/13}$ and $R_0^{-2}\le C(R^{-2}+B^{-1})$. In particular $\alpha_0+3<50/13$. A direct differentiation in the original links gives
$$
              \sum_e\|D_e E\|_k\le C_k R/B .                       \tag{16}
$$
Indeed $D_e Z_f$ is bounded on the face links and costs $O_k(1/B)$ at each other path hit. There are $O(R)$ path links, and the terms with a derivative on $A_f$ cost $O_k(1/B)$ per path link. Use (11) on the undifferentiated $A_f$.

Take even $k\ge2$ and pair (14) with $E^{k-1}$. Hölder and (16) yield
$$
   \|E\|_k^k\le \|E\|_k^{k-1}\|r\|_k+
               C_k\|E\|_k^{k-2}R^{\alpha_0-2}/B^2 .
$$
The second coefficient is $O(R^{-4})$. Thus $\|E\|_k\le C_k R^{-2}$, also when the norm is zero.

## 6. Conclusion

In temporal gauge for the $\mu$ clock the symmetrized reading in (10) uses exactly the average of the parent path and the first alternative path **as rotations** on the face vector. This is the [quaternion identity used for the layer sum](WILSON_CURVATURE_AVERAGES.md#5-removing-the-symmetric-frame). Equation (14) with its moment bound therefore recovers the parent reading from (10). Apply the estimate once more with the second alternative. This proves (2) for the prescribed coordinate order. The proof gives no physical lower mass bound. Its purpose is to control the terminal averages in a further local replacement.


## 7. Checks

[The common verifier](scripts/wilson_swap_correction.py) checks conjugation, the powers and the order of the strip products used in [the sequel](WILSON_CENTERED_WARD.md). The [Lean deductions](UnifiedTheory/Audit/WilsonSwapCorrection.lean) include the differentiated tensor cost, moment absorption and exponent comparisons. [The third note](WILSON_SWAP_CORRECTION.md#7-finite-checks) gives the scope of these checks.

