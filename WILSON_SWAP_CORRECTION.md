# Canceling the local cost of a Wilson seam swap

25 December 2026 AST · Proof for review · [Centered Ward identities](WILSON_CENTERED_WARD.md) · [Original swap and purity](WILSON_WEAK_PURITY.md) · [Repeated steps](WILSON_REPEATED_STEPS.md#3-estimates-independent-of-the-number-of-repeats) · [Twist projections](WILSON_MATCHING_TWISTS.md)

## 1. A gain beyond the uncorrected comparison

In four-dimensional $SU(2)$ Wilson theory take the periods $(2L,4L,4L,4L)$, $V=(4L)^3$, $B=\sqrt b$, $b\ge1$, weakening just the two temporal steps into $0$ and $L$ from $b$ to $0\le g\le g_*=0.7453$. For the ratio
$$
       P_g=\frac{\operatorname{Tr} A_g^4}{(\operatorname{Tr} A_g^2)^2},
              \qquad A_g=T^{(L-1)/2}T_g T^{(L-1)/2},
$$
let $R$ be the largest dyadic integer $\le B^{13/25}$. There are absolute constants $C_0,C$ and $\epsilon>0$ such that
$$
 \boxed{\displaystyle
       0\le-\log P_g\le C g^4 V B^{-8-\epsilon},
              \qquad L\ge C_0 R^3\log(2b).}                         \tag{1}
$$
In particular, for some $\epsilon'>0$,
$$
        \inf_{0\le g\le g_*} P_g\longrightarrow1
              \quad (b,L\to\infty,\quad L=o(b^{4/3+\epsilon'})).     \tag{2}
$$
This includes the smaller boxes by [the earlier bound](WILSON_LONG_WARD.md#1-boundary-replacement-and-purity). It applies also to the neutral and matching traces by the [weak-step twist comparison](WILSON_MATCHING_TWISTS.md#4-the-weak-seam-start-for-the-matching-trace). One can take $\epsilon'=\epsilon/6$. The argument is qualitative about the small positive gain. It gives no bound for the remaining interval $g_*<g\le b$ in the refining limit.

The purpose of the change of variables below is to cancel a local term of order $V B^{-8}$ in the **mean log likelihood** of a swap. There is no smallness assumption on that extensive quantity. Every change of variables, differentiation and integration is on a finite box.

## 2. The two laws and the leading local functions

Use the notation of [the centered identities](WILSON_CENTERED_WARD.md#1-the-reference-integration-by-parts), now on two independent copies of the actual law with the temporal seam links integrated out. Denote this product by $\mu$ too. Keep all links in the ordinary arcs, before any temporal gauge fixing. Write $X_a,Y_a$ for the two sheets incident on the first weak step in copy $a=1,2$, $s_1=1,s_2=-1$ and $\Delta f_X=\sum_a s_a f(X_a)$, similarly for $Y$. Define
$$
  d=W_g(X_1,Y_1)+W_g(X_2,Y_2)-W_g(X_1,Y_2)-W_g(X_2,Y_1).
$$
The [exact swap formula](WILSON_WEAK_PURITY.md#3-the-mixed-term-in-two-independent-copies) gives $P_g=\mathbb E_\mu e^{-d}$. Each single-sheet log contribution cancels in $d$. The adjoint in $\mu$ of the scaled derivative $D_e=B^{-1}\nabla_e$ is denoted by $\delta$ after summation over links and components. With $w$ the sum of the mixed log weights of **both** weak steps in both original copies, $\delta_0 F=\delta F+F\cdot D w$. We will use two benefits of this choice. The separate $\delta_0$ updates keep the arcs disjoint. Their discrepancy from the actual adjoint is a mixed force of order $g^4 B^{-4}$.

Here are precise conventions for the local expansions. Use the [cube decomposition](WILSON_WEAK_PURITY.md#2-a-local-decomposition-including-derivatives) on the seam, gauge each layer on its own coordinate tree, and Taylor expand the mixed terms through total degree eight in the two shortest log arrays. Every participating degree in a given array is at least two by separate color conjugation and subtraction. In $d$ this gives terms
$$
             B^{-j-l} c_i\,\Delta M_{i,X}\Delta N_{i,Y},
                   \qquad j,l\ge2,\qquad j+l\le8,                   \tag{3}
$$
where the monomials are in **scaled** logs of degrees $j,l$, respectively. The coefficients obey $|c_i|\le C g^4 e^{-c h_i}$, where $h_i\ge1$ is the cube radius. At each center there are at most polynomially many labels of any one radius. The remainder in every fixed $L^k$ norm is at most $C_k g^4 V B^{-9}$, absorbing the final winding term. In fact on each cube the scaled log has moments of all fixed orders at polynomial cost by the single-face estimate and a filling. This gives the Taylor bound on taking the radial segment in the charts. We may retain just $h_i\le r$ where $r$ will be a dyadic integer comparable to $B^\theta$ for an arbitrarily small **fixed** $\theta>0$. Any fixed power of $B$ times the discarded tails is negligible. We use the same cutoff for all subsequent leading sums.

Let $i$ henceforth index the bidegree $(2,2)$ terms except where specified. Group the $(2,2)$ monomials into products of two color dot products, one in each layer. This is possible since each local log contribution is invariant under independent root conjugations. A bilinear form on the real three-dimensional color space invariant under every rotation is a scalar multiple of the dot product, as seen by half turns and coordinate interchanges. Apply this first at fixed indices on the other layer and then on that layer. The grouping has only a fixed multiplicity. Let $q_i$ and $p_i$ be the two *leading* face quadratics for $M_i$ and $N_i$ respectively. Define
$$
      d_4=B^{-4}\sum_i c_i\Delta q_{i,X}\Delta p_{i,Y},\qquad
      w_4=B^{-4}\sum_{i,a}c_i q_i(X_a)p_i(Y_a).                     \tag{4}
$$
Each leading variable in a quadratic comes from the signed linear sum of gauged face components in the local tree expansion (14) of the centered proof. In particular the functions in (4) are smooth on the entire group product.

The following derivative estimates use only local Taylor estimates. For $k$ fixed and $e$ on either sheet,
$$
    \|D_e(d-d_4)\|_k\le C_k g^4 B^{-5},\qquad
    \|D_eD_f(w-w_4)\|_k\le C_k g^4 B^{-5}                         \tag{5}
$$
when $e,f$ belong to opposite sheets of the first seam. The first estimate extends to interior links by zero, as does the second on the two disjoint inward patches when an index is interior. For the second, derivatives of the other weak step are absent there. To see (5), on a cube with all its gauged links in a fixed chart around one, differentiate the Taylor formula with the orders reduced by the number of derivatives. A scaled derivative contributes $1/B$. The map from the original links to a tree word has derivatives of fixed order bounded by a polynomial in the radius. Replacing a scaled logarithm by its linear face sum has error $O_k((1+h_i)^A/B)$ also after up to two scaled derivatives on this chart. Indeed its first-order expansion agrees by telescoping the tree words, its next terms have at least two small factors before scaling, and differentiation can replace any small factor by $O(1/B)$ at polynomial cost. Outside this chart use the raw derivative bound for the smooth functions in (5) and the chart failure probability bounded by $C_n (1+h_i)^{A_n} B^{-n}$ for every fixed $n$. This differentiates no chosen log across a cut. After summing the exponential bounds only polynomially many centers of each radius touch a fixed index, giving (5). The same argument gives $O_k(g^4 B^{-4})$ per link for $D d$. This counting also applies to any fixed finite derivatives. We will use deterministic sup bounds on derivatives of the full smooth log separately.

Throughout the proof $C r^A$ can change from line to line and denotes a fixed polynomial expense in the auxiliary radius. Bounds on the norms of fixed orders at each label can absorb fixed powers of $1+h_i$ against the exponential. All sums over the centers themselves are retained.


## 3. The mean of the uncorrected log swap

For a local monomial $M$ of degree $j=2,3,4$ let $V_M,r_M$ be as in [the centered replacement (3)](WILSON_CENTERED_WARD.md#1-the-reference-integration-by-parts). Denote by $\Delta V_{M,X}$ the field with entries $s_a V_M$ in copy $a$ on the $X$ side. In particular $\delta_0\Delta V$ is the difference of the two adjoints. For $M,N$ on opposite sides write $F=\Delta V_{M,X},G=\Delta V_{N,Y}$ and $\rho=\Delta r_{M,X},\tau=\Delta r_{N,Y}$. Then
$$
 \begin{split}
      \mathbb E \Delta M_X\Delta N_Y
        &=\mathbb E [(\rho+F\cdot D w)(\tau+G\cdot D w)]\\
        &\quad+\mathbb E \sum_{e,f} F_e(D_eD_f w)G_f .              \tag{6}
 \end{split}
$$
Vector and covector indices in pairings are contracted. Indeed $\Delta M_X=\delta F+\rho+F\cdot D w$. Pair $\delta F$ first against $\Delta N_Y$ to get zero, since the two arcs are disjoint. Move the other adjoint onto $\rho+F\cdot D w$. Only $w$ can read the opposite arc. This proves (6), including the **positive sign** of the mixed Hessian. For possibly nonsmooth residuals the integrations are along variables on which the residual is constant. The constants in the replacements cancel identically.

Write $n_2=1,n_3=n_4=R$. After multiplying by $B^{-j-l}$ the first term costs at most
$$
    C B^{-j-l}(B^{j-4-\sigma}+n_j B^{-4})
                     (B^{l-4-\sigma}+n_l B^{-4})
$$
up to the polynomial radius allowance. This is $O(B^{-8-2\sigma})$ on decreasing $\sigma>0$. The second term costs $C g^4 B^{-j-l-4} n_j n_l$, negligible compared with $B^{-8}$ by a power except at $(2,2)$. In particular $(2,3)$ costs $O(B^{-9}R)$ and $(3,3)$ costs $O(B^{-10}R^2)$. If one degree is at least five, the other is two or three. Use only the first adjoint on the lower degree and the moment bound for the other factor. The cost is at most $C B^{-9}$ up to polynomial losses. All of these bounds retain the extra factor $g^4$ of the coefficients in (3).

For the remaining Hessian use (5) and then replace both vectors by their direct approximations (4) in the centered proof, denoted here by $V_i^r$ on $X$ and $U_i^r$ on $Y$. These are defined from $q_i,p_i$. At a given $i$ the two vector norm sums are bounded by $C_k(1+h_i)^A$. The substitution costs $C g^4 (1+h_i)^A B^{-4}(1/r+B^{-\sigma})$ **before** the factor $c_i B^{-4}$ by the uniform mixed derivative estimate and (5) of the centered proof. Define
$$
      K_{ij}^a= V_i^r(X_a)\cdot D q_j(X_a),\qquad
      H_{ij}^a= U_i^r(Y_a)\cdot D p_j(Y_a).
$$
Functions of $X_a$ or $Y_a$ here include the indicated inward patch if the definition uses it. Since $w_4$ has matching copies only, the signs in the Hessian multiply to $s_a^2=1$. Thus
$$
 \boxed{\displaystyle
        \mathbb E d=S+O\big(g^4 V B^{-8}(r^{-1}+B^{-\sigma})\big),\qquad
        S=B^{-8}\sum_{i,j,a} c_i c_j\,\mathbb E K_{ij}^a H_{ij}^a .} \tag{7}
$$

It is useful that $|S|\le C g^8 V B^{-8}$ independently of $r$. At fixed $i$ the sum over $j$ of $|c_j|\|K_{ij}^a\|_k$ is at most $C_k g^4(1+h_i)^A$. Indeed interchange the link and label sums. The derivatives $D_e q_j$ at a fixed link require that link in the local paths, so the summed costs in $j$ are bounded. One can include an extra fixed polynomial in $1+h_j$ by decreasing the exponential. Use the individual two-vector bound for $H_{ij}^a$. These arguments also show that a sum of the translated vector norms at a fixed link,
$$
               \sum_i |c_i|(1+h_i)^A\|(V_i^r)_e\|_k\le C_k g^4,      \tag{8}
$$
is bounded uniformly in $r$. For this assertion sum over the spatial translations of each shape in the translation-invariant single-copy law. This sum at a fixed time is at most the full vector norm sum for that shape, and the remaining radii have exponential cost. We choose coordinate orders and all cutoffs by translation throughout.

## 4. A vector on just one side

Define the trial field
$$
           A_0=B^{-4}\sum_i c_i\,\Delta V_{i,X}^r\,\Delta p_{i,Y}.
                                                                    \tag{9}
$$
Only $X$-side variables are updated, though the coefficients can read both sides. We will use a smoothly truncated field $A$ in the actual change of variables. In $V_i^r$ and $p_i$ multiply each occurrence of a scaled face by a smooth cutoff in its squared length divided by $r^2$, equal to one below one and zero above four. Keep frames uncut. This gives deterministic bounds $C g^4 B^{-4} r^A$ per vector entry and for any fixed number of its scaled derivatives, writing $r^A$ generically for a polynomial as before. In fact scaled face derivatives of every fixed positive order are bounded by polynomial path counts, and undifferentiated truncated faces are bounded by $2r$. Each summand has support of radius $C r$ about its center on the two sides. At any fixed link the difference from (9), also in fixed scaled derivatives, has norm
$$
                 O_{k,N}(g^4 B^{-4} r^{-N})                         \tag{10}
$$
for every fixed $N$. This follows by the single-face moment bounds and the polynomial number of terms and paths near a link. Directions in which a field is nonzero are contained in a collar of thickness $C r$ on the $X$ side. Both fields satisfy (8) with the added partner and overall power $B^{-4}$, using (10) or the same moment estimates.

We prove
$$
       \mathbb E A\cdot D d
          =2 S+O\big(g^4 V B^{-8}(r^{-1}+B^{-\sigma_1}r^C)\big)
                                                                    \tag{11}
$$
with some $\sigma_1>0$ and finite $C$. Replacing $A$ by $A_0$ and $d$ by $d_4$ costs at most $C g^4 V B^{-8}(1/r+B^{-1}r^C)$ by (5), (8)–(10). The leading term is exactly
$$
       B^{-8}\sum_{i,j,a} c_i c_j\,
                      \mathbb E K_{ij}^a\Delta p_{i,Y}\Delta p_{j,Y}.
                                                                    \tag{12}
$$
In this sum only pairs of centers at distance $\le C r$ occur, so there are at most $V r^C$ terms up to fixed constants.

Replace $\Delta p_{i,Y}$ by $\delta\Delta U^r_{i,Y}$ in (12). We spell out the error in this replacement because a polynomial factor in $r$ on the terminal product may be too expensive. The exact direct telescope through $r$ gives
$$
    \Delta p_{i,Y}=\delta\Delta U^r_{i,Y}
               +\Delta t_{i,Y}+E_{i,Y},\qquad
    \|t_{i,Y}\|_k\le C_k(1+h_i)^A r^{-4},\qquad
    \|E_{i,Y}\|_k\le C_k B^{-1}r^C.                                  \tag{13}
$$
Here $t_i$ is the corresponding sum of terminal products $T_{r,p}T_{r,q}$, estimated by (7) of the centered proof. In the raw direct telescope the remaining terms beyond incidence are $O_k(B^{-1}r^C)$ by the link and cube identities and the direct derivative estimates. Changing to the actual adjoint costs at most that much too. The deterministic incidences cancel. The sum of the terminal error in (12) costs $C g^8 V B^{-8} r^{-4}$ by the row estimate after (7), using the extra allowed polynomial in $1+h_j$. The remaining error costs $C g^8 V B^{-9} r^C$. The adjoint in (13) hits just $\Delta p_{j,Y}$, because $K_{ij}^a$ uses only the other arc. Thus (12) reduces to
$$
                    B^{-8}\sum_{i,j,a,b'} c_i c_j\,
                                   \mathbb E K_{ij}^a H_{ij}^{b'} .\tag{14}
$$

For a fixed pair of labels the error in replacing the expectation at $a=b'$ by the product of expectations is $\le C B^{-1} r^C$. Indeed (4) of the centered proof is linear in faces times the transported color. In its contraction with the derivative of a quadratic, use the face incidence in that color basis. If the two local trees differ, their rotations at the contact differ by $O_k(r^C/B)$ after transporting to a common root within the patch, for gauge-invariant quadratic contractions as specified below. The resulting readings are local quadratics to this precision. Apply the first crude replacement of [§4 there](WILSON_CENTERED_WARD.md#4-local-polynomial-replacements-and-the-cubic-improvement) on one side, and use (6) there for the change of adjoint. This costs $O_k(r^C(B^{-1}+R/B^4))$. The vector differentiation indices miss the other arc. This proves the asserted covariance bound for the contracted terms.


For detail on that frame issue, in each dot product all three color entries are summed and the same tree is used in (4) of the centered proof. Thus its direct vector is a linear combination of transported face **vectors** in the left frame of the differentiation link. At a contact, both paths to a given root are open paths. Comparing their raw values for two different roots would be invalid. Instead gauge the entire union of the two local patches by one tree. Every link in this gauge is within $O_k(\sqrt r/B)$ of one. A rotated face in either closed contraction can now be replaced by the face in the common frame at cost $O_k(r^C/B)$ by telescoping the gauged paths. The direct derivative of the second dot product has the same expansion, using incidence and bounding any frame derivative by $O_k(r^C/B)$. This gives the quadratic claimed above with no remaining free color at either root.

For $a\ne b'$ the expectation in (14) already factors by copy independence, with the same two marginal expectations. Since there are two equal-copy and two unequal-copy terms and only $V r^C$ contributing label pairs, (14) equals $2S$ up to $C g^8 V B^{-9}r^C$. This proves (11). The factor two comes from allowing both copy indices in (14) while the Hessian in (7) allows only coincident copies.


## 5. Quadratic cost of the change of variables

We will use
$$
      \mathbb E(\delta A)^2
                =\mathbb E A\cdot D d
                     +O\big(g^4 V B^{-8}(r^{-1}+B^{-1}r^C)\big).    \tag{15}
$$
It is sufficient to bound $\mathbb E A\cdot D(\delta A-d)$. In that expression one can first replace $\delta A$ by $\delta A_0$ and $d$ by $d_4$. For $d$ this follows as in (11). For the divergence use (10) through two scaled derivatives. The scaled first derivative of the strong log density at a link is $O_k(1)$ in moments by the single-face estimate, and its second scaled derivatives are uniformly bounded with only boundedly many neighboring indices. The weak log has summable mixed derivatives at each index by the cube decomposition. Thus the error from differentiating the divergence of the cutoff difference at a fixed link has norm at most $C_{k,N}g^4 B^{-4} r^{-N}$ for every fixed $N$. This uses only polynomially many terms for derivatives on the field itself and an absolutely summable row for derivatives on the log force. Sum against the moments of $A$, using (8)–(10).

Next, the $X$ analogue of (13) gives
$$
          \delta A_0-d_4=-B^{-4}\sum_i c_i
                         (\Delta t_{i,X}+E_{i,X})\,\Delta p_{i,Y}.   \tag{16}
$$
There is no derivative of the $Y$ reading, since the vector updates only $X$. We claim
$$
 \begin{split}
    \sum_{e\text{ on }X}\|D_e E_{i,X}\|_k&\le C_k B^{-1} r^C,\\
    \sum_{e\text{ on }X}\|D_e t_{i,X}\|_k&\le
                                      C_k(1+h_i)^A r^{-2}.         \tag{17}
 \end{split}
$$
Here $X$ includes each inward arc. For the first, the errors in the raw direct telescope beyond the incidence are smooth expressions obtained from (9) of the centered proof and from a face derivative with incidence subtracted. For the strong terms, before scaling, every small chord in an expanded word can be differentiated at cost $O(1/B)$ in the scaled derivative, with a polynomial number of hits. More explicitly, the link divergence error is a change of rotation on a scaled face. The cube error consists of such changes and terms with at least two unscaled face chords times $B$. In the direct derivative of a partner, subtraction of incidence leaves a word difference vanishing at identity in the tree, or a frame hit with an explicit $B^{-1}$. The gauged word derivatives are at most polynomial in $r$ times $1/B$, and scaled face derivatives at most polynomial in $r$. These rules give $O_k(B^{-1}r^C)$ also after one derivative. Summing their local indices costs another polynomial. For the weak derivative the first scaled force costs $C g^4/B$ even by a sup bound, and the sum of absolute second scaled derivatives at one slot costs $C g^4/B^2$ by exponential locality. This proves the first line. For the second, $\|T_{r,p}\|_k\lesssim r^{-2}$ and
$$
            \sum_e\|D_e T_{r,p}\|_k\lesssim 1+r/B
$$
by direct incidence and path derivative counting against weights of bounded absolute sum. Differentiate one partner in each terminal product. This proves (17).

In multiplying (17) by the components of $A$, use their uniform per-link moment bound $C_k g^4 B^{-4}$ from (8)–(10). There is no volume loss from pairs of centers here. The sum over $i$ in (16) of the remaining polynomial costs in $h_i$ is bounded by $C g^4 V$. This proves (15). The argument estimates the **pairing** with the divergence error. It does not use a small variance for the sum of all the discarded terminal products.

## 6. The change of variables and its sign

Let $\mathcal A=A\cdot D$ be the first-order differential operator on the two copies and $\Phi_t$ the flow with velocity $-\mathcal A$. Smoothness and compactness give a diffeomorphism for all finite $t$. With density $p$ of $\mu$ against product Haar and Haar Jacobian $J_t$ define
$$
          l_t=\log(p(\Phi_t)J_t/p)-d(\Phi_t).
$$
Then $\mathbb E e^{l_t}=P_g$ exactly, and $\partial_t\log(p(\Phi_t)J_t/p)=(\delta A)(\Phi_t)$. This sign follows since $\delta A$ is minus the divergence of $A\cdot D$ with respect to $\mu$. At $t=0$ the values of $l_t,l_t',l_t''$ are
$$
              -d,\qquad \delta A+\mathcal A d,\qquad
                          -\mathcal A\delta A-\mathcal A^2 d .
$$
The following uniform bounds suffice,
$$
     \|\mathcal A^2 d\|_\infty+
     \sup_{0\le t\le1}\|l_t'''\|_\infty
                                      \le C g^4 V B^{-9} r^C.        \tag{18}
$$
Here is a verification. For a single component of $A$ the sup norms of the component and any fixed scaled derivatives up to order three cost $C g^4 B^{-4}r^C$. At any given component there are polynomially many derivative indices because of the cutoff on the spatial radius of the construction. Each application of $\mathcal A$ therefore costs an extra $C g^4 B^{-4} r^C$ on such local terms, without an additional power of $V$. For the weak logs in $d$ the sum of absolute sup bounds for scaled derivatives of order $j=1,2,3$ is $\le C g^4 V B^{-j}$ by the exponential expansion with derivatives. Thus $\mathcal A^2 d$ has terms with two scaled derivatives of the log costing $O(g^4 V B^{-10}r^C)$. When a derivative hits the field instead there is only one scaled log derivative, giving $O(g^4 V B^{-9} r^C)$. The third derivative involves $\mathcal A^3 d$ and $\mathcal A^2\delta A$ composed with the flow. The first costs at most $C g^4 V B^{-12}r^C$ even dropping the smallness of the differentiated log. The divergence part of $\delta A$ uses only $V r^C$ components. The strong-action part contains a scaled log derivative bounded by $C B$, with boundedly many local neighbors and higher scaled derivatives of size at most $C B$. Its contribution to $\mathcal A^2\delta A$ is at most $C g^4 V B^{-11}r^C$. For the weak part use the summable rows of weak derivatives as above.


Taylor's formula at $t=1$, $\mathbb E\delta A=0$ and integration by parts now give
$$
 \begin{split}
     -\log P_g&\le-\mathbb E l_1\\
       &\le \mathbb E d-\mathbb E\mathcal A d+
                      \tfrac12\mathbb E(\delta A)^2+
                              C g^4 V B^{-9}r^C\\
       &\le S-2S+\tfrac12(2S)
                  +C g^4 V B^{-8}\left(r^{-1}+B^{-\sigma_2}r^C\right)
 \end{split}
$$
by (7), (11) and (15), for a fixed $\sigma_2>0$. This is the promised cancellation. Choose $\theta>0$ small enough for $r^C\le C' B^{\sigma_2/2}$ and $r\le R$, with $r$ dyadic comparable to $B^\theta$. This proves (1), decreasing $\epsilon$ if necessary. The spectral inequality $P_g\le1$ supplies the other direction. Bounded $B$ can be covered by the direct inequality $\mathbb E d\le C g^4 V$ from the local decomposition.

In this proof the use of a flow serves only to change variables in one positive integral. No control of a chain of altered ensembles is assumed. The local estimates were taken in the original law. In particular the argument applies also when the two unmodified replica densities have small overlap.


## 7. Finite checks

The [common verifier](scripts/wilson_swap_correction.py) replays the [recorded checks](data/wilson_swap_correction.json) with

    python3 -B scripts/wilson_swap_correction.py --check

It includes rational tests of signs and powers. In a separate Fourier control on four circles, with density proportional to $e^{t w}$, exchanging two variables preserves the partition function exactly. The verifier computes a direct field with divergence equal to the first-order swap log, using Laurent coefficients. In all four examples the coefficient at order two in the corrected mean cost is zero and the order-four coefficient equals half the variance of the second-order corrected log. In the single-mode example the direct cost starts at $t^2/2$, the corrected cost at $t^4/128$. These checks use no Monte Carlo sampling.

The [Lean module](UnifiedTheory/Audit/WilsonSwapCorrection.lean) and its [axiom checker](scripts/CheckWilsonSwapCorrection.lean) compiled with 22 statements for the three notes and only the standard axioms. They check finite deductions including the remaining exponents, copy signs and the final cancellation. They do not formalize the analytic proof. [A separate comparison](WILSON_WEAK_AFFINITY.md) gives a lower bound on the cost before changing variables.

