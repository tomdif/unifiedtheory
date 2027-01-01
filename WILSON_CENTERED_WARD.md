# Centered Ward replacements at a Wilson boundary

25 December 2026 AST · Proof for review · [Square-sum estimate](WILSON_FRAME_BOUNDS.md) · [Earlier replacement](WILSON_LONG_WARD.md) · [Half-space telescope](WILSON_BOUNDARY_WARD.md)

## 1. The reference integration by parts

Take the [two-step experiment](WILSON_WEAK_PURITY.md) at $0\le g\le0.7453$, $b\ge1$, $B=\sqrt b$, $R$ the largest dyadic at most $B^{13/25}$ and $L\ge C_0 R^3\log(2b)$, with a sufficiently large absolute constant. Integrate out the crossing spins at each weak step. On such a step split its log weight as
$$
 \begin{split}
    W_g(X,Y)&=W_g(X,I)+W_g(I,Y)-W_g(I,I)+w_g(X,Y),\\
    w_g(X,Y)&=W_g(X,Y)-W_g(X,I)-W_g(I,Y)+W_g(I,I).
 \end{split}                                                       \tag{1}
$$
Let $\mu$ be the actual marginal law. Define $\mu_0$ by keeping the entire strong action and dropping just the mixed $w_g$ on both seams. This is a product on the two arcs. Put $D_e=B^{-1}\nabla_e$ using left multiplication, $\delta_0$ its adjoint in $\mu_0$ summed over differentiation links, and $\delta_{\rm str}$ the analogous adjoint in the strong action alone. A subscript on an adjoint below may also specify a link. Write $w$ for the sum of the mixed terms and $U$ for the sum of the single-sheet log terms in (1). Thus
$$
          \delta_0 V=\delta_{\rm str} V-V\cdot D U
                     =\delta_\mu V+V\cdot D w .                     \tag{2}
$$
**All norm estimates are taken in $\mu$**, even on the right of identities using $\delta_0$. This avoids comparing the full densities on a large box.

Consider a monomial $M$ of degree $j$ in components of scaled local spatial curvature or scaled logarithms of local based loops on one sheet. Use a coordinate tree with time last, a common root and radius $h\ge1$ for its local definition. Paths, lengths and fillings can have fixed polynomial complexity in $1+h$. We use shortest logarithms, with the value at the cut chosen measurably. Write $\lesssim$ for constants allowed to depend on a fixed moment order $k$ and on the complexity bounds, times a fixed power of $1+h$. For $h\le R$ there exists an absolute $\sigma>0$ such that
$$
 \boxed{\begin{gathered}
       M=c_M+\delta_0 V_M+r_M,\qquad
       \|r_M\|_k\lesssim B^{j-4-\sigma},\\
       \sum_e\|(V_M)_e\|_k\lesssim
           \begin{cases}
             1 & j=2,\\
             R & j=3,4 .
           \end{cases}
       \qquad (j=2,3,4) .
 \end{gathered}}                                                     \tag{3}
$$
The constants $c_M$ are deterministic, may depend on the parameters, and are identical in independent copies with the same geometry. The vector uses only its own arc, with differentiation indices and dependence in the inward patch of radius $C R$. The residual may read the rest of that arc through $U$. Vectors in the proof are smooth. Logs do not have to be differentiated through their cut.

There is an additional approximation for $j=2$. Expand the two local variables to leading order in scaled faces, and on each resulting pair take just the direct vector of the [quadratic telescope](WILSON_BOUNDARY_WARD.md#4-telescope-the-quadratic-product) up to a dyadic radius $r\le R$. Explicitly for $Z_p^a Z_q^c$ put
$$
       (V^r)_e=\sum_{s<r}
           [v_{s,p}(e)u_e^a T_{s,q}^c+v_{s,q}(e)u_e^c T_{2s,p}^a],
                                                                    \tag{4}
$$
with dyadic $s$. The notation is recalled below. Then one can choose the vector in (3) so that
$$
                \sum_e\|(V_M-V^r)_e\|_k
                             \lesssim 1/r+B^{-\sigma}.              \tag{5}
$$
The estimate also holds for leading local polynomials obtained as sums of such monomials with polynomial cost in $1+h$.

## 2. Notation and uniform estimates

Write $Y_e=B\operatorname{Im}\widehat U_e$ and $Z_f=B\operatorname{Im}\widehat U_f$ for strong links and faces in a coordinate tree. A root color $a$ transported to the left frame of $e$ is $u_e^a$. We use $O_k$ for moment bounds, with the fixed moment order increased finitely often on products. At distance $O(t)$ from the root the chords of these links and faces from one have respective bounds $O_k(\sqrt t/B)$ and $O_k(1/B)$ by [the strip estimates](WILSON_SLICE_CURVATURE.md). Here $1\le t\le C R$. On single links the argument uses a strip with at most three legs of width one.

We record several useful consequences of [the local decomposition](WILSON_WEAK_PURITY.md#2-a-local-decomposition-including-derivatives). For the force of a single sheet,
$$
             \|D_e U\|_k\le C_k g^4 B^{-2}.
$$
Indeed the local cube log at the identity has zero first link derivatives by conjugation invariance, and in a local tree its links are within $O_k((1+h')^A/B)$ of one on a cube of radius $h'$. All fixed derivatives including the log term after constant subtraction have bound $C g^4 e^{-ch'}$. A polynomial number of cube centers occur at each radius. The winding term and any fixed power of $B$ times its derivatives are exponentially small under the size assumption. For the mixed force every differentiated term retains the gain from the other layer, giving
$$
 \begin{split}
     \|D_e w\|_k &\le C_k g^4 B^{-4},\\
     \|D_eD_j w\|_k &\le C_k g^4 B^{-4}e^{-c d(e,j)}
                    \quad\text{on opposite sheets of one seam}.    \tag{6}
 \end{split}
$$
Here $d$ denotes spatial distance. In fact the mixed log vanishes to second order in each layer separately, so a derivative in each layer leaves at least one small factor in each as well as the two explicit inverse $B$ factors. The same statement holds for terms of the local expansion on taking a fixed number of scaled derivatives, retaining $B^{-4}$ and decreasing the spatial exponent if necessary, by paying $1/B$ per differentiated slot. No term joins distinct seams. When differentiating in a given frame one may first gauge by a transformation held fixed at the configuration in question. Each derivative direction is then conjugated by the corresponding tail frame.

Use the reflected smoothing identity [constructed from the lattice Green function](WILSON_BOUNDARY_WARD.md#2-a-compactly-supported-smoothing-identity). Write $T_{s,p}=\langle a_{s,p}, Z\rangle$ with the reflected weights already folded. The strong equations tested against $v_{s,p}$ on links and the analogous test on cubes give $T_{s,p}-T_{2s,p}$. The tests have size $C s^{-3}$ on a ball of radius $C s$, and
$$
 |a_{s,p}|\le C s^{-4},\qquad
 \|T_{s,p}\|_k\lesssim s^{-2},\qquad
                  |d^* a_{s,p}|\le C s^{-5}\ \ (p\text{ spatial}). \tag{7}
$$
The middle bound follows from [the square-sum estimate](WILSON_FRAME_BOUNDS.md) in **any** such tree for $s\ge h$. For smaller $s$ absorb the single-face bound in the polynomial loss. For the last estimate only tangential differences occur. In the expression $\phi_s=\delta_0-\Delta(G\chi(\cdot/s))$ for the smoothing kernel the origin cancels. On the cutoff annulus one additional difference costs $1/s$, by applying the same dyadic Fourier estimate to differences through order three and the product rule to the cutoff. This also covers the exceptional bounded scales by increasing the constant. Folding preserves tangential differences. This extra inverse power will matter for one contraction.

For use below, polynomial losses in a local radius have the following convention. At every fixed Taylor degree or fixed number of substitutions, an expression in $O(m)$ patches of radius $O(m)$ with polynomially many slots, bounded coefficients, and bounded-degree products has a polynomial expense in $m$. All uses below have a fixed such power, independent of $B$. Sums with exponential cube bounds can absorb fixed powers by decreasing the exponent. If a local radius $h$ exceeds a chosen small positive power of $B$, estimates with a polynomial loss in $h$ follow instead by increasing that polynomial and using $V_M=0,c_M=0$ and the raw moment bound. For (5) the norm sum of (4) is $\lesssim1$ by (7). Thus local expansions can throughout assume $h$ smaller than the auxiliary power cutoffs, including for the choice of one set of constants at all moment orders. The powers from counting slots, differentiation and fixed-degree Taylor remainders do not depend on $k$.


## 3. A linear replacement with error $O(R^{-2})$

For any face $f$ at distance $O(t)$ from a parent root, $1\le t\le C R$, use
$$
 \begin{split}
      Z_f^a&=\delta_0 V^a(f)+\rho^a(f),\qquad
                         \|\rho(f)\|_k\le C_k R^{-2},\\
      \|V_e^a(f)\|_k&\le C_k K_3(f,e),\\
      \|V_e^a(f)-\beta_e(f)u_e^a\|_k
           &\le C_k B^{-1}\big(\sqrt t K_2(f,e)+K_{3/2}(f,e)\big).
                                                                    \tag{8}
 \end{split}
$$
Here $K_j=(1+\operatorname{dist})^{-j}$ in four dimensions, $\beta_e(f)=\sum_{s<R}v_{s,f}(e)$ and all vector indices lie within $C R$ of $f$. We prove the stronger error than in [the earlier linear argument](WILSON_LONG_WARD.md#3-re-rooting-and-three-substitutions). Two details are needed beyond changing the terminal estimate.

First, in the [strong link and cube identities](WILSON_SECOND_WARD.md#2-frames-and-their-first-errors), keep the second correction as well. With a bounded number of slots at bounded distance of each tested cell, the error in $dZ$ or in $d^* Z-\delta_{\rm str}u$ is a sum
$$
           B^{-1} A_i Z_i+O_k(t^{3/2}/B^3),\qquad
           A_i=A_i^{(1)}+B^{-1} A_i^{(2)}.                         \tag{9}
$$
The first matrix is a linear combination of cross product maps by $Y_j$ or $Z_j$, and the second a homogeneous quadratic matrix in those fields, all coefficients bounded and deterministic. To check this form, the divergence of the frame vector itself is zero, and a link derivative of the real trace takes the imaginary part of the face at a changed base. This is exactly a rotation of $Z_i$ by a bounded word of gauged links. The oriented six-face product in the cube identity uses those rotations as well. In the imaginary part every term of that product has at least one rotated face imaginary. Thus after extracting one scaled face the remaining factors can all be expanded through order two in the small chords. For the real part of a unit quaternion $q$, use the exact identity
$$
          \operatorname{Re}q=1-\tfrac12|\operatorname{Im}q|^2
                                      -\tfrac18|1-q|^4 .
$$
Two imaginary inputs in a product give their cross product, giving the stated first term. These operations prove (9) in moments with the indicated remainder. In particular it is sufficient to differentiate just the displayed polynomial coefficients. They satisfy
$$
 \begin{split}
       \|A_i\|_k&\le C_k\sqrt t,\\
       (u_e^a\cdot D_e)A_i
           &=\text{a sum of cross product maps by multiples of }a
                                      +O_k(\sqrt t/B).
 \end{split}                                                       \tag{10}
$$
The derivative is supported on a fixed number of straight segments. This uses the [incidence rule](WILSON_SECOND_WARD.md#2-frames-and-their-first-errors) for $Y,Z$.

In a fresh tree rooted at $f$ the initial telescope now has the form
$$
      Z_f=\delta_{\rm str} V_0^{\rm new}
         + B^{-1}\sum_i k_{fi} A_i Z_i+
                    O_k(R^{-2}+R^{5/2}/B^3),\quad |k_{fi}|\le C K_3(f,i).
                                                                    \tag{11}
$$
The terminal term uses (7), and the remainder of (9) on each scale costs $C_k s^{5/2}/B^3$ after testing. Use the rule of replacing the displayed $Z_i$ recursively, using the current tree as its parent. At depth zero keep just the leading divergence, with vector $(V_0^{\rm new})_e=\beta_e(f)u_e^{\rm new}$. At subsequent depths move $A_i$ and the rotation returning to the parent frame inside the adjoints by the product rule. Each new vector contribution before return is bounded by
$$
       C_k B^{-1}\sum_i K_{5/2}(f,i)K_3(i,e)
                        \le C'_k B^{-1}K_{3/2}(f,e)
$$
by [the four-dimensional convolution estimate](WILSON_LONG_WARD.md#2-the-two-kernel-bounds-that-will-be-used). This is bounded by $C_k K_3$ since $R^{3/2}\le B$. The parent path comparison at distance $d$ from $f$ costs $C_k(1+d)\sqrt{t+1+d}/B$, by moving the parent endpoint one link at a time. Multiplying by $|\beta_e(f)|$ gives the remaining part of (8). The error relative to $\beta u$ therefore sums to $O_k(\sqrt t/B)$ on any fixed number of straight segments.

Second, when returning to the parent, a derivative on the returning rotation in direction $u_e^a$ for a path link is the signed infinitesimal conjugation at the root by $a$, divided by $B$, **on the output** of that rotation. This follows since every parent path prefix is a tree path, including the prefix through a reversed link. Against the leading vector after return, the sum over colors vanishes, since the infinitesimal conjugation by $a$ kills $a$. More explicitly, with $O$ the returning rotation, the derivative matrix on a hit is $\pm \operatorname{ad}(a)O/B$ and one contracts against the vector with output color indices in $OV^{\rm new}$. Replacing that vector by $\beta u$ leaves only the line error from (8). The whole derivative thus costs $C_k\sqrt t/B^2$. This is the same trace cancellation as in [the change of frame](WILSON_FRAME_BOUNDS.md#5-a-small-change-of-frame-in-a-four-dimensional-sum).

The derivative on $A_i$ contracts its leading term in (10) to zero for the same reason. Against the line error or using the remainder in (10) the cost is $O_k(\sqrt{1+\operatorname{dist}(f,i)}/B)$ before the factor $k_{fi}/B$. If $r_j$ bounds the residual at depth $j$, uniformly for the stated range of parent distances, we obtain
$$
 \begin{split}
 r_0&\le C_k(R^{-2}+R^{3/2}/B),\\
 r_{j+1}&\le C_k(R^{-2}+R^{5/2}/B^3+R^{3/2}/B^2+
                                                 R^{3/2} r_j/B).
 \end{split}
$$
As usual the earlier depths use fixed higher moments. Here $(R^{3/2}/B)^5\le B^{-11/10}$, $R^{-2}\asymp B^{-26/25}$, so four substitutions suffice. The remaining powers are smaller than $R^{-2}$. The total vector norm sum is $O_k(R)$ by $K_3$. Changing to $\delta_0$ adds $O_k(R/B^2)$ by (2), absorbed in $R^{-2}$. This proves (8).

One consequence for any component $A$ of a link or face at root distance $O((1+h)s)$ within the patch is
$$
      A=\delta_0 M+M',\qquad
       \sum_e\|M_e\|_k\lesssim sR,\qquad
       \|M'\|_k\lesssim s R^{-2}+s\log(2s)/B .                       \tag{12}
$$
For a face use (8). A link in the ordered tree is an ordered product of signed gauged face holonomies over the bent strip on its later legs. Indeed on each such leg both parallel sides in that direction are tree links, so the based face is the product of one transverse link and the inverse of its neighbor, or the reverse ordering with inverse orientation. Starting with the tree link before these later legs gives the assertion by telescoping. Multiplication on the left or right and inversion of individual faces are taken in the order furnished by that telescope. On a single straight leg any contiguous subproduct has chord $O_k(\sqrt d/B)$ for length $d$, by the one-step strip estimate. Combine consecutive subproducts in balanced binary order. For two unit quaternions the difference between the imaginary part of their product and the sum of their imaginary parts has size at most the product of their chords from one. Thus at any one level the cost in the scaled imaginary part is $\lesssim s/B$. Combining the bounded number of legs has the same cost. Summing levels gives $\lesssim s\log(2s)/B$. Apply (8) on the resulting linear combination of faces to get (12). Keeping the binary ordering saves one power of $s$ compared with a direct absolute expansion of the strip.


## 4. Local polynomial replacements and the cubic improvement

For products of at most four face components on a fixed radius $h$ in one tree, (8) on one factor gives a first replacement with vector norm sum $\lesssim R$, constant and error $\lesssim 1/B$. Indeed move the other factors inside the adjoint. In a derivative of any partner against $\beta u$ the incidence is deterministic, and the product now has degree two less. Use induction on these products starting at degrees zero and one. Against $V-\beta u$ or with the incidence error use (8) and the bounded number of path segments, with polynomial loss in $h$. This already suffices for quartics. Odd products at this precision can be assigned zero constant.

For cubics we need a gain beyond $1/B$. We detail the local expansion of the vector used in (8). At a differentiation index $e$ within the local paths write it in the parent color basis. For $f,e$ and the parent root within radius $C h$, let $M$ be an auxiliary integer with $10(1+h)\le M\le R/C$. Then
$$
    V_e^a(f)\cdot u_e^c=\beta_e(f)\delta_{ac}
       + B^{-1} L_{eac} + O_k\big((1+h)^A B^{-1}M^{-3/2}
                                                        + M^A/B^2\big), \tag{13}
$$
where $L_{eac}$ is linear in face components in the parent tree within $C M$, with coefficient sum $\le C M^A$ for some fixed finite $A$.

Here is a verification. The leading vector before the return has the new tree frames. Writing these in the parent basis after return uses the product of gauged parent links along a path of length $O(h)$. Expand through first order and use the leading linear strip formula in (12) before applying the adjoints. More generally any word of polynomial length in the gauged links within $C M$ has a first-order expansion with remainder $O_k(M^A/B^2)$ on the unscaled group. This follows by telescoping the products once for the linear terms and once more for their errors, leaving all unused segments unitary. A quaternion conjugation has the same expansion. The linearly scaled first-order terms are combinations of face components, using the strip formula.

The correction vector at the outer substitution is the sum, up to rotations, of $k_{fi} A_i V_e(i)/B$. For $\operatorname{dist}(f,i)>C M$ use the bound
$$
       \sum_{\operatorname{dist}(f,i)>C M} K_{5/2}(f,i)K_3(i,e)
                                                       \le C M^{-3/2}.
$$
This is the convergent dyadic tail since $e$ is local. For the rest replace $V_e(i)$ by its leading vector in the **outer new tree**, using (8) for the error. In changing bases retain the identity matrix to zeroth order, and use only $A_i^{(1)}$ in the coefficient. New-frame faces can be replaced by their parent versions at cost $O_k(M^A/B)$ and new-frame links by their linear face sums at that cost. All changes in this finite part together cost $O_k(M^A/B^2)$ after including the prefactor. This proves (13). No derivative is taken on the discarded tail.

For a cubic, apply (8) as before and use (13) at each contact. Expand also the derivatives of partner faces through first order. Their leading terms are incidences, and by [the local derivative expansion](WILSON_SECOND_WARD.md#2-frames-and-their-first-errors) their first corrections are linear forms in $Y,Z$ divided by $B$. Replace $Y$ by its linear face sum as above. Leading incidences leave a single face to which (8) applies. The first-order terms leave local **quadratics** divided by $B$ within radius $C M$ and of cost $C M^A$. Apply the first replacement of this section to each quadratic, retaining its constant. This gives for the cubic an error bounded, up to the local polynomial cost, by
$$
                     R^{-2}+B^{-1} M^{-3/2}+ M^{A'}/B^2 .
$$
The norm sum of the added vectors is at most $C M^{A'}R/B$ for a fixed finite $A'$. Choose $M$ comparable to $B^\zeta$ for a sufficiently small fixed $\zeta>0$, so $M^{A'}\le C B^{1/2}$. This proves the cubic assertion with an exponent $\sigma_3>0$, for example any sufficiently small exponent below $\min(1/25,3\zeta/2)$. The costs for $h$ too large compared with $M$ are covered as explained in §2.

The same bounds hold for products on this radius involving local scaled $Y$, transported faces and scaled loop logarithms. For precision, a single such variable has the expansion
$$
             P_1(Z)+B^{-1}P_2(Z)+B^{-2}P_3(Z)+O_k((1+h)^A/B^3),    \tag{14}
$$
with homogeneous polynomials of the indicated degrees and polynomial coefficient sums. For gauged links expand the bent strip product to cubic order. For a loop use these link expansions in its word. In either expansion the real-part identity after (9) gives the scalar terms, and a fixed number of telescopings with unitary remainder gives a polynomial count. For a logarithm the expansion at one has the same homogeneous degrees with this scaling. Off a fixed neighborhood of one use boundedness of the shortest logarithm and the chord moment bounds at a sufficiently high fixed order to retain the remainder estimate. For quartics retain only the leading term. For cubics retain through the quartic correction, to which the quartic replacement applies. This proves (3) for $j=3,4$ before estimating the quadratic.


## 5. The quadratic and its leading vector

First take $Q=Z_p^a Z_q^c$ with both faces spatial. Use the telescoping product
$$
    T_{s,p}^a T_{s,q}^c-T_{2s,p}^a T_{2s,q}^c
    =(T_{s,p}^a-T_{2s,p}^a)T_{s,q}^c+
                         T_{2s,p}^a(T_{s,q}^c-T_{2s,q}^c)
$$
over dyadic $s<R$. In either term call the unchanged factor $T$. The terminal product costs $O_k(R^{-4})\lesssim B^{-52/25}$. The direct divergences give (4) up to $R$ with norm sum $\lesssim s^{-1}$ per scale. The deterministic incidence terms are retained in the constant. We need no infinite-volume interpretation of this constant.

Choose a cutoff $m$ comparable to $B^\delta$ with fixed $\delta>0$ small, to be fixed after the estimates. Use first the regime $h\ll m$. At $s\le m$ do **not** estimate the remaining contributions absolutely at second order. Expand them into local polynomials. The nonconstant contributions after retaining the direct $\delta_0$ vector have the form
$$
              B^{-1}(P_1+P_3)+B^{-2}(P_2+P_4)+O_k(m^A/B^3),              \tag{15}
$$
where $P_j$ are sums of degree $j$ within $C m$, with coefficients of total size $\le C m^A$ for a finite $A$ including the sum of the small scales. Indeed (9) against $T$ gives degrees three and four. A derivative of $T$ against the direct vector has incidence and then degrees one and two. The frame derivative is linear in the scaled face with a factor $B^{-1}$. Direct face derivatives use finite words in the gauged links. Apply (14) to the link terms to obtain the displayed orders. For the single-sheet correction from changing adjoints, $u_e^a\cdot D_e U$ has its first term at $B^{-2}$ linear in the fields, leaving a quadratic after multiplication by $T$. To see this, discard cubes of radius larger than $m$ with error $\lesssim e^{-cm}$, gauge to the common coordinate tree and expand the directional derivative at the identity, with the frame held fixed as in §2. The constant derivative is zero. The remaining Taylor error is $O_k(m^A/B^3)$. Use (8) on $P_1$, §4 on $P_3,P_4$, and the **first** crude replacement of §4 on $P_2$. Keep all deterministic constants. The total error is $\lesssim m^{A'}B^{-2-\sigma'}$ for some $\sigma'>0$, using $B^{-1} R^{-2}\le C B^{-2-1/25}$. The added vector norm sum is $\lesssim m^{A'}R/B$. Choose $\delta$ so small that these bounds gain a fixed positive power over $B^{-2}$ and one respectively. One can require also $m\ll B^\zeta$ of §4 by choosing the powers successively.

We give the full large-scale estimates for $m<s<R$. All constants may include polynomial loss in $1+h$. Put $l_s=\log(2s)$. First, the derivative of $T$ against the direct vector produces, beyond the deterministic incidence, linear terms in $Y,Z$ of coefficient sum $\lesssim 1/(Bs^2)$ and a remainder $\lesssim 1/(s B^2)$. This follows from the test bound $s^{-3}$, at most $C s$ hits per partner face and the derivative expansion through first order with remainder $O_k(s/B^2)$ per hit. Apply (12) to those linear terms. The added vector costs $\lesssim R/(Bs)$, and the error is
$$
                      \lesssim R^{-2}/(Bs)+ l_s/(s B^2).            \tag{16}
$$
The direct single-sheet force term costs $\lesssim 1/(s B^2)$ by §2 and (7). The remainder of (9) tested and multiplied by $T$ costs $\lesssim\sqrt s/B^3$.

The rest of (9) gives contributions
$$
            \frac{s}{B}\sum_f b_f (A_f Z_f)^a T,\qquad
                   |b_f|\lesssim s^{-4},\qquad
                T=\sum_i a_i Z_i^c,\quad |a_i|\lesssim s^{-4}.     \tag{17}
$$
Here the labels allow bounded multiplicities, the $a_i$ are the folded weights of the partner, and (10) applies. Insert (8) for $Z_f$. With the prefactor included, the divergence norm sum is $\lesssim R/(B\sqrt s)$ and the direct residual costs $\lesssim R^{-2}/(B\sqrt s)$. For the derivatives the following bounds already include the prefactor.

* On $A_f$, the leading derivative of (10) vanishes against $\beta u$. The line error in (8) and the other derivative terms in (10) give $\lesssim\sqrt s/B$ before the partner and prefactor. With both these factors this costs $\lesssim 1/(B^2\sqrt s)$.
* For the incidence of $T$ against the leading $\beta u$, sum the partner faces at each link **with signs**. By (7) this gives at most $C s^{-5}$ at each index in the partner box. Summing $K_3$ on the box gives $C s$, so the coefficient of $A_f$ before the prefactor is $\lesssim s^{-4}$. The quadratic part of $A_f$ costs $\lesssim s/B$ before that coefficient. Use (12) on the linear part. This gives added vector norm sum $\lesssim R/(Bs^2)$ and error $\lesssim R^{-2}/(Bs^2)+l_s/(B^2 s^2)$.
* The same signed incidence against $V-\beta u$ is bounded before the $A_f$ and prefactor by
$$
           C s^{-5} B^{-1}(\sqrt s\,s^2+s^{5/2})
                       \lesssim 1/(B s^{5/2})
$$
by (8) and four-dimensional summation of the two powers. Its cost is $\lesssim 1/(B^2 s)$.
* For direct face hits beyond incidence use the whole vector bounded by $C_k K_3$. The average of this kernel in the partner index is $O(s^{-3})$, with a derivative error $\lesssim\sqrt s/B$. This costs $\lesssim 1/(B^2 s)$.
* On the partner frame use the whole vector again and average **first in $f$** against $|b_f|$. This gives the $O(s^{-3})$ bound for every fixed path link. The derivative costs $O_k(1/B)$ there, with $\lesssim s$ hits. Thus the cost is $\lesssim 1/(B^2\sqrt s)$.

For the two incidence estimates, pull back the vector to the color basis $u_e$ at that link before taking the incidence. Its coefficients at fixed $e,f$ are identical for every partner face, so the signed sum is legitimate even for the error vector. No cancellation in $f$ was used.

Summing the large scales adds vector norm sum $\lesssim R/B$. Beyond the terminal product the total error of these scales is bounded by a constant times
$$
          \frac{R^{-2}}B+\frac{1}{B^2\sqrt m}
                                     +\frac{\sqrt R}{B^3}
                              \lesssim B^{-2-\sigma}
$$
for a sufficiently small $\sigma>0$. Here $l_s/s\le C/\sqrt s$. With the small-scale bounds this proves (3) for two faces. The tail of the direct vector after $r$ costs $\lesssim 1/r$, and the other vector contributions are bounded by a negative power of $B$, proving (5).

For general local spatial variables use (14) in their product. Keep the leading face quadratics. Use the improved cubic result for the $B^{-1}$ terms and the quartic result for the $B^{-2}$ terms. Their added vector norm sum is $\lesssim R/B$, and all remainders have the required powers. This proves (3)–(5). The deterministic terms of order $B^{-2}$ need not be calculated, since they cancel in a difference between two copies. The exponent asserted here is positive but no useful numerical value is claimed.


## 6. Checks and application

[The exact checks](scripts/wilson_swap_correction.py) include 24,696 steps on signed coordinate strips in a four-dimensional grid with noncommuting quaternion labels. [The Lean deductions](UnifiedTheory/Audit/WilsonSwapCorrection.lean) include the unit quaternion expansion and the cost of the four extra substitutions. The [swap application](WILSON_SWAP_CORRECTION.md) uses the derivative of the mixed action in (6) and the leading-vector comparison (5) to estimate a likelihood after a change of variables.

