# Rare rough strips in a selected Wilson field

28 December 2026 · Analytic proof for review · [Conditional midpoint estimate](WILSON_MIDPOINT_DOMINATION.md) · [Transport application](WILSON_MATCHED_TRANSPORT.md)

## 1. Estimate

Use four-dimensional Wilson tori with $c\beta\le\log R\le C\beta$, periods greater than $4R+8$. Set
$$
            s=\lfloor\beta^{3/10}\rfloor,\qquad b=\lceil\beta^4\rceil .
$$
Mark a site if some axis-aligned rectangle of width one and length at most $20s$ within maximum distance $100s$ of it has holonomy chord to one greater than $1/s$. Include all positions and orientations. In the ordinary law, for **any** prescribed cube of $b$ sites per side, except on probability at most $\exp(-c_1\beta^{11/10})$ for sufficiently large $\beta$,
$$
             \#\{\text{marked sites in the cube}\}
                                              \le b^4/\beta^2.      \tag{1}
$$
In particular one may impose this on every such cube in a radius-$2R$ neighborhood of the selected root. For the [weighting assumptions (2)](WILSON_LOCAL_FORCE_COMPATIBILITY.md#1-sampling-many-remote-sites), the union costs at most $C R^4(4n/F)=\exp(O(\beta))$. This is a statement about the actual interacting measure. It does not require independence between time steps.

## 2. Many well separated rectangles on a single crossing

If (1) fails, assign to each marked site a rectangle. Regard its short axis as time, the long one as direction $\nu$, and take the forward orientations without changing the chord. There are $O(b)$ choices of ordered directions and time layer together. On one crossing at least $c b^3/\beta^2$ sites therefore have witnesses. Greedily thinning the sites by distance $500s$ in maximum norm leaves at least $c' b^3/(\beta^2 s^4)$ sites, more than $m=\lceil\beta\rceil$ for large $\beta$. Choose $m$ corresponding strips. All their local neighborhoods used below are disjoint. The union over choices within one enlarged cube costs at most $\exp(C m\log\beta)$ because both $b$ and $s$ are polynomial.

For each fixed list use the temporal gauge on that one crossing, and denote the ordered lower and upper links on a strip by $X_j,Y_j$. Write $q_j=Y_j X_j^{-1}$ and $F_j=\operatorname{Im} q_j$. Test **only** the $\nu$ slots on the selected strips in [conditional Gaussian domination (2)](WILSON_MIDPOINT_DOMINATION.md#1-what-is-conditioned-on). Introduce the normalized auxiliary midpoint links of that proof on the other slots.

For each $j$ let $P_j=X_1\cdots X_{j-1}$, and construct $\widehat P_j$ using untested midpoint links as follows. Step onto a parallel row one spatial unit away in a direction distinct from $\nu$ and time. Follow that row and come back to the desired endpoint. Empty paths can stay empty. All used slots are untested, including those on the parallel row. Denote the sum for one strip by
$$
                      Y=\sum_j\operatorname{Ad}_{\widehat P_j}F_j.
$$
Conditionally on the auxiliary list the rotations are fixed. If $h$ specified strips satisfy $|Y|\ge1/(2s)$, choose one of the six signed coordinate directions on each giving projection at least $1/(2\sqrt3\,s)$. The conditional exponential moment bound for their sum has variance proxy at most $20hs/\beta$, since no tested slot is shared. Optimizing the scalar exponential bound and summing over directions gives probability at most
$$
                      6^h \exp(-c_2 h\beta/s^3).                   \tag{2}
$$
This argument uses conditional domination of the joint list, with no independence assumption on the strips.

## 3. Price of using the untested row

For one strip let $P$ be the sum of the following nonnegative quantities, with each slot or face used just once in its list.

* Include the Wilson prices of the strip and of all lower spatial plaquettes between the original and parallel rows.
* On every untested slot used by any detouring path include its crossing face price and $|\zeta|^2/\beta$ for its independent Gaussian auxiliary from [the midpoint construction](WILSON_MIDPOINT_DOMINATION.md#1-what-is-conditioned-on).

There are $O(s)$ entries. The path product triangle inequality, the unit-width fillings on the lower slice, the midpoint chord bound and Cauchy–Schwarz give
$$
     \max_j|P_j-\widehat P_j|\le C\sqrt{sP},\qquad
                         \sum_j|q_j-1|\le C\sqrt{sP}.
$$
Indeed comparing a prefix with its lower detour costs at most the sum of the lower spatial face chords, followed by the sum of individual differences from untested lower links to their noisy midpoints. This costs each needed entry at most a fixed number of times for any one prefix. By telescoping,
$$
        (Y_1\cdots Y_d)(X_1\cdots X_d)^{-1}
                             =\prod_{j=1}^d P_j q_j P_j^{-1}.
$$
For any product of unit quaternions, the difference between the product minus one and the sum of individual increments is bounded by the sum over ordered positions $j<k$ of the products of the two increment norms. This follows by telescoping the prefixes once more. The real parts of the increments cost the original strip prices. Replacing the conjugations by the auxiliary ones in the linear imaginary term costs at most $2\max_j|P_j-\widehat P_j|\sum_j |F_j|$. Hence the strip chord is at most $|Y|+C s P$.

If $h$ fixed strips have $C s P>1/(2s)$, their total price is at least $c h/s^2$. By [the simultaneous face moment bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) and the independent Gaussian integrals, at a sufficiently small constant times $\beta$ the log moment of this total price is at most $C' h s$. Here separation ensures bounded multiplicity and the midpoint auxiliaries are used in their original coupling. The corresponding probability is at most
$$
                   \exp(-c_3 h\beta/s^2+C' h s).                  \tag{3}
$$
If all $m$ chords are too large, at least half the strips satisfy the event in (2) or at least half the event in (3). Take the union over subsets and lists. Since $\beta/s^3\ge\beta^{1/10}$ and $\beta/s^2\gg s$, (2) and (3) prove (1). The argument treats even a large single plaquette on the original or detouring path through (3).

## 4. Two uses of the common event

Take all the cubes in §1. On the resulting good event any ball of radius $d\ge b$ inside the working region contains at most $C d^4/\beta^2$ marked sites by covering it by $b$-cubes. In particular any deterministic list of at least $c d^4$ distinct sample sites there sees a marked fraction $O(\beta^{-2})$. Also for any center $l$ in the working ball of radius $R/4$,
$$
       \sum_{k:\,|x_k|\le R/2}
          (1+|x_k-x_l|)^{-4}\mathbf1_{\{\mathrm{tail}(k)\ {\rm marked}\}}
                       \le C\log(2+b)+C\beta^{-2}\log(2+R).
$$
Use the trivial count inside $2b$ and the improved one on every larger dyadic shell. This estimate is simultaneous over centers, so a later choice of center does not incur a probability penalty.
