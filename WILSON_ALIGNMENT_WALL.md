# Removing shared information before testing the wall records

31 December 2026 · Proof for review · [Wall test](WILSON_WINDOW_WALL.md) · [Detector and transfer audit](WILSON_WINDOW_SECTOR.md#2-construction-input-and-checks) · [Sparse walls](wilson_swarm/results/continuum-20261231T204955432517Z.md)

## 1. Two upper bounds and a remaining binary event

Use the ordinary isotropic Wilson cube, all sectors, the two reflected windows of width one, and the two sparse wall strips of [the wall test](WILSON_WINDOW_WALL.md). Keep the coefficient fixed at the given $P,D$, where $P$ is the physical period, $D$ ticks per unit, $L=PD$. Take one exact fine momentum $v$ with $|v|_\infty=o(P)$ in principal representatives. The second window and its grid are translated through all $L^3$ offsets. Write $\eta$ for the single wall record law, $y,y'$ for the records in aligned coordinates, and $t$ for the gap between the **windows**. For a record function $u$ define
$$
 \begin{split}
  \langle u,K_v(t)u\rangle
    &=L^{-3}\sum_{a\in(\mathbb Z/L)^3} e^{-2\pi i v\cdot a/L}
                  \mathbb E_{a,t}\big[\overline{u(y)}u(y')\big].
 \end{split}                                                       \tag{1}
$$
The operator uses the density $f_v$ of the wall test. This is a **relative** character. Neither an earlier heat trace nor a thermal rank bound is assumed. Use the bounded local detector input of [§2 there](WILSON_WINDOW_WALL.md#2-the-input-from-the-records-and-the-bounded-detector) for conclusions about the selected mass $m$. The finite upper bounds below for ordinary Wilson readings use only their boundedness, differences, supports and geometry.

Fix an even $k\ge2$. Put $n=P^{3(k-1)}$ and $\zeta=(k-1)/(k+1)$. Section 2 defines a family of functions $b_{\mathbf x}$ on the **actual records**, by conditional prediction of bounded local products and spatial phase summation. Write $\operatorname{Av}$ for the average over the full tuple grid with zero for discarded tuples. The following are unconditional bounds for this family on the finite Wilson law, with constants independent of $P,D$.

* For any orthogonal projection $J$ of rank $r$ in $L^2(\eta)$,
$$
             \operatorname{Av}_{\mathbf x}\|J b_{\mathbf x}\|_2^2
                            \le C_k r/n .                          \tag{2}
$$
* If $C=C(y)$ is any finite or countable label and $I_C=-\log\Pr(C)$ is the information content of its observed value, then for $1\le u\le c_k P$,
$$
 \operatorname{Av}_{\mathbf x}
    \|\mathbb E(b_{\mathbf x}\mid C)\|_2^2
 \ \le\ C_k\left[
      P^3\left(\frac{1+u}{P}\right)^{3(k+1)/2}
             +\sqrt{\Pr(I_C>u)}\right].                            \tag{3}
$$
Hence the average squared prediction from the label alone tends to zero whenever $I_C=o(P^\zeta)$ in probability. In particular it suffices that the Shannon entropy is $o(P^\zeta)$. These are upper estimates on the part of the signal explainable by any chosen labels. They place no restriction on how strongly those labels are correlated between the two walls.

Here is a consequence using only ordinary **binary** readings. At each cutoff one may choose a different label $C$ as above and an arbitrary event $S$ of one-record probability $1-o(1)$. Require $I_C=o(P^\zeta)$ in probability. A reading $u$ is admissible if it vanishes outside $S$, takes values $+1,-1$ on $S$, and satisfies
$$
                  \mathbb E_\eta(u\mid C)=0 .                       \tag{4}
$$
Thus it is exactly fair separately in every retained class of positive probability. No auxiliary randomization is needed for nonatomic Wilson records. For $t\sim(\alpha/2)\log P$, $\alpha>0$, if
$$
          \sup_{u\text{ admissible}}\langle u,K_v(t)u\rangle
                                   \le P^{-\gamma+o(1)}              \tag{5}
$$
on arbitrarily large retained periods with arbitrarily late meshes there, under the detector hypothesis on the same indices, then
$$
                         m\ge 2\gamma/(\alpha k).                    \tag{6}
$$
The order is mesh first, then period. No rate for the discarded probability or the information-content tail is needed. For example one can choose $k=2$ and remove **any** prescribed common label of entropy $o(P^{1/3})$ before applying this test. At $v\ne0$ and with $S$ the full record space, the binary score is four times the Fourier coefficient of one event used on both sides because constants disappear. For a proper $S$ use the signed score in (1).

There is also an operator version. For the same $C,S$ compress $K_v(t)$ to the closed space of functions vanishing outside $S$ with conditional mean zero given $C$. For every $a>m$ there is $c_a>0$ such that at least $c_a n$ eigenvalues of the compression are at least
$$
                         c_a e^{-ka t}                              \tag{7}
$$
on the ordered tails. The constant is independent of $t$ for $t$ greater than a fixed threshold and within the allowed facing gaps. In particular one can ignore any $o(n)$ arbitrary exceptional singular directions when using the operator norm to test a rate. No tiny error in variation is needed at the increasing delay to deduce (7).

## 2. The finite upper bounds

Use the $H$-spaced grid $\Omega$ of [the wall test §§3–4](WILSON_WINDOW_WALL.md#3-a-lower-bound-with-just-two-slots-allowed), the separate translate cube $\Gamma$, the fixed good-tuple separation $\epsilon P$ in **each** projection, and $N=|\Omega|^k\asymp P^{3k}$. Write $\mu$ for the ordinary one-window law and
$$
   U_{\mathbf x}(A)=\frac{P^{3/2}}{|\Gamma|}
       \sum_{h\in\Gamma} e^{-2\pi i v\cdot h/P}
                      \prod_{i=1}^k G_{x_i+h}(A),\qquad
   b_{\mathbf x}(y)=\mathbb E[U_{\mathbf x}(A)\mid y].
$$
Set both functions to zero for discarded tuples. The conditional expectation is in the ordinary Wilson law of a single window and its records. In particular the predictor does not change with the second window or its relative offset. By (8) of the wall test and conditional Jensen, for even $2\le q\le c_k P$,
$$
 \begin{aligned}
      \sup_{\mathbf x}\|b_{\mathbf x}\|_q&\le C_k q^{3/2},\\
     \|Y\|_{L^q(\eta\otimes\eta)}
             &\le C_k P^3(C_k q/P)^{3(k+1)/2},\\
      Y(y,y')&=\operatorname{Av}_{\mathbf x}
                  \overline{b_{\mathbf x}(y)}\,b_{\mathbf x}(y').
 \end{aligned}                                                       \tag{8}
$$
Constants here and below can depend on the fixed detector, $H,k,\epsilon$.

### A row sum in the original measure

To prove (2), first work on the whole window. Fix a good tuple $\mathbf x$ and shifts $h,h'\in\Gamma$. Consider the ordinary expectation of the $2k$ marks at $x_i+h$ and $x'_i+h'$ for a second good tuple $\mathbf x'$. In (9) of the wall test retain only the nearest-neighbor factors from the second list. In each coordinate, with distances in $H$-grid units, the factor at $x'_i+h'$ is bounded by
$$
     C_\epsilon P^{-d/3}
          +\sum_{l=1}^k
            (1+|x'_i+h'-x_l-h|/H)^{-d/3},                          \tag{9}
$$
where the displayed positions are projected to that coordinate in physical units. Indeed any other member of the second list is at least $\epsilon P$ away, and $d/3>1$. The shifted grids have a common lift of diameter less than $P/2$. The sum of (9) over the coordinate of $x'_i$ is bounded by a fixed constant. After making this bound discard the good-tuple restriction in the resulting nonnegative sum and multiply the $3k$ sums. Thus summation over $\mathbf x'$ of the absolute expectations costs $O_k(1)$ uniformly at these shifts. Averaging over both shifts with their phases costs at most one before the factor $P^3$.

The unnormalized Gram matrix of $U_{\mathbf x}$ in $L^2(\mu)$ therefore has absolute row sums at most $C_k P^3$. It is Hermitian. Its operator norm obeys the same bound by Schur. Conditional expectation contracts the synthesis operator into $L^2(\eta)$. In particular for the positive finite-rank operator
$$
       A=N^{-1}\sum_{\mathbf x}|b_{\mathbf x}\rangle
                                      \langle b_{\mathbf x}|
$$
we have
$$
                \|A\|\le C_k/n,\qquad \operatorname{Tr}A\le C_k.     \tag{10}
$$
The trace bound uses (8). This proves (2). Taking absolute values **after** projecting each vector on an arbitrary exceptional subspace would not justify the same row estimate.

### Large lists of labels

For (3), let $\pi_j$ be the mass of label $j$. On the independent record law introduce the nonnegative kernel
$$
        L_C(y,y')=\sum_{\pi_j\ge e^{-u}}
             {\bf1}_{C(y)=j}{\bf1}_{C(y')=j}/\pi_j .
$$
Its mass is at most one and its supremum at most $e^u$. Pairing $L_C$ with $Y$ gives exactly the average squared prediction on these labels. Choose $q$ even of order $1+u$, at least $u$, reducing $c_k$ if needed. The $q/(q-1)$ norm of $L_C$ is at most $e^{u/q}$. Apply (8). The remaining labels cost at most $C_k\sqrt{\Pr(I_C>u)}$ by conditional Jensen and the fourth moment in (8). This proves (3). When $I_C/P^\zeta\to0$ in probability choose $u=o(P^\zeta)$ with $\Pr(I_C>u)=o(1)$, or first take $u=\epsilon' P^\zeta$ and then send $\epsilon'$ down to zero.

This estimate also works for a random disclosure $C$ from a one-record channel if its mutual information with the record is $o(P^\zeta)$. Let $l(y,c)$ denote the joint density relative to independent marginals. Its joint-law upper tail above $e^u$ costs at most $(I(y;C)+1/e)/u$, since the negative contribution to $\int l\log l$ is bounded by $1/e$. The squared mean of the truncated conditional predictor uses the kernel $\int (l{\bf1}_{l\le e^u})(y,c)(l{\bf1}_{l\le e^u})(y',c)\,d\Pr_C(c)$, of mass at most one and supremum at most $e^u$. The omitted predictor has squared norm bounded by a constant times the square root of the tail probability, by conditional Jensen and Cauchy–Schwarz. The vanishing conclusion follows. The exact binary balancing statement (4) below uses deterministic labels.


## 3. Preserving a signal after the removal

We give the details concerning the order of choices. Pick $m<a_0<a$ and the detector of the wall test. At a large **fixed** even delay $t_0$ choose the good-tuple separation as there. The positive fine Fourier coefficient in [its §3](WILSON_WINDOW_WALL.md#3-a-lower-bound-with-just-two-slots-allowed) and its exact phase cancellation (7) give
$$
  \operatorname{Av}_{\mathbf x}\int
       \overline{U_{\mathbf x}(A_1)}U_{\mathbf x}(A_2)\,d\nu_v
                      \ge c_0 e^{-ka_0t_0} .                        \tag{11}
$$
Here $\nu_v$ is the signed window law before replacing the unobserved interiors. The fixed-delay lower estimate uses the small spatial ball of one-reading signal and Jensen, then discards close slots only after fixing the Fourier tail radius. Thus $c_0>0$ is independent of $t_0$. The needed $\epsilon$ and ordered thresholds may depend on $t_0$.

One other constant must be kept independent of $t_0$. There exists $C_0$ independent of $\epsilon$ on sufficiently late tails such that
$$
                         \sup_{\mathbf x}\|b_{\mathbf x}\|_2^2\le C_0.  \tag{12}
$$
Indeed bound the corresponding single-window squared norm before conditioning. The two translates in its expansion differ by $h'-h$. In a maximizing axis the extreme center opposite the displacement is isolated by at least $\min(|h-h'|_\infty,\epsilon P)$ up to bounded offsets. The nearest-distance estimate (9) of the wall test thus bounds the expectation by $C(1+\min(|h-h'|_\infty,\epsilon P))^{-d/3}$. Choose $d>3k+9$ so $d/3>3$. For each displacement there are at most $|\Gamma|$ pairs. Summing costs at most $C[1+P^3(\epsilon P)^{-d/3}]$ after the factor $P^3/|\Gamma|$. The constant in (12) can therefore be fixed first.

Apply the sparse comparison (4) of the wall test at delay $t_0$. The integrand is bounded by $P^3$, so the error tends to zero at fixed $P$. It follows that
$$
            \operatorname{Av}_{\mathbf x}
                 \langle b_{\mathbf x},K_v(t_0)b_{\mathbf x}\rangle
                         \ge (c_0/2)e^{-ka_0t_0} .                   \tag{13}
$$
There is no requirement to replace record laws at every future gap.

Write $J$ for orthogonal projection onto functions supported on $S$ and having zero conditional mean given $C$. For $C'=(C,{\bf1}_S)$,
$$
                  Jb={\bf1}_S[b-\mathbb E(b\mid C')].
$$
The additional observed bit has conditional information content with tail above $u$ bounded by $2e^{-u}$ by conditioning on $C$. Thus $C'$ still meets the information requirement. By (3) and (8),
$$
       \operatorname{Av}_{\mathbf x}\|(1-J)b_{\mathbf x}\|_2^2
                     \le o(1)+C_k\sqrt{\eta(S^c)}=o(1).
$$
These bounds are uniform over all choices of $C,S$ meeting the prescribed tolerances. In particular the choices can be made using the deterministic law at the final delay. By contraction and (12), on the ordered tail
$$
       \operatorname{Av}_{\mathbf x}\langle Jb_{\mathbf x},
                   K_v(t_0)Jb_{\mathbf x}\rangle
                        \ge d_0,\qquad d_0=(c_0/4)e^{-ka_0t_0}.       \tag{14}
$$

## 4. The finite delay inequality

Enclose one record in a slab of total physical width $w$ consisting of the central window, blank ticks and strips on either side. With symmetric enlargement the free facing gap is $t-(w-1)$ and the reverse gap is $P-2w-[t-(w-1)]$. The exact one-tick conventions can instead be incorporated by placing the entrance and exit at matching reflected coordinates. In all cases advancing $t$ adds the same length to one free gap and removes it from the other. At large fixed $P$ and late meshes $w-1=o_D(1)$.

On any interval of clocks with positive free gaps the transfer formula for a bounded record function $b$ has the form
$$
   \langle b,K_v(t)b\rangle=
     Z^{-1}\sum_{i,j:\,\ell_i-\ell_j=v}
           |B_{ij}|^2 e^{-(t-w+1)E_i} e^{-(P-2w-t+w-1)E_j},          \tag{15}
$$
up to reversing the label convention. Here $\ell_i$ are fine momentum labels, $B$ is the record insertion with the full containing slab, and $Z=\operatorname{Tr}Q_P$ in physical notation. Reflection conjugates the first insertion. The Fourier sum translates the whole second insertion. Only nonnegative coefficients occur, even though the exponents involve signed differences. Equivalently one can translate an edge of the containing slab by a fixed tick and adjust the corresponding free gap. The identity gives positivity. Cauchy–Schwarz in each ordinary joint law gives $\|K_v(t)\|\le1$ on $L^2(\eta)$. The operator is compact at finite cutoff by bounded densities on the compact lattice, and the quadratic form inequalities extend from bounded functions by density.

Taking the weighted Hölder inequality in (15) between $1$ and $t\ge t_0>1$ gives for every nonzero $b$,
$$
 \frac{\langle b,K_v(t)b\rangle}{\|b\|_2^2}
 \ \ge\
 \left(\frac{\langle b,K_v(t_0)b\rangle}{\|b\|_2^2}\right)^{(t-1)/(t_0-1)}.
                                                                        \tag{16}
$$
The $L^2$ norm is in the same single-record law at all clocks. This is where the ordered loss $o(1)$ in (14) can be paid at a fixed delay.

For (7), take the spectral projection of $JK_v(t_0)J$ for eigenvalues at least $d_0/(2C_0)$ in the range of $J$. Equations (12) and (14) imply that this projection captures at least $d_0/2$ of the average squared norm. By (2) its rank is at least $c_{k,\epsilon}d_0n$. Every vector of its range satisfies the lower bound (16) with base $d_0/(2C_0)$. Choose the fixed $t_0$ large enough to ensure
$$
           \frac{-\log(d_0/(8C_0))}{t_0-1}<ka ,
$$
possible because $a_0<a$ and $C_0,c_0$ were independent of $t_0$. The min-max principle now gives (7). Only the lower rank constant depends on the potentially small separation $\epsilon$.

## 5. Exact balancing of a sign

Select one $b_{\mathbf x}$ in (14) whose projected pairing is at least $d_0$. Truncate $b_{\mathbf x}$ radially at a sufficiently large **fixed** level $M$ and then apply $J$, giving $b'$. By (8) the $L^2$ truncation error can be made small enough to retain at least $d_0/2$ in this pairing. The truncation and projection give $\|b'\|_2^2\le C_0$, while $\|b'\|_\infty\le2M$. The cap can depend on $t_0$. Apply (16) with the **squared norm** in its denominator before using the cap. Positivity and contraction at $t_0$ give $\|b'\|_2^2\ge d_0/2$. Consequently
$$
                  \langle b',K_v(t)b'\rangle\ge (d_0/2)e^{-ka t}.     \tag{17}
$$
This estimate avoids an exponential loss from a large cap. It is sufficient to select a sign separately at the target clock.

One of the real and imaginary parts of $b'$ has pairing at least one quarter of (17), by the triangle inequality for the square root of $K_v(t)$. Divide that real function by $2M$, obtaining $f$ of modulus at most one in the range of $J$. On each positive-probability set $\{C=j\}\cap S$ choose $u=+1$ on the upper half of the values of $\Re(K_v(t)f)$ and $u=-1$ on the lower half. Split ties measurably and set $u=0$ off $S$. The ordinary finite Wilson record law for $SU(2)$ is nonatomic since its density relative to product Haar on the distinct recorded links is positive and finite. The same holds on each positive-probability restricted set. These are countably many choices. Comparing the linear pairing with $f$ after subtracting the class median gives
$$
      \Re\langle u,K_v(t) f\rangle\ge\langle f,K_v(t)f\rangle.
$$
Cauchy–Schwarz for the positive form shows $\langle u,K_v(t)u\rangle\ge\langle f,K_v(t)f\rangle$. Thus the supremum in (5) is at least $c'_a e^{-ka t}$ for every $a>m$. Comparing exponents proves (6).

## 6. What is left

Equations (2) and (3) control what arbitrary exceptional directions and low-information labels can explain on the actual wall detectors. They allow, for example, unrestricted alignment of any polynomial-size list of shared classical labels. That contribution can be removed even when it has no decay at all. The remaining upper bound concerns fair events **inside** the retained classes, or the tail of the singular values after compression. Neither of these remaining upper bounds is proved on the four-dimensional Wilson trajectory. A count of recorded links alone does not meet the entropy requirement, since the mesh limit is taken first.

