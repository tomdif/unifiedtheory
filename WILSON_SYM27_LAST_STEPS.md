# Reducing Wilson pressure ratios to a fixed large terminal parameter

23 December 2026 · Research proof for review · [Marked flow](WILSON_SYM27_MARKED_FLOW.md) · [Compact normalization](WILSON_SYM27_COMPACT_REFERENCE.md) · [Earlier exponential range](WILSON_SYM27_EXPONENTIAL.md)

## 1. Statement

Use the unnormalized Wilson integral $Z_B$ with probability Haar on a periodic four-dimensional $SU(2)$ lattice. Use $M_i,m_i,b_i,\nu_i,L_i$ as in the marked flow, with $M_i=M_0/16^i$, $m_i=m_0/2^i$, $b_0=B$. Assume all period divisions are exact. Fix finite $\alpha\ge4$ and sufficiently high fixed order $P$. This calculation uses the analytic results in the linked proof chain, in particular (2)–(3) of the marked flow. All conclusions here are conditional on those arguments.

Take $D\sigma>\log16$ in that construction, for example $D=32$ with $\sigma=11\log2/(6\pi^2)$. Define $K_k$ by its (2) on the cover with the indicated site counts. There are constants $b_*,m_*,c,C>0$ such that if $b_i\ge b_*$ for $0\le i\le k$ and $m_k\ge m_*$, then with $b=b_k$,
$$
 \begin{split}
     Z_k^{\rm sm}
         &=\int_{\mathcal R_\epsilon}
                 e^{-b A_k(V)-D_k(V;b)-\sum_y f_{k,y}(V)}dV,\\
   \left|\log Z_B-\log K_k-\log Z_k^{\rm sm}\right|
         &\le E_k+\exp[-c b+C M_k(1+\log b)],\\
     E_k&= C M_k(e^{-c b}+e^{-c m_k}).                               \tag{1}
 \end{split}
$$
Here $\mathcal R_\epsilon$ is a fixed sufficiently small maximum face-amplitude domain at the terminal level. The error densities are those of the compact recursion, evaluated on the periodic lift. The constants do not depend on the number of steps. The last exponential in (1) can be large. A useful regime is $M_k(1+\log b)$ sufficiently small compared with $b$. One can also keep just the full marked representation (2) at a larger terminal size satisfying its own hypotheses, instead of using (1).

The point of the last steps is to remove the requirement $m_k\ge C_* b_k$ on the smallest box. In four dimensions that condition would conflict with the elementary terminal tail argument. We give the details of the change of estimates.

## 2. A comparison without spatial separation in the last steps

Use the same compact recursion for the high regular density $f_i$. On any one step with periods larger than a fixed constant, input marks $\Gamma$, and admissible $V,\Gamma'$, one has
$$
 \begin{split}
   \mathcal T_i[I_i e^{-L_i}\mathbf1_{\Gamma}](V,\Gamma')
     &\le \mathcal N_{b_i}
       \exp\{-M_{i+1}(c_i+d_i^{\rm rem})-L_{i+1}
           -c b_i(|\Gamma|+|\Gamma'|)+C M_{i+1}(e^{-c b_i}+e^{-c m_{i+1}})\}.
                                                                    \tag{2}
 \end{split}
$$
$\mathcal T_i$ means the positive normalized transition. The contribution for empty marks at both ends has the reverse lower bound with the last error subtracted, on $I_{i+1}(V,\varnothing)=1$. There is no need to restrict further to a smaller backwards domain at each step.

For (2) take the entire torus as one component in [the insertion integral](WILSON_SYM27_INSERTIONS.md). We give the changes in detail because the earlier locality radius $C_D b_i$ need not embed. Use the true centers, all the ordinary extended actions, untruncated tapers and the true input $f^\#$ with its maximal regular cube. Use (6) of the compact reference for the single global $O$ with the same fixed excluded collar about $\Gamma'$. For its tilt use a fixed small fraction of the distance to the excluded cells, capped at $m_{i+1}/16$ for the comparison if there are holes. With no holes use the periodic lift. The normalizing error (7) there is bounded by
$$
                      C|\Gamma'|+C M_{i+1}e^{-c m_{i+1}}.             \tag{3}
$$
Indeed the comparison at a base to its cover completion uses the smaller of the distance to the holes and a fixed fraction of the period; it is the estimate before discarding distant terms in §5 there. Equivalently apply §6 of [the local remainder proof](WILSON_SYM27_EXACT_STEP.md#6-exact-normalization-up-to-a-boundary-charge) with the compact Gaussian interpolation. At a regular periodic field the period calculation uses the comparison with distinct cover variables before identifying translated copies, as in [§2.3 of the response proof](WILSON_SYM27_RESPONSE.md#23-infinite-volume-interpretation).

For a fixed $T$, the exact (1) of the insertion proof now has the leading difference $\Delta-F_O$. On a cut field the global blended inequality holds by §4 of [the quiet test](WILSON_SYM27_QUIET_TEST.md#4-the-energy-and-the-smooth-extension-of-a-free-event). The cut difference is (7) of [the excision proof](WILSON_SYM27_EXCISIONS.md#4-comparing-across-an-artificial-cut). For the tilt comparison with the auxiliary clamped cubes the previous estimate $C n$ is replaced by $C n+C M_{i+1}e^{-c m_{i+1}}$ because of the cap. Every other comparison in (7)–(8) of the insertion proof is unchanged, including the moment bound during deletion of the interior. This yields the exponential charge for $|\Gamma|+|\Gamma'|+|T|$ with (3) added, absorbing the constant per charge. For no exceptional choice the integral is exactly the compact reference times its exterior normalizing constants. Summing over $T$ costs at most $(1+e^{-c b_i})^{49 M_{i+1}}$. For the lower bound use just the compact pieces, so $T=\varnothing$. On the full empty-mask output domain all the input tests are then automatic by (3) of the quiet test, and every pin bit fails with probability one. All the $\#$ evaluations on these fields agree with their lifted versions. Thus (3) proves the lower bound.

## 3. Choice of the switch

Take the last index $j\le k$ for which $m_j\ge C_* b_j$, using the marked-flow constant. If there is none, start with the initial Wilson law and use (2) beginning at index zero. In this latter case set $j=0$ for the estimates below. The initial weight satisfies the upper bound $I_0 e^{-L_0}$ and equality for empty initial marks, since if $I_0(U,\varnothing)=1$ then all initial tests pass. If there is a qualifying $j$, all earlier levels qualify by doubling the periods and $b_i/b_{i+1}<2$. Use (2)–(3) of the marked flow there. It gives the upper bound by $K_j I_j e^{-L_j}$ and the lower bound by that same expression on empty marks, with log errors bounded in absolute value by
$$
                       C M_j(e^{-D b_j}+e^{-c b_j}).                  \tag{4}
$$
We used its (10) and at this point only the magnitude bound on the $g$ sum.

For $j<k$ one has $k-j=O(1+\log b)$ uniformly. Indeed $b_{k-h}\le b+C h$ and $m_{k-h}=2^h m_k$. A choice $h=\lceil 2\log_2 b+C'\rceil$ already satisfies the required inequality for large $b$, if such a level exists. If $k<h$ the claim is automatic. In particular $M_j\le C M_k b^8$. Also $b_i\ge b+\sigma(k-i)-C$ on the run by compensation.

Now iterate (2) forward from this index. Summing over input masks costs at most $(1+e^{-c b_i})^{16M_{i+1}}$. The lower comparison takes only empty masks. The unused $d_i^g$ for these steps, if kept in $K_k$, cost at most $C M_{i+1}e^{-c b_i}$ by (7) of the marked flow. They are well-defined on the cover by the same level recursion, since at every finite depth it can be carried out on arbitrarily large tori. Keeping them makes $K_k$ independent of the location of the switch. The errors (4) and the $b_i$ errors of the last steps sum to at most $C M_k e^{-c' b}$ by the polynomial estimate and a reduction of the exponent. The period errors sum to at most
$$
                C M_k\sum_{h\ge0}16^h e^{-c 2^h m_k}
                                  \le C' M_k e^{-c' m_k}.
$$
Consequently
$$
 \nu_k(V,\Gamma)\le K_k e^{E_k} I_k(V,\Gamma)e^{-L_k(V,\Gamma)},\qquad
 \nu_k(V,\varnothing)\ge K_k e^{-E_k} I_k(V,\varnothing)
                                                    e^{-L_k(V,\varnothing)}.
                                                                    \tag{5}
$$
The assertion includes a switch at $j=k$.

## 4. Terminal comparison and scale

Take $\epsilon$ small so every field in $\mathcal R_\epsilon$ has $I_k(V,\varnothing)=1$ at every level, using the uniformly bounded number of tests in (2) of the quiet-test proof. In this domain (5) uses exactly the displayed regular integral. Off that event, meaning at least one mark or some face larger than $\epsilon$, coercivity of $\mathcal B_k$ gives
$$
       \sum_\Gamma\int_{\rm off}\nu_k\le
                               K_k e^{E_k+C M_k-c b}.
$$
Here all the corrections have a bounded per-site cost and the number of masks is at most $2^{M_k}$. The lower cap of links within chord $c'/\sqrt b$ of identity gives $Z_k^{\rm sm}\ge e^{-C M_k(1+\log b)}$ by the regular action upper bound. The two inequalities in (5) and $\log(1+x)\le x$ prove (1). The normalized probability outside the event is at most $\exp[2E_k-c b+C M_k(1+\log b)]$. In particular the terminal law in that regime is close in total variation to the indicated normalized regular law with empty marks. For a fixed $P$ one can omit $\sum f_{k,y}$ at a further log cost at most $C_P M_k b^{1-P}$.

With the same bare coefficient and number of steps on the pair of shapes $(s,n,n,n)$ and $(v s,n,n,n)$ for a fixed integer $v\ge2$, all $K_k$ cancel in $v\log Z_B(s,n,n,n)-\log Z_B(vs,n,n,n)$. Write $s'=s/2^k$, $n'=n/2^k$. For example take bounded terminal aspect ratios with $n'\asymp b^\omega$, $0<\omega<1/4$, and $b$ sufficiently large. Then (1) gives
$$
 \begin{split}
   v\log Z_B(s,n,n,n)-\log Z_B(vs,n,n,n)
     &=v\log Z_k^{\rm sm}(s',n',n',n')
        -\log Z_k^{\rm sm}(vs',n',n',n')\\
     &\qquad +O_v(\exp(-c b^\omega)).                                \tag{6}
 \end{split}
$$
The constants are uniform in the earlier $B$ and $k$. The order of the two large parameters matters. One can stop at the last step above a fixed large threshold $b^\dagger$ as $B\to\infty$. Then $b\in[b^\dagger,b^\dagger+C]$, so the error in (6) is **uniformly small** for a sufficiently large threshold. To conclude it tends to zero from this estimate one must also increase the terminal parameter. The period sizes in (6) are chosen integers at the terminal level.

Under the determinant and higher-order estimates in the running comparison,
$$
       k=\frac{B-b}{\kappa}+O_P(1+\log(B/b)),\qquad
                     \kappa=\frac{11\log 2}{3\pi^2}.                  \tag{7}
$$
Indeed sum the compensated increments $\kappa+O_P(1/b_i)$ using their uniform lower bound. For fixed terminal threshold this gives $\log M_0=(12\pi^2/11)B+O_P(1+\log B)$ with the terminal size fixed as above. This is a much larger range than the first exponential comparison. It does not identify the $O(\log B)$ correction in (7), calibrate a physical length from a separately prescribed bare trajectory or demonstrate that the right side of (6) is small. The effective integral in (6) retains the full stationary action and its corrections, and it may depend on $k$ even at fixed $b$. In particular (6) alone supplies neither a lower bound on the gap of the continuum theory nor the existence of that theory.
