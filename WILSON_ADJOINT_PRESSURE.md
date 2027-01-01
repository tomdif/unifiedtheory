# A finite-range adjoint integral for the Wilson size tests

[Size criteria](WILSON_DYADIC_TRANSPORT.md) · [Flux projection](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/center.md) · [Marked Wilson estimates](WILSON_EXPONENTIAL_TESTS.md#2-many-exceptions-are-exponentially-unlikely) · [Checks](scripts/wilson_adjoint_pressure.py) · [Record](data/wilson_adjoint_pressure.json)

The $SU(2)$ Wilson size tests can be reduced to **one ordinary integral over $SO(3)$ links with a finite-range weight**. The range can be held fixed in lattice ticks during the prescribed refinement $b\gtrsim\log D$. There is no remaining sum over a global sign field in this integral. An alternative retaining six global bits recovers the ordinary partition with a vanishing log error even before division by the clock multiple.

The exact sign formulation is classical. See [Kovács and Tomboulis on the center variables](https://arxiv.org/pdf/hep-lat/9709042) and [Alexandru and Haymaker on the periodic constraints](https://arxiv.org/abs/hep-lat/0002031). We use the [companion normalization N1–2](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/center.md#1-sign-conventions-and-two-traces). The steps below concern eliminating the sign variables at a quantified cost, keeping the flux information if required, and controlling the error on two rectangles at the same bare coupling.

## 1. Finite estimate

On an ordinary periodic four-dimensional rectangle $Q$ with $V$ sites, write $Z$ for the raw $SU(2)$ Wilson partition with probability Haar, one orientation per face, half traces $W_f=\tfrac12\operatorname{Tr} U_f$ and weight $\exp[-b\sum_f(1-W_f)]$. Use natural logarithms. Let $K\ge1$ be an integer and assume
$$
 \begin{split}
    \min_i n_i&\ge 8K+1,\\
    b&\ge1024[80+8(K+1)\log21],\\
    \xi&=V\exp[-b(K+1)/512]\le 1/2048 ,
 \end{split}                                                        \tag{1}
$$
where $n_i$ are the periods in ticks. The constants are deliberately conservative.

Sections 3–5 define a nonnegative finite-range weight $w_K(G)$ on adjoint links $G_e\in SO(3)$ and a six-bit value $\omega_K(G)$ on its positive set. Write
$$
        Z_K=2^{-3V}\int w_K(G)\,dG,\qquad
        Z_{K,0}=8\cdot2^{-3V}\int w_K(G)\mathbf1_{\{\omega_K=0\}}\,dG ,
$$
with probability Haar in each link. Then
$$
 \boxed{\displaystyle
     |\log Z-\log Z_K|\le\log 8+1548\xi,\qquad
     |\log Z-\log Z_{K,0}|\le36\xi .}                              \tag{2}
$$
The weight is a product of functions of bounded neighborhoods of faces, with possible hard exclusions. Global parity is used only for $Z_{K,0}$. Neither positivity of a modified transfer nor inequalities between boxes for this new weight are assumed. The estimates of those types below are for the original Wilson action.

## 2. Fluxes and marked moments in the original measure

Use additive cellular cochains over $\mathbb F_2$, with differential $d$. For a closed face cochain $\tau$, denote the twisted price by
$$
            X_f^\tau=b(1-(-1)^{\tau_f} W_f)
$$
and the integral by $Z_\omega$, where $\omega=[\tau]\in\mathbb F_2^6$. Its coordinates are the sums on the six types of coordinate two-tori. They are independent of transverse position by closedness. Each class is represented by stacks of the indicated faces crossing the two seams in the corresponding plane. These facts follow directly by splitting each coordinate circle's cochain complex into the constants and seam, plus the bijection from rooted vertex functions to edge functions of sum zero. In the graded tensor product any summand containing a bijective factor is contractible by its inverse. This also gives $\dim\ker(d:C^1\to C^2)=V-1+4=V+3$ and $|\operatorname{im}(d:C^1\to C^2)|=2^{3V-3}$. Addition of an exact twist is a Haar-preserving sign change on links.

For any one time direction the three fluxes involving time give a unitary closing flip of the corresponding spatial link seams. The remaining fluxes can be represented by static twists repeated on each slice. The ordinary transfer with those static twists is positive. Indeed the temporal-gauge crossing kernels $e^{b u\cdot v}$ on unit quaternions are positive by the power series, commute in product with gauge averaging, and the static Boltzmann factors enter in equal halves. Dropping the closing flip bounds the trace by that of the untwisted closing. Repeating in all directions yields $0<Z_\omega\le Z$. Thus for
$$
         Z^*=\tfrac18\sum_{\omega\in\mathbb F_2^6}Z_\omega
          \quad\text{one has}\quad Z/8\le Z^*\le8Z .              \tag{3}
$$

We need a moment estimate with the **ordinary** denominator. For any deterministic face set $A$ and any class,
$$
       \frac1Z\int e^{-\sum_f X_f^\tau}
                    e^{\sum_{f\in A} X_f^\tau/8}\,dU
                    \le e^{(80+6\log b)|A|}.                      \tag{4}
$$
Choose a unit four-cell containing each chosen face and mark every distinct chosen cell by $\exp(\sum_{f\subset\mathrm{cell}}X_f^\tau/8)$. This only increases the integrand. Each face occurs in at most four marked cells.

For detail on the twist cost, take any axis of length $l$ and move all fluxes involving it to the closure as above. The other twists are static. Give each strip half of each original static weight at each end and the full marks of the cells lying in that strip. Each such mark adds **identical** static multipliers at both ends, even when adjacent strips have different patterns. Crossing-face coefficients are at least $b(1-4/8)=b/2$, possibly varying with the spatial link. Each corresponding product of positive kernels still commutes with gauge projection. Thus every strip operator $T_a$ is positive. Its bounded continuous kernel on the compact slice gives finite Hilbert–Schmidt norm, hence finite Schatten $l$ norm for $l\ge2$. The closing seam flip $U$ preserves the static factors and implements the remaining signs of the closing strip. Schatten Hölder gives
$$
       |\operatorname{Tr}(U T_1\cdots T_l)|
                 \le \prod_{a=1}^l(\operatorname{Tr}T_a^l)^{1/l}.
$$
The operator norm of $U$ is exactly one. Each repeated term has the cell pattern of one strip copied throughout this axis and only the static fluxes. Their representatives can be changed for the next axis by the same link substitution, including inside every mark. Iterating over all four axes leaves the ordinary uniform pattern selected by one uniformly sampled cell. With $Y$ the set of marked cells the resulting bound on the log ratio is $(|Y|/V)\log[Z(b/2)/Z(b)]$.

For $Z(b)$ gauge a spanning tree to identity and take the remaining $3V+1$ links in angular balls of radius $1/\sqrt b$. Each ball has Haar mass at least $b^{-3/2}/16$ by the radial density $2\sin^2\theta/\pi$. Each price is at most eight by subadditivity of the quaternion chord. This gives $Z(b)\ge e^{-48V}(b^{-3/2}/16)^{3V+1}$. For $Z(b/2)$ retain only crossing faces in one axis of length $l$, skipping the last layer. Conditional on axial links these are open chains. Each integration pays at most $10 b^{-3/2}$ by $1-\cos\theta\ge2\theta^2/\pi^2$ and the radial density, giving the upper bound $(10 b^{-3/2})^{3V(1-1/l)}$. The log ratio per site is at most $48+4\log16+3\log10+(3/2)(1/V+3/l)\log b<80+6\log b$. This proves (4). There is no inverse twisted partition in this bound.

## 3. Unfolding the signs and excluding large connected sets

Choose arbitrary measurable lifts of the adjoint links to $SU(2)$. Let $a_f$ be the absolute half trace of the lifted face, and $q_f$ the bit giving its sign, so the half trace is $(-1)^{q_f}a_f$. Zero traces are Haar null and may be ignored. The invariant magnitude satisfies $a_f=\sqrt{(1+\operatorname{tr}G_f)/4}$ with the ordinary three-dimensional trace. The cochain $q$ changes by an exact cochain under a new lift, so $dq$ depends only on the adjoint links. Both $a$ and $dq$ are invariant under vertex gauge changes.

With independent uniform link lift bits $r$, let $s=q+\tau+dr$ be the effective negative face set, identifying subsets with their indicators. The price is
$$
          X_f^\tau=b(1-a_f)+2b a_f s_f.
$$
Every image of $dr$ has the same probability $2^{-(3V-3)}$. Thus $Z_\omega$ equals
$$
  2^{-(3V-3)}\int e^{-b\sum_f(1-a_f)}
     \sum_{\substack{ds=dq\\[q+s]=\omega}}
                     e^{-2b\sum_{f\in s}a_f}\,dG .                 \tag{5}
$$
For $Z^*$ omit the class condition and use $2^{-3V}$ in front. Both factors are needed when comparing absolute log partitions.

Let $\mathcal G$ be the face graph joining different faces on a common elementary three-cube. It has degree at most 20 since each face belongs to four such cubes. Write $N_l(B)$ for the closed distance-$l$ neighborhood in this graph. Put
$$
     D=\{f:1-a_f\ge1/32\},\qquad R=4K+4 .
$$
Every cube with $dq=1$ has a face in $D$. Indeed the six appropriately oriented face products, transported to a common base point, multiply to one in a suitable order. This follows by attaching the four side faces successively to the opposite face, canceling common paths, then closing the disk with the last face. Correcting signs to nonnegative half traces would give product $-1$ on such a cube. Outside $D$ the corrected chords from one are less than $1/4$, so their sum is less than two, the chord of $-1$. This argument needs no commutativity of the original face holonomies.

Keep only configurations for which

* every component of $D$ in the graph joining faces at distance at most $R$ has size at most $K$,
* every component of $s$ in $\mathcal G$ has size at most $K$.

Call the two restrictions together the good event. The discarded probability is at most $12\xi$ in the normalized ordinary measure and $768\xi$ in the normalized $Z^*$ measure. To see this, the event that a specified set $A$ is contained in $D$, or that it is contained in $s$, implies $X_f^\tau\ge b/32$ for all its faces. For each separate condition (4) bounds the integral divided by $Z$ by $\exp[(80+6\log b-b/256)|A|]$. In $Z^*$, summing over the 64 twists and normalizing costs at most 64 **once** by (3).

The larger graph has degree at most $21^R$ by allowing idle steps. A connected set of size greater than $K$ contains a connected set of size $K+1$. For either graph such sets number at most $6V(21^R)^{2K}$ by traversing a spanning tree from a root. The union bound gives
$$
     2\cdot6V\,
          \exp[2KR\log21+(80+6\log b-b/256)(K+1)]
                       \le12\xi
$$
per twist with denominator $Z$. Indeed $2KR\le8(K+1)^2$ and $6\log b\le b/1024$ by (1), the latter already valid for $b\ge81920$ by monotonicity of $b/\log b$. This use of twisted estimates makes no assertion about typical configurations after normalizing a rare twist by its own partition.

## 4. Independent local choices and the remaining closed sets

If the first restriction fails put $w_K=0$. Otherwise let $D_i$ be the components in that restriction. Two distinct $D_i$ have graph distance greater than $R$. Split the set of cubes where $dq=1$ into disjoint sets $B_i$ according to which $D_i$ meets that cube. The Bianchi argument in §3 gives existence, and the graph gives uniqueness.

For each $i$ enumerate the following finite list $\mathcal A_i$ of face sets $A_i$.

* $A_i\subset N_K(D_i)$, and each of its ordinary graph components has size at most $K$ and meets $N_1(D_i)$.
* $d A_i=\mathbf1_{B_i}$ on all three-cubes.

The second test only needs cubes incident on $A_i$ or $D_i$. Allow the empty set when permitted. If some list is empty use zero weight. Given a retained $s$, take $A_i$ to be the union of all its components meeting $N_1(D_i)$. Each lies in $N_K(D_i)$ by the size restriction. A single component cannot meet two of these neighborhoods. Moreover no cube can receive signs from two different components of $s$. Any frustrated cube meets $D_i$ for some $i$, so its contributing component meets $N_1(D_i)$. This proves the two list conditions.

The remaining components are connected, nonempty closed sets $C$ of size at most $K$ in
$$
             U=U_0\setminus\bigcup_i N_1(A_i),\qquad
             U_0=\mathcal F\setminus N_1(D),
$$
where $\mathcal F$ is the set of all faces. Any two such components have distance greater than one. Closedness of a set always means $d\mathbf1_C=0$ in the full torus. Conversely every tuple of the local choices and every such collection in $U$ gives exactly one good $s$ with $ds=dq$. Distances exclude all unintended contacts. Thus the decomposition is bijective.

The class of $q+s$ on this good event is already known from $G$. Any closed face set of nonzero class has at least $(\min_i n_i)^2$ elements, since one orientation has odd sum on every parallel two-torus. In particular each free $C$ is exact. Also $|N_1(D_i)|\le21K$, so $|A_i|\le21K^2$ by the component condition. The difference of any two choices for this $i$ is closed of size at most $42K^2$, hence exact by (1). Select any one admissible $A_i^0$ for each component and define
$$
                       \omega_K(G)=[q+\textstyle\sum_i A_i^0].
                                                                    \tag{6}
$$
This class is independent of every choice and of all lifts. It consists of six parity readings, one on each coordinate two-torus after local corrections. It may be set arbitrarily on the excluded adjoint configurations.

## 5. Eliminating the closed sets by a finite expansion

For $U\subset U_0$, define
$$
  P_U(t)=\sum_{\mathcal C}
                  \prod_{C\in\mathcal C} t^{|C|}
                                     e^{-2b\sum_{f\in C}a_f},
$$
where the sum includes the empty collection and precisely the closed components in §4 with mutual distances greater than one. For $f\in U$ splitting according to the component containing $f$ gives
$$
     P_U=P_{U\setminus\{f\}}+
       \sum_{\substack{C\subset U,\ f\in C\\ C\ \mathrm{admissible}}}
            t^{|C|}e^{-2b\sum_{g\in C}a_g}P_{U\setminus N_1(C)} .    \tag{7}
$$
On $|t|\le e^{b/2}$ every activity in this sum has modulus at most $e^{-b|C|}$ since $a_g>31/32$. Starting from $P_\emptyset=1$, induction gives nonvanishing and
$$
                    |P_U/P_{U\setminus\{f\}}-1|\le\tfrac12 .
$$
Indeed each smaller quotient in (7) after division by $P_{U\setminus\{f\}}$ costs at most $2^{21|C|}$ by removing the neighboring sites successively. Summing over connected sets from $f$ costs at most $\sum_{l\ge1}20^{2(l-1)}e^{-bl}2^{21l}<1/2$ for $b\ge25$. Summing the analytic logs of the ratios, with value zero at $t=0$, bounds $|\log P_U(t)|$ by $|U|$ on that disk. Cauchy's estimate yields
$$
       \left|\log P_U(1)-L(U)\right|
                  \le 2|U|e^{-b(K+1)/2}\le12\xi,\qquad
       L(U)=\sum_{\ell=1}^K [t^\ell]\log P_U(t).                  \tag{8}
$$

The truncated expression $L(U)$ is local. In the formal expansion use one variable $t_f$ per face in place of $t$, multiplying each component by $\prod_{f\in C} t_f$. Coefficients supported on exactly $Y$ only need $P_Y$, by setting other variables to zero. If $Y$ is disconnected this polynomial is a product on the components of $Y$, so the log coefficient on exactly $Y$ vanishes. Therefore
$$
      L(U)=\sum_{\substack{Y\subset U\ {\rm connected}\\1\le |Y|\le K}}\ell_Y,\qquad
      \ell_Y=\sum_{Y'\subset Y}(-1)^{|Y|-|Y'|} L(Y') .
$$
All operations use finite polynomials and finite enumerations. Since distinct $N_1(A_i)$ have distance greater than $K$, no such connected $Y$ can meet two of them. Put
$$
            J_i(A_i)=
            \sum_{\substack{Y\subset U_0\ {\rm connected},\ 1\le |Y|\le K\\
                            Y\cap N_1(A_i)\ne\emptyset}}\ell_Y .
$$
Then $L(U)=L(U_0)-\sum_i J_i(A_i)$. This is why truncating the **logarithm** gives independent local sums.

The promised weight, subject to the exclusions of §4, is
$$
 w_K(G)=e^{-b\sum_f(1-a_f)+L(U_0)}
          \prod_i\left[
             \sum_{A_i\in\mathcal A_i}
                   \exp\!\left(-2b\sum_{f\in A_i}a_f-J_i(A_i)\right)
                 \right].                                         \tag{9}
$$
It uses only $a_f$ and local cube signs $dq$. To see the finite range explicitly, a forbidden rough set is witnessed by $K+1$ connected rough faces in the distance-$R$ graph, visible within distance $KR$ of one of its members. Each allowed component and its isolation can also be checked within $KR$ of a member. For an allowed component the needed neighborhoods for $A_i$, $J_i$ and the test $Y\subset U_0$ extend at most $2K+2$ further steps, including incident cube checks. One can assign equal $1/|D_i|$ powers of its bracket to the members of $D_i$. The remaining exponential factors are products on individual faces and connected sets $Y$ with their distance-one neighborhoods. Thus graph radius $16(K+1)^2$ suffices for all local factors. This is a range bound, with no claim of computational efficiency.

To prove (2) first restrict (5), or its $Z^*$ version, to good configurations. Since $-\log(1-p)\le 2p$ for $0\le p\le1/2$, the log cost is at most $24\xi$ for $Z$ and $1536\xi$ for $Z^*$. Use the decomposition in §4 and replace $P_U(1)$ by $e^{L(U)}$. The log error is at most $12\xi$ by (8) uniformly in the adjoint data and in all local choices. This is a **single** multiplicative comparison of positive sums, regardless of how many components occur. Now the independent sums give (9) exactly. For $Z$ the indicator (6) remains, and the prefactor in (5) is $8\cdot2^{-3V}$. For $Z^*$ it is $2^{-3V}$. This proves $|\log Z_{K,0}-\log Z|\le36\xi$ and $|\log Z_K-\log Z^*|\le1548\xi$. Apply (3) for the remaining comparison. In particular under the probability proportional to $w_K(G)\,dG$ the event $\omega_K=0$ has probability at least $\exp(-1584\xi)/64$, by taking the ratio $Z_{K,0}/(8Z_K)$.

## 6. Consequences for the actual two-integral difference

Use the dyadic rectangles $Q_j=(m_j n_j,n_j,n_j,n_j)$, $n_{j+1}=2n_j$, and the original reference coefficient $b$ on both. Denote by $\Delta^K_j$ the difference with $Z_K$ in both terms and by $\Delta^{K,0}_j$ the one with $Z_{K,0}$. In the notation of [the two-integral test](WILSON_DYADIC_TEST.md) we have the finite estimate
$$
 \begin{aligned}
  |\Delta^{\rm raw}_j-\Delta^K_j|
    &\le\left(\frac1{m_j}+\frac1{16m_{j+1}}\right)\log8
                 +3096\, n_j^4 e^{-b(K+1)/512},\\
  |\Delta^{\rm raw}_j-\Delta^{K,0}_j|
    &\le72\, n_j^4 e^{-b(K+1)/512}.                                \tag{10}
 \end{aligned}
$$
In particular $\Delta^K_j$ plus the first error is an upper bound on the genuine Wilson difference. Each of the two volume errors in (2) divided by its corresponding denominator gives the same term. The local factor $2^{-3V}$ cancels exactly. The $\log 8$ loss is charged **in each log** and one cannot assume the signs of the two corrections match.

Suppose $D_{\rm mesh}$ ticks per physical unit tend to infinity and $b\ge\kappa\log D_{\rm mesh}$ eventually for some fixed $\kappa>0$. Choose $K+1>2048/\kappa$. At fixed physical reference and $j$, all periods grow proportionally to $D_{\rm mesh}$, and $n_j^4 e^{-b(K+1)/512}\to0$. Thus (1) holds eventually. If the lower coefficient constant depends on a fixed reference, choose $K$ separately for that reference before taking its mesh limit. No uniform limit in simultaneous growing $j$ is used.

For $m_j=(j+1)^2$ the remaining error from $\log8$ is $o(1/j)$. Hence the strict threshold in [the improved test (1)](WILSON_DYADIC_TRANSPORT.md#1-two-sufficient-bounds) is unchanged on passing to ordered upper limits of the finite-range integral. For $m_j=j$ the error after multiplication by $j$ is at most $(1+j/[16(j+1)])\log8$ in the mesh limit. It is bounded, **not vanishing**. This preserves the sufficient condition $j\Delta_j=O(1)$, and after multiplication by $j/\log j$ the error tends to zero, preserving [test (14)](WILSON_DYADIC_TRANSPORT.md#6-a-shorter-clock-with-a-logarithmic-allowance). With (6) the entire error vanishes for each fixed $j$ before these comparisons. The conclusions about a reconstructed spectrum require the same field and pressure hypotheses as those tests.

The [finite checks](scripts/wilson_adjoint_pressure.py) exercise the counts, local factorization, signs and error constants. They supply no large-size bound on (9). The remaining adjoint integral contains the full continuous nonabelian interaction, including rough clusters through their local weights. Controlling the sign sum removes a topological ambiguity at the stated accuracy. It leaves the large-volume Wilson pressure estimate open.
