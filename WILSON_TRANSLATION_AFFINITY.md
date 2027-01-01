# A fractional moment of translated partitions bounds every moving level

27 December 2026 (New York) · Proof for review · [Integer momenta](WILSON_TIGHT_LATTICE_MOMENTA.md) · [Two lengths](WILSON_TWO_LENGTH_FOLD.md) · [Application to polynomial lengths](WILSON_POLYNOMIAL_TUBES.md)

## 1. Ordinary measurements on a tube

Use the original periodic $SU(2)$ Wilson transfer on a spatial tube with two equal lengths and one other length. The two equal axes have the same number $N$ of ticks. Measure time in any fixed units, with $n$ ticks in a unit and with $nt$ integral. Let $\Pi$ be the projection onto neutral electric character and **zero momentum along the third axis**. These are averages of center flips and translations. They commute on physical functions, since shifting a center seam is a vertex gauge change. The transverse translation by an element $a$ of $(\mathbb Z/N)^2$ is $U_a$. Put
$$
 Z_t(a)=\operatorname{Tr}(\Pi U_a T^{nt}),\qquad
 B_t=\mathbb E_a Z_t(a),\qquad F_t(a)=Z_t(a)/B_t
$$
using uniform average. These are ordinary positive partition integrals or averages of them. For example one inserts a translation and the specified seams at the time closing, using the original spatial action. Positivity follows from the Wilson kernel on configurations. Reflection of each transverse coordinate and square symmetry are preserved. $B_t$ is the trace in the fully translation-invariant neutral space. The projection and the clock in $B_{2t}$ use exactly the same spatial box and bare coefficient.

Define
$$
       A_t=(\mathbb E_a F_t(a)^{1/3})^3,\qquad
       D_t=1-B_{2t}/B_t^2,\qquad
       d_t=A_t/4-D_t .                                              \tag{1}
$$
Here $0<A_t\le1$, $0\le D_t<1$. All ratios cancel a common bulk factor or Perron normalization. In particular (1) requires no separate computation of the ground state. $A_t$ measures how much the distribution with density $F_t$ overlaps the uniform distribution of transverse translations. It is one for a uniform distribution and can be small for a highly concentrated distribution. It does not impose a bound on the maximum density.

Let $G_y$ be the gap measured from the ordinary Perron value on $\operatorname{Ran}\Pi$, removing the vacuum once. It includes arbitrary momenta on the two equal axes. Use any ordered refinement on the given fixed tube on which each bounded-energy sequence satisfies $|p|/N\to0$ for its centered transverse momentum indices, as in [the unit shift estimate](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_unit.md) or [the stronger integer lift](WILSON_TIGHT_LATTICE_MOMENTA.md). For $t$ fixed, or clocks tending to a fixed positive $t$, the conclusion is
$$
      \boxed{\displaystyle
        d=\liminf_{\rm mesh}d_t>0
          \quad\Longrightarrow\quad G_y\ge -\frac{\log(1-d)}t
                                             \ \ge\frac d t .}       \tag{2}
$$
Here $G_y$ on the right family means its lower limit over the same grids. No convergence of an individual moving eigenvector, of $F_t$ as a function, or of the full translation spectra is necessary. If the third axis is omitted from $\Pi$ by dropping its **translation** average, the proof controls nontrivial transverse characters relative to the sector with transverse momentum zero, but then the averaged trace includes all longitudinal momenta. We keep $\Pi$ as given for the application.

## 2. Two independent phases from one

For a nontrivial transverse character $p=(p_1,p_2)$ write $p'=(-p_2,p_1)$, $\chi_p(a)=\exp(2\pi i p\cdot a/N)$ and
$$
      \rho_p=\mathbb E_a F_t(a)\Re\chi_p(a).
$$
Fourier projection of the trace shows that $\rho_p$ is the ratio of the raw thermal weight in label $p$ to the zero label weight $B_t$. In particular it is nonnegative, and $\rho_{p'}=\rho_p$ by the quarter-turn symmetry of the two transverse axes. Write
$$
       W(a)=2-\Re\chi_p(a)-\Re\chi_{p'}(a).
$$
For every $\epsilon>0$, Hölder with exponents $3,3/2$ gives the **finite** inequality
$$
 \begin{aligned}
       A_t
       &=\big[\mathbb E_a ((W+\epsilon)F_t)^{1/3}
                                          (W+\epsilon)^{-1/3}\big]^3\\
       &\le [2(1-\rho_p)+\epsilon]\,
                     [\mathbb E_a (W+\epsilon)^{-1/2}]^2.           \tag{3}
 \end{aligned}
$$
The regularization matters because $W$ has zeros on every grid.

For an exact finite comparison extend $F_t$ to $\mathbb T^2$ by taking the constant value $F_t(a)$ on the square of side $1/N$ centered at $a/N$. Both the mean and the fractional moment are unchanged. The two continuous Fourier coefficients become $\rho_p s_N(p)$, with
$$
       s_N(p)=\prod_{j=1}^2 \frac{\sin(\pi p_j/N)}{\pi p_j/N}
$$
using centered representatives and value one at zero. This follows by integration over each square. Apply the continuous version of (3). The two phases under unweighted Haar measure have joint Haar law, since the integer matrix with rows $p,p'$ has determinant $p_1^2+p_2^2>0$ and thus gives a surjective torus homomorphism. On $[-1/2,1/2]^2$ one has $1-\cos(2\pi x)\ge8x^2$, so
$$
       \int\frac{dx\,dy}{\sqrt{2-\cos(2\pi x)-\cos(2\pi y)}}
          \le\frac1{\sqrt8}\int\frac{dx\,dy}{\max(|x|,|y|)}
          =\sqrt2 .
$$
Here the square of radius $b$ has area $4b^2$. The two independent phases make the singularity integrable. Taking $\epsilon\downarrow0$ proves on every finite grid
$$
                    A_t\le4(1-\rho_p s_N(p)).                      \tag{4}
$$
If $|p|/N\to0$, any common limits satisfy $A\le4(1-\rho_p^*)$.

## 3. Using the second clock

Write $w_j$ for the normalized weights $\lambda_j^{nt}/B_t$ in transverse momentum zero on $\operatorname{Ran}\Pi$, so $\sum_j w_j=1$. The vacuum has weight
$$
              w_0=\max w_j\ \ge\ \sum_j w_j^2=1-D_t.
$$
The Perron vector of the strictly positive kernel is invariant by uniqueness. A nonvacuum level of zero transverse momentum has weight at most $D_t$, with the normalization by $B_t$. A level in a nonzero transverse character $p$ has weight at most $\rho_p$ in that normalization. Dividing by $w_0$, the two upper bounds for its Perron-normalized weight $e^{-tE}$ are therefore
$$
                \frac{D_t}{1-D_t},\qquad \frac{\rho_p}{1-D_t}.
$$
On a bounded-energy subsequence with converging $A_t,D_t$ and either always zero or always nonzero momentum, write $A,D$ for the limits. If $d>0$, the first ratio has limit at most $1/3$. By (4) the second has upper limit at most
$$
                 \frac{1-A/4}{1-D}
                  =1-\frac{A/4-D}{1-D}\le1-d .
$$
Since $d\le1/4$, the first ratio is also small enough. Taking the infimum of possible limiting energies gives (2). The whole argument preceded the choice of the candidate slow label. In particular no factor counting all the labels enters (2).

## 4. A purely finite version

Let $b_j=\mathbb E_a|F_t(a+e_j)-F_t(a)|$ for the two unit shifts and put
$$
              d'_t=d_t-\frac{\pi^2}{48}(b_1^2+b_2^2).
$$
For a positive value, (2) holds at this one cutoff with $d'_t$ on its right and the actual finite gap. To see this use $\rho_p|1-e^{2\pi i p_j/N}|\le b_j$, so $4\rho_p |p_j|/N\le b_j$. If $\rho_p\ge1/2$, then
$$
        \rho_p(1-s_N(p))
           \le\frac{\pi^2}{6}\rho_p\sum_j (p_j/N)^2
           \le\frac{\pi^2}{48}\sum_j b_j^2 .
$$
The first inequality uses $1-\sin x/x\le x^2/6$ and both factors in $[0,1]$. Therefore $\rho_p\le1-A_t/4+\pi^2\sum b_j^2/48$ by (4). This also holds for $\rho_p<1/2$. Repeat §3. This finite version can be used with no prior information about the momentum of a low state.

For completeness, $b_j\to0$ if the ordinary trace has the compact earlier-clock bound and the unit-shift estimate at this fixed tube. Indeed the Fourier triangle inequality bounds $b_j$ by a sum of the Perron-normalized weights times the one-step chord. The denominator in those units is at least one. On bounded energies the chords tend to zero uniformly and the ordinary earlier clock controls the high-energy tail. This justification only concerns a fixed physical geometry in the extraction.

An ingredient still missing on large tubes is quantitative control of the fractional moment relative to $D_t$. Strict positivity of each finite Wilson integral alone gives no useful lower bound here.


## 5. Finite comparisons

[The finite controls](scripts/wilson_translation_affinity.py) use lazy walks on $(\mathbb Z/N)^2$ for $3\le N\le20$ with generator steps of one or two and a small uniform refresh. An independent two-state factor carries zero momentum. The two-step walk on even grids tests the contribution from characters at the boundary of the momentum zone. The checks use exact transition probabilities and 180- and 256-bit balls for roots and trigonometric functions. They verify (4) and the finite correction on 45,552 nonzero characters in 288 profiles, with 864 choices of the two-clock test including the extra factor. A positive finite lower bound is obtained in 199 of them. The [record](data/wilson_translation_affinity.json) gives selected rows $(N,\text{step},t,A_t,d_t',1-\rho_\text{max})$, with the last three quantities rounded down in millionths.

[The Lean comparisons](UnifiedTheory/Audit/WilsonTranslationAffinity.lean) include finite Hölder from two applications of Cauchy–Schwarz, the basic phase identities, and the transfer from the vacuum weight to a relative weight. Neither the toy tests nor those comparisons establish the Wilson input.

~~~sh
python3 -B scripts/wilson_translation_affinity.py
~~~

