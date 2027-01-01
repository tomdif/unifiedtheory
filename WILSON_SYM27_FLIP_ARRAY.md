# A smaller flip threshold and an array forcing rough plaquettes

24 December 2026 AST · Integer witness and proof for review · [Two stars](WILSON_SYM27_FLIP.md) · [Local stability](WILSON_SYM27_FLIP_LOCAL.md)

## 1. A finite rational improvement

Use the same pin action $\mathcal S_\alpha=E+\alpha P$ as in (1) of the two-star calculation. Each coarse period is at least three. For a single negative target the threshold of §4 there satisfies
$$
              0<\alpha_{\rm g}<9.397,\qquad
                  \inf\mathcal S_{18}<19.827.                       \tag{1}
$$
The identity has action $36$ at $18$ and is locally stable through $18.3$. These are bounds on the actual variational problem. The alternative below need not attain the infimum.

The [2000 integers](data/wilson_sym27_flip_patch.json) list the positive fine links internal to the vertex box $[-1,3]\times[-2,2]^3$ in lexicographic order of starting vertex and axis, with axis zero along the flip. For an entry $q$ use the unit quaternion
$$
         U=\frac{2000^2-q^2+4000 q n}{2000^2+q^2}
$$
where $n$ is a common unit imaginary quaternion. All other links are identity. There are 1396 nonzero entries. The search used commuting phases, initialized from the two stars, with a quadratic penalty on the distance of the unnormalized flipped mean from a small negative real number. Neither optimization accuracy nor convergence of the search enters the check.

[Verification script](scripts/wilson_sym27_flip_patch.py) · [All 16 checks](data/wilson_sym27_flip_patch_bounds.json). Run `python3 -B scripts/wilson_sym27_flip_patch.py` with the standard library. It reconstructs the fine products as rational complex numbers, verifies unit norm and sums all 79 paths at each potentially affected base. For output mean $a+nb$ with $n^2=-1$, after multiplying by the central target sign, $a>0$ in every case. The check rounds $a/\sqrt{a^2+b^2}$ down in units of $10^{-14}$ by integer square root. It verifies
$$
 \begin{split}
 E&\le17.66578402155302,\quad
       P\le0.12004544698464,\qquad
       E/(2-P)\le 9.39692078897223,\\
 \mathcal S_{18}&\le19.82660206727654,\qquad
          M_e<-1/2000\ \text{real},\qquad \Re M_f>1/2\quad(f\ne e).
 \end{split}                                                        \tag{2}
$$
The ratio uses the exact fine cost and the upper bound on the pin cost. These rational tests give (1) and an improved interval of coexistence of local stability with global suboptimality.

To check size coverage, in any direction transverse to a path its base coordinate must be within one of the fine box interval for that path to meet the patch. In the longitudinal direction the interval of possible bases extends from two before the lower endpoint up to the upper endpoint. Each such interval has diameter at most six, and only even bases occur. The possible bases of affected fine plaquettes have diameter at most five. Thus in any coordinate of fine period at least eight no two different candidate bases can be identified, nor can a path meet two distinct translates along that coordinate. Period six is checked with explicit reduction modulo the period, including all path products after folding. Hence it suffices to test coarse periods three and four independently in all four coordinates. The same reasoning works with some axes infinite.

## 2. A positive density of flips

Take all coarse periods to be multiples of four. For every coarse site with all coordinates divisible by four reverse the target sign in direction zero. Let $N$ be the number of reversals. There are $256N$ coarse sites and $4096N$ fine sites. The patch in §1 repeats with period eight in fine coordinates. There is no overlap of affected base sets between translates. Its action at penalty $18$ is less than $19.827 N$. The identity has action $36 N$.

The identity remains **locally stable**. In (2) of the local certificate translate the same unwrapped witness separately for every reversal. The fine-face supports have coordinate diameters at most six and the coarse-link supports at most three. Thus for distinct translated witnesses their supports of either type are disjoint. Cauchy-Schwarz in each support and summation gives
$$
    2\alpha\sum_{\text{reversals }e}|(PA)_e|^2
          \le \ell_\alpha \big(\|DA\|^2+\alpha\|PA\|^2\big)
$$
using the **linear map** $P$ of the Hessian calculation on this line. The unwrapped bound $\ell_{18.3}\le0.9994085511$ holds uniformly in $N$. The positive direction result on a gauge slice follows exactly as for one reversal.

## 3. A uniform probability estimate at large bare coefficient

Let $\mu$ be the full fine conditional probability measure with weight $\exp(-b_0\mathcal S_{18})$ relative to product Haar. The target and penalty are fixed as in §2. We have the elementary bound
$$
    \Pr_\mu\{\mathcal S_{18}\ge21N\}\le
                    \exp[(1\,220\,000-b_0)N].                       \tag{3}
$$
Indeed take a chord ball of radius $\delta=10^{-10}$ on each fine link about the periodic competitor. A product of $k$ links changes by at most $k\delta$, by telescoping and isometry. A path here has length at most eight, so the mean changes by at most $8\delta$. Normalization changes it from its old unit direction by at most $16\delta/|M|$ by the triangle inequality. In view of (2) the action increase per reversal is at most
$$
          24576\cdot4\delta+1024\cdot18\cdot32000\delta<0.06 .
$$
Thus the balls have action below $20N$. Each has Haar probability at least $10^{-32}$ by integrating $(2/\pi)\sin^2\theta$ for $0\le\theta\le\delta$ and using $\sin\theta\ge2\theta/\pi$. The product is at least $\exp(-1\,220\,000N)$ for the $16384 N$ links. Restrict the denominator to this set and use Haar probability at most one in the numerator. This proves (3). The numerical onset in (3) is deliberately crude.

## 4. Roughness cannot be removed at this prescribed target

For a flipped link use the six coarse three-link staples and the flipped edge itself. Take the local set of fine plaquettes consisting of the four fine squares of each of the six coarse squares and the strips between the straight double links and each offset path used on any of these edges. Each strip translates the double link by at most three signed transverse steps and has at most six fine plaquettes. These sets use vertices in $[-1,3]\times[-3,3]^3$ relative to the flip in fine units. Indeed the coarse squares use longitudinal coordinates zero and two and only one additional axis, with other displacements at most one. The sets for distinct flips are disjoint. The coarse edge sets are disjoint as well.

Call a set good if every such plaquette has chord from the identity at most $1/200$. On it each path differs from the straight product by at most $6/200$ by moving it through the strip, with any surrounding transports unitary. The polar output differs from the straight product by at most $12/200$. Comparing the flipped edge with each alternate product $C_j$ of three coarse outputs gives
$$
                         |B_e-C_j|\le(4\cdot12+4)/200=52/200 .
$$
As in the flat-field comparison in §4 of the two-star note,
$1-\Re C_j\le 3\sum_{f\in j}(1-\Re B_f)$. Average this over the six disjoint staples. Therefore the pin cost on the coarse edge set, including the reversed link, is at least $2-52/200=1.74$.

On $\mathcal S_{18}<21N$ the fraction of good sets is at most $21/(18\cdot1.74)<0.68$. It follows that
$$
   \Pr_\mu\{\#\{p:|U_p-1|>1/200\}\le0.32 N\}
       \le \exp[(1\,220\,000-b_0)N].                               \tag{4}
$$
This is a volume-uniform obstruction to approximating the fine conditional measure by globally regular fields **at all prescribed targets**. It concerns the specified one-step polar map. The target array itself can be extremely unlikely in the joint Wilson measure. A proof retaining the rough marks or imposing estimates only in probability over the target is a different problem.
