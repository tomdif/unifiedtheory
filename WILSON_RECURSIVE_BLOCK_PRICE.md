# A recursive estimate for boundary-preserving block prices

28 December 2026 · Analytic argument for review · [First block bound](WILSON_BOUNDARY_COOLING.md) · [Gaussian estimate](WILSON_GAUSSIAN_SLICE_COST.md) · [Response bound](WILSON_THIRD_POWER_CHARGE.md)

## 1. A price that can be used again

Use open four-dimensional $SU(2)$ rectangles $Q$ with all sides $t$ or $t+1$, where $t$ is the minimum. Keep the boundary edges of [the first replacement](WILSON_BOUNDARY_COOLING.md#1-the-price-retained-on-a-block), meaning all internal links with at least one endpoint on the vertex boundary. Define
$$
  P_Q^+(U)=\min_{V:\,V|_\partial=U|_\partial}
     \left(S(V)+t^{-2}\sum_{e\subset Q}|U_e-V_e|^2
                       +\sum_{e\subset Q}|U_e-V_e|^4\right).
$$
All distances are quaternion chords. For every fixed $0<z<1/3$, $t\asymp\beta^z$, there exist $\lambda_z,C_z>0$ independent of $\beta$ with
$$
             \boxed{\displaystyle
          \log\mathbb E_{Q,\rm open} e^{\lambda_z\beta P_Q^+}
                                                    \le C_z t^3.}   \tag{1}
$$
The fourth powers let us pass from a small sum of finer prices to a small $\ell^4$ representative on the larger cube. They do not require an increase to a volume-order right side.

## 2. A good domain for the Gaussian comparison

Write $L=\log(2\beta)$ and $h=L^{-20}$. Suppose we have any measurable domain $\mathcal G$ in the link space such that $P_Q^+\le h$ on it. A minimizer $V$ there has $S(V)\le h$. By [the open cube gauge](WILSON_OPEN_CUBE_GAUGE.md#1-uniform-estimates-in-the-counting-norms) it has a representative with log $\ell^4$ norm $O(\sqrt h)$. In the same gauge $U$ differs by at most $h^{1/4}$ in chord $\ell^4$. Taking principal logs gives $\|x\|_4\le C h^{1/4}$ since every chord to one is small. Apply [the restoring contraction](WILSON_OPEN_CUBE_GAUGE.md#2-extension-by-a-single-layer) just through the first bound $\|a\|_4\le C\log(2t)\|x\|_4=o(1)$. Its hypothesis $\|x\|_4\log^3(2t)=o(1)$ holds. We do **not** need the original $S(U)$ to be small. Thus $\mathcal G$ is covered by the injective chart where [the Gaussian slice estimate (1)](WILSON_GAUSSIAN_SLICE_COST.md#1-domain-of-the-estimate) applies.

For an upper estimate in this chart, project $a$ to $y$ preserving the boundary as in [the first projection proof](WILSON_BOUNDARY_COOLING.md#3-which-components-are-paid-for). Write $d$ for curl, $\Pi$ for the corresponding orthogonal projection of the curl image, $A=\sqrt\beta a$ and $X=\|A\|_4$. Then on $\mathcal G$,
$$
            \beta P_Q^+\le C\big(\|\Pi dA\|_2^2+X^2\big).           \tag{2}
$$
If $\|dy\|_2$ is at most a small fixed constant, $\|y\|_4\le C\|dy\|_2$, so $e^y$ is an admissible trial, $S(e^y)\le C\|dy\|_2^2$, and both changes of links together cost at most $C(\|a\|_4^2+\|dy\|_2^2)$ by Hölder and the bounded norms. If $\|dy\|_2$ exceeds that constant, simply use $P_Q^+\le h$ and $\|\Pi d A\|_2^2=\beta\|dy\|_2^2$. This second case avoids assuming the projected field is always in the small log ball.

For sufficiently small absolute $\lambda_*>0$, the upper Jacobian bound and the [lower integral comparison](WILSON_GAUSSIAN_SLICE_COST.md#4-lower-comparison-for-the-normalizing-integral) give
$$
       \mathbb E_{Q,\rm open} 1_{\mathcal G} e^{\lambda_*\beta P_Q^+}
                                                   \le e^{C t^3}.  \tag{3}
$$
Indeed apply Cauchy–Schwarz in the Gaussian integral to the exponential of the signed action error times the chart indicator and to the exponential of the right side of (2) times $\lambda_*$. Use (1) of the Gaussian slice estimate on the first, and on the second use the rank $O(t^3)$ square integral with [the Gaussian $\ell^4$ bound (3)](WILSON_BOUNDARY_COOLING.md#2-comparison-with-a-gaussian-on-the-slice), by Cauchy–Schwarz once more. All chart and Gaussian constants needed here can be fixed at sufficiently large $\beta$ for any fixed $z<1/3$.

## 3. Passing to the next exponent

For $z<1/4$, take $\mathcal G=\{S(U)\le h\}$. We have $P_Q^+\le S(U)$ by the unchanged trial. Outside this domain, the moment with parameter $\min(\lambda_*,1/2)$ costs at most $\exp(-\beta h/2+Ct^4\log\beta)$ using the direct cap lower bound on $Z_{\rm open}$. This proves (1) in the starting range.

Assume (1) at $y$ with $0<y<z$ and $4z-1<y$. Subdivide $Q$ into smaller rectangles $Q_j$ with side lengths comparable to $s=\beta^y$ and differing by at most one. For example divide each coordinate interval as equally as possible into the same number $\lfloor t/s\rfloor$ of pieces. The smallest and largest resulting lengths differ by at most one since the original lengths are consecutive integers. Let
$$
          B=\sum_j P_{Q_j}^+(U)+\sum_{p\ {\rm internal\ to}\ Q
                 \ {\rm but\ not\ internal\ to\ a\ child}} S_p(U).
$$
Then $P_Q^+\le B$. Assemble the child minimizers, leaving the edges between children unchanged. The interchild faces are unchanged since their internal edges are on the retained boundaries. Outer boundary edges are retained as well. The coefficient of the squared changes on the parent is at most the corresponding child coefficients, and the fourth-power costs add exactly.

For some $\lambda'>0$ depending on the previous step,
$$
               \log\mathbb E_{Q,\rm open}e^{\lambda'\beta B}
                                  \le C_y (t^4/s)\log(2+\beta).    \tag{4}
$$
Here are the boundary details. Identify the same sites with a torus of the parent side lengths, including additional wrapping edges endowed with probability Haar. Dropping the wrap faces shows $Z_{\rm open}\ge Z_{\rm torus}$. Deleting wrap and interchild faces from the torus yields precisely $\prod_j Z_{Q_j,\rm open}$, since all unused link integrals are one. The number of deleted faces is $O(t^4/s)$, so [the arbitrary-period erasure estimate](WILSON_SPARSE_PRICE_ERASURE.md#1-erasure-on-arbitrary-periodic-rectangles) bounds the ratio of this product to $Z_{\rm open}$ by $\exp(C(t^4/s)\log(2+\beta))$. In the numerator of (4) the interchild face coefficients remain nonnegative for $\lambda'\le1$ and can be dropped for an upper bound. The child moments apply for $\lambda'\le\lambda_y$, with summed logarithms $O_y(t^4/s)$. This proves (4).

Use $\mathcal G=\{B\le h\}$ in (3). The remaining part at parameter $\lambda_z=\min(\lambda_*,\lambda'/2)$ costs at most
$$
           \exp\left(-\lambda'\beta h/2+C_y(t^4/s)\log(2+\beta)\right)
                                                               =o(1)
$$
by (4) and $4z-y<1$. This establishes (1) at $z$.

Starting at the interval $0<y<b_0=1/4$, each such step reaches the entire open interval below $b_{j+1}=(1+b_j)/4$. These endpoints increase to $1/3$, so every fixed exponent strictly below it takes only finitely many steps. The conclusion is for fixed exponents. It neither requires nor gives a uniform positive lower bound on $\lambda_z$ as $z\uparrow1/3$.

## 4. Why retaining an entire boundary costs surface order

For every fixed $\lambda>0$ the logarithm in (1), with $\lambda$ in place of $\lambda_z$, is at least $c\lambda t^3$ for all sufficiently large $t,\beta$. Indeed, $P_Q^+$ contains the unchanged action of all faces on the lower side of the fourth coordinate, including at least $c t^3$ faces of orientation $12$. Given all other links, one edge on such a face has a tilted spherical density with respect to Haar at most $C\beta^{3/2}$ for $\beta\ge1$. This follows from the cap bound since the tilt is at most $6\beta$. The face word is an orthogonal transform of that edge. The Haar volume of $\{1-\operatorname{Re}U\le s/\beta\}$ is at most $C(s/\beta)^{3/2}$ by the three-dimensional spherical cap volume. Choose $s>0$ small fixed so that, conditionally, $\beta S_p\ge s$ has probability at least $3/4$. Sum the resulting lower means and use Jensen. The same argument works for the original price without the fourth-power term.

This lower bound concerns the chosen boundary prescription. It does not rule out an estimate involving smoother overlap between neighboring regions.
