# A lower matrix bound in Appell coordinates for Wilson plaquette polynomials

27 December 2026 · Proof for review · [Spacetime derivative estimate](WILSON_SPACETIME_DERIVATIVE_BUDGET.md) · [Time bands](WILSON_JOINT_CUMULANT_BANDS.md)

## 1. An unconditional bound from below

Use the ordinary four-dimensional $SU(2)$ Wilson face list $t_f=(1+b)(1-\operatorname{Re}U_f)$ on any finite set of distinct faces $\mathcal F$ as in [the spacetime proof](WILSON_SPACETIME_DERIVATIVE_BUDGET.md#1-claim), and $\mathcal O$ all links outside the union of those faces. Write $L=\mathbb R^{\mathcal F}$ with counting norm. Define symmetric Appell tensors $A_j(t)$ of this **actual joint probability** by the formal series
$$
     \frac{\exp\langle z,t\rangle}{\mathbb E\exp\langle z,t\rangle}
              =\sum_{j\ge0}\frac1{j!}\langle z^{\otimes j},A_j(t)\rangle .
                                                                         \tag{1}
$$
Subsets of the slots give exactly the corresponding tensors for their marginal. Translation and reflection carry these arrays to those of the transformed lists. The definition uses formal derivatives at zero and needs no uniform analyticity radius.

Every centered polynomial $g$ of degree at most $m$ in this list has a unique expansion
$$
             g=\sum_{j=1}^m c_j:A_j(t),\qquad
                 c_j=\frac1{j!}\mathbb E\nabla_t^j g,                 \tag{2}
$$
where $c_j$ is a symmetric tensor with the Euclidean norm on **ordered** lists of indices, allowing repetitions, and $:$ is bilinear contraction. Indeed (1) has the monic leading tensor $t^{\otimes j}$ and expectation zero in positive orders. Take the derivatives of (1) in the scalar variables $t$ and then expectation, obtaining $z^{\otimes j}$ for derivative order $j$. Comparing coefficients proves (2), first as a polynomial identity and then in probability by the independence from polynomial relations in [the derivative proof](WILSON_SPACETIME_DERIVATIVE_BUDGET.md). Complex coefficients are allowed.

Then
$$
    \boxed{\displaystyle
       \sum_{j=1}^m (j!)^2 [C(1+m)]^{-Cj}\|c_j\|_2^2
                        \le \mathbb E\operatorname{Var}(g\mid\mathcal O).} \tag{3}
$$
To see this use Jensen on the expectation in (2), and (1) of the spacetime proof. Increase the numerical constant to give a factor at most $2^{-j}$ in each order and sum the geometric series. The same assertion holds on a single spatial cut with $\mathcal O$ all links outside the cut, by [the spatial estimate](WILSON_PLAQUETTE_DERIVATIVE_BUDGET.md). The matrix bound applies after projecting off all exterior predictions. It holds in arbitrary dimension of the coefficient space with the cost determined only by $m$.

## 2. The operator needed from above

For $a,b'\ge1$ write $T_{a b'}$ for the matrix of **joint cumulants**, with $a$ ordered face indices on one side and $b'$ on the other. Its entry is the derivative at zero of
$$
                     \log\mathbb E e^{\langle z,t\rangle}
$$
along the $a+b'$ indicated coordinate directions, with no division by factorials. The symbol $b'$ is a degree. It does not denote the Wilson coefficient. Write $G_{a b'}=\mathbb E[A_a(t) A_{b'}(t)^{\mathsf T}]$ for the corresponding moment matrix. Both are maps between full ordered tensor powers. Their norms are unchanged upon restricting to symmetric tensors on each side. Put
$$
       K_m=\max\big(1,\max_{a,b'\le m}\|T_{a b'}\|_{\rm op}\big),
       \quad U_m=\max\big(1,\max_{j\le m}\|G_{jj}\|_{\rm op}\big) ,
$$
where all degrees in maxima start at one. Then
$$
                U_m\le(2m)^{2m}K_m^m,\qquad
                K_m\le(2m)^{2m}m!\,U_m^m .                           \tag{4}
$$

Indeed the generating series of $G$ is
$$
    \mathbb E\frac{e^{\langle z+w,t\rangle}}
                     {(\mathbb E e^{\langle z,t\rangle})
                      (\mathbb E e^{\langle w,t\rangle})}
       =\exp\left(\Psi(z+w)-\Psi(z)-\Psi(w)\right),\quad
                 \Psi(z)=\log\mathbb E e^{\langle z,t\rangle}.
$$
Differentiate by the list on each side at zero. The result is a sum over all partitions of the labeled $a+b'$ positions for which every block touches **both** lists. Each term is a tensor product of $T_{cd}$ over the blocks, composed with a permutation on either side. There is no internal contraction or summed index. Its norm is bounded by the product of the block norms, at most $K_m^{\min(a,b')}$. The number of partitions is at most $(2m)^{2m}$. This proves the first inequality and also gives the sharper bound using the actual products. Taking the logarithm gives the reverse formula with $G$ in the products and coefficient $(-1)^{r-1}(r-1)!$ for $r$ blocks. This coefficient follows by expanding $\log(1+x)$ and counting the $r!$ orders of the blocks. Each $\|G_{cd}\|\le\sqrt{\|G_{cc}\|\|G_{dd}\|}$ by Cauchy, proving the second inequality. Labeled positions implement repeated indices correctly.

In particular, with $m$ fixed, boundedness of either collection uniformly in volume and cutoff is equivalent to boundedness of the other. The transfer of the norm uses no additional dimension factor. The matrix identity gives the conditional comparison
$$
           \operatorname{Var} g\le
                 [C(1+m)]^{Cm} U_m\,\mathbb E\operatorname{Var}(g\mid\mathcal O),
                                                                        \tag{5}
$$
by $\operatorname{Var}g\le m U_m\sum_j\|c_j\|^2$ and (3). Formula (5) is an inequality at each lattice. A bound on $U_m$ at all parameters does not follow from the proof of (3).

## 3. The first nonlinear case

Write $T_{11}=C$ for this paragraph. Then
$$
        A_2=(t-\mathbb E t)^{\otimes 2}-C,\qquad
        G_{22}=T_{22}+(I+\mathrm{swap})(C\otimes C).
$$
In particular, if $\|C\|$ stays bounded, the only further upper bound for degree two in (5) is the **fourth cumulant flattened two indices against two**. One only needs an upper bound on its quadratic form since $G_{22}\succeq0$ bounds its negative part by $2\|C\|^2$. Unlike a test on squares of individual linear statistics, the matrix test allows coefficient tensors of growing rank. The earlier [linear comparison](WILSON_PLAQUETTE_LIMIT.md#1-statement-and-inputs) supplies the covariance input on its prescribed cubes under the assumptions there. It does not establish the fourth cumulant bound.
