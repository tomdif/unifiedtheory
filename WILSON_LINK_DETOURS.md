# Spatial link detours with the normalization retained

26 December 2026 (New York) · Proof for review · [Interval verifier](scripts/wilson_link_detours.py) · [Integer verifier](scripts/wilson_link_detours.cpp)

## 1. Which term is being bounded

Consider the magnetic matrix of the [twelve polygon orbits](WILSON_LOOP_ORBITS.md#3-the-empty-coordinate-matrix) for $SU(2)$ at $b=1.020$ on the spatial $6^3$ torus. The twelve orbits contain 864 skew hexagons and 44712 neutral octagons. We will improve the estimate of $\langle h,K_0 h\rangle/z$ in the [combined test](WILSON_UNUSED_SIDES.md#5-one-sufficient-remainder-for-all-the-selected-graphs). This is one of several terms in a sufficient fixed-coupling test.

The interest here is that one can change a loop many times **inside the same integral**. There is a positive expansion which keeps an independent scalar in $[0,1]$ for each step. The scalars affect both future coefficients and the final partition function. Both effects are useful.

For a matrix entry apply exactly the deletion of linear factors and positive mixture from the orbit proof. Fix all the mixing variables. With $c=1+4u^6$, the normalization price is at most $c^{-(l_i+l_j)/2}$ where $l_i$ is the number of faces meeting a polygon of orbit $i$. Inside the expectation each face $p$ now carries
$$
                \exp(\beta_p\tau(Q_p U_p)),\quad
 r_0=b-2\delta\le\beta_p\le b+(2-d_p)\delta\le s=b+2\delta .
$$
Here $\tau$ is the half trace, $Q_p$ is a fixed unit quaternion, $\delta=.0141$, and $d_p$ counts how many of the **original two polygons** meet that face. A cyclic placement of the rotation is fixed once and for all. Use the posterior probability on mixing variables only after obtaining bounds independent of them.

## 2. One link, four choices

In the two words being traced, choose a spatial link $e$ occurring exactly once. In that orientation write $x$ for its quaternion. The entire dependence of the exponential on $x$ is $\exp(x\cdot H)$ with $H=\sum_{p\ni e} a_p D_p$, where $a_p$ is the current coefficient. Each $D_p$ is a unit quaternion, the other three links of $p$ in the appropriate order and orientation with the rotation included. Put
$$
 Z(r)=\int_{S^3} e^{r x_0}\,dx
     =\sum_{j\ge0}\frac{(r^2/4)^j}{j!(j+1)!}.
$$
Termwise differentiation and radial symmetry give the exact identity
$$
          \int x e^{x\cdot H}\,dx
            =\frac H4\int_0^1 4t^3 Z(t|H|)\,dt.                 \tag{1}
$$
It also holds at $H=0$. Inversion and multiplication by fixed quaternions are real linear.

Thus branch on $p\ni e$ with factor $a_p/4$, substitute $D_p$ for $x$, and reinsert $x$ with **all four** incident coefficients multiplied by $t$. Integrate $t$ against $4t^3\,dt$. This is an identity of unnormalized integrals. The denominator remains the original partition function. The resulting words are allowed to contain fixed rotations, repetitions and reversals.

Keep two sets $A,C$ of links occurring once and at least twice. In branch $p$ replace them by
$$
         (A\triangle p)\setminus C,\qquad C\cup((A\cap p)\setminus\{e\}).
$$
There is no simplification of a word, even when the new occurrences could cancel. A policy may use the earlier link and face choices and may stop at any finite depth. The choices below are independent of both the integration variables and the scalars $t$.

## 3. A terminal bound for an arbitrary history

A terminal branch has coefficients $a_p=\beta_p\prod_{i:e_i\in p} t_i$. Fix the exterior of $A$ including $C$. Put $n_j=\#\{p:|A\cap p|=j\}$. For each of the eight rows of the [spatial-link dilation](WILSON_LINK_DILATION.md#3-decoupling-all-active-links), the conditional signed integration on $A$ gives an absolute bound of the following form after integration of the exterior and division by the original partition function:
$$
          4 W^{|A|} f^{n_2}g^{n_3}h^{n_4}
             \frac{\mathcal Z(\widetilde a)}
                  {\mathcal Z(\widetilde\beta)}.                   \tag{2}
$$
Here $\mathcal Z$ integrates the spatial links with the same rotations throughout. A tilde multiplies a coefficient by $B_j(s)/s$ according to the number $j$ of active sides, using 1 for $j=0$. All $\widetilde\beta_p$ lie in $[r_0,1.45]$.

To verify this, keep the scalar argument for the fundamental degree of [the orbit calculation](WILSON_LOOP_ORBITS.md#3-the-empty-coordinate-matrix), with the following choices.

* One active variable uses a linear field. With two active variables the interaction is $a_p x\cdot O y$. In addition to the common Gaussian with variance $a_p$ per coordinate add independent noises of variance $s-a_p$ on the two links. The constant in the decoupling exponent is now $-s$. After dilation by $\ell$ and reintegration the constant cost is $s(\ell^2-1)$ and the coupling is exactly $a_p\ell^2$. The two variables still depend on a single independent group of noises for this face.
* With three or four active variables perform the split at $a_p$, and in the term multiplying the first Gaussian length use the upper coefficient at $s$. In the notation of the dilation this gives $z_j=1-t(s)/R$. Completing the square gives $a_p\ell^j/z_j$, with log constant bounded by $C_j(s)$ since the coefficient of $a_p$ in the remaining constant is nonnegative. This choice of $z_j$ matters for retaining the scalar history.
* After radial integration each trace has absolute value at most two apart from the scalar factors, even with the fixed matrices and repeated links. Restore the links and condition as in the orbit proof. For $i$ incident two-variable faces the covariance of the sum of their Gaussian fields on a link is $is\,I_4$. Use $D(is)$ in the spatial Cauchy–Schwarz estimate. No temporal field is present.
* For the ratio $\mathcal Z(\widetilde\beta)/\mathcal Z(\beta)$ interpolate from the **unattenuated** coefficients. Raise each by the same increment until its target is reached. Use the pressure bound of the orbit calculation with $S=s+x$ at increment $x$, and 32 right endpoints between each two successive increments $0,B_1(s)-s,\ldots,B_4(s)-s$. The target increases for type $j$ are at most $B_j(s)-s$. Add $C_j(s)$ once. The resulting prices $W,f,g,h$ are computed as in that calculation, with the stated covariance.

Multiplying the two partition ratios proves (2). It is also possible to use just $4\mathcal Z(a)/\mathcal Z(\beta)$ without dilation. This gives the cap by one on the product of prices below, since the next estimate is uniform in the chosen dilation, including no dilation. At the root alone we can take the original orbit price as an additional option. The upper coefficient $b+\delta$ of that price need not hold on a face newly reached by detours.

## 4. Restoring the incident coefficients

Number the chosen links in order. Let $b_i$ be the number of faces incident to $e_i$ which were not incident to an earlier chosen link. A chosen link need not be new. Define
$$
 A_d=\tfrac{21}{40}d,\quad
 P_d(t)=1+\tfrac{A_d}8 t^2+\tfrac{A_d^2}{192}t^4+\tfrac{A_d^3}{9216}t^6 .
$$
For every history,
$$
           \frac{\mathcal Z(\widetilde a)}
                {\mathcal Z(\widetilde\beta)}
       \le \prod_i\frac{P_{b_i}(t_i)}{P_{b_i}(1)}.                   \tag{3}
$$

Restore the scalars in **reverse** order. At step $i$ put all four incident coefficients at their values with $t_i$ removed, denoting these by $h_p$. Earlier attenuations are still present. In particular at least $d=b_i$ of the $h_p$ are at least $r_0$. Delete the four faces and write $\mathbb E_0$ for the remaining probability. By integrating the central link the ratio for this step is exactly
$$
           \frac{\mathbb E_0 Z(t_i|H|)}{\mathbb E_0 Z(|H|)},\qquad
                 H=\sum_{p\ni e_i} h_p D_p .
$$
Among the four three-link detours take their four middle links, each parallel to the central link. No two are on a common face, since their transverse positions are different signed neighbors of the central position on the six-torus. Each occurs just in its own detour. Given all other links they are independent, each with at most three incident interactions of magnitude at most 1.45. Therefore each unit $D_p$ has conditional mean of norm at most $c_1(4.35)$. Independence and the squared norm of the conditional mean of the sum give
$$
        \mathbb E_0|H|^2\ge
        (1-c_1(4.35)^2)\sum h_p^2\ge A_d .
$$
This includes cases where some other coefficients vanish.

For $X=|H|^2$ and $j\ge0$ one has $\mathbb E_0 X^{j+1}\ge \mathbb E_0 X\,\mathbb E_0 X^j$ by averaging $(X-X')(X^j-X'^j)\ge0$ on two copies. For $d>0$ the coefficient ratios in $\mathbb E_0 Z(t\sqrt X)$ to $P_d(t)$ are thus nondecreasing through degree six. The higher terms can only lower the normalized value at $0\le t\le1$. Indeed for indices $i<j$ among the first four, the contribution to the cross-multiplied difference with the larger side first is
$$
       (p_i z_j-p_j z_i)(t^{2i}-t^{2j})\ge0 ,
$$
where $p_i,z_i$ denote the respective coefficients of $P_d$ and the expectation. For higher $j$ put $p_j=0$. All series converge absolutely. For $d=0$ monotonicity of $Z$ suffices. This proves (3).

## 5. Integrating the history

Set
$$
 I(d,m)=\int_0^1 4t^{3+m}\frac{P_d(t)}{P_d(1)}\,dt .
$$
Compute this rational number by replacing each monomial $t^{2j}$ of $P_d$ by $4/(4+m+2j)$ and dividing by $P_d(1)$. At a terminal branch the cost from the history, besides the terminal price and the factor four in (2), is at most
$$
         \prod_i \frac{b+(2-d_{p_i})\delta}{4}
                  \prod_i I(b_i,m_i),                               \tag{4}
$$
where $m_i$ counts later chosen faces containing $e_i$. In fact before integrating, these later choices each use one extra factor $t_i$ in (1). There is just one scalar per step. In particular a later use of the same link as a chosen link creates a **new** scalar.

For a new choice $e,p$ multiply the current bound in (4) by
$$
         \frac{b+(2-d_p)\delta}{4} I(b_{\rm new},0)
          \prod_{i:e_i\in p}\frac{I(b_i,m_i+1)}{I(b_i,m_i)} .        \tag{5}
$$
Increment those old counts and store the new link with count zero. The ratios in (5) are taken between **exact** rational envelope integrals. No comparison of two upper bounds for actual partition functions is involved. Products of these ratios telescope on each path. This also explains why it is valid to take the cheaper of stopping at a node and summing the four continuations with (5). Both options bound the integrated contribution from that node after division by its common positive history price. One can equivalently choose an entire finite tree and use (4) leaf by leaf.

## 6. Integer comparison

Use the twelve representatives and all the columns of the orbit proof. For each unordered pair of orbits take the smaller orbit as the row, breaking ties by index. In the column use the stabilizer of that row under signed axis permutations and translations. The translation of the origin must be a vertex of the row. The verifier constructs these permutations on links, checks their order by the full orbit sizes, and partitions the column accordingly. Bounds on a representative can be transported to the entire orbit of pairs, as the original integral has these symmetries. This does not require that the policy break ties equivariantly. Reversing a block multiplies its per-row absolute sum by the size of the old row orbit divided by that of the old column orbit. This follows by summing over the full block and using symmetry of the original matrix.

In each of the resulting 116742 cases the integer code picks a link in $A$ by a score depending on the numbers of active and repeated links in its incident faces and their previous uses. Any such choice is valid. Store the product of terminal prices and the branch estimates in units $10^{-12}$. Start the product at one, apply all factors $W$ first, then $f,g,h$, rounding each multiplication up. Once the decreasing factors have all been applied, stop early if the remaining nondecreasing factors cannot improve the current price. Use the cap one throughout. For (5) use $10^{-6}$ units rounding every individual factor up and multiplying upwards. The leading face factor in those units is exactly $262050-3525d_p$. Sum four products before dividing upwards by $10^6$. A branch can stop summing when this would already reach the stopping price. The largest possible sum is $4\cdot10^{18}<2^{64}$ and the terminal price multiplications use unsigned 128-bit products.

For each block multiply the resulting column sum by $4c^{-(l_i+l_j)/2}u^{|\gamma_j|}/.97796^2$ and round up in units $10^{-10}$. Here the factor four restores the two trace bounds in (2), and the remaining factors are precisely those of the orbit comparison. The resulting matrix admits a positive integer test vector by the weighted Schur argument there.

## 7. Seven-step result and comparison

The [record](data/wilson_link_detours.json) gives the matrix, test vector and price table. At depth seven the largest certified ratio is at most $.0135904635$. Thus
$$
                \langle h,K_0 h\rangle \le .01360\,z .
$$
The original estimate was $.03215\,z$. Reuse the gains, square caps and sign weights of the [previous comparison](WILSON_UNUSED_SIDES.md#5-one-sufficient-remainder-for-all-the-selected-graphs). For the same uncharged raw trace $B_{\rm mixed}$ the new implication is
$$
 \boxed{B_{\rm mixed}(|k|<200)\le .02327\quad\Longrightarrow\quad
 U(4;6^3)<.01030\quad\Longrightarrow\quad g_{\rm lattice}\ge .0102.}
$$
The first estimate is open. Its normalized allowance is $.01391$. This concerns $b=1.020$ on the lattice. A continuum construction and physical mass bound remain separate problems.

Here are the details in the notation of the [cubic calculation](WILSON_EIGENVALUE_BUDGET.md#5-how-a-given-square-degree-contributes). Take
$$
      (p,q,r,t_Y,m)=(.000549,.006569,.002349,.011239,.12831).
$$
Insert $K_0$ after degree two, then $J_0$ and $Y_0$ in this order after degree four. Use slope $.15$ after degree eight. The verifier checks the slope ordering through 648 and $X^3\le Y,\ H^3\le Y+m(H-X)$ at the thirteen vertices with $H=.31858$. Use $x=.003045/3$, $y=.004792$. The derivative test is $2(x+y)+.000454+.031/1.67219<m$. Under the hypothesis a failure would imply
$$
\begin{aligned}
 .01030\le{}&p\cdot.191773+q\cdot.034859+(m-q)\cdot.007890\\
       &+r\cdot.04667+(m-r)\cdot.005960+t_Y\cdot.012044+(m-t_Y)\cdot.002065\\
       &+m\left(.00146+.003352+.007614+.033393+
                        \frac{.02327+.000876}{1.67219}\right)
        +3x^2+2xy+y^2 <.01030 .
\end{aligned}
$$

~~~sh
python3 -B scripts/wilson_link_detours.py
~~~

The seven-step run visited 1911754595 terminal nodes at maximum depth. Interval prices and Schur checks agree at 160 and 256 bits. The [Lean checks](UnifiedTheory/Audit/WilsonLinkDetours.lean) cover the finite coefficient comparison, auxiliary algebra, the twelve Schur rows, vertex checks and final scalar inequality. The integral estimates, geometry and tree evaluation are separate arguments.
