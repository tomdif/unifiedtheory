# An initial interval for observations of an ordinary Wilson step

31 December 2026 (New York) · Conditional proof for review · [Response integral](WILSON_POSTERIOR_RESPONSE.md) · [Replica moments](WILSON_REPLICA_MOMENTS.md) · [Longer range](WILSON_REPLICA_EXTENSION.md) · [Checks](scripts/check_wilson_posterior_window.py) · [Record](data/wilson_posterior_window.json) · [Lean](UnifiedTheory/Audit/WilsonPosteriorWindow.lean)

## 1. A power bound on the response

Use the [ordinary observation experiment](WILSON_POSTERIOR_RESPONSE.md#1-what-the-response-measures). Assume the [replica hypotheses](WILSON_REPLICA_MOMENTS.md#1-statement-and-inputs) for all the plaquette orientations used below, including the temporal ones. In particular take the periodic $SU(2)$ Wilson box of time $N$, spatial sides $2N$, $128\mid N$, $S=(2N)^3$, and keep all sectors. Use the same coefficient $b\asymp\log N$ as on the even reference cube of side $N\le n_0\le C_{\rm ref}N$. At a fixed reference index assume the central pressure, transfer and strip bounds, quantitative opposite-slab comparison S1 and the signed source bound
$$
     \log\mathbb E e^{\sum_f c_f(W_f-w)}
                \le C+C\sum_f c_f^2,\qquad \max|c_f|\le c_0
$$
on the test lattice and on boxes of side $o(N)$ on the reference, with a common deterministic $w\in[-1,1]$. The constants can depend on that reference.

On one ordinary time step put the second cut in the temporal frame of the first, writing the cuts $X,Y$ as arrays of $3S$ unit quaternions. Write $Z=X+Y$, and $O_s=\sqrt s\,Z+G$ with independent standard real Gaussian coordinates in $G$. **The entire prior stays at the original coefficient $b$.** For any gauge-invariant feature $\Phi$ of the ordinary field with values in a real separable Hilbert space and $\|\Phi\|\le1$, set
$$
    V_\Phi(s)=\mathbb E\big\|\mathbb E[\Phi\mid O_s]-\mathbb E\Phi\big\|^2 .
$$
With the [replica extension](WILSON_REPLICA_EXTENSION.md) we get
$$
  \boxed{\displaystyle
        \sup_{0\le s\le \frac12 N^{-.734}} V_\Phi(s)
                   \le N^{-.0001875+o(1)} .}                       \tag{1}
$$
The first row of the original [replica estimate](WILSON_REPLICA_MOMENTS.md) alone gives $s\le\tfrac12N^{-.74375}$ and bound $N^{-.00025+o(1)}$. Both statements are uniform in the feature, including features that depend on the mesh. Take $\Phi=\Psi(X)=H(X,\cdot)$, the unit row of the ordinary opposite-cut kernel. Then $V_\Phi(s)=\int_0^s r(v)\,dv$ by the [Gaussian differentiation identity](WILSON_POSTERIOR_RESPONSE.md). The estimate controls a shrinking interval. Section 7 states the remaining question.

A comparison with a Gaussian of matching variance would leave an exponential factor of size $\exp(O(Ss^4))$. To cancel it we change the density used in the second-moment calculation by a degree-four polynomial in the observations. The polynomial includes pairs of links at a growing spatial distance.

## 2. The first two Hermite coefficients

Let $m=(1+w)/2$, $q=s/(1+sm)$, $a=\sqrt q$, and normalize $u=O_s/\sqrt{1+sm}$. Given $Z=z$, $u$ has mean $az$ and covariance $(1-ma^2)I$. Denote standard Gaussian probability on this space by $\gamma$. Average the conditional likelihood relative to $\gamma$ over fresh independent Haar vertex frames on the first spatial slice. Denote it by $L_z(u)$. This leaves the joint law of $\Phi,u$ unchanged, since the original field is gauge invariant in law, $\Phi$ is invariant, and $Z$ transforms under the common vertex action.

Before averaging, the coefficient of $a^j$ in the density lies in the Gaussian Hermite subspace of total degree $j$. Indeed integrating the generating function $\exp(t\cdot u-|t|^2/2)$ against the conditional law gives $\exp(at\cdot z-ma^2|t|^2/2)$. This identity determines every Taylor coefficient since at each fixed order the derivative of the likelihood at zero is a polynomial. Averaging kills odd degrees by the bipartite vertex signs. Write
$$
        L_z=1+q A_z+q^2 B_z+q^3 C_z+\cdots .
$$
For fixed $z$, write $W_e=X_e\cdot Y_e$ for the temporal plaquette, and set
$$
 d_e=\frac{W_e-w}{2}=\frac{|z_e|^2}{4}-m,\qquad
 h_e(u)=\frac{|u_e|^2-4}{2}.
$$
With Gaussian inner products $\|h_e\|_2^2=2$. Haar rotation on an edge has covariance $|z_e|^2 I_4/4$. The two coefficients have the form
$$
 \begin{aligned}
 A_z &=\sum_e d_e h_e,\\
 B_z &=\sum_e b_e(z)+\sum_\square b_\square(z)
                       +\sum_{e<f} d_e d_f h_eh_f .                 \tag{2}
 \end{aligned}
$$
Here $b_e$ and $b_\square$ are polynomials in the indicated Gaussian variables with uniformly bounded coefficients depending only on $z$ there. Their Hermite degree patterns are respectively four on one edge and one on each of the four distinct edges in a spatial square.

For detail, a central sign at one vertex multiplies a term by the sign raised to the sum of its incident Hermite degrees. Only even sums survive. For total degree four the resulting multigraph is a quadrupled edge, two doubled distinct edges, or a unit square, since spatial periods exceed four. On a forest the rotated quaternions are independent conditional on their lengths, by successively integrating a leaf frame. This proves the coefficient for the two doubled edges, also when they share a vertex. The individual supports and degree patterns in (2) are orthogonal in $L^2(\gamma)$. All coefficients after frame averaging are invariant readings on the original field, since transporting the second slice uses only the temporal links incident to the edge.

For an explicit square check let $P_\square(x)$ be the real part of the cyclic quaternion product using conjugates on reversed edges. Then $b_\square(z)(u)=P_\square(z)P_\square(u)/64$. Indeed take the product of the four degree-one factors $\operatorname{Re}(\bar u_e g_i z_e\bar g_j)$ in cyclic orientations. Integrating the three non-root vertices by $\int\operatorname{Re}(A g)\operatorname{Re}(\bar g B)\,dg=\operatorname{Re}(AB)/4$ leaves the factor $4^{-3}$ times the real part of the product of the conjugated $u$ holonomy and a root conjugate of the $z$ holonomy. Averaging the root conjugate keeps only its real part. These same second moments are exact when each vertex integration uses just the four quaternion basis vectors.

## 3. Keeping nearby pairs in the comparison density

Use $C_{ef}=\mathbb E d_e d_f$ on the ordinary ring. Applying the signed source bound to a sufficiently small fixed multiple of every unit vector, at both signs, gives
$$
           \|C\|_{\rm op}+\|\mathbb E d\|_2^2=O(1).
$$
This uses the second moment around the stated reference center. No exact identity between that center and the test mean is needed. Put $R=\lceil N^{.10}\rceil$, with distances of the spatial edge roots in the maximum metric on the original $2N$ circles. In $\bar B=\mathbb E B_Z$ omit the terms $C_{ef}h_e h_f$ with distance above $R$ and call the result $P$. Then
$$
          \|\bar B\|_2^2=O(S),\qquad
          \|\bar B-P\|_2^2=O(S N^{-.070}).                          \tag{3}
$$
The first assertion follows from (2) by summing the row squares of $C$. For the second, use the [separation bound and time filter](WILSON_SEPARATED_INSERTIONS.md) at
$$
  (a_{\rm sep},d_{\rm filter},h,v,u_{\rm move},r)
             =(.002,.070,.072,.077,.084,.10).
$$
The three required margins are $.003,.003,.014$. Write $T d_e$ for the reproducing time average of stride one and width parameter the nearest odd integer to $N^{.070}$, with the prescribed order $200000p$ for the largest even $p\le N^{.002}$. Its squared coefficient sum is $O(N^{-.070})$. Different time translates are distinct temporal plaquettes. Consequently $\mathbb E|T d_e|^2=O(N^{-.070})$ by the source bound in unit directions on the test torus. For distant $f$ the separation estimate gives $|\mathbb E[(1-T)d_e\,d_f]|\le N^{-20p}$. By testing the vector $(\mathbb E[(T d_e)d_f])_f$ in unit directions, its squared norm is at most $\|C\|_{\rm op}\mathbb E|T d_e|^2$. Summing over $e$ proves (3).

Use $\mathcal E=\{\max_e|u_e|\le\log N\}$ and compare on that set with the probability
$$
 dQ_0=c^{-1}\mathbf1_{\mathcal E}\exp(q^2 P)\,d\gamma,\qquad
 c=\int_{\mathcal E}\exp(q^2 P)\,d\gamma.
$$
The omitted probability is smaller than every inverse power of $N$ under each conditional Gaussian, uniformly in the field and the stated ranges. The cutoff keeps the integrals finite for either sign of the degree-four tilt.

## 4. A uniform logarithmic expansion

For two fixed arrays $z,z'$ write
$$
 \begin{aligned}
 I(z,z')&=c\int_{\mathcal E} L_z L_{z'} e^{-q^2P}\,d\gamma,\\
 V&=\langle A_z,A_{z'}\rangle=2\sum_e d_e d'_e,\\
 D&=\langle B_z,B_{z'}\rangle-\tfrac12 V^2
        -\langle P,B_z+B_{z'}+A_zA_{z'}\rangle+\|P\|_2^2 .
 \end{aligned}
$$
This is the Gram kernel of the restricted observation densities relative to $Q_0$. Uniformly in the two arrays from ordinary steps we claim
$$
               \log I=q^2 V+q^4 D+O(N^{-.27+o(1)}).                \tag{4}
$$
For the coefficients through order eight in $a$, first ignore the cutoff when integrating the Taylor coefficients. The log of $c$ contributes $q^4\|P\|^2/2$. Orthogonality of unequal Hermite degrees gives the unweighted integral of $L_z L_{z'}$ as $1+q^2 V+q^4\langle B_z,B_{z'}\rangle$ through this order. The term $-q^2P$ in the weight pairs first with the order-$q^2$ part of $L_z L_{z'}$. The weight also contributes $q^4\|P\|^2/2$. Taking the logarithm subtracts $q^4 V^2/2$. Restoring the cutoff in these coefficient calculations costs less than every inverse power by Gaussian tails, since each of these finitely many coefficients has polynomially bounded second moment. This computation uses no untruncated exponential of the quartic.

**Control of the Taylor remainder.** Work at complex $|a|\le N^{-.040}$ with $q=a^2$. Take the Gaussian variables conditioned on $\mathcal E$, which remain independent across edges. For the second integral also use the two independent arrays of vertex Haar frames before averaging in $L_z,L_{z'}$. Each log likelihood is a sum of edge terms, each depending only on a Gaussian slot and its two frame variables. At a rotated value $\tilde z_e$ the term is
$$
    -2\log(1-ma^2)+
    \frac{2a\,u_e\cdot\tilde z_e-a^2|\tilde z_e|^2-ma^2|u_e|^2}
         {2(1-ma^2)} .
$$
Use the log branch at zero. Each sup norm is $O(|a|\log N+|a|^2\log^2 N)$. In either integral the total norm of quartic interactions incident to any one variable is bounded by
$$
   C |a|^4\log^4 N\,(1+R^{3/2})=o(1)
$$
by the row square bound for $C_{ef}$ and Cauchy–Schwarz. Indeed $4(.040)>.15$. The number of variables per interaction is bounded by a fixed $K$ even though the pairs can extend to distance $R$.

Here is the zero-free argument for these product integrals. Replace each exponential by $1+f_i$ and put $\epsilon=\max_x\sum_{i:\,x\in S_i}\|f_i\|_\infty=o(1)$ for supports $S_i$. In the expansion group chosen interactions into connected components under intersection of supports. Disjoint components have product expectations. For a fixed variable $x$ the sum of absolute weights of size-$j$ components incident to it is at most $4^{j-1}K^{j-1}\epsilon^j$. Choose an ordered rooted spanning tree starting at an interaction containing $x$. There are at most $4^{j-1}$ plane tree shapes. Each child has summed norm at most $K\epsilon$ given its parent. Allowing repetitions for this upper bound only enlarges the sum.

For a subset $U$ of the variables let $Z_U$ retain interactions supported inside $U$. Split off the component involving $x\in U$, if any. In $Z_U/Z_{U\setminus\{x\}}$ each nonempty component contributes its weight times a ratio deleting at most $Kj$ further variables. By induction from the empty set, each such ratio costs at most $2^{Kj}$ since all one-variable ratios on smaller sets are within $1/2$ of one. Summing the geometric majorant gives $O(\epsilon)<1/2$ for the current deviation too. This proves nonvanishing and an analytic logarithm bounded by $O(S)$ by summing the logs of the one-variable ratios. The Gaussian cutoff mass contributes a negligible constant.

The integrals are even in $a$ by the vertex signs. Cauchy's bound from degree ten gives
$$
      O\big(S(|a|N^{.040})^{10}\big)=O(N^{-.27})
$$
since $|a|\le N^{-.367}$ in the larger interval. Together with the cutoff error this proves (4).

## 5. Concentration and cancellation of the fourth-order term

Take two independent ordinary rings and use their steps as $z,z'$. Use either row below. The symbols $\ell,\theta$ are the probability and accuracy exponents of layer concentration and $\beta,\alpha$ those of the replica estimate.

| Estimate | $\beta$ | $\alpha$ | $\ell$ | $\theta$ |
|---|---|---|---|---|
| [Original geometry](WILSON_REPLICA_MOMENTS.md) | $.0125$ | $.001$ | $.027$ | $.040$ |
| [Extended geometry](WILSON_REPLICA_EXTENSION.md) | $.032$ | $.00075$ | $.0642$ | $.065$ |

We have
$$
   |D|\le CS\log^3 N,\qquad
   \Pr\{|D-\mathbb E D|>CS N^{-\theta}\}
                     \le C e^{-c_1 N^\ell}.                        \tag{5}
$$

To verify the form needed for (5), in $\langle B_z,B_{z'}\rangle$ the two-edge terms contribute $4\sum_{e<f} d_ed'_ed_fd'_f$. This cancels every off-diagonal term of $V^2/2$. Of the remaining terms only the inner product with $P$ has any growing support. Pairing its two-edge part against $B_z,B_{z'}$ and $A_z A_{z'}$ leaves fixed multiples of
$$
  \sum_e d_e^{(i)}\sum_{\operatorname{dist}(e,f)\le R}
                           C_{ef}d_f^{(j)},\qquad i,j\in\{1,2\},
$$
and bounded local diagonal corrections. The one-edge and square pairings use only their indicated edges by orthogonality. In particular a single-edge Hermite component of degree four cannot pair with the product of two degree-two factors on distinct edges.

For the uniform bound in (5), the band truncation of $C$ has operator norm $O(\log^3 N)$. Expand the spatial indicator in characters of the original torus. Each character of the difference conjugates $C$ by a diagonal unitary, unchanged on orientations. The absolute coefficient sum is $O(\log^3 N)$ by multiplying the three one-dimensional bounds, each given by summing the geometric progression estimate $O(\min((2R+1)/(2N),1/|j|))$ at nonzero centered frequencies $j$. Now use $\|d^{(i)}\|_2^2\le3S$.

For the probability bound in (5), each reading at a spatial root is supported within $O(R)$, is gauge invariant on both fields and has sup norm $O(1+R^{3/2})$ by the row square bound. Its $p$-norm on the reference is $O(p)$ at the required even $p$ of order $N^{.028}$ or $N^{.0656}$. In fact the inner linear sum has bounded exponential moment at both signs of a fixed sufficiently small strength by the source bound on a local box and the row square bound. The outer factor is bounded. The coefficients used here can always be those of the test torus, translated according to the same offsets on the reference. The spatial translation symmetry gives just finitely many root orientations. Thus [layer concentration](WILSON_LAYER_CONCENTRATION.md#1-the-estimate-and-the-extra-input) or the [extended layer proof](WILSON_REPLICA_EXTENSION.md#3-concentrating-the-quadratic-coefficient) applies to these readings. The respective support allowances $O(N^{.190})$ and $O(N^{.2622})$ both cover $R$. The [tensor product argument](WILSON_REPLICA_MOMENTS.md#2-independent-copies) supplies the product transfer, comparison and S1 inputs. Tiling the layer and centering at the expectation gives (5).

Independence and (2) give the exact cancellation
$$
      \mathbb E D=-\tfrac12\mathbb E V^2+
                  \|\bar B-P\|_2^2-\langle P,(\mathbb E A_Z)^2\rangle .
                                                                    \tag{6}
$$
The last term is $O(\sqrt S)$ by (3) and $\|\mathbb E d\|_2=O(1)$, since under $\gamma$ the $h_e$ are independent, mean zero and have bounded fourth moment.

## 6. Comparison with the replica kernel

On the ordinary step use
$$
    Z_{12}^{\rm time}=S^{-1/2}\sum_e(W_e-w)(W'_e-w),\qquad
    q^2 V=t Z_{12}^{\rm time},\qquad t=q^2\sqrt S/2.
$$
For $s\le\tfrac12 N^{-3/4+\beta/2}$ we have $2t\le N^\beta$. Write $M(t)=\mathbb E e^{q^2 V}$ and $K_t=e^{q^2 V}/M(t)$. The replica estimates in the table give
$$
    \log M(t)=q^4\mathbb E V^2/2+O(N^{-\alpha+o(1)}),\qquad
    \|K_t-\Pi\|_{\rm op}\le N^{-\alpha/4+o(1)}.                     \tag{7}
$$
Here $\Pi$ is projection onto constants on the ordinary ring space. To check the change from spatial to temporal plaquettes, use the original temporal plaquette on each independent full field, before transporting the second cut. Every translated set of spatial roots and different time shifts gives distinct plaquettes with the same orientation labels. The bipartite conditional source proof is therefore identical. Each reading is gauge invariant within one tick. Time reflection sends step $j$ to $-1-j$ and is covered by the even and odd decomposition for arbitrary local readings. The support enlargement by one tick fits the same filter, spatial separation, and strip bounds. The four-cycle cancellation uses only the second moment matrix and mean bounds from §3. This proves (7) with the very same exponents on independent ordinary rings.

On the good set in (5), (3)–(7) give
$$
   \log(I/K_t)=O\left(N^{-\alpha+o(1)}
        +N^{2\beta-\theta}+N^{2\beta-.070}+N^{2\beta-3/2}
        +N^{-.27+o(1)}\right)=O(N^{-\alpha+o(1)}).
$$
On the exceptional set use $I\le e^{q^2V}\exp(C N^{2\beta}\log^3 N)$ from (4)–(5). Cauchy–Schwarz at $2t$ costs at most $\exp(O(1+N^{2\beta}))$ by (7) and the bounded second moment of the normalized overlap. Since $2\beta<\ell$ in each row, the exceptional contributions for $I$ and $K_t$ decay faster than all powers. Consequently
$$
                 \mathbb E |I-K_t|\le N^{-\alpha+o(1)}.              \tag{8}
$$

Write $p$ for the ordinary output density restricted to $\mathcal E$ relative to $Q_0$. Write $B_{\rm out}$ for the corresponding density weighted by $\Phi-\mathbb E\Phi$. Using a pair of independent fields in these squared integrals gives
$$
 \begin{aligned}
    \int (p-1)^2dQ_0 &\le N^{-\alpha+o(1)},\\
    \int \|B_{\rm out}\|^2dQ_0 &\le N^{-\alpha/4+o(1)} .
 \end{aligned}
$$
Indeed $\int p^2=\mathbb E I$ and $\int p$ misses only the cutoff tail. The second integral contracts $I$ with the inner product of the two centered features. Replacing $I$ by $K_t$ costs at most four times (8). The constant projection then cancels, and (7) applies coordinate by coordinate with summed variances at most one.

On $p\ge1/2$ the integral of $\|B_{\rm out}\|^2/p$ costs at most twice the second bound. On $p<1/2$ its integrand is at most $4p\le8(p-1)^2$. Outside $\mathcal E$ bound the squared prediction by four and use the Gaussian tail. The resulting bound on $V_\Phi$ proves (1).

## 7. What remains

For the ordinary experiment let $s_-=\tfrac12 N^{-.734}$ and $s_+=b-cb\sqrt{\log N/S}$ with $0<c<1/\sqrt3$. Use the same $r$ and the same bounded $\Psi$ as in §1. By (1) and the [upper-end recovery estimate](WILSON_POSTERIOR_RESPONSE.md),
$$
  \int_{s_-}^{s_+} r(s)\,ds
       = 1-\frac{\langle v,Q^Nv\rangle}{z(N)}+o(1)
       \ge \frac{z(N)-1}{z(N)}-o(1).
$$
Here $Q$ is the ordinary transfer in Perron units, $z(N)=\operatorname{Tr} Q^N$, and $v$ is the square root of the ordinary slice density. A **mesh upper limit of $.09362$** on this remaining nonnegative integral would suffice for the [trace row $.10330$](WILSON_JOINT_SHIFT_MOMENTS.md#1-four-finite-implications). It is open. The estimate through $s_-$ gives no bound at a fixed positive strength. The [nonlocal parity model](WILSON_POSTERIOR_PARITY.md) explains a limitation of estimates using only susceptibility and the trace. Further [continuum assumptions](WILSON_CONTINUUM_AUDIT.md) apply even if a trace row succeeds.

## 8. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_posterior_window.py | diff -u data/wilson_posterior_window.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_posterior_window.py --lean
~~~

The rational replay includes both power schedules and 36 small models of correlated squared lengths with independent quaternion directions on trees. These check the Gram and tilted coefficients, including nonzero second-order means and truncation of pairs. The separate square contraction tests cover 64 pairs with every orientation pattern and 256 basis words. The Lean replay checks 576 named deductions in 40 files, including 13 finite deductions here. The analytic, probabilistic and limiting parts are written arguments for review.
