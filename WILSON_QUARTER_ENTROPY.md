# A classical upper bound on thermal entropy from four cuts

27 December 2026 (New York) · Analytic argument for review · [Transfer convention](WILSON_CUT_PARTITIONS.md) · [Information comparison V26–28](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/information.md#4-iteration-and-a-bound-on-the-trace) · [Thermal tails](WILSON_THERMAL_LOG_TAILS.md)

## 1. An inequality at a single period

Use the ordinary periodic Wilson transfer on the full gauge-invariant space, including all electric and momentum sectors. Take $s$ divisible by four. Write $Q$ in Perron units and let
$$
 Z=\operatorname{Tr}Q^s,\quad Y=\log Z,\quad
 p_i=q_i^s/Z,\qquad S=-\sum_i p_i\log p_i .
$$
Here $q_i$ are its eigenvalues. On the **one** circle of length $s$ take the complete spatial cuts $X_1,\ldots,X_4$ at intervals $s/4$. Mutual informations below use natural logarithms. Then
$$
 \boxed{\displaystyle
          Y\le S \le
       I\big((X_1,X_2);(X_3,X_4)\big).}                           \tag{1}
$$
The first inequality follows from $p_i\le e^{-Y}$. In the second, both records have their true correlated two-cut distributions. It is important to group successive cuts. The right side is unchanged if one reverses the order in the second record. In particular if the energy in physical units is $E_i=-D\log q_i$ and $P=s/D$, the right side bounds $Y+P\sum_i p_i E_i$.

More generally take any even $r\ge4$ dividing $s$, $r$ equal spacings and $r/2$ consecutive disjoint pairs $U_j=(X_{2j-1},X_{2j})$. Then
$$
 \boxed{\displaystyle (r/2-1) S
       \le D_{\rm KL}\left(\mathcal L(U_1,\ldots,U_{r/2})
                            \ \middle\|\ \bigotimes_j\mathcal L(U_j)\right).}
                                                                    \tag{2}
$$
The finite-clock proof below only needs a nonnegative self-adjoint transfer in spectral order whose indicated powers have continuous strictly positive integral kernels on a compact probability space with full support. Null eigenvalues are allowed. In particular the strictly positive entries and the nonnegative spectrum are distinct inputs. The physical projection may be implemented with a zero extension on the rest of cut space.

## 2. Interpolation on one edge of the circle

Use $A=Q^{s/r}/Z^{1/r}$ conjugated to the true one-cut reference $\pi$ as in [§3 of the partition argument](WILSON_CUT_PARTITIONS.md#3-no-loss-of-thermal-mass-at-the-actual-period). Write $a(x,y)$ for its kernel and $c(x,y)$ for the kernel of the **operator** power $A^{r-1}$. We have
$$
 \operatorname{Tr} A^r=1,\qquad
 W(x_1,\ldots,x_r)=\prod_{i=1}^r a(x_i,x_{i+1}),\quad
 m(x,y)=a(x,y)c(x,y).
$$
These are the densities of the full circle and one consecutive pair against products of $\pi$, with $x_{r+1}=x_1$. In particular $m$ integrates to one. By cyclic symmetry the divergence on the right of (2) is
$$
       \frac r2\int m\log(a/c)\,d\pi^{\otimes2}.                   \tag{3}
$$
Set $d=r/2-1$. For $0\le\Re z\le1$ let $B_z$ have kernel $a(x,y)^{1-z/2} c(x,y)^{z/2}$ using **scalar** powers, and put
$$
                    F(z)=\operatorname{Tr}(B_z A^{r-1-dz}).
$$
The second power here is spectral with the zero modes omitted. The function is bounded and continuous on the strip and analytic on its interior. Indeed $a,c$ and their reciprocals are bounded at the fixed mesh. For the other factor its real exponent is at least $r/2$, so the squared Hilbert–Schmidt tail is bounded by the corresponding tail of $\operatorname{Tr}A^r$. Finite spectral truncations thus give uniform approximation. The function extends across zero, since there is slack in this exponent there.

* At $z=iu$, the Schatten $r$-norm of $B_z$ is at most one. To see this expand $\operatorname{Tr}(B_z^*B_z)^{r/2}$ as a cycle integral. Absolute values give at most the integral of $W$, since $|B_z(x,y)|=a(x,y)$. The conjugate Schatten norm of $A^{r-1-idu}$ is one. Hence $|F(iu)|\le1$ by trace Hölder.
* At $z=1+iu$, the squared absolute kernel of $B_z$ is $m$. Its Hilbert–Schmidt norm is one. The other factor has the same norm since $r-1-d=r/2$. Thus $|F(1+iu)|\le1$.

The strip maximum principle gives $|F|\le1$ throughout. For instance apply the rectangle principle to $e^{\epsilon(z^2-1)} F(z)$, take the height large and then let $\epsilon$ decrease to zero. Since $F(0)=1$ and $F$ is real on the real segment,
$$
 0\ge F'(0)
  =-\tfrac12\int m\log(a/c)\,d\pi^{\otimes2}
            -d\operatorname{Tr}(A^r\log A)
  =-\tfrac12\int m\log(a/c)\,d\pi^{\otimes2}+dS/r .
$$
Together with (3) this proves (2) and hence (1). All norm estimates precede the derivative. No entropy continuity in a varying dimension is used.

The constant in (2) is sharp in the finite transfer class. In the limit of disjoint diagonal states of positive probabilities $p_i$, all records equal the same label and the divergence is $(r/2-1)S$. One can add a small positive multiple of the all-ones matrix to the diagonal quarter or $1/r$ transfer and normalize again to obtain strictly positive examples approaching equality.

## 3. The matching lower measurement

For opposite single cuts one has the reverse entropy comparison
$$
 \boxed{\quad Y\le I(X_1;X_3)\le S\le
                                  I\big((X_1,X_2);(X_3,X_4)\big)
                         \qquad(r=4). \quad}                       \tag{4}
$$
Here is a direct proof. Put $K=A^2$, with kernel $k$. The opposite density $k^2$ has both marginals one. By Jensen and the operator norm,
$$
  e^{-I(X_1;X_3)/2}\le \int k\,d\pi^{\otimes2}
                           \le\|K\|=e^{-Y/2}.
$$
Now form $G(z)=\operatorname{Tr}(C_z K^{1+z})$, where $C_z$ has scalar kernel $k^{1+z}$. On the left boundary both Hilbert–Schmidt norms are one. On the right the trace norm of the spectral power is one, and $C_z$ has operator norm at most one by domination by the bistochastic kernel $k^2$. The same strip principle applies. At zero $G(0)=1$ and its right derivative is $(I(X_1;X_3)-S)/2$. This time the derivative of the spectral term follows by summing the derivative of $\operatorname{Tr}K^{2+z}$ at zero, since $S$ is finite at fixed mesh. For example $\operatorname{Tr} A^2<\infty$ suffices. The remaining difference quotient converges by the Hilbert–Schmidt continuity on the left edge. This proves (4).

Another consequence is a bound via the density of the entire list against the fully independent reference. If $D_r=\int W\log W$, then
$$
                 D_r\ge (r-2)S+Y .                                \tag{5}
$$
Indeed (2) bounds $D_r-(r/2)I(X_1;X_2)$ from below. The divergence to the probability density $a/\int a$ gives
$$
         I(X_1;X_2)\ge D_r/r-\log\int a\ge (D_r+Y)/r ,
$$
since $\langle1,A1\rangle\le\|A\|=e^{-Y/r}$. Substitution proves (5).

## 4. Through the mesh limit

Suppose the [reverse sampling and information bounds V26–27](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/information.md) hold for the selected histories. At a fixed admissible physical cube of side $P$ and $s=P D_N$ divisible by four this gives
$$
 \boxed{\qquad Y_N+P\sum_i p_{i,N}E_{i,N}= S_N\le C_B P^3 .\qquad} \tag{6}
$$
For large $P$ use a fixed separation parameter $R\ge C_B$ in the V27 iteration. Start with the two unions of consecutive pairs of cuts. Their cross distances are at least $P/4$. In the proof of V27 keep the neighborhoods of both pieces in each union. The size factors in V26 at each step are at most twice those for one cut on each side, with the same buffers and read radii. The root regions still have disjoint opposite groups and at most $C_B P^3$ links per group. Thus the information loss above the root is at most $C_B P^3 e^{-c_B R}$. At the root, successive one-link conditional upper bounds T7 give a density relative to product Haar at most $e^{C_B P^3}$ also when conditioned on the other group. Subtracting the nonnegative unconditioned relative entropy gives the root information bound. For the finitely many smaller admissible $P$ start at a sufficiently high fixed grid as in V28. Apply (1).

For example the sum of ordered weights outside the first $M$ is at most $C_B P^3/\log(M+1)$, since each omitted probability is at most $1/(M+1)$. This alone suffices for convergence of the thermal probabilities in $\ell^1$ along every ordered energy extraction and for convergence of the traces at $P$, by [the same tail argument as (4)](WILSON_CUT_PARTITIONS.md#3-no-loss-of-thermal-mass-at-the-actual-period). The full product partition estimate is valuable for convergence of the actual cut records. Stronger quantitative control giving convergence of the entropy itself is discussed in [the tail estimate](WILSON_THERMAL_LOG_TAILS.md).

Equation (6) uses neither a pressure comparison with differently shaped boxes nor a bound on a shorter trace. It grows with the physical volume. Even for a fixed $P$, bounded entropy alone would allow weight $1/\log n$ distributed evenly over $n$ additional states with nonvanishing entropy carried by that tail. None of (1)–(6) excludes arbitrarily low-energy states in infinite volume.
