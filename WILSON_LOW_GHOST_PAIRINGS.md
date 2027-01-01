# Keeping the low ghost pairings on an open Wilson chart

29 December 2026 · Proof for review · [Joint flow](WILSON_JOINT_LOCAL_FLOW.md) · [Interpolation](WILSON_JOINT_FUTURE_EQUATION.md)

## 1. Conditional algebra

We work on a rooted open Coulomb section in a cube of side $L$ in lattice steps, with $a$ the scaled link logs, $g=1/B$, $D^*a=0$. Assume that $a$ and the canonical primitive $T^*a$ are bounded in sup norm by $A\ge1$ with $g A\log(2L)=o(1)$. We use only the portion of the chart with these bounds. In [the density calculation](WILSON_TRANSVERSE_WILSON_SCORE.md#2-volume-element) put
$$
 \Delta=D^*D,\qquad G^o=\Delta^\dagger,\qquad
 W=D^*Q(a),\qquad J=G^oD^* .
$$
Use the same polynomials $G_s=(1-M_s)/\lambda$ on the **open** $\Delta$, with zero value at zero. Put $R_s=G^o-G_s=G^o M_s$, where $M_s$ here acts on vertices. Thus $R_0=G^o$. At any finite list of times $s\ge0$ take odd variables $c_s,\bar c_s$ with free pairings
$$
        \langle c_s\bar c_t^t\rangle_{\rm free}=R_{\max(s,t)}
$$
and reversed negative transpose. Like variables have zero pairing. At coincident times use the same variables. Use the normalized linear functional
$$
     \mathcal L_a(h)=
       \frac{\langle h\exp(-\bar c_0^t W c_0)\rangle_{\rm free}}
            {\det(I+G^o W)} .                                        \tag{1}
$$
This is an exact finite expression, with the ordinary exponential in the odd algebra terminating at the dimension. In particular $\mathcal L_a(1)=1$. The denominator is precisely the chart determinant, since $G^o W=JQ$ takes values in mean-zero arrays. Its determinant with $I$ added agrees with that on mean-zero vertices. No small lower bound on the determinant itself will be used.

For a fixed $a$ the tilted pairing is
$$
   \mathcal L_a(c_s\bar c_t^t)
       = R_{\max(s,t)}-R_s W(I+G^o W)^{-1}R_t =: H_{st}.              \tag{2}
$$
All higher moments use the signed pairings with this matrix. For a direct proof apply free Wick contraction to the first $c_s$ in a word times the tilt. Its contractions with the word use the original blocks, while the tilt contributes $-R_s W c_0$ in that first slot. Solve the resulting equation at $s=0$, then substitute for general $s$. This proves the recurrence with $H_{st}$, including signs from the positions of the remaining $\bar c$ slots. Words with equal numbers can always be ordered to begin with $c$ and all other words of nonzero charge vanish. This also proves the two-point formula. One may use the recurrence before conditioning on any auxiliary real Gaussian variables.

## 2. Operator estimate

The primitive product rule in [equation (2) of the density calculation](WILSON_TRANSVERSE_WILSON_SCORE.md#2-volume-element) gives
$$
                         W=D^*\Lambda D,\qquad
                 \|\Lambda\|_{2\to2}\le Cg A.                         \tag{3}
$$
Indeed $G^o W=G^o D^*\Lambda D$ and multiplying by $\Delta$ removes $G^o$ since $D^*$ has mean-zero range. The local bound on $\Lambda$ gives the norm stated here by absolute row and column sums. Write $P_D=D G^o D^*$, the orthogonal projection onto gradients. Then
$$
             W(I+G^o W)^{-1}
                =D^*\,\Lambda (I+P_D\Lambda)^{-1}D .
$$
To see this use $D(I+G^o W)=(I+P_D\Lambda)D$. Thus the middle operator $\Lambda'=\Lambda(I+P_D\Lambda)^{-1}$ has norm at most $2C g A$ for $B$ large. This estimate need only hold **on the transverse slice**. No differentiation of (3) in unrestricted directions is used.

At length $r=2^s$ and any difference $\partial^j$ in spatial coordinates of order $0\le j\le2$, every row has
$$
       \|\partial^j R_s^{1/2}(y,\cdot)\|_2+
       \|\partial^j(R_s D^*)(y,\cdot)\|_2
                            \le C_j r^{-1-j}.                         \tag{4}
$$
Here differences act on the first kernel coordinate and are taken where defined. The second squared norm is at most the first squared norm since $R_s\Delta R_s\le R_s$. For the first use the open path eigenvectors $n^{-1/2}$ and $(2/n)^{1/2}\cos(\pi k(y+1/2)/n)$ with $n$ vertices per side and $1\le k<n$. Substitution at interior and endpoints gives the eigenvalue $4\sin^2(\pi k/(2n))$, and finite cosine sums give orthonormality. Take products. For a nonzero four-index $k$, the squared norm in (4) for the first term is bounded after summation by
$$
       C n^{-4}\sum_{k\ne0}
              (|k|/n)^{2j-2}(1+r|k|/n)^{-24}
                       \le C' r^{-2-2j} .
$$
Use at most $C m^3$ indices of length in $[m,m+1)$ and split at $n/r$. For $r>n$ use the decay factor directly. The zero mode vanishes. This proves (4) including near the walls.

## 3. Applying the estimates to products

Here is the precise use of (4). Given one pairing of a $c_s$ slot with a $\bar c_t$ slot, one can realize its value as an ordinary real cross moment $\mathbb E[X_s Y_t^t]=H_{st}$ of two centered Gaussian arrays, conditional on $a$. With independent standard real Gaussian vectors $v$ on vertices and $w$ on links, take
$$
 X_s=R_{\max(s,t)}^{1/2}v-R_s D^* \Lambda' w,\qquad
 Y_t=R_{\max(s,t)}^{1/2}v+R_t D^* w .
$$
The sign for a reversed pairing is handled separately. Each array has standard deviations for the differences in (4) bounded by $C_j 2^{-(1+j)s}$ or $C_j 2^{-(1+j)t}$ at its own scale. Therefore its multiplier of the input ball $\mathcal B_{2^s}$ or $\mathcal B_{2^t}$ in [the power estimate](WILSON_JOINT_POWER_COUNTING.md#1-claim-and-norms) has conditional moments $O_p(\sqrt{\log(2L)})$ by a union bound. Near a stencil in the interior, ordinary smooth extension by cutoff is available as there.

For any fixed product first expand in homogeneous degrees and species, and polarize just the odd slots. Reorder the remaining odd scalars, with the signs from the left derivatives, once for each term. Take a fresh independent pair of real arrays as above per paired pair of slots. Then evaluate the resulting ordinary multilinear expression and average over those real arrays. The signed sum reproduces the exact functional (1) by (2). In particular the number of terms depends on the degrees and number of factors, with **no loss depending on the number of sites**. This prescription holds as well if some coordinates are labels summed in a matrix product. In that case one uses the same pair of arrays across all the labels in a term, and may take absolute row sums of the ordinary matrices after the substitutions. For matrices whose output species and input species vary, first split into the finite sequence of species, so signs and degrees are independent of the spatial labels. A product of a fixed number of such rows is controlled by the product of their operator bounds. No norm of an absolute sum of the coefficients of an unpaired Grassmann polynomial is required.

For the scaled logs in the chart, $a=d^*\Psi$, $|\Psi|\le A$. By summation by parts in the [filter bounds](WILSON_SMOOTH_LINK_SHELLS.md#2-bounds), $M_s a$ in an interior neighborhood belongs to $C A \mathcal B_{2^s}$. The real Gaussian bridge added to that field has input multipliers with the same logarithmic moment bound as in the odd pair construction, by [the bridge covariance](WILSON_SMOOTH_LINK_SHELLS.md#3-an-auxiliary-gaussian-family). Hence the preceding estimates apply together to the ordinary and odd slots with constants fixed at each moment order. They also give polynomial bounds for all fixed degree insertions on chart cutoff supports.

