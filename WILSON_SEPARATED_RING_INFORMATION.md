# Information in separated intervals of a Wilson circle

28 December 2026 · Finite-regulator estimate · [Bulk coupling](WILSON_BULK_REFLECTION_COUPLING.md) · [Independent cubes](WILSON_INDEPENDENT_CUBE_COMPARISON.md) · [Thermal square](WILSON_SQUARE_GAP.md)

## 1. A product upper measure

Read the ordinary periodic Wilson integral along any one coordinate, with fixed spatial periods. Let $K$ be the positive self-adjoint transfer divided by its leading eigenvalue, on the full slice Haar space. It has a continuous nonnegative kernel. All statements here are on a fixed lattice. Let
$$
                  Z(g)=\operatorname{Tr}K^g,\qquad g\ge1
$$
for positive integer gaps. In particular $Z(g)\ge1$. Take $j$ closed path intervals of lengths $s_i\ge0$ in cyclic order, with gaps $g_i\ge1$ between their ends and the following beginnings. Record every slice in each interval and the connecting links **internal to the interval**. A zero length interval records one tangential slice. Set $L=\sum_i(s_i+g_i)$. Denote the resulting ordinary joint probability by $\mu$.

There are single-interval probabilities $\nu_i$ such that
$$
                \boxed{\displaystyle
                 \mu\le \frac{\prod_i Z(g_i)}{Z(L)}
                                   \bigotimes_i\nu_i .}              \tag{1}
$$
They need not be the marginals. To see this, on interval $i$ take path measure $dM_i$ with endpoint slice coordinates $(a_i,b_i)$, integrating to $K^{s_i}(a_i,b_i)$ against endpoint Haar. This is the product of the one-step Wilson weights, with half tangential potentials at the endpoints and the Perron normalization per step. At $s_i=0$ use diagonal Haar. The joint law is
$$
             Z(L)^{-1}\prod_i dM_i\, K^{g_i}(b_i,a_{i+1}).
$$
Positivity of the operator, with continuous kernel, implies
$$
              K^g(x,y)\le h_g(x)h_g(y),\qquad
                         h_g(x)=\sqrt{K^g(x,x)} .
$$
This follows from the two-point positive matrix, or by approximating point masses. The integral of $h_{g_{i-1}}(a_i)h_{g_i}(b_i)$ against $M_i$ is
$$
         \langle h_{g_{i-1}}, K^{s_i} h_{g_i}\rangle
                           \le\sqrt{Z(g_{i-1}) Z(g_i)} .
$$
Normalize these weighted interval measures. Multiplication proves (1), including the case of separated single slices.

## 2. Unconditional information

Partition the intervals into disjoint groups and let $A,B$ be readings of two of the groups. Use natural logarithms. The relative entropy to a product upper measure bounds the mutual information, by the chain identity subtracting the two marginal relative entropies. Hence
$$
                   I(A;B)\le \sum_i\log Z(g_i)-\log Z(L).            \tag{2}
$$
This allows the readings to include complete high-resolution records. One may also use the sum of all marginal entropies relative to $\nu_i$ plus total correlation on the left before grouping.

For the application take two fixed spectator lengths $1,1$ and use units of a physical width $r$. With the compact rectangular extraction and the notation of [the square estimate](WILSON_SQUARE_GAP.md#2-the-logarithmic-cost-on-a-long-rectangle), put $P=1+Y(1/8;1,1,1)$. For fixed $s,t\ge1$, the limiting $\log Z$ at spatial lengths $(1,1,s)$ and clock $t$ obeys
$$
       Y(t;1,1,s)\le
       \begin{cases}
       2P+(P/2)\log s,&t\ge s,\\
       2P+(P/2)\log t+Ps/(4t),&1\le t\le s .
       \end{cases}                                                   \tag{3}
$$
The first line follows by clock monotonicity and the square bound. In the second use the symmetry of $D(s,t)$, the subtraction $Y(t;1,1,s)\le D(s,t)=s h(t)+Y(s;1,1,t)$ and $t h(t)\le P/4$. The same estimates with an absolute factor hold for all sufficiently fine compatible meshes at a finite list of these fixed shapes. Each gap in (2) may be shortened for the upper bound, so a lower bound on a gap suffices. No entropy bound at vanishing physical separation is asserted.

In particular (2) can be used twice with different axial readings. For three records $X,Y,W$ with the indicated finite informations,
$$
              I(X;Y\mid W)\le I(X;Y)+I((X,Y);W).                   \tag{4}
$$
Expand $I(X;(Y,W))$ in the two orders and use monotonicity under forgetting $X$ in the second term on the right. The separation used for $(X,Y)$ need not be the separation used for $((X,Y),W)$. This distinction lets the two gaps be macroscopic even when $W$ extends around the entire first circle.

