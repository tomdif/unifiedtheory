# The smallest row singular value of a Gaussian octahedral matrix

27 December 2026 · Proof for review · [Wilson application](WILSON_INVERSE_PLAQUETTE_GRAM.md)

Use the twelve unoriented edges of the octahedral graph $K_{2,2,2}$ with arbitrary fixed orientations. For each $e$ write $\mathbf b_e$ for the incidence row with entries $+1$ and $-1$. Given vectors $v_e\in\mathbb R^3$ use the matrix with rows $\mathbf b_e\otimes v_e^{\mathsf T}$ and put
$$
                     s(v)=\min_{\|\alpha\|_2=1}
                      \left|\sum_e\alpha_e\mathbf b_e\otimes v_e\right| .
$$
Here and below the norm is the Euclidean norm after identifying row and column coordinates. For independent standard real Gaussian vectors $G_e$ in dimension three and $0<t\le1$,
$$
                        c t^3\le\mathbb P(s(G)\le t)\le C t^3 .       \tag{1}
$$
The upper bound needs the entire matrix, with no fixed choice of a square minor.

## 1. Counting constraints

Let $r(S)$ be the rank of the incidence rows of an edge set $S$, equivalently the size of a spanning forest in its graph. For every nonempty $S$,
$$
    3r(S)-|S|+1=3\quad(|S|=1),\qquad
    3r(S)-|S|+1\ge4\quad(|S|\ge2).                                    \tag{2}
$$
In a connected component with $n=2,3,4,5,6$ vertices the maximum edge counts are $1,3,5,8,12$. This follows by distributing $n$ over the three pairs as evenly as possible, since two vertices from the same pair lose the edge. Subtract the count from $3(n-1)$ and sum over nontrivial components. This proves (2).

## 2. A net on the possible relations

It suffices to prove the upper bound on $|G|\le R$ for a fixed numerical $R$ with $\mathbb P(|G|\le R)>0$. Indeed the joint Gaussian radius and direction are independent. At fixed direction the event $s(G)\le t$ is decreasing in radius, hence the probability restricted to that ball is at least $\mathbb P(s(G)\le t)\mathbb P(|G|\le R)$.

Use dyadic $\delta=2^{-L}$, $L\ge1$. If $s(G)\le\delta$ then after dividing a realizing unit vector by its largest coordinate in absolute value with its sign, there is a relation with some chosen pivot coefficient $1$, all others in $[-1,1]$, and residual norm at most $\sqrt{12}\,\delta$. Round the nonpivot coefficients to nearest multiples of $\delta$. On the chosen ball the residual then has norm at most $C_R\delta$ by the triangle inequality. There are twelve choices for the pivot.

Group the rounded coefficients by their absolute sizes $a_e$. Use $j_e\in\{0,\ldots,L-1\}$ when $2^{-j_e-1}<a_e\le2^{-j_e}$ and set $j_e=L$ if $a_e\le\delta$. The pivot has $j_e=0$. For fixed labels the number of rounded vectors is at most
$$
              C\prod_{e\ne{\rm pivot}} 2^{L-j_e}.                    \tag{3}
$$
This count allows zeros and either sign for the nonpivot entries.

## 3. Probability for a fixed vector and summation

Process the edges of $j_e<L$ by increasing $j_e$ and retain each whose endpoints are not yet connected by retained edges. Call the resulting forest $T$. For every $0\le i<L$, at the end of label $i$ its size so far is $r(S_i)$, where $S_i=\{e:j_e\le i\}$, because it connects every pair already connected in that graph.

For fixed rounded coefficients, condition on all $G_e$ outside $T$. The map from the list $(\alpha_e G_e)_{e\in T}$ to the contribution of the forest to the residual is injective with a bounded left inverse. For instance removing an edge and summing the rows at the vertices of one part of its tree recovers that vector up to sign. Thus a residual in a ball of radius $C_R\delta$ forces every such scaled vector into a ball of radius $C'_R\delta$ about a prescribed center. Independence and the three-dimensional Gaussian density give a probability at most
$$
              C\prod_{e\in T}2^{-3(L-j_e)} .                          \tag{4}
$$
One can drop the additional radius restriction in computing this probability.

Multiplying (3) and (4) gives the upper bound for fixed labels
$$
              C 2^{-\sum_{i=0}^{L-1}(3r(S_i)-|S_i|+1)} .
$$
Indeed $L-j_e$ counts the levels including that edge, and the pivot was fixed. If $a$ levels include at least one other edge, (2) makes this at most $C2^{-3L-a}$. All other edge labels are then at least $L-a$, so there are at most $(a+1)^{11}$ label choices for a given $a$. Summing uses $\sum_{a\ge0}(a+1)^{11}2^{-a}<\infty$. This proves the upper bound first for dyadic and then for arbitrary $t$. The lower bound follows by using any one unit coordinate as $\alpha$ and the probability $|G_e|\le t/\sqrt2$.

For a closely related consequence, let $H_e$ be independent probability Haar points of $SU(2)$. Then
$$
                    \mathbb P(s((\operatorname{Im}H_e))\le t)
                                                   \le C t^3.          \tag{5}
$$
Adjoin independent radii of four-dimensional standard Gaussians to the independent unit directions. The imaginary parts after multiplication by the radii are independent three-dimensional standard Gaussians. With fixed positive probability all radii are bounded by four. Row scaling by numbers at most four makes $s$ at most four times its original value, by dividing a test relation by these numbers and renormalizing. The radii are positive almost surely. Apply (1) at $4t$, increasing the constant when necessary. This avoids an upper bound on the imaginary-coordinate Haar density near the equator, where that density is unbounded.
