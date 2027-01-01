# Four copies detect two different slopes without a spread assumption

28 December 2026 · Moment lemma for review · [Application to two time scales](WILSON_TWO_STAGE_EVEN_FOLD.md) · [Earlier recovery with a floor](WILSON_FOLDED_CONVOLUTION.md)

## 1. Statement

Let $G$ be a finite abelian group with probability counting measure. For each $\alpha\in G$ let $\mu_\alpha$ be a finite nonnegative measure on $[0,q^{-1}]$ with $0<q\le1/100$. Assume $\mu_{-\alpha}=\mu_\alpha$, $\mu_\alpha([0,q^{-1}])\le q^{-1}$. Put
$$
        f_i(\alpha)=\int z^i\,d\mu_\alpha(z),\qquad
        R_i=f_i^{*4}(0),\qquad 0\le i\le4 ,
$$
using normalized convolution, and let $\bar f_i$ denote the group average. We can also assume just evenness of the five functions by averaging the measures in opposite pairs. Suppose
$$
   |R_i-a x^i-b y^i|\le q^{10000}\quad(0\le i\le4),\qquad
   q\le a\le q^{-1},\quad 0\le b\le q^{-1},\quad
   1\le x\le q^{-1},\quad 0\le y\le q^{-1}.                        \tag{1}
$$
Use $0^0=1$. Then
$$
             \boxed{\quad \bar f_1\ge q^{20},\qquad
                     \bar f_4\ge (1-q^{26})\bar f_1 .\quad}         \tag{2}
$$
No floor on $f_i$ or on its convolution, no bound on the group size and no lower bound on $b,y$ enter this statement. Constants are intentionally loose.

## 2. Squaring a pair of bins

Regard $R_i$ as the $i$-th moment of $Z=z_1z_2z_3z_4$, integrating the four measures at $\alpha_1,\alpha_2,\alpha_3,-\alpha_1-\alpha_2-\alpha_3$ and averaging the first three variables. Call the resulting finite measure $\Lambda$. For $p(Z)=(Z-x)(Z-y)$ we have
$$
               \int p(Z)^2\,d\Lambda
                    \le (1+x)^2(1+y)^2q^{10000}\le q^{9995}.       \tag{3}
$$
Indeed the measure $a\delta_x+b\delta_y$ integrates the polynomial to zero. Also $R_4\ge q/2$ while $R_4\le q^{-15}\bar f_4$ by bounding three factors. Thus $\bar f_4\ge q^{17}$ and $\bar f_1\ge q^3\bar f_4\ge q^{20}$.

Partition $[0,q^{-1}]$ into at most $q^{-802}$ disjoint intervals of diameter at most $q^{800}$. For a bin $I$ write $m_I(\alpha)=\mu_\alpha(I)$ and let $r_I$ be its right endpoint. Call it retained if
$$
              r_I\ge q^{90},\qquad \bar m_I\ge q^{900}.
$$
In $\bar f_i$ for $1\le i\le4$ the bins with too little mass cost at most $q^{-4}q^{-802}q^{900}=q^{94}$. Those of small right endpoint cost at most $q^{89}$. Consequently some bin is retained.

For any two bins $I,J$ the $\Lambda$ mass coming from $I,J,I,J$ is
$$
        (m_I*m_J*m_I*m_J)(0)
         =\int (m_I*m_J)^2\ge(\bar m_I\bar m_J)^2.                 \tag{4}
$$
Evenness is used here. For retained bins the right side is at least $q^{3600}$. The corresponding product $Z$ is within $4q^{797}$ of $r_I^2r_J^2$. The same applies to $I,I$ and $J,J$.

If two retained endpoints $r<s$ differ by at least $q^{110}$, the three numbers
$$
                      r^4,\quad r^2s^2,\quad s^4
$$
are separated by at least $q^{380}$, by factoring the consecutive differences and using $r\ge q^{90}$. One is at distance at least $q^{380}/3$ from **both** $x,y$. Its product bin therefore has $|p(Z)|^2\ge q^{1524}$. With (4) this contradicts (3). Hence all retained endpoints are within $q^{110}$ of one another.

## 3. Which of the two slopes is forced?

Fix one retained endpoint $z_0$ and let $g(\alpha)$ be the total mass of the retained bins there. For $1\le i\le4$,
$$
     \|f_i-z_0^i g\|_1\le q^{87},\qquad
          |R_i-z_0^{4i}g^{*4}(0)|\le q^{71}.                        \tag{5}
$$
The first estimate adds the two omitted costs to at most $8q^{-4}q^{110}$ by the power rule. For the second telescope and use the first bound together with three sup bounds $q^{-5}$. These comparisons omit $i=0$ to allow a substantial mass arbitrarily close to the zero node.

Set $w=z_0^4\le q^{-4}$. Apply (5) and then (1) to $R_3-2wR_2+w^2R_1$. The one-node comparison in (5) gives zero in this combination. Hence
$$
            a x(x-w)^2+b y(y-w)^2
       \le (1+w)^2(q^{71}+q^{10000})\le q^{62}.
$$
Since $a x\ge q$, $|x-w|\le q^{29}$. In particular $w\ge1-q^{29}$, so $z_0^3\ge1-q^{29}$ also. Apply the first estimate of (5) at $1,4$ to get
$$
            \bar f_4\ge (1-q^{29})\bar f_1-(1+q^{-3})q^{87}
                      \ge (1-q^{26})\bar f_1 .
$$
This proves (2). A positive measure with two different nodes can evade a rank-one test on a single power sum. Here the four-copy constraint forces **three** visible products from any two separated positive nodes of significant average mass, even if they occur on disjoint portions of the translation group.

