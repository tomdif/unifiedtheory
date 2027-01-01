# Seven positive factors and two possible rates

28 December 2026 · Moment argument for review · [Triangle insertion](WILSON_TRIANGLE_INSERTION.md) · [Even comparison](WILSON_FOUR_FOLD_RIGIDITY.md) · [Reflected trace](WILSON_SINGLE_KLEIN_CLOSING.md)

## 1. Only one lower value

Take a finite abelian group with probability counting measure. At each point $\alpha$ let $\mu_\alpha=\mu_{-\alpha}$ be a nonnegative measure of mass at most $q^{-1}$ on $[0,q^{-1}]$, $0<q\le1/100$. Put
$$
         f_i(\alpha)=\int z^i\,d\mu_\alpha(z),\qquad
         R_i=f_i^{*7}(0),\qquad 0\le i\le4.
$$
Use $0^0=1$. As in the four-factor version evenness of the five functions suffices by symmetrization. Suppose
$$
   f_4^{*3}(0)\ge q,\qquad
   |R_i-a x^i-b y^i|\le q^{50000},\quad
   0\le a,b,x,y\le q^{-1},\quad x\ge1,\quad a x^4\ge b y^4-q^{50000}.         \tag{1}
$$
Then
$$
      \boxed{\displaystyle
         \bar f_1\ge q^{14},\qquad
         \bar f_4\ge(1-q^{16})\bar f_1 .}                         \tag{2}
$$
In particular the assumption $x\ge1$ is attached to the rate with at least half the approximating fourth moment up to the stated tolerance. No size test on the second coefficient is needed.

Write $\Lambda$ for the product measure over the seven nodes averaged over seven shifts with sum zero, pushed forward by $Z=z_1\cdots z_7$. Thus $R_i$ are its moments. The two comparison atoms give
$$
        \int (Z-x)^2(Z-y)^2 d\Lambda
             \le (1+x)^2(1+y)^2 q^{50000}\le q^{49995}.             \tag{3}
$$
The three-fold lower bound and $f_4\le q^{-5}$ give $\bar f_4\ge q^{11}$ by bounding two factors. Thus $\bar f_1\ge q^3\bar f_4\ge q^{14}$. In [the triangle inequality (1)](WILSON_TRIANGLE_INSERTION.md) take the three functions all $f_4$ and $g=f_4*f_4$. This gives
$$
               R_4\ge q^{15}(q\,q^{22})^2=q^{61}.
$$
By (1), $a x^4\ge q^{61}/3$ and hence $a\ge q^{80}$.

## 2. Keeping the same triangle for all three pairs

Partition into at most $q^{-1602}$ intervals of diameter at most $q^{1600}$, cutting also at $q^8$. Write $m_I(\alpha)=\mu_\alpha(I)$ and $r_I$ for its right endpoint. Choose the endpoint conventions so the union of the high intervals is $[q^8,q^{-1}]$. Let $h$ be the total mass of these intervals as a function of $\alpha$. The omitted part of $f_4$ is at most $q^{31}$ pointwise. Its cost in the triple integral is at most $3q^{21}$. As the high part of $f_4$ is at most $q^{-4}h$, this gives
$$
      h^{*3}(0)\ge q^{12}(q-3q^{21})\ge q^{15}.
$$
Choose **one** triple $I_1,I_2,I_3$ of high bins with
$$
       P(0)=(m_{I_1}*m_{I_2}*m_{I_3})(0)\ge q^{4822},\qquad
                W=r_{I_1}r_{I_2}r_{I_3}\ge q^{24}.
$$
The first estimate follows by summing over the triples.

Call $I$ retained if $r_I\ge q^{170}$ and $\bar m_I\ge q^{1800}$. For any $1\le i\le4$ the loss in $\bar f_i$ from bins of small mass is at most $q^{-4}q^{-1602}q^{1800}=q^{194}$ and that from small right endpoints at most $q^{169}$. Thus some bin is retained. For retained $I,J$, the $\Lambda$ mass contributed by the fixed triple followed by $I,J,I,J$ is at least
$$
               q^3 [P(0)\bar m_I\bar m_J]^2\ge q^{16847}            \tag{4}
$$
by [inserting the same pair twice](WILSON_TRIANGLE_INSERTION.md#2-an-odd-number-of-factors). Here each of the first three functions is bounded by $q^{-1}$. Each resulting $Z$ lies within $7q^{1594}$ of $W r_I^2 r_J^2$ by telescoping.

If two retained right endpoints $r<s$ have $s-r\ge q^{200}$, use those two bins in all three unordered pairs with repetitions. The three product centers
$$
                    W r^4,\quad W r^2s^2,\quad W s^4
$$
are successively separated by at least $q^{734}$, using $W r^3(s-r)$ as a lower bound. One center is at distance at least $q^{734}/3$ from both $x,y$. Its whole product bin has squared polynomial in (3) at least $q^{2940}$ since each factor has absolute value at least $q^{735}$. Equation (4) contradicts (3). Therefore all retained endpoints are within $q^{200}$ of one another.

## 3. Selecting the large rate

Choose one retained right endpoint $z_0$ and let $g$ be the summed mass of the retained bins. For $1\le i\le4$ the omission bounds and power rule give
$$
        \|f_i-z_0^i g\|_1\le q^{167},\qquad
        |R_i-z_0^{7i} g^{*7}(0)|\le q^{134}.
$$
For the second inequality telescope with six other factors bounded by $q^{-5}$. Let $w=z_0^7$. Combining $R_3-2wR_2+w^2R_1$ eliminates this single product rate. Thus
$$
       a x(x-w)^2+b y(y-w)^2
          \le(1+w)^2(q^{134}+q^{50000})\le q^{119}.
$$
Since $a x\ge q^{80}$, we have $|x-w|\le q^{19}$. Consequently $z_0^3\ge1-q^{19}$, whether $z_0$ is above or below one. By the first norm estimate at $1,4$,
$$
         \bar f_4\ge(1-q^{19})\bar f_1-(1+q^{-3})q^{167}
                         \ge(1-q^{16})\bar f_1 .
$$
This proves (2). The numerical powers serve only to leave slack in finite-mesh applications.
