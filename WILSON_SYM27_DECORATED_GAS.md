# A log integral with random sets of pinned coordinates

23 December 2026 · Proof for review · [Compact comparison](WILSON_SYM27_TILTED_MIXING.md) · [Component estimates](WILSON_SYM27_GRADED_GAS.md)

## 1. A finite system

Keep the hypotheses and notation of the compact comparison, including its exponent $a$, tilted interaction bound (1) and metric $d_*$. Some sites can be permanently pinned. The other sites can be released in a set $X$, with the rest fixed at zero. Make a finite catalog of possible components $C$. A component has a nonempty footprint $S_C$, grade $j_C\ge1$, activity $z_C\ge0$, and a probability distribution $d\chi_C$ of records. Its record gives values to pin at all its sites, and arbitrary additional local data, which can include a copy of its full discrete description. An entry of activity zero can be omitted. The catalog already excludes any entries incompatible with the permanently retained objects. Assume
$$
 \begin{split}
    |S_C|&\le B b^4 j_C,\qquad \operatorname{diam}_* S_C\le B b j_C,
        \qquad R\le B b,\\
    \sup_u\sum_{C:\,u\in S_C} z_C e^{s b j_C}&\le e^{-s b}             \tag{1}
 \end{split}
$$
for some fixed $B,s>0$. Distinct occupied components must have ordinary distance greater than $R$. We always require $S_C\subset X$ to occupy $C$. Use the same records and activities whenever the component is allowed. In particular, restriction to $X$ does not change a record distribution at its edge.

For a compatible family $\mathcal P$ with records, pin the indicated coordinates and release the rest in $X$ except the permanent pins. Use the conditional probability law of the compact comparison, **normalized separately** for each $\mathcal P$. Take $D_X$ to retain the terms $D_B$ of the tilt with $B\subset X$, and allow them to read the records on $B$. Use a common majorant in (1) of that comparison. Write $A_X(\mathcal P)$ for the resulting log tilted expectation. Define
$$
 Z(X)=\sum_{\mathcal P}\int \left(\prod_{C\in\mathcal P}z_C\,d\chi_C\right)
                              e^{A_X(\mathcal P)},\qquad
 F(X)=\log Z(X)-\log Z^0(X),                                         \tag{2}
$$
where $Z^0$ has zero tilt. Thus $F(\varnothing)=0$. If $|\sum_{B\subset X} D_B|\le E |X|$ uniformly, then $|F(X)|\le E |X|$ with the **same** constant.

**Claim.** Choose $0<a'<a$ sufficiently small with respect to $s,B$ and use all sufficiently large $b$. For arbitrary $X$ and distinct $x,y$ outside it,
$$
       |F(X+x+y)-F(X+x)-F(X+y)+F(X)|
                           \le C b^p e^{-a' d_*(x,y)}.                \tag{3}
$$
The notation $+x$ means adjoining $x$. The estimate also holds with the free catalog empty. It is uniform in the permanent data. No spatial decay assumption on how two observables of the record of a **single** component are correlated is necessary.

## 2. Conditional probabilities in the discrete sum

Let $\pi_X$ be the law of the family with records in $Z(X)$. At each catalog entry use the state space consisting of absence and its record space. All functions below need only be evaluated on compatible families. For the compact calculation use bounded local extensions to partial copies of a record if necessary. In particular the switch for $x\in X$ activates a term only when all its sites are switched on. The data for a single activation or for one component insertion then change at just the indicated sites. Put
$$
    \rho=C b^p e^{C a\sqrt b}\epsilon,\qquad
    t_C=z_C e^{\rho|S_C|}.
$$
The compact comparison gives
$$
 \begin{split}
   |\partial_C A_X|&\le\rho |S_C|,\\
   |\partial_D\partial_C A_X|
            &\le C b^p\sum_{u\in S_C,\,v\in S_D}e^{-a d_*(u,v)}         \tag{4}
 \end{split}
$$
for compatible insertions by telescoping individual sites. A change of $X$ at $y$ acts in the same bounds with $S_D=\{y\}$ if it keeps $C$ allowed. These are bounds for the **whole** normalized log integral including the changes to the compact law. They do not require a lower bound on any activity.

If an entry $C$ is allowed and unblocked by its neighbors, its conditional measure relative to the unit mass at absence has occupied part
$$
                     z_C d\chi_C\,\exp(\partial_C A_X).
$$
Thus its occupied probability is at most $t_C$, even after conditioning on any subcollection of other entries. For a blocked or forbidden entry it is zero. When another entry $D$ changes, the conditional total variation distance at $C\ne D$ is bounded by
$$
 k_{CD}= C_1 b^p t_C
           \sum_{u\in S_C,\,v\in S_D}
               [\,\mathbf1_{d_*(u,v)\le R}+e^{-a d_*(u,v)}\,].        \tag{5}
$$
If the blocking status changes, the first term suffices. Otherwise use (4) on the two occupied densities. The absolute difference of their exponentials is bounded by the larger exponential times the absolute difference of the exponents. The normalizing denominator is at least one. A change of record at $D$ can first remove and then reinsert it, costing at most twice this estimate. Likewise the effect of changing $X$ to $X+y$ at fixed other entries admissible in both is bounded by $k_{Cy}$ with the singleton convention. This includes newly allowed components, since then $y\in S_C$. The bound holds also for the untilted law.

## 3. Summing the response of all the components

For a source at $y$ give entry $C$ the weight
$$
              w_C=|S_C|\max_{u\in S_C}e^{a' d_*(u,y)}.
$$
Use for $y$ itself a weight one. For any pair $u\in S_C,v\in S_D$,
$$
           \frac{w_C}{w_D}\le\frac{|S_C|}{|S_D|}
                   e^{a'(\operatorname{diam}_* S_C+d_*(u,v))}.
$$
Consequently for $D$ an entry or the source,
$$
                   \sum_{C\ne D} w_C k_{CD}\le\tfrac12 w_D           \tag{6}
$$
for large $b$. Indeed the sum over $C$ containing $u$ of
$t_C |S_C| e^{a'\operatorname{diam}_* S_C}$ is at most $C b^4 e^{-s b}$ by (1), for $a'B<s/4$ and $B b^3\rho<s/4$. The sum over $u$ for each $v$ now costs at most $C(1+R)^4 e^{a'R}+C_{a-a'}$. The sum over $v$ cancels $|S_D|$ in the denominator. Counting with the actual pair sum in (4) is important for this cancellation.

We give the comparison explicitly to handle the hard exclusions. On the union of the two catalogs use the ordinary weighted Hamming seminorm, taking the maximum one-entry oscillation divided by $w_C$ over feasible pairs. It bounds the full difference on feasible configurations by the weighted number of mismatches. One can first remove entries present only on the first side, then replace changed records and then add entries present only on the second side. The update of a uniformly chosen entry contracts the seminorm by $1-1/(2n)$, where $n$ is the size of the union catalog. Indeed on a single discrepancy at $D$ an update at $D$ eliminates it, and in the other updates the total possible new cost is bounded by (6). This argument applies in the larger space, for $X+y$. In the two updates evaluated at a state from the smaller space, the discrepancy of their conditional kernels costs at most $\sum_C w_C k_{Cy}/n$. Telescoping iterates of the larger update against the smaller invariant law, as in (5) of the compact comparison, gives
$$
           |\pi_{X+y} f-\pi_X f|\le C
                       \max_C w_C^{-1}\operatorname{osc}_C f.         \tag{7}
$$
Here $f$ uses the larger state space. The empty-catalog case is constant. The estimate is valid also after forbidding an arbitrary common list of entries. It makes no assertion about changing a permanent record at distant copies of it.

## 4. The mixed difference

Let $E_x$ be the event that no occupied footprint contains $x$. It has probability at least $1-\sum_{C\ni x} t_C\ge1/2$ in every system in question. For configurations allowed on $X$ put
$$
                  g_x^X=A_{X+x}-A_X .
$$
The following identity separates the change in normalized compact integrals from the change in the catalog.
$$
  F(X+x)-F(X)
        =\log\pi_X(e^{g_x^X})
               -\log\pi_{X+x}(E_x)+\log\pi^0_{X+x}(E_x).              \tag{8}
$$
It follows by evaluating the integral restricted to $E_x$ in the larger system. The log probabilities change by at most $C e^{-a'd_*(x,y)}$ on adjoining $y$, by (7) applied with base $X+x$. Only entries meeting $x$ can change this indicator. For the first term $|g_x^X|\le\rho$. On the smaller catalog $|g_x^{X+y}-g_x^X|\le C b^p e^{-a d_*(x,y)}$ by (2) of the compact comparison. On the larger catalog the oscillation of $g_x^{X+y}$ for an entry $C$ is bounded by $C b^p\sum_{u\in S_C} e^{-a d_*(x,u)}$ by (4). On dividing by $w_C$ this gives at most $C b^p e^{-a'd_*(x,y)}$. Apply (7) to its exponential, which lies between $e^{-\rho}$ and $e^\rho$, then take logs. This proves (3).

For later use, (3) summed over sites bounds the mixed difference for adjoining disjoint sets $I,J$ outside any base by
$$
                  C b^p |I||J|e^{-a'd_*(I,J)} .                      \tag{9}
$$
In particular with base empty this controls the failure of additivity on two distant pieces. The result does not rely on exact factorization when a separating band is clamped.

