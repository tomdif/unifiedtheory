# Leading Wilson susceptibility at the prescribed coupling

[Vacuum response](WILSON_VACUUM_RESPONSE.md) · [Explicit token](WILSON_VACUUM_TOKEN.md) · [Trial family](WILSON_SEQUENCE_SELECTION.md) · [Cell curvature](WILSON_CELL_CURVATURE.md)

For the reference cube, the scale dependence of the actual coefficients gives a sharp leading term in the variance of the Wilson action. The real coefficient interval can have fixed width. This is a mathematical deduction using the same [pinned input](https://github.com/yang-mills-group/YM/tree/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM) and assumptions as [Vacuum response](WILSON_VACUUM_RESPONSE.md). We inspected those statements without rebuilding the formalization. Paths below are relative to that tree, with `F/` denoting `FullVolume/`.

## 1. Result

Keep the reference period index $p$ fixed as $N\to\infty$. Use the notation of Vacuum response §1, with $W_i=(P_pD_i)^4$, $H_i=B+\xi\log D_i$, $t_N$ the prescribed bare coupling, $S$ the sum of fundamental half traces, and $Z_N(b)$ the Haar partition with price $6W_N-S$. There is a constant $c_p>0$ independent of $N$ such that the bare partition has no zeros on $|b-t_N|<2c_p$. Uniformly for real $|b-t_N|\le c_p$,
$$
 \boxed{\displaystyle
  \frac b{W_N}\mathbb E_b(6W_N-S)=\frac92+O_p(b^{-57/256}),
  \qquad
  b^2\chi_N(b)=\frac{b^2}{W_N}\operatorname{Var}_b S
                     =\frac92+O_p(b^{-49/256}).}                 \tag{1}
$$
Consequently for the elementary scalar cell the squared-weight fraction in [Cell curvature (2)](WILSON_CELL_CURVATURE.md#1-the-scalar-estimate) through fixed physical energy $E_*$ is $O_{p,E_*}(1/D_N)$ under its stated noncancellation condition. This concerns a specific microscopic reading. No positive lower bound on spectral support follows from (1).

## 2. Summable sensitivity of the coupling update

Write
$$
        a=31/32,\qquad \sigma=1/10,\qquad g=1/128 .
$$
Use $A_i$ for `stow` at step $i$ in `F/Gain/Motion.lean`. Retaining the explicit factors instead of the prefix bound gives
$$
     0\le A_i\le C H_i^{-\sigma},\qquad
              \sum_{i\ge0} A_i H_{i+1}^{-a}<\infty .              \tag{2}
$$
Indeed `stow` is twice `fn` of `F/Table/Mirth.lean`. By `chores` in `F/Sym/Purse.lean` it is
$$
 \frac{2v\,\mathrm{Time.credit}(G,\mathrm{params}_i)
                  \,\delta E(H_i)}{\mathrm{threshold}_i^2}
$$
with the same fixed gain parameter $v$ throughout the campaign. By `authorized` in `AnalyticBridge/VERIFIED_RESET_STEP/Tables.lean` the credit is at most $1/64$, uniformly over the stage. By `Next/SCHEDULE/Dues.lean`, `F/Gain/Quotes.lean` (`hip`, `trade`) and `RG/History.lean`,
$$
 \delta E(H_i)=H_i^{-11/10},\qquad
 \mathrm{threshold}_i=H_i^{-1/2}\exp((\log\log H_i)^2).
$$
Nonnegativity also follows from `Pulse.cost` below. Since $H_{i+1}-H_i\ge \xi\log3>0$ and $a+\sigma=171/160>1$, these bounds prove (2).

For the difference $d_i$ of two real trial coefficients use [Trial family §2](WILSON_SEQUENCE_SELECTION.md#2-how-far-a-trial-moves-the-bare-coefficient). Its inequality for $M_i=\max_{i\le j\le N}|d_j|$ is
$M_i\le(1+4 A_i H_{i+1}^{-a})M_{i+1}$. By (2), $|d_0|\le C|d_N|$ uniformly. Thus $|\mathcal B_N'(s)|\ge c>0$ on $|s|<1$, where $\mathcal B_N$ is the trial bare coupling and $d_0$ uses the fixed positive `beamWidth`. The Montel argument in [Vacuum response §6](WILSON_VACUUM_RESPONSE.md#6-the-bare-disk-and-the-real-susceptibility) now gives a fixed bare disk. Decrease $c_p$ so that each real $|b-t_N|\le c_p$ is attained with $|s|\le r_p/2$ in the common trial disk of that note.

## 3. Analytic estimates per incoming level

Fix one such real trial, and put $\bar\beta_j=\beta_j(s)$, $\bar\beta_N=b$. We estimate Taylor coefficients at this trial in the **bare** displacement $\tau$. Locally this coordinate exists by the derivative bound above. For each $i\le N$ we construct power series for the levels $j\ge i$ on
$$
                         |\tau|\le R_i=\epsilon H_i^a ,
$$
where $\epsilon>0$ is a sufficiently small constant. The radii depend on the level at which we stop. Only a neighborhood of zero must coincide with real trials. We do not assert that large complex bare displacements are simultaneously represented at every level.

For real scalar or normed-space coefficients write
$\|u\|_R=\sum_{k\ge0}\|u_k\| R^k$ for $u=\sum_k u_k\tau^k$. Use the maximum norm in each product space. A sequence of multilinear forms of orders $k\ge1$, each of norm at most $T$, evaluated on a series of norm $d\le1/2$ has total coefficient norm at most $T d/(1-d)\le2Td$. This follows from the triangle inequality for each Cauchy product. Real coefficients suffice, even for estimates of the scalar series on complex disks.

Write $B_j$ for the displacement of $\beta_j$, $U_j$ for that of `pitch` and $X_j$ for that of `realm`. Put $Y_j=(U_j,X_j)$ in the completed space of Vacuum response §4. The following rules determine their germs.

* $B_N=\tau$. The scalar coordinate is $\mathrm{pitch}=H_j^{1/32}\sqrt{\beta_j/H_j}$. By `Contest.bound`, $3H_j/4\le\bar\beta_j\le5H_j/4$. The square-root series therefore gives $\|U_j\|_R\le K H_j^{-a}\|B_j\|_R$ whenever $\|B_j\|_R\le H_j/8$, for an absolute $K\ge1$. For example expand $(1+B_j/\bar\beta_j)^{1/2}$ and bound its positive-order coefficients in modulus by one.
* $X_N$ is given by a series on $U_N$ with positive-order multilinear norms at most $g$. At $j<N$, $X_j$ and $B_j-B_{j+1}$ are series on $Y_{j+1}$ with positive-order multilinear norms at most $g$ and $A_j$, respectively. These series have zero constant term. To verify this use `shineTop` and `shinePoint` in `F/Gain/Cannon.lean` **at the chosen real contest**, with `nestTop`, `forthB` and `owed` in `F/Gain/Dance.lean`. The scalar represented by `drum` is $\beta_j-\beta_{j+1}-\alpha_j$, with fixed $\alpha_j$. `Hits.jingle` in `F/Gain/Rate.lean` subtracts the center values and `Pulse.fares` in `F/Amp/Shelf.lean` bounds every positive order by the indicated price. These equalities apply to nearby actual real inputs, since their displacement tends to zero by `Contest.score` and `zipped`. The isometry uses the activity seminorm before taking the completion.

Here are details that make the radii uniform. Work at $R=R_i$ and put $M_j^*=\max_{j\le l\le N}\|B_l\|_R$. Let
$$
    K_*=\exp\left(4K\sum_{j\ge0}A_j H_{j+1}^{-a}\right).
$$
Descending induction gives
$$
 \begin{aligned}
 M_j^*&\le R\prod_{j\le l<N}(1+4K A_l H_{l+1}^{-a})\le K_*R,\\
 \|Y_j\|_R&\le 2K H_j^{-a} M_j^* .                              \tag{3}
 \end{aligned}
$$
Choose $\epsilon$ so $K_*\epsilon\le1/8$ and $2K K_*\epsilon\le1/(16e)$. Since $H_j>1$, this keeps the scalar and multilinear series within their indicated bounds. At the top $\|X_N\|_R\le2g\|U_N\|_R$. Given (3) at $j+1$, the update costs at most $2 A_j\|Y_{j+1}\|_R$ in the first line. The new activity costs at most $2g\|Y_{j+1}\|_R\le K H_j^{-a}M_j^*$. Adding the scalar-coordinate bound proves the second line, including the possible loss from summing a maximum norm over coefficients. This proves existence by convergent compositions. Each series agrees locally on the real axis by the rules above and finite descent.

At radius $R_j$, summing the increments of $B$ and using (2)–(3) gives
$$
       \|B_j-\tau\|_{R_j}
        \le C R_j \sum_{l=j}^{N-1} A_l H_{l+1}^{-a}
        \le C (N-j) H_j^{-\sigma}.                              \tag{4}
$$
For the step from $j$ to $j-1$, write $F_{j-1}$ for the real correction (3) of Vacuum response, evaluated on the varying incoming data. Retaining the scale factor $v_j=\mathrm{fire}/2=H_j^{1/256}/2$ in (6)–(7) there improves the bound on its order-$k$ Taylor form to
$\delta_{j-1}(4e/v_j)^k$. This follows from the factor $v_j^{-k}$ on each line before polarization. See `F/Sector/Reign.lean` for `fire` and `F/Table/Mirth.lean` for the fine hat identification. The line argument works unchanged around the current real contest by its own `mildS` and `sparkN` bounds. Inserting $Y_j$ using (3), and omitting the constant, yields
$$
      \|F_{j-1}(\tau)-F_{j-1}(0)\|_{R_j}
                   \le C H_j^{-\eta},\qquad \eta=1/4+1/256.       \tag{5}
$$
Indeed $\delta_{j-1}\le H_j^{-1/4}$ and the ratio in the geometric sum is at most $1/(4v_j)$.


## 4. The two normalization factors combine

At the step $j\to j-1$ let $J$ count free fine bonds. By `count_clear` in `SectorNext/VACUUM_NORMALIZATION/ForestLine.lean`,
$$
               J=3W_j+W_{j-1}.
$$
The forest fixes one bond for each fine site other than the coarse roots. The penalty $\kappa>0$ is fixed once for this calendar. In `RG/History.lean`, `Calendar.op` uses the single `Calendar.kernel` at every level and period. Its positive penalty in `RG/Patch.lean` enters `RG/Block.lean`, `penaltyWeight`.

Let $\beta=\bar\beta_j+B_j(\tau)$ on $|\tau|\le R_j$. Decrease $\epsilon$ in (3) so $K_*\epsilon\le1/16$. Then $|\beta/\bar\beta_j-1|\le1/12$. The one-link integral of [Explicit token](WILSON_VACUUM_TOKEN.md) satisfies
$$
       \log A(\kappa\beta)=C_\kappa-\tfrac32\log\beta
                                      +O(H_j^{-1})                 \tag{6}
$$
on this disk, with logarithms real at the center and holomorphic throughout. In detail, for $t=\kappa\beta$,
$$
 A(t)=\tfrac2\pi\int_0^2 e^{-t u}u^{1/2}\sqrt{2-u}\,du
     =\tfrac{2\sqrt2}\pi\Gamma(3/2)t^{-3/2}
                                      +O((\Re t)^{-5/2}).
$$
The error follows by replacing $\sqrt{(2-u)_+}$ by $\sqrt2$ on $u\ge0$, with pointwise error bounded by $C u$. Here $\Re t\asymp |t|\asymp H_j$ with constants depending on the fixed penalty. For large $H_j$ the relative error is $O(H_j^{-1})$. For bounded $H_j$ the uniform logarithm bound of Explicit token (2), and compactness at positive real centers, give (6) with an enlarged constant.

The incoming vacuum has already been removed in $L_{j-1}$. Hence by Explicit token (1),
$$
 \begin{aligned}
 L_{j-1}(\beta)
   &=C_j-4W_{j-1}\log A(\kappa\beta)-\tfrac32 J\log\beta\\
   &=C'_j-\tfrac92(W_j-W_{j-1})\log\beta+O(W_{j-1}H_j^{-1}).
 \end{aligned}                                                     \tag{7}
$$
All $C'_j$ are constant in $\tau$. The coefficient in the second line uses $6W_{j-1}-3(3W_j+W_{j-1})/2$. In particular this cancellation keeps track of the number of coarse roots even if a block is small.

To replace $\log\beta$ by $\log(b+\tau)$ put $T_j=H_N-H_j=\xi\log(D_N/D_j)$. At the real center, `Relays.drift` in `Shoot/Criteria.lean` and `Drifting` in `Shoot/Reach.lean`, supplied by `Plato.firm`, give
$$
                  |\bar\beta_j-b|\le \tfrac54 T_j.
$$
Indeed each step's increase differs from the hatted increase by at most a quarter of that increase. Since $(N-j)\xi\log3\le T_j$, (4) gives $|\beta-(b+\tau)|\le C T_j$. Both arguments have real part at least $H_j/2$. Integrating the derivative of the logarithm on the segment gives an error $\le C T_j/H_j$. Combining with (7),
$$
 \left|L_{j-1}(\bar\beta_j+B_j(\tau))-C'_j
          +\tfrac92(W_j-W_{j-1})\log(b+\tau)\right|
          \le C W_j(1+T_j)H_j^{-1}\qquad(|\tau|\le R_j).          \tag{8}
$$

## 5. Summing Taylor coefficients

On the real trial germ the log partition is
$$
 \log Z_N(b+\tau)=\log Q_N(s(\tau))+
    \sum_{j=1}^N\left[
       L_{j-1}(\bar\beta_j+B_j(\tau))-W_{j-1}F_{j-1}(\tau)\right]
$$
by [Vacuum response (10)](WILSON_VACUUM_RESPONSE.md#5-assembling-the-unnormalized-logarithm). Here $s(\tau)=s+B_0(\tau)/\mathrm{beamWidth}$. At radius $R_0=\epsilon H_0^a$ we can decrease $\epsilon$ depending on $p$ so $|s(\tau)|\le 3r_p/4$ by (3). The uniform upper and positive modulus lower bounds for $Q_N$ on this trial disk imply $O_{p,k}(1)$ for every fixed positive-order Taylor coefficient of $\log Q_N(s(\tau))$, by Cauchy estimates on $Q_N$ and the logarithmic derivative. The radius $R_0$ is independent of $N$.

For fixed $k\ge1$, apply Cauchy's estimate separately to (8) at $R_j$ and the coefficient bound (5). Dividing by $W_N$, the combined error in the order-$k$ coefficient is at most
$$
 C_{p,k}\left[W_N^{-1}+
 \sum_{j=1}^N\frac{W_j}{W_N}
       \left((1+T_j)H_j^{-1-ak}+H_j^{-\eta-ak}\right)\right]
     =O_{p,k}(H_N^{-\eta-ak}).                                   \tag{9}
$$
Indeed $W_j/W_N=e^{-4T_j/\xi}$ and $H_N/H_j\le 1+T_j$. Every fixed polynomial power of $1+T_j$ is absorbed by $C e^{2T_j/\xi}$ and the remaining weights sum geometrically. This step compares Taylor coefficients of a finite sum and needs no common disk of radius $R_N$.

The leading terms in (8) telescope to $-\tfrac92(W_N-W_0)\log(b+\tau)$. The $W_0/W_N$ error is exponentially small in $H_N$ for fixed $p$. Thus, writing $q_N=W_N^{-1}\log Z_N$, we get
$$
  q_N^{(k)}(b)
     =(-1)^k\tfrac92(k-1)!\,b^{-k}
                       +O_{p,k}(b^{-\eta-ak}).                   \tag{10}
$$
For $k=1$, $q_N'=-\mathbb E_b(6W_N-S)/W_N$ and $\eta+a-1=57/256$. For $k=2$, $q_N''=\chi_N$ and $\eta+2a-2=49/256$. This proves (1). The remainder in (10) is smaller than the displayed term through $k=8$, since $\eta-k/32=(65-8k)/256$. For larger fixed orders it still gives a bound.

Finally, under these same limits the centered statistic $b(S-\mathbb E_b S)/\sqrt{W_N}$ converges in law to a centered Gaussian of variance $9/2$. To see this, take its real log moment generating function at fixed $t$. It equals
$$
 W_N\big[q_N(b+h)-q_N(b)-h q_N'(b)\big],\qquad h=tb/\sqrt{W_N}.
$$
The integrated second derivative in (1) gives the limit $9t^2/4$, uniformly for $t$ in compact sets. One may halve the real interval first to allow the two endpoint shifts. The convergence of the moment generating functions near zero gives convergence in law and of every fixed moment. This is a statement about the total action in the refining reference box. It supplies no distributional limit for a fixed physical local field.

