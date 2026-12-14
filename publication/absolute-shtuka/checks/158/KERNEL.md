# Kernel comparisons at a first odd precision and at precision eight

**Komorebi P. · Research checkpoint 158 · 14 December 2026**

This is a working derivation for the next revision of *Toward an Absolute Shtuka*. We use the conventions of [edition 0.11](https://github.com/KomorebiP/The-Komorebi-Program/tree/d91fb4fd98e2aa46817b7de7ec946b4d7e6a90fa/publication/absolute-shtuka). The results below are written arguments awaiting independent review. We have not changed the published paper or its Lean declarations.

## 1. The comparison we can make

Throughout, $G=G_{\mathbb Q_p}$, $H=\ker\chi$, with the oriented roots of unity of Supplement 155. On $H$ define
$$
 g(c^{1/N})/c^{1/N}=\zeta_N^{\kappa_{N,g}(c)},\qquad N=p^b,
$$
for nonzero $c$ fixed by $H$. This uses the indicated orientation. A different choice of the radical leaves the character on $H$ unchanged. We write $\kappa_g=\kappa_{p,g}$.

We retain the ordered interval action on finite covers used in Supplement 155, the cyclic primitive of main §15 and the period action of Supplement 155, §20. These are inputs to the proofs. Put $X=E_{12}$, $Y=z E_{21}$, $x=I+X$, $y=I+Y$, $P=xy$, and $R(M)=M_{12}/M_{11}$ whenever the denominator is a unit. Use $r_g=R(f_g)$ for $f_g=b^{-1}g(b)$ with $b$ the oriented interval, and $C_g=d_h+S-\rho_h(gS)$ where $h=\chi(g)$ and $(\varphi-1)S=d_F$. Thus $C_g=S-gS$ on $H$.

**Theorem 1.** For every odd prime $p$ and every $g\in H$ we have
$$
 [z]C_g=[z]r_g
 =-\sum_{a=1}^{p-1}a^2\kappa_g(1-\zeta_p^a)\quad\bmod p .
$$
In particular the kernel test holds in weight three at this precision. By the unit descent argument of §20, the equality at this weight extends to the full group after a unique constant adjustment in this quotient. Indeed if $J=[z](C-r)$ then $J$ factors through the units and $2J(h)=(1-h^3)J(-1)$, so we add the coboundary of $-J(-1)/2$.

**Theorem 2.** For $1\le m\le(p-1)/2$ put
$$
 W_m(a)=\binom{a+m}{2m}+\binom{a+m-1}{2m}.
$$
For every odd prime $p$ the cyclic side satisfies
$$
 [z^m]C_g=-\sum_{a=1}^{p-1}W_m(a)\kappa_g(1-\zeta_p^a)\quad\bmod p,\qquad g\in H.
$$
Only the first of these coefficients is identified here with the actual path. The other entries are targets for a geometric calculation.

### The first path coefficient at every prime power

For $N=p^b$, including powers of two, we claim the more precise formula
$$
 [z]r_g=-\sum_{a=1}^{N-1}a^2\kappa_{N,g}(1-\zeta_N^a)
                 \pmod N,\qquad g\in H. \tag{1}
$$
Use the spatial cover $t^N=s$, labeling the sheets at the initial tangent by $t=\zeta_N^j s^{1/N}$. For $1\le a<N$ adjoin an $N$th root of $1-\zeta_N^a t$. Its branch equal to one at the initial tangent has coefficients fixed by $H$. On the principal sheet at the terminal tangent its value is an $N$th root of $1-\zeta_N^a$. The action of $b^{-1}g(b)$ on that radical therefore adds $\kappa_{N,g}(1-\zeta_N^a)$ to its exponent. The sign is positive for a positive simple loop about a simple zero.

Write a word of zero total $x$ exponent as a product of $x^j y^n x^{-j}$. Rightmost continuation first puts the principal sheet on sheet $-j$, so the conjugate contributes $n$ to the $a$th radical precisely when $j=a\bmod N$. The first-order matrix of the conjugate is
$$
 I+nz\begin{pmatrix}j&-j^2\\1&-j\end{pmatrix}.
$$
Hence its contribution to the first coefficient is $-nj^2$. The omitted class $a=0$ contributes zero. The matrix coefficient and the sheet counts are read on finite quotients, so the result on ordinary commutators passes by continuity to $f_g$. This proves (1). At $N=3$ the product of the two factors is $3$, since both exponents are one modulo three. At $N=8$ the odd factors have product $2$, those at $2,6$ also have product $2$, and the weight at $4$ vanishes. Thus the answer is $-5\kappa_{8,g}(2)=-\kappa_{8,g}(2)$ because $H$ fixes $\sqrt2$.

## 2. The prime primitive and its principal part

Work in $\mathbb F_p((u))$, $q=1+u$. Write $\equiv_+$ for equality modulo $u\mathbb F_p[[u]]$, retaining the constant coefficient. Put $b_m=[z^m]d_F\bmod p$. All inverses below are Laurent inverses. Define $c_j(v)=[T^j]T/((1+T)^v-1)$ on the units and zero on multiples of $p$.

In the notation of main §15, differentiate $\exp J$ at the point variable $Z=1$. Since $J(1)=0$ this gives $J'(1)$. In the $m$th coefficient the logarithm supplies $-1/m$, the coefficient of $Y^a$ in $K(Y)^m$ is $\binom{a+m-1}{2m-1}$ and differentiation supplies $a$. Their product is $-W_m(a)$. For $2m\le p-1$, $W_m$ is an even polynomial over $\mathbb Z_p$ divisible there by the square of its argument, by the product formula
$$
 W_m(a)=\frac{a^2\prod_{i=1}^{m-1}(a^2-i^2)}{m(2m-1)!}.
$$
Thus all shells with $p\mid a$ vanish after reduction. With $U=u^p$ we obtain
$$
 b_m=-\sum_{i=1}^{p-1}\sum_{j\ge0}U^{j-1}
           \left.\sum_{v\ge1}W_m(v)c_j(v)Y^v\right|_{Y=q^i}. \tag{2}
$$
The inner expression is the rational function specified by its expansion at zero. We do not substitute into an infinite series at a boundary point.

The factorial cutoff in main §15 bounds the Newton degree of $c_j$ modulo $p$ by $p(1+\lfloor j/(p-1)\rfloor)-1$. Multiplication by $W_m$ increases this bound by at most $2m$. Using $\sum_{v\ge0}\binom vk Y^v=Y^k/(1-Y)^{k+1}$ and $\operatorname{ord}_u(1-q^i)=1$, each summand has order at least
$$
 p(j-1)-p(1+\lfloor j/(p-1)\rfloor)-2m. \tag{3}
$$
The bound is nondecreasing in $j$.

For $p\ge5$ the value at $j=p-1$ is at least $p(p-4)-(p-1)>0$. When $0\le j<p-1$, the coefficient $c_j(v)$ modulo $p$ depends only on $v\bmod p$, since only binomial coefficients through degree $j+1<p$ enter the reciprocal. Grouping by this period gives a denominator $1-q^{ip}$ of order $p$. We may extend the sum on representatives $a=1,\ldots,p-1$ to all $j$ since the restored tail has order at least $p(p-2)-p>0$. Summing over $j$ on each representative yields
$$
 b_m\equiv_+\sum_{a,i=1}^{p-1}
   \frac{W_m(a)q^{ai}}{(1-q^{pa})(1-q^{pi})}. \tag{4}
$$
In particular $u^{2p}b_m$ is integral.

Let $h(X)=\sum_{i=1}^{p-1}X^i/i$ over $\mathbb F_p$. Expand
$$
 \frac{1}{1-q^{pi}}=\frac{-U^{-1}-1/2}{i}+\frac12+U E_i(U),
 \qquad E_i\in\mathbb F_p[[U]].
$$
For a fixed $i$ the last term has no pole in (4) and its constant is $-E_i(0)\sum_a W_m(a)/a=0$, by the pairing $a,p-a$. The contribution of the middle term before the factor $1/2$ is
$$
 \sum_a W_m(a)\left(\frac1{1-q^a}-\frac1{1-q^{pa}}\right).
$$
Indeed sum the geometric series over $i=1,\ldots,p-1$. This expression also vanishes modulo positive powers. To see this, put $F(u)=\sum_a W_m(a)/(1-q^a)$. Its only possible pole is simple and the pole coefficient is $-\sum_a W_m(a)/a=0$. The expression is $F(u)-F(u^p)$, which has zero constant. Consequently
$$
 b_m\equiv_+(-U^{-1}-1/2)
       \sum_{a=1}^{p-1} W_m(a)\frac{h(q^a)}{1-q^{pa}}. \tag{5}
$$
In particular the pole order is at most $2p-1$ since $h(1)=0$.

## 3. Reading the character at one finite cyclotomic level

We give the comparison of additive characters explicitly. Take $\pi=\zeta_{p^n}-1$, $\delta=\zeta_p-1$, and normalize $v(\pi)=1$. Write $e=v(p)=p^{n-1}(p-1)$ and $d=v(\delta)=p^{n-1}$. We use $n=2$ for $p\ge5$ and $n=3$ for $p=3$. In both cases $e>2p$.

Let $B$ be a lift of the nonpositive part of $b_m$ to a Laurent polynomial with integral coefficients, supported in degrees at least $-2p$. Suppose that $L$ is fixed by $H$, $\Theta^p=L$, and $Y=A\Theta$ for some nonzero $A$ fixed by $H$. Suppose
$$
 v\left(\frac{Y^p-1}{\delta^p}-B(\pi)\right)>0,
 \qquad v(B(\pi))>-2p. \tag{6}
$$
Then for any solution $\alpha^p-\alpha=b_m$ in the period field of §20,
$$
                 g\alpha-\alpha=\kappa_g(L)\qquad(g\in H). \tag{7}
$$

**Proof.** Put $y=(Y-1)/\delta$. Condition (6) gives $v(Y^p-1)>pd-2p>0$, so $Y$ has residue one. If $0<v(Y-1)<d$, the term $(Y-1)^p$ alone has least valuation in $Y^p-1$ since $e=(p-1)d$. It follows that $v(y)>-2$. If $v(Y-1)\ge d$ this is automatic. From $(1+\delta)^p=1$ we have $p/\delta^{p-1}\equiv -1$ with error of valuation at least $d$. For $2\le k<p$ the coefficient $\binom pk\delta^{k-p}$ has valuation $(k-1)d>2k$ at these levels. Thus
$$
                     v(y^p-y-B(\pi))>0 .
$$

In the characteristic-$p$ field, $u^2\alpha$ is integral by the pole bound. Take a lift of its $n$th coordinate and divide by $\pi^2$ to get $w$. The equation for $u^2\alpha$ is
$$
 (u^2\alpha)^p-u^{2p-2}(u^2\alpha)=u^{2p}b_m .
$$
At this coordinate it holds modulo $p$. After division the error has valuation at least $e-2p>0$, and positive Laurent terms have positive valuation. Thus $v(w^p-w-B(\pi))>0$ and $v(w)\ge-2$. In mixed characteristic all cross terms in $(w-y)^p$ have valuation at least $e-2p>0$. Hence $w-y$ is integral with residue in $\mathbb F_p$, since it solves the Artin–Schreier equation with zero right-hand side in the residue field. This residue is fixed by $H$. Now $g(y)-y=Y(\zeta_p^{\kappa_g(L)}-1)/\delta$ reduces to $\kappa_g(L)$. The quantity $g\alpha-\alpha$ belongs to $\mathbb F_p$, and its image after taking this coordinate agrees with the residue of $g(w)-w$, since the coordinate error after division by $\pi^2$ has valuation at least $e-2>0$. This proves (7). $\square$

### The comparison for $p\ge5$

Take $n=2$. Put $\xi=1+\pi$, $X_a=\xi^a$ and choose
$$
 L=\prod_{a=1}^{p-1}(1-\zeta_p^a)^{W_m(a)},\qquad
 Y=\Theta\prod_{a=1}^{p-1}(1-X_a)^{-W_m(a)},\qquad \Theta^p=L .
$$
We verify (6). Put $h_0(X)=(1-X^p-(1-X)^p)/p\in\mathbb Z[X]$. Its reduction is $h(X)$ by the binomial formula. Then
$$
 Y^p=\prod_a\left(1+\frac{p h_0(X_a)}{(1-X_a)^p}\right)^{W_m(a)} .
$$
Each correction has valuation at least $e-p$. Products of two corrections have valuation at least $2(e-p)>p^2=pd$. After subtracting one and dividing by $\delta^p$ we may keep only the linear sum, up to positive valuation. From $(1+\delta)^p=1$ we obtain
$$
 \frac{p}{\delta^p}
 =-\delta^{-1}\left(1+\frac{p-1}{2}\delta+O(\delta^2)\right)^{-1}
 =-\pi^{-p}-\frac12+\text{an error of valuation at least }p .
$$
Here $\delta-\pi^p$ has valuation at least $e+1$ and the change of the inverse has valuation at least $e+1-2p\ge p$. The error in the last display is harmless because $h_0(1)=0$, so each fraction $h_0(X_a)/(1-X_a)^p$ has valuation at least $1-p$.

It remains to identify the nonpositive part of
$$
 (-\pi^{-p}-1/2)\sum_a W_m(a)\frac{h_0(X_a)}{(1-X_a)^p}.
$$
In the formal parameter $u$ with $X_a=(1+u)^a$ this is a Laurent series over $\mathbb Z_p$ of pole order at most $2p$. The leading coefficient of $(1-X_a)/u$ is a unit. Reduction in characteristic $p$ therefore gives exactly the right side of (5). Two lifts of its nonpositive part differ at $\pi$ by terms of valuation at least $e-2p>0$. This proves (6). By (7) and $C_g=S-gS$, the coefficient is $-\kappa_g(L)$ as claimed.

### The calculation at three

Now $m=1$, $p=3$. Formula (3) is positive for $j\ge5$. For $0\le j\le4$ put $a_j(v)=v^2 c_j(v)$ and $D_j=3(1+\lfloor j/2\rfloor)+1$. In (2) the contribution of $j$ is
$$
 -u^{3(j-1)}\sum_{i=1}^2\sum_{k=0}^{D_j}\nabla^k a_j(0)
                         \frac{q^{ik}}{(1-q^i)^{k+1}} .
$$
Both omitted residue classes must be included. In ascending exponents from $-6$ through $0$ the rows modulo three are

| $j$ | $-6$ | $-5$ | $-4$ | $-3$ | $-2$ | $-1$ | $0$ |
|---|---|---|---|---|---|---|---|
|0|0|1|1|1|0|2|1|
|1|0|0|0|0|2|2|2|
|2|0|0|0|1|0|2|2|
|3|0|0|0|0|0|0|1|
|4|0|0|0|0|0|0|0|

For direct reproduction use $c_0(v)=1/v$ on units and $c_j(v)=-c_0(v)\sum_{k=1}^j\binom v{k+1}c_{j-k}(v)$, followed by ordinary forward differences. Terms with positive initial order are discarded. This gives $B(t)=t^{-5}+t^{-4}-t^{-3}-t^{-2}$.

Take $n=3$, $L=3$, $\Theta^3=3$, and
$$
 G(t)=1+t^3-t^4-t^5+t^8,\qquad Y=-\Theta G(\pi)/\pi^6.
$$
In the basis of ascending powers through degree $17$, the remainder of
$$
 3G(t)^3+t^{18}\{1+((1+t)^9-1)^3 B(t)\}
$$
modulo $1+(1+t)^9+(1+t)^{18}$ has coefficients modulo $27$
$$
 (0,0,0,0,0,0,0,0,0,0,9,0,9,18,9,0,0,9).
$$
This is obtained by monic polynomial division, also implemented in verify.py. Since $v(3)=18$, the unique term of least valuation is the term of degree ten, of valuation $46$. Dividing by $\pi^{18}\delta^3$ costs $45$. This gives (6) with residual valuation one. Equation (7) yields $[z]C_g=-\kappa_g(3)$. Equation (1) gives the same sign. This completes the proofs of Theorems 1 and 2.


### An explicit geometric test in degree two

At $p\ge5$ write a representative of an ordinary commutator word as an ordered product $\prod_i x^{j_i}y^{n_i}x^{-j_i}$, with matrix factors multiplied from left to right. Set
$$
 Q_1=\sum_i n_i j_i,\quad Q_2=\sum_i n_i j_i^2,\qquad
 D=\sum_{i<k} n_i n_k j_i j_k(j_i-j_k).
$$
The rank-one matrix in the proof of (1) is the column $(j,1)^t$ times the row $(1,-j)$. Its products show that $A=1+Q_1z+O(z^2)$ and $B=-Q_2z+Dz^2+O(z^3)$ in the first row. Thus $[z^2]R=D+Q_1Q_2$. For $f_g$, $g\in H$, the scalar theorem gives $A=1$, so the extra product vanishes. These expressions are evaluated on finite quotients by the matrix coefficients and by the radical counts from (1). They therefore have well-defined limiting values on the path without choosing an infinite word.

As $W_2(a)=a^2(a^2-1)/12$, the **remaining geometric identity** for this coefficient modulo $p$ is exactly
$$
  12D+\sum_i n_i(j_i^4-j_i^2)=0\pmod p . \tag{10}
$$
The second sum is read on the $p$-sheeted power cover. Its value at residue zero has weight zero. The first sum uses the actual order of the factors.

Set $u_j= x^j y x^{-j}$. Take the word $[u_1,u_2][u_{-2},u_{-1}]$. All single-variable sums $\sum_i n_i F(j_i)$ vanish, whereas $D=-8$. Indeed $[u_a,u_b]$ contributes $b^2-a^2$ in the top-left entry of degree two and $2ab(a-b)$ in the top-right entry. Thus the diagonal corrections $3$ and $-3$ cancel and the two upper entries are both $-4$. The top-left entry agrees with one through the tested order. Nevertheless (10) fails at every prime $p\ge5$. This rules out a deduction from the single-variable counts and that truncated diagonal alone on arbitrary words. We do not assert that the word is a Galois interval.

**Proposed test using five marks.** Transport between the five boundary parenthesizations of a real cell of $\overline M_{0,5}$ is the next geometric constraint to try. First establish the exact relation on the chosen tangential lifts, including orientation. Keep the ordinary two-letter word algebra through length five before passing to the alternating quotient. With the lower coefficients fixed, the degree-five variations of a product are linear in the degree-five unknowns. Reduce the resulting equations against the functional in (10), including the inhomogeneous terms from lower degrees. For small primes retain the integral word basis throughout to avoid division by five. A nonzero value on a homogeneous solution would disprove sufficiency of the chosen truncated equations, without disproving (10) on the actual path. This route is a proposal.

## 4. A path formula modulo eight

The next observation concerns the path only. It does not assume a lift of the comparison.

**Lemma.** For a commutative ring and matrices of determinant one, write $N_{11}=a$, $N_{21}=c$. Whenever the denominators are units,
$$
 R(MN)=R(N)+\frac{R(M)}{a(a+cR(M))}. \tag{8}
$$
This follows by dividing the first row of $MN$ by $M_{11}$ and subtracting $N_{12}/a$. On the subgroup congruent to the identity modulo two, $R$ is therefore additive modulo eight. Indeed $a^2-1$ and $acR(M)$ are divisible by four and $R(M)$ by two. This uses $(1+2t)^2=1+4(t+t^2)$, also valid for series. The subgroup can have nontrivial commutators modulo eight.

**Theorem 3.** In the dyadic setting let $n$ be a power of two with $n>4d$, $d\ge1$. Use the cover and tangents of Supplement 155, §11 as specified by the equation below. Let $\eta=\zeta_{2n}$, $\xi=\eta^2$, and for $c\in\mu_{2n}$ define
$$
 x_{\rm sp}=-\frac{(v^n-1)^2}{4v^n},\qquad
 k_c=\frac{b_c}{a_c},\quad
 a_c=\begin{cases}1-c&c\ne1\\2i/n&c=1,\end{cases}\quad
 b_c=\begin{cases}\eta-c&c\ne\eta\\-2i\eta/n&c=\eta.\end{cases}
$$
Use $i=\zeta_4$ with positive orientation. For each $j=0,\ldots,n-1$ write
$$
 P^{-j}=\begin{pmatrix}A_j&B_j\\C_j&D_j\end{pmatrix}
$$
with $C_j$ here denoting the entire lower-left entry. Set
$$
 U_j=\frac{A_j^2}{1-2A_j C_j},\qquad
 V_j=\frac{-z B_j^2}{1+2z B_j D_j}.
$$
Then on $H$ we have
$$
 \frac{r_g(z)}2\equiv\sum_{j=0}^{n-1}
   \left(U_j\kappa_{4,g}(k_{\xi^j})+
         V_j\kappa_{4,g}(k_{\eta\xi^j})\right)\pmod4 \tag{9}
$$
in coefficients $z^\ell$ with $2\ell+1\le d$. In contrast with the reduction modulo two, the calculation retains the negative sign and both denominators.

**Proof.** By the ordered-cover construction for the lifted interval, $f_g$ belongs to the subgroup of this cover. Its image is generated as a normal subgroup by the images of $x^2,y^2,P^n$ using the presentation of the deck group. Work modulo eight and truncate the length filtration after $d$. The first two matrices are congruent to the identity modulo two. For $1\le k\le d$ we have $v_2\binom nk=v_2(n)-v_2(k)\ge3$ and $P-I$ has positive length, so $P^n$ is the identity here. Hence (8) makes $R/2$ an additive map to the indicated series modulo four on the subgroup. The use of the truncated matrix algebra is valid since omitted terms cannot contribute to an entry of smaller length.

The peripheral loops at $\xi^j$ and $\eta\xi^j$ have images represented up to conjugacy within the subgroup by $P^{-j}x^2P^j$ and $P^{-j}y^2P^j$. Applying $R/2$ to these matrices gives exactly $U_j,V_j$ by multiplication. Access paths inside the subgroup do not affect this character. The remaining loops at zero and infinity give zero because $P^n$ vanishes in the group quotient. The abelianization of the punctured parameter sphere is generated by the peripheral loops with their total relation. Its coordinates modulo four at the finite punctures are read by fourth roots of $v-c$, with infinity omitted. Along the lifted arc, $a_c,b_c$ are the leading endpoint coefficients in the half-parameters. Continuing a chosen fourth root identifies these two fourth roots up to a fourth root of unity, fixed by $H$. The difference under $g$ is therefore $\kappa_{4,g}(b_c/a_c)$. This establishes (9). Reducing (9) modulo two recovers the square-root formula in the paper. $\square$

**Sharp obstruction.** Direct multiplication gives
$$
 [x^2,y^2]=
 \begin{pmatrix}1+4z+16z^2&-8z\\8z^2&1-4z\end{pmatrix},
 \qquad R([x^2,y^2])=-8z\bmod16 .
$$
Consequently the same character on the whole cover subgroup cannot factor through its abelianization modulo sixteen from length three on. This is an obstruction to that calculation, not a counterexample on the restricted set of Galois interval values.

## 5. A way beyond the first abelian cover

There is a useful alternative filtration. For $A=(\mathbb Z/p^b)[[z]]$ and an ideal $I$ of finite index in its power-series topology consider the subgroup of determinant-one matrices with first row $(1,0)$ modulo $I$. At fixed finite length use the corresponding truncation, or impose $z^s$ among the generators of $I$. On this subgroup (8) makes $R\bmod I^2$ additive, because $a=1\bmod I$ and $R(M)\in I$. This requires no divisibility of the lower-left entry. In particular $I=(z^s)$ doubles the number of known coefficients at a fixed precision.

For an actual path with $f_{11}=1$, choose a word $W$ whose top row $(a,b)$ agrees with that of $f$ modulo $I$. This is possible in the finite quotient by the definition of the closed word image. Put $c=W_{21}$ and $r_0=b/a$. Then $fW^{-1}$ belongs to the row subgroup and
$$
 R(fW^{-1})=\frac{a^2(r-r_0)}{1-ac(r-r_0)}
            \equiv a^2(r-r_0)\pmod{I^2}.
$$
The next block can thus be read by an abelian character on the inverse image of a row stabilizer. A different reference word changes the abelian coordinate together with the offset, leaving the reconstructed value unchanged. The subgroup and such a character specify a finite-cover calculation, but we still need its geometric evaluation. Higher covers can have nonzero genus, so a list of puncture radicals alone has no general justification there.

## 6. Remaining tests

1. Compare (9) with the next Witt digit of the cyclic solution. First test index one, where (1) predicts $-\kappa_{8,g}(2)$. A match of the reduction modulo four leaves a binary discrepancy. When $C-r$ on $H$ is divisible by four, division by four and reduction modulo two gives an additive difference there. To invoke the two-element theorem one can test the original cocycle modulo eight without dividing it on the full group.
2. At odd primes compare the actual path at index two with Theorem 2 for $p\ge5$. Here $W_2(a)=a^2(a^2-1)/12$. Formula (1) uses only abelian counts. At the next coefficient order enters. A trace or inertial calculation cannot simply discard this information.
3. An independent mixed comparison has to carry the witness action, including $h=[\delta]$ over $\mathbb F_p[\delta]/(\delta^2)$. After this first test, prove compatibility on higher nilpotent extensions and descent on overlaps. On a square-zero extension, differences of two lifts that agree after reduction take values in the additive endomorphisms tensored with the ideal for locally free objects. Composition gives the corresponding cocycle law. One still needs existence and vanishing or canonical selection of the discrepancy, including the actual coefficient action.
4. Prove that the independent comparison selects a primitive normal generator and the integral extensions of the whole flag. A line isomorphism integral with integral inverse at each finite prime has rational scaling $\pm1$ on a fixed rational line with specified lattices. This observation requires those lattices to be identified first. It cannot rule out higher shears. Use the equal-determinant example of Supplement 154, Proposition 16.2, as a rejection test. Only then compare the real measurement and the global degree.

These results do not establish independent absolute recognition, the absolute shtuka or any new radical inequality.
