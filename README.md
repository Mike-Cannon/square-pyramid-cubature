# Minimal fully symmetric degree-five cubature on the square pyramid

Mike Cannon · Version 1.0.0 · 28 November 2026

[Paper PDF](pyramid-minimum.pdf) · [LaTeX source](pyramid-minimum.tex) · Reserved preprint DOI [10.5281/zenodo.24633293](https://doi.org/10.5281/zenodo.24633293)

## Result

Fifteen evaluations suffice to integrate every polynomial of degree at most five exactly on a square pyramid with full square symmetry. Earlier authors constructed rules with 15 nodes. This paper proves that every such rule needs at least 15, even when weights can be negative and nodes can lie outside the pyramid. It also describes every positive, strictly interior rule attaining that minimum.

| Question | Result |
| --- | --- |
| How few nodes can a fully symmetric rule use? | Exactly 15. With 14 or fewer nodes, neither possible arrangement satisfies the moment equations. |
| Which positive interior rules attain 15? | Two one-parameter families. One has two horizontal axis orbits and one diagonal orbit. The other has two diagonal orbits and one axis orbit. |
| What fixes a rule within either family? | The lower height of the repeated orbit type determines all nodes and weights. In the two-axis family, four nodes must lie below 0.87% of the pyramid height. |

## Contents

[Full paper](#abstract) · [Earlier work](#1-the-minimum-and-its-scope) · [Files](#files) · [How the rules were found](#how-the-rules-were-found) · [Verify the proofs](#verify-the-proofs) · [Licensing](#licensing)

## Abstract


Positive interior rules with 15 nodes are known for integrating polynomials of total degree at most five on the square pyramid. We prove that full square symmetry forces at least 15 nonzero-weight nodes, even for signed real weights and nodes anywhere in $`\mathbb R^3`$. With at most 14 nodes, the radial and angular moments force three four-point orbits, and the unique orbit of its type must lie at height one eighth of the pyramid. Under the 14-node budget, subtracting the three orbits leaves a univariate moment sequence supported on at most two points. For two horizontal axis orbits, the two order-three Hankel determinants of this sequence are incompatible. For two diagonal orbits, the shifted determinant forces the remaining off-centre orbit to have zero radial mass. We classify all positive interior minimizers into two one-parameter families and give an exact algebraic example in each. In the family with two axis orbits, four nodes must lie below 0.87% of the pyramid height. Lean 4 verifies the lower bound and the classification for finite weighted point sets and ordinary polynomial integration.

## 1. The minimum and its scope

Let $`P=\{(x,y,z):0\le z\le1,\ |x|,|y|\le1-z\}`$ and let $`I`$ denote ordinary volume integration over $`P`$. Its volume is $`4/3`$. A cubature rule is a finite set $`S`$ of distinct nodes with weights $`w_u`$, acting by $`Q(f)=\sum_{u\in S}w_u f(u)`$. Allow $`S\subset\mathbb{R}^3`$ and arbitrary real weights. Dropping zero-weight nodes preserves both the weighted sum and its symmetry; henceforth $`S`$ denotes the nonzero support. Full symmetry means that independent horizontal sign changes and interchange of $`x,y`$ preserve the support and weights. We say the rule is exact through degree five if $`Q(f)=I(f)`$ for every real polynomial of total degree at most five.

**Theorem 1.** 
Among fully square-symmetric real rules exact through degree five on $`P`$, the minimum cardinality of the nonzero support $`S`$ is 15. It is attained both by a rule with two horizontal axis orbits and one diagonal orbit and by a rule with two diagonal orbits and one horizontal axis orbit. Both constructions have positive weights, strictly interior nodes and three centreline nodes.

For comparison, Kubatko, Yeager and Maggi [1] derive a degree-five lower bound of 12 by a recurrence-matrix rank correction to the general dimension bound of 10. Their Table 1, p. 66, records 14 in the nonproduct column, without specifying the symmetry, weight signs or interiority of that entry. Table A5, p. 71, gives a positive 15-node formula with a centreline node below the base, and a positive interior 17-node formula. Their conversion to our height is $`z=(1+\zeta)/2`$. The exterior node at $`\zeta\simeq-1.01403`$ remains exterior. They already use 14 independent moment equations at degree five.

Earlier work gives a 15-node rule. In the literature we reviewed, we found no proof of the matching lower bound under full square symmetry or of the classification of all positive, strictly interior minimizers. Witherden and Vincent [2] give such a rule with full square symmetry, positive weights, and strictly interior nodes. Subsequent computations include the symmetric rules of Jaśkowiec and Sukumar [3] and the comparison in Table 6 of Diallo and Worku [4], which again gives 15. Their supplementary degree-five data illustrate the two-axis family below: in our height coordinate the lower axis orbit is at approximately $`z=0.00521443`$. Theorem 1 explains why every real degree-five rule using at most 14 nodes must break full square symmetry, irrespective of node locations and weight signs. Its proof uses the rank of the height moments *after* removal of the horizontal orbits.

## 2. Moments and the orbit budget

Take the representative $`(x,y,z)`$ of each orbit with $`x\ge y\ge0`$ and write $`m`$ for its total mass. The per-node weight is $`m`$ divided by the orbit size. Every point on the vertical centreline forms a one-point orbit. Off the centreline the horizontal axis type $`\mathrm{A}`$ has $`x>0,y=0`$, the diagonal type $`\mathrm{D}`$ has $`x=y>0`$, and each has size four. The remaining representatives have $`x>y>0`$ and size eight. Sorting the absolute horizontal coordinates shows that these cases partition any symmetric weighted support.

Define the invariant polynomials

```math
U=(x^2+y^2)/2,\qquad D=x^2y^2,\qquad A=(x^2-y^2)^2,
 \qquad \beta_{n,k}=\frac{n!\,k!}{(n+k+1)!}.
```

Exactness reduces to the following table. The middle column lists the permitted powers of height.

| $`F`$  |  $`k`$  |  $`I(Fz^k)`$ |
| --- | --- | --- |
| $`1`$  |  $`0,\ldots,5`$  |  $`4\beta_{2,k}`$ |
| $`U`$  |  $`0,\ldots,3`$  |  $`(4/3)\beta_{4,k}`$ |
| $`D`$  |  $`0,1`$  |  $`(4/9)\beta_{6,k}`$ |
| $`A`$  |  $`0,1`$  |  $`(32/45)\beta_{6,k}`$ |

Indeed, horizontal integration is over $`[-(1-z),1-z]^2`$, and the remaining integral is $`\int_0^1 z^k(1-z)^n\,dz=\beta_{n,k}`$. Averaging a monomial over sign changes kills odd horizontal powers. Averaging over the swap leaves, at horizontal degrees zero, two and four, the spans of $`1`$, $`U`$, and $`\{D,A\}`$ respectively. For example the average of $`x^4`$ is $`A/2+D`$. Both $`I`$ and $`Q`$ are invariant, so this verifies sufficiency as well as necessity of the table.

It will be convenient to set $`t=8z-1`$ and to multiply all moments by 315. The preceding table gives, in increasing order of $`k`$,

```math
\begin{aligned}
H_k=315 I(t^k)&:\quad 420,\ 420,\ 1428,\ 4788,\ 19332,\ 84420, \qquad (1)\\
315 I(Ut^k)&:\quad 84,\ 28,\ 116,\ 252, \qquad (2)\\
315 I(Dt^k)&:\quad 20,\ 0,\qquad
315 I(At^k):\quad 32,\ 0. \qquad (3)
\end{aligned}
```

**Lemma 2.** 
Let a fully square-symmetric real rule be exact through degree five on the square pyramid. If its nonzero support has at most 15 nodes, it has three four-point orbits, of both horizontal types. The remaining nodes are on the centreline. The lone orbit of its type has $`t=0`$.

**Proof.** 
The first three radial moments have determinant $`84\cdot116-28^2=8960`$. A signed measure supported at a single height $`t`$ has first three moments proportional to $`(1,t,t^2)`$ and determinant zero, as does the zero measure. Only off-centre orbits contribute, so there must be at least two distinct off-centre heights. Suppose exactly two off-centre orbits occur. At least one has size four, since two generic orbits cost 16 nodes. Put $`G=5A-8D`$. Equation (3) says $`I(G)=I(tG)=0`$. With distinct heights the two equations force the contribution $`mG`$ of each orbit to vanish. Yet $`G`$ is strictly positive on an axis orbit and strictly negative on a diagonal orbit. This excludes the two-orbit case, including a mixed four- and eight-point pair.

Now at least three off-centre orbits must fit. Each costs at least four, so exactly three fit and each has size four. Both types occur since $`I(A),I(D)>0`$. Among these orbits, $`A`$ sees only the axes and $`D`$ sees only the diagonals. The appropriate first shifted angular moment in (3) is zero and its lone contributor has nonzero mass. Thus its height is $`t=0`$, or $`z=1/8`$.

## 3. Exclusion of the two arrangements

Label the repeated type by its shifted heights $`p,q`$ and the singleton by height zero. Use $`m,n,o`$ for the three orbit masses *after* multiplication by 315. Write $`a,b,\ell`$ for the corresponding masses multiplied by $`U`$, and $`\alpha,\gamma,L`$ for the masses multiplied by $`U^2`$. All nine quantities are nonzero, since each off-centre orbit has $`U>0`$ and nonzero mass. Thus $`\alpha m=a^2`$, $`\gamma n=b^2`$ and $`Lo=\ell^2`$. On the axes $`U^2=A/4`$ and on the diagonals $`U^2=D`$. With $`B=\alpha+\gamma`$, (3) gives

```math
\alpha p+\gamma q=0,\qquad
 (B,L)=\begin{cases}(8,20)&\text{repeated axes},\\(20,8)&\text{repeated diagonals}.\end{cases}
```

The four radial equations are

```math
a+b+\ell=84,\quad ap+bq=28,\quad ap^2+bq^2=116,\quad ap^3+bq^3=252.
```

If either height were zero, the angular equation would force both to be zero, contradicting $`ap+bq=28`$. Put $`s=p+q`$, $`v=pq`$ and $`d=28s-116`$. Since each height satisfies $`t^2=st-v`$, the radial equations give

```math
7v=29s-63,\qquad v(a+b)=d,\qquad v\ell=84v-d\ne0.
 \qquad (4)
```

The first identity follows from $`252=116s-28v`$. We now have only one independent height parameter.

### The residual rank test

Write $`c_k=H_k-mp^k-nq^k-o\,\mathbf1_{k=0}`$ for the shifted moments left to the centreline. For any sequence $`C`$, put

```math
\Delta_j(C)=\det(C_{i+h+j})_{0\le i,h\le2},\qquad j=0,1.
```

An atom at $`t`$ with mass $`w`$ contributes $`wt^j(1,t,t^2)^{\mathsf T}(1,t,t^2)`$ to this matrix. With at most two atoms, both determinants vanish, even when a shifted height is negative or zero.

### The two contradictions

Eliminate $`q`$ using $`(7p-29)q=29p-63`$ from (4). At $`p=29/7`$ the right side is nonzero, so $`q=(29p-63)/(7p-29)`$. The values $`p=0,63/29`$ would give $`pq=0`$. At $`p=7,9/7`$ we would have $`q=p`$, which by $`\alpha p+\gamma q=0`$ would force $`Bp=0`$. Thus all denominators below are nonzero.

Solving $`ap+bq=28`$ and $`ap^2+bq^2=116`$, then setting $`\ell=84-a-b`$, gives

```math
\begin{aligned}
a&=\frac{-1600}{p(p-7)(7p-9)}, &
 b&=\frac{4(7p-29)^3}{(p-7)(7p-9)(29p-63)},\\
 \ell&=\frac{320(7p^2-14p-5)}{p(29p-63)}.
\end{aligned}
```

The angular equations give $`\alpha=Bq/(q-p)`$ and $`\gamma=-Bp/(q-p)`$. Substitute $`m=a^2/\alpha`$, $`n=b^2/\gamma`$ and $`o=\ell^2/L`$ into the residual moments $`c_k`$ above.

For repeated axes, $`(B,L)=(8,20)`$. Expanding the shifted determinant and factoring gives

```math
\Delta_1(c)=-\frac{8257536(671p^2-1162p-1225)^2}{p^2(29p-63)^2}.
```

Its vanishing forces $`671p^2=1162p+1225`$. Reducing the numerator and denominator of $`\Delta_0(c)`$ by this quadratic relation gives, at either root,

```math
\Delta_0(c)=-\frac{249945762299904}{14706125}\ne0.
```

For repeated diagonals, $`(B,L)=(20,8)`$. The same substitution gives

```math
\Delta_1(c)=-\frac{79305375744(7p^2-14p-5)^2}{p^2(29p-63)^2}
            =-\frac{19361664}{25}\ell^2.
```

Its vanishing forces $`\ell=0`$, contradicting the nonzero radial mass of the singleton orbit. Lemma 2 exhausts the node budget, proving the lower bound.

## 4. Two exact rules attaining the bound

We specify only three off-centre representatives per rule. In Table 1, the axis representative is $`(x,0,z)`$ and the diagonal representative is $`(x,x,z)`$ with $`x>0`$. Each of its four nodes receives one quarter of the listed *unscaled* mass. We give the centreline construction once for both rules.

| Rule  |  Type  |  $`x^2`$  |  $`z`$  |  Orbit mass $`m`$ |
| --- | --- | --- | --- | --- |
| I  |  $`\mathrm{D}`$  |  $`31/64`$  |  $`1/16`$  |  $`32768/146475`$ |
| I  |  $`\mathrm{D}`$  |  $`31/169`$  |  $`11/26`$  |  $`1485172/4540725`$ |
| I  |  $`\mathrm{A}`$  |  $`31/60`$  |  $`1/8`$  |  $`2560/6727`$ |
| II  |  $`\mathrm{A}`$  |  $`355601/390625`$  |  $`1/1000`$  |  $`122070312500000/1382731968644271`$ |
| II  |  $`\mathrm{A}`$  |  $`5689616/20187049`$  |  $`3991/8986`$  |  $`1830973644346505693/5116554326554333110`$ |
| II  |  $`\mathrm{D}`$  |  $`355601/986028`$  |  $`1/8`$  |  $`432111651904/885164498407`$ |

**Table 1.** Off-centre data. All coordinates and weights are exact algebraic numbers.

One way to obtain these data is to fix one repeated shifted height $`p`$. Equation (4) fixes $`q=(29p-63)/(7p-29)`$. The angular equations fix $`\alpha,\gamma`$ and the first two positive-degree radial equations fix $`a,b`$. Then $`\ell=84-a-b`$, and the three masses and radii follow from $`m=a^2/\alpha`$ and $`U=\alpha/a`$, together with the corresponding equations for the other orbits. Dividing the recovered masses by 315 gives the table. Rule I uses $`p=-1/2`$; rule II uses $`p=-124/125`$.

In each row $`0<z<1`$ and $`0<x^2<(1-z)^2`$. The three heights within each rule are distinct. Direct substitution gives exactly (2) and (3): for an axis row use $`(U,D,A)=(x^2/2,0,x^4)`$ and for a diagonal row use $`(x^2,x^4,0)`$. Only the six ordinary height moments remain. Define the residual functional on polynomials of degree at most five by

```math
R(z^k)=h_k=\frac{8}{(k+1)(k+2)(k+3)}-\sum_{\rm rows}m z^k
 \qquad(0\le k\le5).
```

The following cubics $`g`$ satisfy $`R(g)=R(zg)=R(z^2g)=0`$. To compute them, take the null vector of the three rows $`(h_j,h_{j+1},h_{j+2},h_{j+3})`$, $`j=0,1,2`$, and clear denominators. Ordered by descending power, their integer coefficients are

```math
\begin{aligned}
{\rm I}:&\quad(191311184,-195945242,41274922,-126799),\\
 {\rm II}:&\quad(27674700432569025421952,-28311371552588694420416,\\
 &\hspace{39mm}5845700899710332330926,-132277407956029041937).
\end{aligned}
```

Adding the three roots as centreline nodes is justified by the following isolating intervals. The entries are the integer endpoints for $`1000z`$.

```math
\begin{array}{c|ccc}
 &a&b&c\\ \hline
 {\rm I}&(3,4)&(290,300)&(720,740)\\
 {\rm II}&(25,26)&(247,248)&(749,750)
\end{array}
```

The signs of $`g`$ at the two endpoints of each interval, after dividing the endpoints by 1000, are respectively $`(-,+),(+,-),(-,+)`$. Hence there is one simple root in each interval.

Give the node $`(0,0,a)`$ the weight

```math
w_a=\frac{h_2-(b+c)h_1+bc\,h_0}{(a-b)(a-c)}
```

and define $`w_b,w_c`$ by permutation. These are the residual integrals of the quadratic Lagrange basis polynomials. For clarity, all three weights are strictly positive: bounding the sums and products in their numerators by the displayed rational endpoints gives, in node order, the bounds $`>1/100`$, $`<-2/100`$, $`>2/100`$ for *each* rule. For instance the first lower bound uses $`h_2-(b_{\max}+c_{\max})h_1+b_{\min}c_{\min}h_0`$; the denominators have signs $`+,-,+`$.

Finally write any univariate polynomial $`f`$ of degree at most five as $`f=ug+r`$ with $`\deg u,\deg r\le2`$. Orthogonality gives $`R(ug)=0`$, and $`ug`$ vanishes at the three nodes. Quadratic interpolation integrates $`r`$ exactly with the stated weights. Thus the centreline supplies all six missing moments, and the horizontal moments are unaffected. Each rule has $`3\cdot4+3=15`$ distinct positive interior nodes. This completes the proof of Theorem 1.

## 5. Classification of the positive interior minimizers

Let $`p=8z_{\rm low}-1`$, where $`z_{\rm low}`$ is the lower of the two repeated-type heights. Define

```math
\begin{aligned}
F(p)={}&267488067p^6-1187680522p^5-607008591p^4+6569155684p^3\\
        &-204224075p^2-9294382650p-3726399625,\\
 G(p)={}&116258919p^4-441394058p^3+154876904p^2+501620042p+149055985.
\end{aligned}
```

**Theorem 3.** 
Up to ordering the nodes, every positive strictly interior minimizer occurs exactly once in the following list. Each allowed parameter gives exactly one rule.

| Repeated type  |  Open range of $`p`$  |  Defining root brackets |
| --- | --- | --- |
| Axis  |  $`(-1,\alpha)`$  |  $`F(\alpha)=0`$, $`-931<1000\alpha<-930`$ |
| Diagonal  |  $`(\beta,\gamma)`$  |  $`G(\beta)=G(\gamma)=0`$, $`-512<1000\beta<-511`$, |
|  |   |  $`-445<1000\gamma<-444`$ |

Each bracket isolates one root. The upper axis height bound for the lower orbit is $`(1+\alpha)/8\simeq0.008694`$; the corresponding diagonal heights range between approximately $`0.061112`$ and $`0.069457`$.

**Proof.** 
At 15 nodes Lemma 2 leaves precisely three distinct centreline nodes. Positivity gives $`\alpha' p+\gamma' q=0`$ with positive repeated-type quartic masses $`\alpha',\gamma'`$ and nonzero shifted heights. Label the lower repeated orbit by $`p`$, so $`p<0<q`$. Exchanging the two orbit labels describes the same weighted support; requiring $`p<0`$ selects exactly one of the two heights. Interiority implies $`-1<p<0`$. The singleton is at shifted height zero. The moment equations force

```math
q=\frac{29p-63}{7p-29},\quad
 a=\frac{116-28q}{p(p-q)},\quad b=\frac{116-28p}{q(q-p)},\quad \ell=84-a-b.
```

Conversely $`0<q<7`$ on this domain, so all heights $`z_i=(1+t_i)/8`$ for $`t_i=p,q,0`$ are strictly between zero and one. Write $`u=(a,b,\ell)`$ and

```math
f=\left(\frac{Bq}{q-p},\,\frac{Bp}{p-q},\,L\right).
```

Every $`f_i`$ is positive. In the notation of Section 3, $`u_i=315m_i U_i`$ and $`f_i=315m_i U_i^2`$, where $`m_i`$ now denotes unscaled orbit mass. Reconstruction gives

```math
m_i=\frac{u_i^2}{315 f_i},\qquad x_i^2=\kappa_i f_i/u_i,
 \qquad \kappa_i=2\ \text{on axes},\quad \kappa_i=1\ \text{on diagonals}.
```

Thus the off-centre checks are exactly $`u_i>0`$ and $`(1-z_i)^2-x_i^2>0`$. The radial equations of orders zero, one and two follow by substitution, and the order-three equation follows from $`7pq=29(p+q)-63`$. The two quartic equations of each type follow from the definitions of $`f_i`$. This proves necessity and sufficiency of the reconstruction for the horizontal moments.

**Existence and uniqueness on the centreline.**
Form $`h_k=8/[(k+1)(k+2)(k+3)]-\sum_i m_i z_i^k`$, $`0\le k\le5`$. Put $`H=(h_{i+j})_{0\le i,j\le2}`$, $`K=(h_{i+j+1})_{0\le i,j\le2}`$. Three distinct nodes in $`(0,1)`$ with positive weights exist exactly when $`K`$ and $`H-K`$ are positive definite. Indeed, a representation makes each quadratic form a positive weighted sum of squared polynomial values at three distinct nodes. Conversely use $`H=K+(H-K)`$ as an inner product on polynomials of degree at most two in a variable $`z`$. The self-adjoint operator $`T`$ defined by $`\langle Tu,v\rangle_H=u^{\mathsf T}Kv`$ (coefficient vectors) has all its eigenvalues in $`(0,1)`$. Since $`T1=z`$ and $`Tz=z^2`$, the vector $`1`$ is cyclic. Its projection on each eigenspace is nonzero and the three eigenvalues are simple. Use these eigenvalues as nodes and the squared norms of the three projections as weights. Pairing $`T^i1`$ with $`T^j1`$ gives the required moments for $`0\le i,j\le2`$; pairing $`T^2 1`$ with $`T(T^2 1)`$ gives $`h_5`$.
For uniqueness, the monic cubic vanishing at the three nodes is orthogonal to $`1,z,z^2`$ under the residual functional. The coefficients below leading order solve a linear system with invertible matrix $`H`$. Its roots fix the unordered nodes and quadratic interpolation fixes their weights.

**The parameter intervals.**
Use the six off-centre tests above and the six leading principal minors of $`K,H-K`$ (Sylvester's criterion). Appendix B lists all twelve tests for each branch. Write $`\Delta=p^3(29p-63)^3>0`$ on $`(-1,0)`$. Direct substitution gives

```math
\det K=\begin{cases}-F(p)/(8001504000\Delta)&\text{two axes},\\
 -(7p^2-14p-5)G(p)/(4000752000\Delta)&\text{two diagonals}.\end{cases}
```

In the diagonal case $`\ell=320(7p^2-14p-5)/(p(29p-63))`$, so $`\ell>0`$ and $`\det K>0`$ force $`G(p)<0`$. In the axis case $`h_1`$ has numerator $`7694p^4-32109p^3+27508p^2+15743p-8000`$ over $`45p^2(29p-63)^2`$. This numerator has no root on $`[-11/20,0]`$ by Sturm division and is negative at zero. Hence $`p<-11/20`$ and $`F(p)<0`$ are necessary.

For reproducibility, the signs can be checked entirely with rational endpoints. The following are the variation counts of the ordinary Sturm chains at the endpoints listed from left to right (the horizontal coordinates shown are $`1000p`$).

```math
\begin{array}{c|r|l}
 &1000p&\text{variations}\\\hline
 F &-1000,-931,-930,-550 &5,5,4,4\\
 G &-1000,-512,-511,-445,-444,0 &4,4,3,3,2,2
\end{array}
```

Both polynomials are square-free. Their signs at the examples in Table 1 are negative and their signs at the right ends of these lists are positive. This gives precisely the necessary open intervals in the theorem. To see the strict axis height bound without rounding, evaluate inside the isolating bracket:

```math
F(-1163/1250)=\frac{872875646844790221774603}{3814697265625000000}>0.
```

Since $`F`$ changes from negative to positive at its unique root there, $`p<\alpha<-1163/1250`$. Hence $`z_{\rm low}=(1+p)/8<87/10000`$. Thus the lower axis orbit lies below $`0.87%`$ of the pyramid height.

For sufficiency, on $`[-1,-930/1000]`$ for axes and $`[-512/1000,-444/1000]`$ for diagonals, the other eleven tests each have positive value at the corresponding example. For each reduced numerator and denominator in these eleven tests the difference of Sturm variations at the two bracket ends is zero and neither endpoint is a root. Thus all eleven signs are constant throughout the relevant bracket. Together with $`\det K>0`$ this proves sufficiency. At the three algebraic endpoints $`\det K=0`$; at $`p=-1`$ the lower off-centre orbit is on the base. All four ends are excluded. Distinct parameters give different lower heights and the two patterns have different orbit types. Within each interval the reconstruction is continuous: the residual cubic has rational-function coefficients after normalization, its three simple roots vary locally continuously in their increasing order, and the Lagrange weights are continuous at distinct nodes.

## 6. Formal verification and scope

The accompanying Lean 4 project uses `MvPolynomial (Fin 3)` over the reals and defines integration by the iterated interval integral on the square cross-sections of $`P`$. The Lean theorems use this iterated integral. To identify it with the volume integral over $`P`$, observe that a polynomial is bounded on the compact pyramid and hence integrable there. Fubini's theorem then gives the stated horizontal slices. This identification is a separate step in the mathematical argument outside Lean. In the positive interior specialization `PointRule true`, the support is a finite set of real triples. Its fields require $`w_u>0`$, $`0<z`$ and $`\max(|x|,|y|)<1-z`$ on the support, and membership with equal weight for all eight horizontal signed permutations. The lower bound also accepts arbitrary finite real triples and real weights: its only hypotheses are invariance of the weighted set and polynomial exactness. Zero-weight entries are discarded inside the theorem. The formal correspondence with disjoint canonical orbits preserves both cardinality and the weighted sum of every integrand. Expansion into monomials identifies the 14 moment equations with exactness for every polynomial of total degree at most five.

With Lean 4.33.1 and the supplied Lake manifest, `lake build` builds the development. After `import Pyramid`, the declarations

`Pyramid.symmetric_lower_bound`  
`Pyramid.point_minimum_fifteen`  
`Pyramid.point_fifteen_both_arrangements`

give the unrestricted symmetric lower bound, the positive interior minimum, and the two positive interior attainments, respectively. The symbolic elimination is in `Pyramid/Eliminate.lean`; the two algebraic certificates are in `Witness.lean` and `SecondWitness.lean` under `Pyramid/`. The construction proofs use rational arithmetic and sign bounds at rational endpoints. No numerical root approximation enters the certificates.

The declaration `Pyramid.classify_positive_minimizers` verifies Theorem 3 in both directions, including uniqueness of the parameter and uniqueness of weights on the support. The declaration `Pyramid.axis_height_bound` verifies the strict bound $`z_{\rm low}<87/10000`$. The public classification theorem gives the endpoint brackets. The supporting lemmas establish strict monotonicity in each bracket. Section 5 gives the continuity argument and reports decimal approximations to the algebraic endpoints. Lean proves centreline existence by interlacing the zeros of successive leading determinants of the pencil $`K-zH`$ and obtains positivity by integrating squares of interpolation polynomials. For the interval signs it uses rational substitutions on bounded intervals and polynomial identities. The companion script `classify_positive_parameters.py` uses the same moment formulas to check the rational identities and reproduce the interval calculation independently of Lean. It isolates the zeros and poles of the strict tests and computes the Sturm variations reported in Section 5.

**Research software and AI assistance.**
The Lean sources and pinned build configuration accompany the manuscript. Generative AI was used in developing the proofs and formalization, drafting the manuscript and conducting adversarial checks. The mathematical claims above are supported by the displayed arguments and the accompanying proof certificates.

## Appendix A. Arithmetic check for the centreline completion

For a short independent way to reproduce the cubic and positivity checks, use Table 1 and compute in the rationals throughout. Write the listed cubic as $`g(z)=\sum_{i=0}^3g_i z^i`$ in ascending order for the following calculation. For an isolating interval $`J`$ write $`J^-,J^+`$ for its endpoints in $`z`$. If the other two roots are in $`J,K`$, the following quantities enclose the numerator of the Lagrange weight:

```math
\begin{aligned}
N^- &= h_2-(J^++K^+)h_1+J^-K^-h_0,\\
 N^+ &= h_2-(J^-+K^-)h_1+J^+K^+h_0 .
\end{aligned}
```

Here $`h_0,h_1>0`$ in both cases by substitution in the residual formula. The table gives reproducible integer checks. The last three entries are floors after multiplication by $`1000`$; the middle root uses an upper bound because its denominator is negative.

| Rule  |  $`\left(\sum_{i=0}^3 g_i h_{i+j}\right)_{j=0,1,2}`$  |  $`\lfloor1000 N^-_a\rfloor`$  |  $`\lfloor1000 N^+_b\rfloor`$  |  $`\lfloor1000 N^-_c\rfloor`$ |
| --- | --- | --- | --- | --- |
| I  |  $`(0,0,0)`$  |  13  |  $`-28`$  |  27 |
| II  |  $`(0,0,0)`$  |  15  |  $`-25`$  |  26 |

For example, the first three residual moments of rule I are $`17384/43245`$, $`641/4805`$, and $`4115/60543`$. Inserting $`J=(290,300)/1000`$ and $`K=(720,740)/1000`$ gives the first lower bound in the table. All checks involve only operations on the orbit data and rational endpoints.

## Appendix B. Sign tests for the two families

Set $`J=(p-7)(7p-9)`$, $`R=p(29p-63)`$ and $`E=7p^2-14p-5`$. Throughout $`-1<p<0`$, both $`J`$ and $`R`$ are positive. First test the three scaled radial masses, common to both branches:

```math
a=\frac{-1600}{pJ}>0,\qquad
 b=\frac{4(7p-29)^3}{J(29p-63)}>0,\qquad
 \ell=\frac{320E}{R}>0.
```

The first two signs follow from $`-1<p<0`$. The third requires $`E>0`$. With this restriction, each of the three wall gaps $`(1-z_i)^2-x_i^2`$ must also be positive. The repeated orbits are ordered by increasing height.

| Wall gap  |  Two axes  |  Two diagonals |
| --- | --- | --- |
| Lower repeated  |  $`A_{\rm w}/1600`$  |  $`D_{\rm w}/320`$ |
| Upper repeated  |  $`A_{\rm w}/[4(7p-29)^2]`$  |  $`5D_{\rm w}/[4(7p-29)^2]`$ |
| Singleton  |  $`(227p^2-434p-245)/(64E)`$  |  $`(1251p^2-2422p-1225)/(320E)`$ |

Here $`A_{\rm w}=1225+658p-439p^2`$ and $`D_{\rm w}=245+182p-111p^2`$.

For the remaining six tests, let $`M_j`$ and $`N_j`$ denote the leading minors of order $`j`$ of $`K`$ and $`H-K`$, respectively. By the determinant formulas in Section 5, $`M_3>0`$ is equivalent to $`-F(p)>0`$ on the axis branch or $`-G(p)>0`$ on the diagonal branch, since $`E>0`$. The other five minors have the signs of the polynomials in the table. Each row gives the integer coefficients of $`\sum_{k=0}^6 c_k p^k`$ in descending degree. A dash denotes zero. All five polynomials for the chosen branch must be strictly positive.

| Minor  |  $`c_6`$  |  $`c_5`$  |  $`c_4`$  |  $`c_3`$  |  $`c_2`$  |  $`c_1`$  |  $`c_0`$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| *Two axes*  |    |    |    |    |    |    |   |
| $`M_1`$  |  —  |  —  |  $`7694`$  |  $`-32109`$  |  $`27508`$  |  $`15743`$  |  $`-8000`$ |
| $`M_2`$  |  $`-1283163`$  |  $`-9241204`$  |  $`122502366`$  |  $`-296272200`$  |  $`48458401`$  |  $`277101300`$  |  $`67700500`$ |
| $`N_1`$  |  —  |  —  |  $`1248`$  |  $`-7049`$  |  $`15510`$  |  $`-9233`$  |  $`-11200`$ |
| $`N_2`$  |  $`-922229`$  |  $`-79873136`$  |  $`656358542`$  |  $`-1329265308`$  |  $`-288280925`$  |  $`1697650500`$  |  $`721157500`$ |
| $`N_3`$  |  $`-1719773`$  |  $`-948486`$  |  $`70446453`$  |  $`-172333364`$  |  $`-38796963`$  |  $`236383770`$  |  $`105392875`$ |
| *Two diagonals*  |    |    |    |    |    |    |   |
| $`M_1`$  |  —  |  —  |  $`6193`$  |  $`-40488`$  |  $`112661`$  |  $`-102914`$  |  $`-40000`$ |
| $`M_2`$  |  $`-163243059`$  |  $`954462572`$  |  $`-1401947316`$  |  $`-609063462`$  |  $`1463922931`$  |  $`679964250`$  |  $`67700500`$ |
| $`N_1`$  |  —  |  —  |  $`-40653`$  |  $`150668`$  |  $`-31161`$  |  $`-206626`$  |  $`-56000`$ |
| $`N_2`$  |  —  |  —  |  $`-27219661`$  |  $`103134444`$  |  $`-34588789`$  |  $`-122246810`$  |  $`-28846300`$ |
| $`N_3`$  |  —  |  —  |  —  |  —  |  $`-52241`$  |  $`92722`$  |  $`86035`$ |

These sign polynomials follow by clearing positive rational factors, powers of $`R`$, and, on the diagonal branch, factors of $`E`$. For example, $`M_1`$ on the axis branch is its displayed polynomial divided by $`45R^2`$. To check sufficiency, use $`[-1,-930/1000]`$ with sample $`-124/125`$ for axes, or $`[-512/1000,-444/1000]`$ with sample $`-1/2`$ for diagonals. For $`E`$, the wall numerators and the five listed minor polynomials, the Sturm variations at the two bracket ends agree, neither end is a root, and the sign at the sample is positive. This leaves $`M_3`$ as the only test that changes sign in either bracket.

## References

[1] E. J. Kubatko, B. A. Yeager and A. L. Maggi,
New computationally efficient quadrature formulas for pyramidal elements,
*Finite Elements in Analysis and Design* 65 (2013), 63–75.
<https://doi.org/10.1016/j.finel.2012.10.012>.

[2] F. D. Witherden and P. E. Vincent,
On the identification of symmetric quadrature rules for finite element methods,
*Computers & Mathematics with Applications* 69 (2015), 1232–1241.
<https://doi.org/10.1016/j.camwa.2015.03.017>.

[3] J. Jaśkowiec and N. Sukumar,
High-order symmetric cubature rules for tetrahedra and pyramids,
*International Journal for Numerical Methods in Engineering* 122 (2021), 148–171.
<https://doi.org/10.1002/nme.6528>.

[4] M. Diallo and Z. A. Worku,
High-order symmetric positive interior quadrature rules on two and three dimensional domains,
arXiv:2601.14488 (2026). <https://arxiv.org/abs/2601.14488>.



## Files

| File | What it contains |
| --- | --- |
| [Manuscript](pyramid-minimum.pdf) and [editable source](pyramid-minimum.tex) | Full argument, two exact rules, parameter intervals and arithmetic appendices. |
| [Lean development](Pyramid/) and [theorem checks](Verify.lean) | Proofs of the lower bound, attainment and classification, and the commands that report their axiom dependencies. |
| [Example check](check_second_arrangement.py) and [recorded output](verification/second-example.txt) | Exact arithmetic for the two-axis example. |
| [Interval check](classify_positive_parameters.py) and [recorded output](verification/intervals.txt) | Independent symbolic checks for the two parameter families. |

## How the rules were found

The proof starts with the 14 moments fixed by square symmetry. Removing the three off-centre orbits leaves a height measure with at most two atoms in any putative smaller rule. Its two Hankel determinants give the [exclusion identities](Pyramid/Eliminate.lean) and the [lower bound](Pyramid/Exclusion.lean).

Fixing a rational orbit height gives the [first](Pyramid/Witness.lean) and [second](Pyramid/SecondWitness.lean) example certificates. Run the [two-axis reconstruction](check_second_arrangement.py) with SymPy to check its horizontal moments, wall inequalities and positive definite matrices. Varying this height gives the two families. The [symbolic interval calculation](classify_positive_parameters.py) and its [output](verification/intervals.txt) identify their endpoints. The [Lean classification](Pyramid/Classification.lean) proves existence and uniqueness for each allowed parameter.

## Verify the proofs

Install Git and [elan, the Lean toolchain manager](https://github.com/leanprover/elan). Clone or download this repository and open a terminal in the directory containing `lean-toolchain`. The first run needs internet access to obtain Lean 4.33.1 and the dependencies pinned by [the Lake manifest](lake-manifest.json).

To speed up the build, optionally run `lake exe cache get` first. If the cache download or decompression fails, continue with the commands below. Lake builds any missing dependencies from source.

```sh
lake build
lake env lean Verify.lean
```

The build compiles the project's proof modules. The verification command imports the built library, prints the types of the three theorems, and lists their axiom dependencies. Look for a successful build and three axiom reports listing only `propext`, `Classical.choice`, and `Quot.sound`. An unfinished proof using `sorry` would introduce `sorryAx` into its axiom report.

To read the statements alongside the paper, start with [polynomial exactness and the point-set minimum](Pyramid/Polynomial.lean) and [the classification](Pyramid/Classification.lean). The [centreline proof](Pyramid/Centreline.lean) determines when the remaining moments give three positive nodes, and the [parameter intervals](Pyramid/ParameterIntervals.lean) give the exact admissible height ranges.

## Reproduce the interval calculations independently

The optional [Python script](classify_positive_parameters.py) uses exact symbolic arithmetic to check the horizontal moments and reproduce the root-isolation and sign calculations for the two families. From the same directory, with Python in an activated virtual environment, run

```sh
python -m pip install sympy==1.14.0
python classify_positive_parameters.py
```

Compare the two branches and their Sturm variation counts with the paper's arithmetic appendix. Python is optional for the Lean verification.


## Licensing

Original code is distributed under the [MIT license](LICENSE-CODE). The manuscript, including its reproduction above, is distributed under [CC BY 4.0](LICENSE-MANUSCRIPT).
