# The Maker–Breaker degree game has value $d/2+o(d)$ on every $d$-regular graph

Sri Nesan · 26 December 2026 · [Paper](paper.pdf) · [Sources and checks](AUDIT.md)

Maker and Breaker take turns claiming edges of a finite simple graph, Maker first. If the maximum degree is at most $d\ge2$, Breaker can keep Maker's lead at every vertex at most $2800d^{3/4}\log d$ after every round. On $d$-regular graphs the value of Maker's maximum degree is therefore $d/2+o(d)$, uniformly in the number of vertices. More generally, Breaker can claim $d/2-o(d)$ edges at every vertex of every graph of minimum degree $d$. This answers the last question of Beck's Open Problem 16.1. Breaker maintains one linear inequality for every positive weighting of the vertices, and we show that a single reply preserves all of them.

## 1. The degree game

Each player takes one previously unclaimed edge per move until none remain. A round consists of a move by Maker and the reply by Breaker if an edge remains. Write $m_v$ and $b_v$ for the degrees claimed so far at $v$ by Maker and Breaker respectively. Their difference is Maker's lead. All logarithms are natural.

**Theorem 1.** For every integer $d\ge2$ and every finite simple graph of maximum degree at most $d$, with Maker moving first, Breaker has a strategy such that against every play of Maker, after every round, including a final unpaired move by Maker, simultaneously at every vertex $v$,

```math
m_v-b_v\le 2800d^{3/4}\log d .
```

**Corollary 2.** For every integer $d\ge2$ and every nonempty finite simple $d$-regular graph $G$, the largest final maximum degree $D(G)$ that Maker can force when moving first satisfies

```math
d/2\le D(G)\le d/2+1400d^{3/4}\log d .
```

In particular $D(G)/d$ tends to $1/2$ uniformly over these graphs. Moreover, on every finite simple graph of minimum degree at least $d$, with Maker moving first, Breaker can claim at least $d/2-1400d^{3/4}\log d$ edges at every vertex.

**Proof.** Maker takes at least half the edges, so her average degree is at least $d/2$. At exhaustion $2m_v=d+(m_v-b_v)$. Apply Theorem 1 and use $(\log d)/d^{1/4}\to0$.

For the last statement replace each vertex $v$ by one or more new vertices. Give $d$ of the edges at $v$ to the first of them and distribute the remaining edges at $v$ among the others, at most $d$ to each. The edges of the two graphs correspond, so a play on one is a play on the other. The new graph has maximum degree $d$. It is simple, since two of its edges with the same ends would come from two edges of the old graph with the same ends. By Theorem 1 Breaker claims at least $d/2-1400d^{3/4}\log d$ of the $d$ edges at the first copy of $v$. ∎

Beck [2, pp. 231, 234] describes Székely's work on the complete graph and his question about the excess Maker can force on every regular graph. Beck's Theorem 16.3 gives an excess of at least $\sqrt d/15$. In the other direction Beck credits Szabó with the pairing bound $3d/4$ when $4$ divides $d$ and asks whether one can replace $3/4$ by a smaller constant, then asks “Is it possible to get $c=1/2+o(1)$?” [2, Open Problem 16.1, p. 244].

Győrffy [5, Theorem 1, p. 2] gives Breaker $\lfloor d/3\rfloor$ at every vertex of the hypercube. In the Chooser–Picker game, where Picker offers pairs, Picker secures $\lfloor d/3\rfloor$ on every $d$-regular graph [6, Theorem 2, p. 2].

For graphs on $n$ vertices with minimum degree $d$ a theorem of Alon, Krivelevich, Spencer and Szabó [1, Theorem 1] gives Breaker $d/2-O(\sqrt{d\log n})$ at every vertex (see [3, p. 1]), which settles the leading term when $\log n=o(d)$. The difficulty is to remove $n$.

Chen, Chen and Yang [3, Corollary 1.2, p. 2] answered the first part of Beck's problem. For graphs of minimum degree $d$ above their threshold they guarantee Breaker at least $d/3-\sqrt{d\log d}$ at each vertex. We are not aware of an earlier answer to the last question, also recorded as a folklore conjecture in [6, Conjecture 6, p. 4].

The numerical bound here gives no improvement over $m_v\le d$ up to $\log d=47$ and improves it by $\log d=48$. On regular graphs it improves $3d/4$ only for $\log d$ above about $50.2$ and $2d/3$ only above about $51.9$. Even asymptotically the error is far from the conjectured $O(\sqrt{d\log d})$ in [5, Conjecture 5, p. 5]. The theorem is one-sided.

### How the reply is found

Let $F$ be the free edges and $x_v=m_v-b_v$. Give each vertex a strictly positive price $p_v$ and call the vector $p$ a test. Write $p(S)=\sum_{v\in S}p_v$, $|p|=p(V)$ and $p(uv)=p_u+p_v$. We will reserve an amount $V_F(p)$ for future moves and keep

```math
p\cdot x+V_F(p)\le W|p|
                 \qquad\text{for every }p>0 . \qquad (1)
```

Here $W$ is the bound of Theorem 1. The reserve is nonnegative and cannot increase when free edges disappear. Thus $p\cdot x\le W|p|$. Taking one price equal to one and all others tending to zero gives the claim at that vertex.

After an attack on $e$, a test $p$ may need a payment to restore (1). We measure this need in units of $p(e)$. A reply on $f$ pays at least $p(f)$ in the original units. We choose a test within a small tolerance of the largest normalized need. The main point is that its reply also works for every other test.

Part of the reserve is a minimum over partitions. Each crossing edge pays the cheaper of its two prices when it disappears. Inside a part we pay just once for the largest forecast price of a free edge. If the attack removes the only expensive edge, the maximum falls and covers much of the attack. Otherwise there is an expensive reply in the same part.

The forecasts must approximate prices, yet the reserve must be concave in the prices. We buy ratios of ball masses to individual prices and use them backwards, starting from a list of fractions of the part mass. With the ratios and fractions fixed, even the maximum is linear in that mass. A split can reuse the early ratios. A cheap cut would then save more on the size of the part than it costs to make the split. Thus every minimizing part expands, which also makes its forecasts accurate.

Finally take two tests that need help and add their prices. How close each test was to equality in (1) limits the gain from adding the prices. An entropy term turns this fact into a small energy for the fraction belonging to the first test. An electrical term makes the two tests agree at the attacked ends, even across a cut. Within the chosen part a large change of this fraction would force its squared deviation from a median to grow through successive balls faster than the global cut bound permits. The last radius pays for that entire comparison, however many radii the graph requires. This transfers the price of the chosen reply to every competing test.

## 2. Scales and their cost

Write $\ell=\log d$, $t=d^{1/4}$ and set

```math
\epsilon=40\ell/t,\qquad K=t^3,\qquad W=70\epsilon d .
```

For $\log 2\le\ell\le47$, $W/d=2800\ell e^{-\ell/4}\ge1$. Indeed this function increases up to $4$ and decreases thereafter, and both endpoints give more than one. At $48$ it is less than one. For these comparisons use $126000<e^{47/4}<127000$ and $e^{12}>160000$, obtained for example by raising $2.71828<e<2.71829$ to integer powers (raise the first comparison to the fourth power). The bounds on $e$ follow by summing through $1/10!$ and bounding the remaining tail by $2/11!$.

The theorem also gives a lead at most $70d^{3/4}\ell^2$ for every $d\ge2$. For $\ell\ge40$ this follows from $2800\ell\le70\ell^2$. On $[\log 2,40]$ the function $70\ell^2 e^{-\ell/4}$ has its minimum at an endpoint by differentiation, and both values exceed one.

Henceforth $\ell\ge47$, so $t>10^5$ and $0<\epsilon<1/64$ by the same monotonicity. We can assume the vertex set is nonempty. For $i\ge1$ put

```math
\begin{aligned}
 r_1&=\lceil160\ell/\epsilon\rceil=\lceil4t\rceil,&
 r_{i+1}&=r_i^2,& D_i&=(d+1)^{r_i},& A_i&=\log D_i,\\
 h_i&=\epsilon/(2i^2),& g_i&=h_i r_i/4,& G_i&=\exp(g_i),&
 \eta_i&=\epsilon 2^{-i}.
\end{aligned}
```

Here $D_i$ bounds the number of vertices within distance $r_i$ of a vertex, by counting walks of that length with stays allowed. Define

```math
L_1=1,\qquad L_i=\frac{\prod_{j=1}^{i-2}D_j}{G_{i-1}}\quad(i\ge2),
 \qquad a_i=\frac{4L_i}{\epsilon},\qquad b_i=\frac{8L_i}{\eta_i}.
```

An empty product is one. All scale indices are integers. The $L_i$ will bound the influence of a change at a single vertex on an earlier forecast.

**Lemma 3.** For these parameters, for every $i\ge1$,

```math
r_i^{40}\le G_i\le D_i , \qquad (2)
```

and

```math
a_i(2+A_i)\le\frac{\epsilon d\log 2}{8i^2 A_i},
 \qquad \sum_{j\ge1} b_j(1+A_j)\le\frac{\epsilon d}{4}. \qquad (3)
```

**Proof.** Since $\ell\ge47$, $\log(d+1)\le\ell+1/d\le1.1\ell$ and $4t\le r_1\le4.1t$. Thus $A_1\le5t\ell$. Also $r_1\le t^2$, so $g_1\ge20\ell\ge40\log r_1$. The ratio $g_i/\log r_i$ increases at each step by the factor $r_i i^2/(2(i+1)^2)\ge r_i/8$. This proves the lower bound in (2), and $g_i\le r_i\le A_i$ gives the other.

The first inequality in (3) is equivalent to

```math
32 i^2 L_i A_i(2+A_i)\le d\epsilon^2\log 2 .
```

For $i=1$ the left side is at most $960t^2\ell^2$ since $2+A_1\le6t\ell$. The right side is $1600t^2\ell^2\log 2$, and $\log 2>2/3$ by integrating the tangent to $1/x$ at $3/2$ on $[1,2]$.

For $i\ge2$ put $r=r_{i-1}$. We claim $L_i\le r^{-20}$. For $i=2$ use $L_2=1/G_1$. For $i\ge3$, doubling or faster growth gives $\sum_{j=1}^{i-2} A_j\le2.2\sqrt r\ell$. On the other hand

```math
\frac{g_{i-1}}{\sqrt r}=\frac{\epsilon r_{i-2}}{8(i-1)^2}\ge5\ell .
```

At $i=3$ this uses $\epsilon r_1\ge160\ell$, and the successive factor is $r_{i-2}(i-1)^2/i^2>1$. Hence $\log L_i\le-g_{i-1}/2$, as claimed. Since $i\le r$ and $A_i=r^2\log(d+1)\le r^3$ (use $\ell=4\log t$), we obtain $32i^2 L_i A_i(2+A_i)\le64r^{-12}<1$, whereas $d\epsilon^2\log2>1$.

Finally $b_i=2^{i+1}a_i$ and $A_i\ge r_i\ge4^i$ by induction. The bound just proved gives $b_i(1+A_i)\le2^{-i-2}\epsilon d$. Summing proves the lemma. ∎

## 3. A charge for the attacked edge

For positive prices $p$ give each free edge $ij$ conductance $c_{ij}=\min(p_i,p_j)$. Write $\mathcal E_{F,p}(z)=\sum_{ij\in F}c_{ij}(z_i-z_j)^2$, counting edges once. For $e=uv\in F$ use the Dirichlet definition of effective resistance [7, Exercise 9.9(a), pp. 126–127],

```math
R_e^{-1}=\min_{z_u=1,\,z_v=0}\mathcal E_{F,p}(z).
```

Clipping to $[0,1]$ cannot increase energy, so the minimum exists. The edge itself gives $0<c_e R_e\le1$. Rescaling any function $y$ by subtracting $y_v$ and dividing by $y_u-y_v$ gives

```math
(y_u-y_v)^2\le R_e\mathcal E_{F,p}(y), \qquad (4)
```

also immediate if the two values agree.

**Lemma 4.** For any free set $F$ in a finite simple graph of maximum degree at most $d$, there is a nonnegative concave, positively homogeneous function $B_F$ of the positive prices, with

```math
B_F(p)\le(1+\log(d+1))|p|,\qquad
 B_F(p)-B_{F-e}(p)\ge c_e^2 R_e/2\quad(e\in F). \qquad (5)
```

Here and below $F-e$ deletes $e$, and the resistance is measured before deletion.

**Proof.** Choose an ordering of the vertices and linearly independent real unit vectors $\xi_i$ in any finite dimension. Require their inner products $q_{ij}$ to be nonzero on $F$. Let $\lambda_i$ be the squared distance of $\xi_i$ to the span of the preceding vectors. Minimize

```math
\sum_{ij\in F} c_{ij}(-\log q_{ij}^2)
                 +\sum_i p_i(-\log\lambda_i) \qquad (6)
```

over these choices to define $B_F$. Each fixed objective is nonnegative, concave and homogeneous in $p$ since $c_{ij}$ is a minimum of linear functions. Taking the infimum preserves these properties. With orthonormal $e_0,e_1,\ldots,e_{|V|}$ take $\xi_i=(\sqrt d e_0+e_i)/\sqrt{d+1}$. Then $\lambda_i\ge1/(d+1)$, $-\log q_{ij}^2=2\log(1+1/d)\le2/d$, and $\sum c_{ij}\le d|p|/2$, proving the upper bound.

For clarity, the minimum is attained. The Gram matrices with diagonal one that are positive semidefinite form a compact set, since their entries have absolute value at most one. Every such matrix is realized by vectors by taking a square root. On a bounded sublevel of (6) all $\lambda_i$ and all required $q_{ij}^2$ stay bounded away from zero because the prices are positive. Gram–Schmidt gives the determinant as $\prod_i\lambda_i$ by triangular factorization. Thus a limiting matrix is positive definite and the distances are continuous there, being ratios of successive principal determinants. There are only finitely many orders.

For fixed vectors put the prices in decreasing order. Indeed, interchanging two adjacent entries with the more expensive one later increases its $\lambda$ weakly, keeps their product fixed and changes no other distance. The cost therefore cannot rise. In this order the second sum in (6) equals

```math
\int_0^\infty -\log\det Q_s\,ds ,
```

where $Q_s$ is the Gram matrix on vertices of price at least $s$, with empty determinant one. Each layer is a prefix and the term for $i$ occurs over length $p_i$. This is a finite sum of rectangles.

Fix a minimizer and a minimizing voltage $z$ for $e$. Replace each $\xi_i$ by $(\cos(\theta z_i)\xi_i,\sin(\theta z_i)\xi_i)$ in two orthogonal copies of the space. Its inner product with the new $j$ is $q_{ij}\cos(\theta(z_i-z_j))$, nonzero on $F$ for small $\theta$. In any subset and any order the squared distances cannot decrease. Indeed the contraction

```math
(a,b)\longmapsto \cos(\theta z_i)a+\sin(\theta z_i)b
```

sends the current vector to $\xi_i$ and each predecessor to a multiple of the old predecessor. Apply it to every residual in the distance minimization. This proves independence and determinant monotonicity, the latter a case of Oppenheim's inequality [4, p. 1].

In a layer containing $u,v$ evaluate its determinant with these two vertices first. This does not change the layer or the order in the objective. Writing $q=q_{uv}$, the first two squared distances now have product $1-q^2\cos^2\theta$ in place of $1-q^2$. The other distances do not fall. Such layers have total length $c_e$. By optimality,

```math
c_e\log\frac{1-q^2\cos^2\theta}{1-q^2}
 \le \sum_{ij\in F} c_{ij}\bigl(-\log\cos^2(\theta(z_i-z_j))\bigr).
```

Divide by $\theta^2$ and let $\theta\to0$. Using $\sin s/s\to1$ and $\log(1+s)/s\to1$, we get $c_e q^2/(1-q^2)\le1/R_e$. Hence $-\log q^2\ge\log(1+c_eR_e)\ge c_eR_e/2$, since the derivative of $\log(1+s)$ is at least $1/2$ on $[0,1]$. Keeping the same vectors and order after deletion saves $c_e(-\log q^2)$, proving (5). ∎

## 4. The budget over partitions

Define $H(a,b)=(a+b)\log(a+b)-a\log a-b\log b$ for $a,b>0$. It is $(a+b)$ times the binary entropy $H(s,1-s)$ at $s=a/(a+b)$. The latter has second derivative $-1/(s(1-s))$ and maximum $\log 2$ at $1/2$. Thus $0\le H(a,b)\le(a+b)\log2$, and $H$ is homogeneous and superadditive by concavity of binary entropy with weights given by the two totals. For homogeneous functions superadditivity and concavity are equivalent, by applying either inequality to scaled inputs.

Our full budget is

```math
V_F(p)=64\epsilon\sum_{e\in F}p(e)
 +\sum_{v:\deg_F(v)>0}p_v
 +\epsilon\sum_{ij\in F}H(p_i,p_j)+K B_F(p)+J_F(p). \qquad (7)
```

Only $J_F$ uses a partition. Fix any integer $M\ge1$ with $|V|\le D_{M+1}$. Minimize the following total over partitions of $V$ into nonempty parts and all choices within them. Pay $\min(p_i,p_j)$ for every free edge between parts. For each part $C$ of size $n$ choose an integer depth $0\le m\le M$ with $n\le D_{m+1}$ and pay

```math
\epsilon d\,p(C)\left(
     \mathbf 1_{n\ge2}+\sum_{i=1}^m\frac1{i^2}
                    +\frac{\log n}{4(m+1)^2 A_{m+1}}\right). \qquad (8)
```

For each $1\le i\le m$ let $U_i(v,w)$ for $v,w\in C$ indicate distance at most $r_i$ in the *original graph*, including the diagonal. Paths may leave the part. Every row and column sum is at most $D_i$. Put $S_i=U_i p$ using only prices in $C$. Choose $s_{v,i}\ge G_i$ and $0<\tau_v\le p(C)$, and pay

```math
\sum_{i=1}^m b_i\sum_{v\in C}
 \left(p_v\log\frac{s_{v,i}}{G_i}+\frac{S_i(v)}{s_{v,i}}\right)
 +a_{m+1}\sum_{v\in C}\left(\tau_v-p_v\log\frac{\tau_v}{p(C)}\right). \qquad (9)
```

Starting with $z_{m+1}=\tau$, form $z_i(v)=(U_i z_{i+1})(v)/s_{v,i}$ for $i=m,\ldots,1$. The last charge for the part is

```math
I_C=\max_{uv\in F[C]}(z_1(u)+z_1(v)), \qquad (10)
```

where $F[C]$ consists of the free edges within $C$. An empty maximum is zero. At depth zero $z_1=\tau$.

**Lemma 5.** For each $F$ and $p>0$ the minimum defining $J_F$ exists. Both $J_F$ and $V_F$ are nonnegative, concave and homogeneous in $p$, and cannot increase on deletion. Moreover $V_F(p)\le W|p|$.

**Proof.** At fixed $p$, bounded cost bounds the ratios above and keeps the $\tau_v$ away from zero by (9). Compactness and continuity give minima for the finitely many discrete choices. To vary $p$, fix the ratios and the fractions $\tau_v/p(C)$. Every $z_i$ is then a fixed vector times $p(C)$, so even (10) is linear in $p$. The crossing costs are concave. Taking the infimum gives the asserted shape of $J_F$. Deleting edges at fixed choices can only reduce crossing costs and maxima, since all $U_i$ stay fixed. The other terms of (7) have the required properties by construction and Lemma 4.

At fixed ratios, changing one coordinate of $z_i$ by $\delta$ changes each coordinate of $z_1$ by at most $L_i|\delta|$. For $i=1$ this is immediate. Otherwise the first step towards $z_1$ uses a single column with entries at most $1/G_{i-1}$ and each subsequent step costs at most its row sum bound $D_j$. In particular

```math
I_C\le2 L_{m+1}\sum_{v\in C}\tau_v . \qquad (11)
```

Use one part of depth $M$, $s_{v,i}=D_i$ and $\tau_v=|p|/|V|$. In units of $\epsilon d|p|$, (8) costs at most $1+2+1/4$ by $\sum_{i\ge1}1/i^2\le1+\int_1^\infty x^{-2}dx$. The ratio terms cost at most $1/4$ since $\sum_{v\in C}S_i(v)\le D_i |p|$, by (3). The terminal sum with (10) costs at most $a_{M+1}(2+A_{M+1})|p|$ in original units by (11) and $2L_{M+1}\le a_{M+1}$. This is at most another $1/4$ in the chosen units. The four terms before $J_F$ cost respectively at most $64,1/4,1,1/4$ since $\sum_{e\in F}p(e)\le d|p|$, $\epsilon d\ge4$, and $(1+\log(d+1))/(40\ell)<1/4$. The sum is less than $70$. ∎

In particular (1) holds at the start. The next two sections describe what the minimum guarantees during play.

## 5. Splitting a minimizing part

Fix $F$, $p>0$ and any minimizing choices for $J_F(p)$. In a part $C$ of depth $m$ let $c(\partial S)$ denote the total conductance $\min(p_u,p_v)$ of free edges between $S$ and $C\setminus S$. Put

```math
h_*=\frac{\epsilon\log 2}{8(m+1)^2 A_{m+1}} .
```

**Lemma 6.** For $S\subseteq C$ the cut satisfies the following three bounds.

```math
\begin{aligned}
 c(\partial S)&\ge h_i d p(S)
       &&(|S|\le D_i,\quad 1\le i\le m),&\quad (12)\\
 c(\partial S)&\ge h_* d p(S)
       &&(|S|\le |C|/2),&\quad (13)\\
 c(\partial S)&\ge (\epsilon/2)d p(S)
       &&(|S|=1,\quad |C|\ge2).&\quad (14)
\end{aligned}
```

**Proof.** Assume $S$ is nonempty. Split it off at any depth $j\le m$ for which $|S|\le D_{j+1}$. On a nonempty remainder keep the depth, the ratios and the terminal values clipped to its new mass. Each surviving $S_i(v)$ can only decrease. The terminal fraction increases or stays fixed and the linear terminal cost cannot rise. The matrices restrict to submatrices, so the forecasts and the maximum on the remainder cannot increase. Its size cost per unit mass cannot increase either.

On $S$ inherit all ratios through $j$. Their terms are covered by the old charges at these same vertices, since again the numerators only decrease. Use $\tau_v=p_v$ on $S$. For $\alpha_v=p_v/p(S)$, Jensen's inequality gives $\sum_{v\in S}\alpha_v\log(1/\alpha_v)\le\log |S|$. By (11) and (3) the fresh terminal cost and the one new maximum together cost at most

```math
a_{j+1}(2+A_{j+1})p(S)
 \le \frac{\epsilon d\log 2}{8(j+1)^2 A_{j+1}}p(S). \qquad (15)
```

The only new crossing cost is $c(\partial S)$. These comparisons also allow $S=C$, when we simply change the depth. By minimality the cut must cover the saving in (8) less (15).

For (12) choose $j=i-1$. Per unit mass of $S$ the sum in (8) saves at least $\epsilon d/i^2$ and the new logarithmic term costs at most $\epsilon d/(4i^2)$. Subtract at most $\epsilon d/(8i^2)$ more by (15). For (13) keep $j=m$. The logarithm saves at least $2h_*d$ per unit and the fresh cost is at most $h_*d$. Finally, the indicator never increases on either side. For (14) use $j=0$ on the singleton. Its entire size cost vanishes, saving at least $\epsilon d$ per unit, and the fresh cost is at most $\epsilon d/8$. This works even at $m=0$. ∎

**Lemma 7.** In each minimizing part, $(1-2\epsilon)p_v\le z_1(v)\le p_v$ for every $v$. For $e\in F[C]$ it follows that

```math
J_F(p)-J_{F-e}(p)\ge (1-2\epsilon)p(e)-
                   \max_{f\in F[C],\, f\ne e} p(f). \qquad (16)
```

For $e=uv$ crossing parts the drop is at least $\min(p_u,p_v)$.

**Proof.** Put $s^0_{v,i}=\max(G_i,S_i(v)/p_v)$. We first show

```math
\frac{p_v}{1+\epsilon}\le\tau_v\le p_v,\qquad
 s^0_{v,i}\le s_{v,i}\le(1+\eta_i)s^0_{v,i}. \qquad (17)
```

The scalar terms of (9) are minimized at $p_v$ and $s^0_{v,i}$ respectively, by differentiation. Decreasing a larger $\tau_v$ or increasing a smaller ratio towards those minima can only decrease the forecasts. Thus $\tau_v\le p_v$ and $s_{v,i}\ge s^0_{v,i}$. Inductively $z_i\le p$ at every level.

If $\tau_v<p_v/(1+\epsilon)$, increasing it saves at rate $a_{m+1}(p_v/\tau_v-1)>4L_{m+1}$ against at most $2L_{m+1}$ in (10), by the single-coordinate estimate of Lemma 5. If $s_{v,i}>(1+\eta_i)s^0_{v,i}$, decreasing its logarithm saves at rate

```math
b_i(p_v-S_i(v)/s_{v,i})>
 b_i p_v\eta_i/(1+\eta_i)>4L_i p_v .
```

Only $z_i(v)$ changes at level $i$, at rate $z_i(v)\le p_v$, so the maximum increases at rate at most $2L_i p_v$. These upper bounds hold separately for each of finitely many edges, hence also for the upper right derivative of a tied maximum. Either strict improvement contradicts minimality, proving (17).

A ball about $v$ in the free graph on $C$ has size at most $D_i$ through radius $r_i$. By (12) its mass grows by a factor at least $1+h_i$ at every step to that radius. Indeed the cut ends in the new shell and each new vertex $w$ receives at most $dp_w$. The original ball contains this free ball. Thus $S_i(v)\ge(1+h_i)^{r_i}p_v\ge G_i p_v$ since $\log(1+h_i)\ge h_i/2$. Applying $U_i$ to $p$ and dividing by the chosen ratios therefore loses at most a factor $1+\eta_i$. By positivity and (17),

```math
z_1(v)\ge\frac{p_v}{(1+\epsilon)\prod_{i=1}^m(1+\eta_i)}
        \ge e^{-2\epsilon}p_v\ge(1-2\epsilon)p_v ,
```

using $\sum_i\eta_i=\epsilon$. This includes $m=0$. Keeping the old choices after deletion removes the crossing charge or changes the maximum from at least $(1-2\epsilon)p(e)$ to at most the alternative in (16). Minimizing again only helps. ∎

## 6. A voltage bound independent of the number of vertices

**Lemma 8.** Let $C$ be any minimizing part at $p>0$, of depth $m$. If $y$ is real on $C$, $\mathcal E_{F[C],p}(y)\le2/\epsilon$ and $a$ is a median of $y$ by *number of vertices*, then

```math
\min(1,p_v)|y_v-a|\le\epsilon\qquad(v\in C). \qquad (18)
```

**Proof.** A singleton is immediate. Otherwise take $u=(y-a)_+$ or $u=(a-y)_+$. Its positive support has size at most $|C|/2$ and its energy $E(u)$ within $C$ is at most $2/\epsilon$ by contraction.

We use the level-set argument in the proof of the Cheeger inequality [7, Theorem 13.10 and Lemma 13.13, pp. 183–185]. For $f\ge0$ on $C$ put $T(f)=\sum_{w\in C}p_w f_w^2$. If every subset $S$ of its positive support has $c(\partial S)\ge hd p(S)$, then

```math
hd T(f)\le\sum_{ij\in F[C]}c_{ij}|f_i^2-f_j^2|
                \le2\sqrt{d E(f) T(f)} . \qquad (19)
```

Integrate the cut inequality for $f^2>s$ over $s\ge0$. Each vertex appears for length $f_i^2$ and each edge crosses for length $|f_i^2-f_j^2|$. For the second inequality use Cauchy–Schwarz on $|f_i-f_j|(f_i+f_j)$ and $\sum c_{ij}(f_i+f_j)^2\le2d T(f)$ by the weighted degree bound. Applying (13) only to subsets of the support of $u$ gives

```math
T(u)\le\frac{8}{d\epsilon h_*^2}. \qquad (20)
```

Suppose (18) fails at $v$ and choose the sign giving $\min(1,p_v)u_v>\epsilon$. Then $p_v u_v^2>\epsilon^2$ since $\min(1,p_v)^2\le p_v$. Let $B_j$ be the radius-$j$ ball at $v$ in the free graph on $C$ and $T_j=\sum_{w\in B_j}p_w u_w^2$. For the first shell use (14) and $u_v^2\le2(u_v-u_w)^2+2u_w^2$ on each incident edge. This gives

```math
\tfrac12 d\epsilon^3
 < u_v^2 c(\partial B_0)
 \le 2E(u)+2\sum_{w:\,vw\in F[C]}c_{vw}u_w^2
 \le 4/\epsilon+2T_1 .
```

Here simplicity matters. Each neighbor occurs once and $c_{vw}\le p_w$. As $d\epsilon^4=(40\ell)^4\ge16$, we have

```math
T_1\ge d\epsilon^3/8 . \qquad (21)
```

At $m=0$ this exceeds (20). Indeed the required strict inequality is $d\epsilon^3\log 2>64 A_1$, and the left side is $40^3 t\ell^3\log2$ while $64 A_1\le320t\ell$.

Now $m\ge1$. For $1\le i\le m$ and $1\le j\le r_i$ *every* subset of $B_j$ has size at most $D_i$. Apply the first half of (19) with (12) to $u$ on $B_j$ extended by zero. On internal edges the second half of the same calculation bounds the sum by $2\sqrt{d E(u) T_j}$, using the original energy only there. Each exiting edge contributes $c_{ab}u_a^2$ with $a\in B_j\setminus B_{j-1}$, since a neighbor of $B_{j-1}$ lies in $B_j$. Thus exits cost at most $d(T_j-T_{j-1})$. Dividing by $d$ gives

```math
h_i T_j\le 2\sqrt{2T_j/(\epsilon d)}+T_j-T_{j-1}. \qquad (22)
```

Put $r_0=1$. If $T_{r_{i-1}}\ge Q_i=32/(\epsilon d h_i^2)$, then for $r_{i-1}<j\le r_i$ monotonicity gives $T_j\ge Q_i$. Squaring shows the radical term, including its coefficient, is at most $h_i T_j/2$. Hence $T_j\ge T_{j-1}/(1-h_i/2)$ by (22). There are at least $r_i/2$ steps, so

```math
T_{r_i}\ge T_{r_{i-1}}\exp(h_i r_i/4)=T_{r_{i-1}}G_i . \qquad (23)
```

The start follows from (21) because $d^2\epsilon^6=t^2(40\ell)^6\ge1024$. Each $Q_{i+1}/Q_i=(1+1/i)^4\le16$, whereas $G_i\ge r_i^{40}>16$. Thus (23) holds through $m$.

Finally put $r=r_m$. The ratio of the cap (20) to the lower bound in (21) is

```math
\frac{4096(m+1)^4 A_{m+1}^2}{d^2\epsilon^6(\log 2)^2}
                    \le 2^{14}r^{10}<r^{12},
```

since $m+1\le r$, $A_{m+1}\le r^3$ and $r>10^5$. The last interval alone gives a factor $G_m\ge r^{40}$. This contradicts $T_{r_m}\le T(u)$ and proves the lemma. ∎

## 7. One reply for all prices

Assume (1) before Maker takes $e=uv$. Define the old slack, the deletion payment and the remaining need by

```math
\begin{gathered}
 A(p)=W|p|-p\cdot x-V_F(p),\qquad \Delta(p)=V_F(p)-V_{F-e}(p),\\
 N(p)=p\cdot x+p(e)+V_{F-e}(p)-W|p|=p(e)-A(p)-\Delta(p).
\end{gathered}
```

Both $A$ and $\Delta$ are nonnegative. Call a test with $N(p)>0$ a threat. By homogeneity normalize each threat by $p(e)=1$. Then

```math
0<N(p)\le1-64\epsilon \qquad (24)
```

by the first term of (7). It suffices to find one remaining edge $f$ with $p(f)\ge N(p)$ for every normalized threat. Indeed the reply subtracts $p(f)$ from the linear term, and deleting $f$ can only lower the budget further. Nonthreats need no payment.

If the attack exhausts both ends, the second term of (7) pays both prices. This covers the last unpaired move. If just $u$ is exhausted then $N(p)\le p_v$ for all $p$, so reply at $v$, and similarly with the ends reversed. Whenever no threat exists, take any legal edge if one remains. Assume henceforth that there is a threat and both ends still have free edges.

**Lemma 9.** For any two normalized threats $p,q$ at this position, write $w=p+q$ and $y_i=p_i/w_i$. Then

```math
\mathcal E_{F,w}(y)\le2/\epsilon,\qquad
             |p_u-q_u|=|p_v-q_v|\le\epsilon . \qquad (25)
```

**Proof.** The definition using $V_{F-e}$ shows that $N$ is superadditive. Thus $N(w)>0$ and $w(e)=2$. We obtain two separate bounds,

```math
V_F(w)-V_F(p)-V_F(q)=A(p)+A(q)-A(w)<2,\qquad \Delta(w)<2, \qquad (26)
```

since $A(p),A(q)<1$ and $\Delta(w)=2-A(w)-N(w)$. Each of the five terms of (7), counting the entire minimum as one term, is superadditive and separately nonincreasing on deletion.

For $ij\in F$ put $s=w_i+w_j$, $\alpha=w_i/s$ and $H_0(x)=H(x,1-x)$. Expanding logarithms gives

```math
\begin{aligned}
 &H(w_i,w_j)-H(p_i,p_j)-H(q_i,q_j)\\
 &\quad=s\bigl(H_0(\alpha y_i+(1-\alpha)y_j)
              -\alpha H_0(y_i)-(1-\alpha)H_0(y_j)\bigr)\\
 &\quad\ge 2s\alpha(1-\alpha)(y_i-y_j)^2
       \ge\min(w_i,w_j)(y_i-y_j)^2 .
\end{aligned}
```

Indeed $H_0(x)+2x^2$ is concave since $H_0''\le-4$, and $2w_iw_j/s\ge\min(w_i,w_j)$. Sum and apply the first bound in (26) to the entropy term, giving the energy bound in (25).

Put $c=\min(w_u,w_v)>0$. The second bound in (26) and (5) give $Kc^2R_e/2<2$ at prices $w$. By (4), $|y_u-y_v|^2\le8/(Kc^2\epsilon)$. The small conductance cancels exactly where needed. Since $p_u+p_v=1$ and $w_u+w_v=2$,

```math
|p_u-q_u|=|2p_u-w_u|=|p_u w_v-p_v w_u|
   =w_u w_v |y_u-y_v|
   \le 2\sqrt{8/(K\epsilon)}\le\epsilon ,
```

using $w_u w_v\le2c$ and $K\epsilon^3=(40\ell)^3\ge32$. The other difference has the same magnitude. ∎

**Completion of the proof of Theorem 1.** By (24) we may choose a normalized threat $p$ within $\epsilon$ of the supremum of the normalized needs. Thus $N(q)\le N(p)+\epsilon$ for every normalized threat $q$. Fix a minimizing partition at $p$ before the attack. Only this partition will be used to choose $f$.

If $e$ crosses parts, suppose $p_u\ge p_v$ by symmetry. The crossing payment and the direct payment give $N(p)\le p_u-64\epsilon$. Take any surviving edge $f$ at $u$. For every such $q$, $q(f)\ge q_u\ge p_u-\epsilon\ge N(q)$ by (25).

Otherwise $e\in F[C]$. By (16) and the direct payment,

```math
\max_{f\in F[C],\,f\ne e}p(f)\ge N(p)+62\epsilon>0 .
```

Thus the alternative exists. Fix a maximizing $f$ now. For any normalized threat $q$, form $w,y$ as in Lemma 9. The energy of $y$ on $F[C]$ at prices $p$ is at most its energy on $F$ at prices $w$ by termwise comparison. Apply Lemma 8 to $C$ at $p$ and let $a$ be a median there. At an end $i$ of $e$ with $p_i\ge1/2$ we have

```math
|y_i-1/2|=\frac{|p_i-q_i|}{2w_i}\le\epsilon,\qquad
 |a-y_i|\le2\epsilon .
```

Consequently $|a-1/2|\le3\epsilon$ and, for each end $j$ of $f$, $\min(1,p_j)|y_j-1/2|\le4\epsilon$. If $y_j\le1/2$ then $q_j\ge p_j$. Otherwise

```math
q_j\ge\min(1,p_j)\frac{1-y_j}{y_j}
     \ge\min(1,p_j)\bigl(1-4(y_j-1/2)\bigr)
     \ge\min(1,p_j)-16\epsilon .
```

Here the ratio is nonnegative and $2/y_j\le4$. Adding the two bounds and using (24) gives

```math
q(f)\ge\min(1,p(f))-32\epsilon
       \ge N(p)+30\epsilon\ge N(q).
```

Indeed both $1$ and $p(f)$ are at least $N(p)+62\epsilon$. This same $f$ works for all $q$, whatever their partitions.

We have proved existence of a legal reply preserving (1) whenever one is required. For instance, take the first such edge in any fixed order. Induction starting with Lemma 5 and the vertex tests following (1) prove the theorem. ∎

## 8. Formal verification

Theorem 1 and all parts of Corollary 2 have been proved in Lean. Read [Statement.lean](lean/Statement.lean) for the exact statements. Section 8 of the [paper](paper.pdf) has the table from the lemmas here to the Lean declarations and lists the places where the Lean proof takes another way.

**Acknowledgements.** OpenAI's GPT-6.3 Astra found and wrote the proof. Anthropic's Claude Opus 5.6 checked an earlier version with a weaker bound, suggested the shorter first radius and the step to minimum degree, and read this version line by line. The author ran the project and takes responsibility for the paper. It has not yet been refereed by a mathematician. The Lean proof was written by the same two AI models. GPT-6.3 Astra wrote the main part, and Claude Opus 5.6 wrote the files on Lemmas 3 and 4 and on the entropy function $H$ and prepared the statement file.

## References

1. N. Alon, M. Krivelevich, J. Spencer and T. Szabó, [Discrepancy Games](https://doi.org/10.37236/1948), Electronic Journal of Combinatorics 12 (2005), R51, Theorem 1.
2. J. Beck, [Combinatorial Games: Tic-Tac-Toe Theory](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=259), Cambridge University Press, 2008, pp. 231, 234, 244.
3. K. Chen, X. Chen and H. Yang, [A One-Third Bound for the Maker–Breaker Degree Game](https://arxiv.org/pdf/2608.20644#page=2), arXiv:2608.20644v1, 21 August 2026, pp. 1, 2.
4. S. Fallat, [Oppenheim’s Determinantal Inequality for Certain P-matrices](https://w7.cms.math.ca/Events/winter09/abs/pdf/mts-sf.pdf), CMS Winter Meeting abstract, 2009, p. 1.
5. L. Győrffy, [Degree Game for Special Regular Graphs](https://arxiv.org/pdf/2608.11007#page=5), arXiv:2608.11007v1, 11 August 2026, pp. 2, 5.
6. L. Győrffy, [Chooser-Picker Degree Games for Regular Graphs](https://arxiv.org/pdf/2608.11035#page=4), arXiv:2608.11035v1, 11 August 2026, pp. 2, 4.
7. D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, [Markov Chains and Mixing Times](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf), second edition, 2017, pp. 126–127, 183–185.
