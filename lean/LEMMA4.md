# Lemma 4 as it is proved in Lean

This note belongs to [Half/Electrical.lean](Half/Electrical.lean). It proves Lemma 4 of the paper, combined with inequality (4), without vertex orders and without showing that the minimum is attained. Nothing else depends on this note.

```text
Data. Q: V x V real, symmetric, unit diagonal, x^T Q x > 0 for x != 0, Q_ij != 0 for ij in F.
For W subset V let M_W be Q on W x W and the identity elsewhere; g_Q(W) = -log det M_W.
a: V -> R is feasible for Q if a(W) := sum_{i in W} a_i >= g_Q(W) for every W.
cost_{F,p}(Q,a) = sum_{ij in F} c_ij (-log q_ij^2) + sum_i p_i a_i.  B_F(p) = inf of the cost.
(The vertex orders of the paper are the extreme points of the feasible a.)

1 One step. det M_W > 0 and i not in W. Let b = M_W^{-1} (q_ik 1[k in W])_k, x = e_i - b. Then x_i = 1,
supp x in W+i, (Qx)_k = 0 on W. With lam = x^T Q x > 0:
(a) y^T Q y >= y_i^2 lam for all y supported on W+i (y = y_i x + w, w supported on W, cross term 0);
(b) det M_{W+i} = lam det M_W (T = identity with row i replaced by x; T M_{W+i} T^t = M_W with entry (i,i) lam).
So det M_W > 0 for all W by induction and lam(W,i) = det M_{W+i}/det M_W = min { y^T Q y : y_i = 1, supp in W+i }.

2 Consequences. T subset S, i not in S: lam(S,i) <= lam(T,i), so g(T+i)-g(T) <= g(S+i)-g(S).
Rotation Q'_ij = q_ij cos(t(z_i-z_j)): x^T Q' x = (x cos tz)^T Q (x cos tz) + (x sin tz)^T Q (x sin tz)
>= x_i^2 lam. So lam' >= lam, and det M'_W/det M_W grows with W. On {u,v} it is (1-q^2cos^2)/(1-q^2), q = q_uv.
Hence g_{Q'}(W) <= g_Q(W) - G 1[u,v in W], G = log((1-q^2 cos^2)/(1-q^2)) >= 0.

3 Greedy. Let g(empty)=0, g have increasing increments, a(W) >= g(W) + G 1[u,v in W] for all W. Then some b has
b(W) >= g(W) for all W and sum p b <= sum p a - min(p_u,p_v) G.
Add vertices in decreasing price, b_i = g(S+i)-g(S). Induction claim for the current S and every 0 <= m <= min_S p:
b(W) >= g(W) for W in S, b(S) = g(S), and sum_S p(a-b) >= m (a(S)-g(S)) + 1[u,v in S](min(p_u,p_v)-m) G.
End with S = V, m = 0.

4 Easy parts. a_i >= g({i}) = 0 and q^2 <= 1: cost >= 0. For fixed (Q,a) the cost is homogeneous and superadditive in p
(min(p+q) >= min p + min q); inf keeps both. Upper bound: q_ij = d/(d+1), a_i = log(d+1); y^T Q y >= y_i^2/(d+1),
so det M_W >= (d+1)^{-|W|}; edges cost 2 log(1+1/d) sum c <= (2/d)(d|p|/2) = |p|.

5 Drop. Take (Q,a) with cost < B_F(p) + t^4. Same pair on F-e: c_e log(1/q^2) <= D + t^4, D = B_F - B_{F-e}.
By 2 and 3 with z = y: c_e G <= t^4 + sum_F c_ij (-log cos^2(t(y_i-y_j))) <= t^4 + t^2 E/(1-t^2 m^2), m >= |y_i-y_j|, |t m|<1.
Put h = (t^2 + E/(1-t^2m^2))/c_e, X = t^2 h, Y=y_u-y_v, r = q^2/(1-q^2), s = sin^2(tY) >= t^2Y^2(1-t^2Y^2).
G = log(1+rs) >= rs/(1+rs), so rs(1-X) <= X and 1/r >= (1-X) Y^2 (1-t^2Y^2)/h if X<1. Therefore
D + t^4 >= c_e log(1 + (1-t^2h) Y^2 (1-t^2Y^2)/h). The right side is continuous at t = 0 (E > 0 if Y != 0), so
D >= c_e log(1 + c_e Y^2/E) >= c_e^2 Y^2/(2E), because c_e Y^2 <= E and log(1+x) >= x/(1+x) >= x/2 on [0,1].
```
