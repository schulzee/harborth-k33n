r"""Standalone, zero-dependency, exact-integer verifier for the All-n (Even and Odd)
Zero-x_1-Cap K_{3,3,n} X_0 = 1 Exact iocr Theorem (ZERO K_{3,3,n-1} induction!).

Theorem (All-n Unrestricted-x_1 Exact iocr Closure at X_0 = 1, Both Even and Odd n >= 1):
  Let n >= 1 be ANY integer (even or odd). Assume:
    (a) For n >= 3: x_2(u, v) >= 1 for all distinct u, v in C
        (for n >= 3, in any hypothetical counterexample with iocr(D) < H(3, 3, n), this
        follows via Lemma 3.2 from iocr(K_{3,3,n-2}) >= H(3, 3, n - 2), iocr(K_{6,3}) >= 6,
        and Lemma Q; for n = 1, x_1 >= 2 gives iocr >= 3 = H(3, 3, 1); for n = 2,
        X_0 = 1 + Lemma Q gives iocr >= 7 = H(3, 3, 2));
    (b) [SS] Theorem 2: iocr(K_{6, m}) >= Z(6, m) = 6 * floor(m / 2) * floor((m - 1) / 2)
        for m = n and for m = t = |C_D| <= n;
    (c) Theorem 5.19 (verify_k33n_m120_alln.py, already independently certified for all
        even and odd n >= 1): no counterexample exists with t = 0, all x_1(c) <= 5,
        Delta in {1, 2, 3}, and k_{4,00} = k_5 = 0.
  Let D be ANY drawing of K_{3,3,n} with X_0 = 1 (the unique independent K_{3,3} edge pair
  with odd crossing parity, pinned WLOG by Aut(K_{3,3}) transitivity to ((1, 4), (2, 5))),
  with NO upper bound on x_1(c) (all x_1(c) in {2, 3, ..., 36} allowed). Then:
      iocr(D) >= H(3, 3, n) = 1 + ceil(3 n^2 / 2)
                             = 6 * floor(n / 2) * floor((n + 1) / 2) + 1 + 2 * (n mod 2)
                             (i.e. 6 r^2 + 1 for n = 2r, and 6 r^2 + 6 r + 3 for n = 2r + 1).

Notice that this proof uses ZERO K_{3,3,n-1} induction!

Proof structure (untrusted floating-point Cholesky oracle with 100% exact-integer acceptance checks,
zero numpy, zero SAT, zero third-party imports, zero assert statements, passes python3 -O):
  Let n >= 2 and assume for contradiction that iocr(D) < H(3, 3, n), i.e.
      2 (iocr(D) - H(3, 3, n)) <= -2.
  Write X_1 = sum_{c in C} x_1(c), X_2 = sum_{{u, v} subset C} x_2(u, v), and
  Delta := 3 n - X_1.
  1. [SS] Theorem 2 on K_{6, n} forces Delta >= 1 (even n) and Delta >= 2 (odd n):
       - Even n = 2r: iocr(D) <= 6r^2, X_0 = 1, X_2 >= Z(6, 2r) = 6r^2 - 6r
                      => X_1 <= 6r - 1 => Delta = 6r - X_1 >= 1.
       - Odd n = 2r+1: iocr(D) <= 6r^2 + 6r + 2, X_0 = 1, X_2 >= Z(6, 2r+1) = 6r^2
                      => X_1 <= 6r + 1 => Delta = 6r + 3 - X_1 >= 2.
  2. Across ALL 2^{28} valid F_2 K_{3,3,1} states for pinned X_0 = 1 (all x_1 in {2, ..., 36}),
     exact F_2 linear algebra on the 28-dim kernel ker(H_1) certifies:
       - All 17 zero-on-X_2 compatibility checks of K_{3,3,2} vanish identically on every pair
         of valid K_{3,3,1} states;
       - The 19-bit syndrome map s6(x) has full rank 19 (attaining all 2^{19} = 524,288 values,
         512-to-1) and ker(s6) subset ker(s7), so s6 uniquely determines s7 via a single exact
         affine map across ALL 2^{28} states.
     Exhaustive enumeration of x_1 <= 5 yields 1,960 exact K_{3,3,1} states realizing 1,238
     distinct syndromes S_{<=5}, and lossless row-deduplication of M_{1,clip} (diagonal clipped
     to 6, off-diagonal max(1, M_raw)) gives the 1,460 x 1,460 matrix M1460. Every s6 in S_{<=5}
     satisfies dist[s6 ^ s7(s6) ^ base] >= 6.
  3. Partition C = C_K u C_D by s6(c) in S_{<=5} vs s6(c) not in S_{<=5}, with t = |C_D| >= 0
     and n' = |C_K| = n - t. Every c* in C_D necessarily satisfies x_1(c*) >= 6, so
     s(c*) := x_1(c*) - 3 >= 3 and S := sum_{c* in C_D} s(c*) >= 3 t.
     Map each c in C_K to a row u(c) in {0, ..., 1459} of M1460:
       - If x_1(c) <= 5: its exact lossless-deduplicated class in M1460.
       - If x_1(c) >= 6: any row u(c) in M1460 sharing s6(u(c)) = s6(c).
     Define the lumped multiplicity vector y in Z_{>=0}^{1460} by
         y_u := |{c in C_K : u(c) = u}|   for u = 0, ..., 1459.
     Let v = v_num / 20 in Q^{1460} be the certified weight vector on M1460 (satisfying
     v_u = 1 on S_2, 0 on S_3, -1 on S_{4,11}, >= 7/20 on S_{4,00}, >= -5/20 on S_5, and
     in particular v_u >= -1 EVERYWHERE on M1460). Then:
       (I1) x_2(c, c') >= M1460[u(c), u(c')] for all distinct c, c' in C_K, so
            y^T (M1460 - 3 J) y <= 2 X_2(C_K) - (3 (n')^2 - 6 n').
       (I2) For every c in C_K, v_{u(c)} >= 3 - x_1(c), with strict excess >= 27/20 if
            c in S_{4,00} u S_5 and strict excess >= +2 if x_1(c) >= 6 (since v_u >= -1
            and 3 - x_1(c) <= -3). Summing over C_K gives:
                v^T y >= sum_{c in C_K} (3 - x_1(c)) = Delta + S.
       (I3) For every c* in C_D and c in C_K, x_2(c*, c) >= max(1, dist[s6(c*) ^ s7b(u(c))])
            = 3 - a(c*)_{u(c)}, where a(c*)_u := 3 - max(1, dist[s6(c*) ^ s7b(u)]).
  4. Exact crossing expansion (using 2 H(3, 3, n) = 3 n^2 + 2 + 1_{n odd},
     X_0 = 1, and 2 X_1 = 6 n - 2 Delta):
         2 (iocr(D) - H(3, 3, n))
           = 2 X_2(C_K) + 2 X_2(C_K, C_D) + 2 X_2(C_D) + 2 X_1 + 2 - (3 n^2 + 2 + 1_{n odd})
           >= y^T (M1460 - 3 J) y - 2 sum_{j=1}^t a(c_j*)^T y + Q - 2 Delta - 1_{n odd},
     where Q := 2 X_2(C_D) - (3 t^2 - 6 t) >= 3 (t mod 2) >= 0 by [SS] Theorem 2 on K_{6, t}
     (and Q = 0 when t = 0).
  5. Case t = 0 (C_D = empty, S = 0, Q = 0):
       - By cert_P1, A45 := M1460 - 3 J - (9/20) v v^T = (P_1 + N_1) / DEN1 >= 0 on R_{>=0}^{1460},
         so 2 (iocr(D) - H) >= (9/20) (v^T y)^2 - 2 Delta - 1_{n odd}.
       - If any c in C has x_1(c) >= 6: (I2) gives v^T y >= Delta + 2, so
           even n (Delta >= 1): (9/20)(Delta + 2)^2 - 2 Delta >= +41/20 > -2;
           odd  n (Delta >= 2): (9/20)(Delta + 2)^2 - 2 Delta - 1 >= +11/5 > -2.
       - If all c in C have x_1(c) <= 5:
           * If Delta >= 4: (9/20) Delta^2 - 2 Delta - 1 >= (9/20)*16 - 9 = -9/5 > -2;
           * If Delta in {1, 2, 3} and k_{4,00} + k_5 >= 1: (I2) gives v^T y >= Delta + 27/20,
             so (9/20)(Delta + 27/20)^2 - 2 Delta - 1_{n odd} >= +3881/8000 (even, Delta>=1)
             and >= +401/8000 (odd, Delta>=2), both > -2;
           * If Delta in {1, 2, 3} and k_{4,00} = k_5 = 0: closed by Theorem 5.19
             (verify_k33n_m120_alln.py) for ALL even and odd n >= 1!
  6. Case t >= 1 (S = sum_{j=1}^t s_j >= 3 t >= 3, Q >= 0):
     Since v^T y - S >= Delta >= 1 > 0, assign gamma_j in {0, 1/10} to each c_j* in C_D
     (gamma_j = 1/10 for the single Stab(pin)-orbit of s6 = 1812, and gamma_j = 0 for all
     other 30,728 orbits and all Rule-0 syndromes). Using s_j >= 3 and v^T y - S > 0:
         (9/20) (v^T y)^2 = (9/20)(v^T y - S)^2 + (9/10) S (v^T y - S) + (9/20) S^2
                          >= (9/20) Delta^2 + (4/5) Delta S
                             + (9/20) S^2 + sum_{j=1}^t 3 gamma_j (v^T y - S),
     since (9/10 - gamma_j) >= 4/5 and gamma_j s_j >= 3 gamma_j for all j.
     Exact convexity identity (requiring NO shared P across different c_j*!):
         (9/20) S^2 + sum_{j=1}^t 3 gamma_j (v^T y - S) + y^T A45 y - 2 sum_{j=1}^t a(c_j*)^T y
           = sum_{j=1}^t (s_j / S) [ ((9/20) s_j^2 - 3 gamma_j s_j) tau_j^2
                                     - 2 tau_j (a(c_j*) - (3 gamma_j / 2) v)^T y + y^T A45 y ],
     where tau_j := S / s_j > 0. For all s_j >= 3:
       - when gamma_j = 0:    (9/20) s_j^2 >= 81/20 = 4.05;
       - when gamma_j = 1/10: (9/20) s_j^2 - (3/10) s_j >= 63/20 = 3.15 (strictly increasing for s_j >= 3).
     Thus if EVERY outside syndrome s6 not in S_{<=5} satisfies its single-syndrome bound:
         (81/20 - 9 gamma) tau^2 - 2 tau (a(s6) - (3 gamma / 2) v)^T y + y^T A45 y >= 0
     for all tau >= 0, y in R_{>=0}^{1460}, then every summand is >= 0, whence:
         2 (iocr(D) - H) >= (9/20) Delta^2 + (4/5) Delta S - 2 Delta - 1_{n odd}.
       - Even n (Delta >= 1, S >= 3): >= 9/20 + 12/5 - 2 = +17/20 > 0 > -2!
       - Odd  n (Delta >= 2, S >= 3): >= 9/5  + 24/5 - 5 = +8/5   > 0 > -2!
     All 523,050 outside syndromes (modulo the explicitly certified 4-element stabilizer Stab(pin),
     which leaves v invariant!) are exhaustively certified:
       - Rule 0 (400,693 syndromes, gamma = 0): dist[s6 ^ s7b(u)] >= 3 for all u in 0..1459, so
         a(s6) <= 0 entrywise, hence (81/20) tau^2 - 2 tau a^T y + y^T A45 y >= 0 immediately.
       - Remaining 122,357 syndromes = 30,729 Stab(pin)-orbits:
         (6a) 30,693 easy orbits (gamma = 0): 5,220 sparse integer Cauchy-Schwarz vectors z_k on P_1
              with P_1 z_k >= a(s6) and z_k^T P_1 z_k <= 81/20 (exact integer check!).
         (6b) 32 tight-quad/shifted orbits (31 with gamma = 0, plus s6 = 1812 with gamma = 1/10):
              exact integer w_int (D_w = 10^6) with w_int >= D_w * (a(s6) - (3 gamma / 2) v)
              and K_c (T_raw_c^T w_int) == 0, certified via exact Python Fraction Gershgorin
              diagonal-slack completing-the-square on P_1's 4 symmetry blocks:
                  (DEN1 / (16 D_w^2)) * sum_{c=0}^3 sum_i q_c[i]^2 / s_c[i] <= 81/20 - 9 gamma!
         (6c) 4 special orbits (212763, 65672, 66320, 262648; all gamma = 0): exact integer 4-block
              Z_2 x Z_2 bordered Schur-complement decompositions H_orb = P_orb + N_orb (1464 x 1464)
              with Lam in {72/20, 80/20} < 81/20, N_orb >= 0 outside the unused 4x4 off-diagonals,
              and exact-integer W B_ff W^T strict diagonal dominance on all 4 symmetry blocks!
"""
import gzip
import itertools
import json
import math
import os
import time
from fractions import Fraction
from operator import mul

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def canon_pair(p):
    e1 = tuple(sorted(p[0]))
    e2 = tuple(sorted(p[1]))
    return (e1, e2) if e1 < e2 else (e2, e1)


# =============================================================================
# 1. Pure-Python Self-Certifying Tutte-Wu F_2 Engine (K_{3,3,1} & K_{3,3,2})
# =============================================================================

def graph(sizes):
    cls = []
    for i, s in enumerate(sizes):
        cls += [i] * s
    V = len(cls)
    edges = [(i, j) for i in range(V) for j in range(i + 1, V) if cls[i] != cls[j]]
    return cls, V, edges


def three_line_points(sizes):
    dirs = [(1, 0), (0, 1), (-1, -1)]
    pts = []
    for i, ni in enumerate(sizes):
        a, b = (ni + 1) // 2, ni // 2
        dx, dy = dirs[i]
        for k in range(1, a + 1):
            r = Fraction(k, a + 1)
            pts.append((r * dx, r * dy))
        for k in range(b):
            r = Fraction(3 + k)
            pts.append((-r * dx, -r * dy))
    return pts


def orient(p, q, r):
    v = (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])
    require(v != 0, "Collinear points in base drawing")
    return v > 0


def base_vector(sizes, edges):
    pts = three_line_points(sizes)
    pairs = []
    r0 = []
    for a in range(len(edges)):
        for b in range(a + 1, len(edges)):
            e, f = edges[a], edges[b]
            if set(e) & set(f):
                continue
            x = (orient(pts[e[0]], pts[e[1]], pts[f[0]]) != orient(pts[e[0]], pts[e[1]], pts[f[1]])) and \
                (orient(pts[f[0]], pts[f[1]], pts[e[0]]) != orient(pts[f[0]], pts[f[1]], pts[e[1]]))
            pairs.append((a, b))
            r0.append(int(x))
    return pairs, r0


def gauge(V, edges, pairs):
    pidx = {p: i for i, p in enumerate(pairs)}
    at = {v: [i for i, e in enumerate(edges) if v in e] for v in range(V)}
    cols = {}
    for a, e in enumerate(edges):
        for v in range(V):
            if v in e:
                continue
            mask = 0
            for b in at[v]:
                f = edges[b]
                if set(e) & set(f):
                    continue
                mask |= 1 << pidx[(min(a, b), max(a, b))]
            cols[(a, v)] = mask
    basis = {}
    free = []
    for key, mask in cols.items():
        m = mask
        while m:
            hb = m.bit_length() - 1
            if hb in basis:
                m ^= basis[hb]
            else:
                basis[hb] = m
                free.append(key)
                break
    return free, cols, basis


def f2_rref_and_nullspace(rows_int, ncols):
    A = list(rows_int)
    m = len(A)
    piv_cols = []
    row = 0
    for col in range(ncols):
        bit = 1 << col
        piv = None
        for i in range(row, m):
            if A[i] & bit:
                piv = i
                break
        if piv is None:
            continue
        if piv != row:
            A[row], A[piv] = A[piv], A[row]
        ar = A[row]
        for i in range(m):
            if i != row and (A[i] & bit):
                A[i] ^= ar
        piv_cols.append(col)
        row += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    H = []
    for fc in free_cols:
        h = 1 << fc
        fbit = 1 << fc
        for r, pc in enumerate(piv_cols):
            if A[r] & fbit:
                h |= (1 << pc)
        H.append(h)
    return len(piv_cols), piv_cols, H


def f2_rref_cols(rows_int, cols_order):
    A = list(rows_int)
    m = len(A)
    r = 0
    piv_cols = []
    for col in cols_order:
        bit = 1 << col
        piv = None
        for i in range(r, m):
            if A[i] & bit:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        ar = A[r]
        for i in range(m):
            if i != r and (A[i] & bit):
                A[i] ^= ar
        piv_cols.append(col)
        r += 1
    return r, piv_cols, A


class ExactF2Engine:
    """Self-certifying pure-Python exact F_2 Tutte-Wu engine for K_{3,3,1} and K_{3,3,2}."""

    def __init__(self):
        t0 = time.time()
        cls1, V1, edges1 = graph((3, 3, 1))
        pairs1, r01 = base_vector((3, 3, 1), edges1)
        free1, cols1, _ = gauge(V1, edges1, pairs1)
        P1 = len(pairs1)
        require(P1 == 54, f"Expected 54 K_{{3,3,1}} pairs, got {P1}")
        G1_rows = [cols1[k] for k in free1]
        rk1, _, H1 = f2_rref_and_nullspace(G1_rows, P1)
        require(rk1 == 45 and len(H1) == 9 and rk1 + len(H1) == P1, f"Bad K_{{3,3,1}} ranks: {rk1}, {len(H1)}")
        for g in G1_rows:
            for h in H1:
                require((g & h).bit_count() % 2 == 0, "G1 @ H1^T != 0 mod 2")
        rk_h1, _, _ = f2_rref_cols(H1, list(range(P1)))
        require(rk_h1 == 9, f"H1 not full rank: {rk_h1}")

        self.edges1 = edges1
        self.pairs1 = pairs1
        self.X0_1 = []
        self.X1_1 = []
        self.p1_by_key = {}
        for pi, (ea, eb) in enumerate(pairs1):
            pk = canon_pair((edges1[ea], edges1[eb]))
            self.p1_by_key[pk] = pi
            if 6 in edges1[ea] or 6 in edges1[eb]:
                self.X1_1.append((pi, pk))
            else:
                self.X0_1.append((pi, pk))
        require(len(self.X0_1) == 18 and len(self.X1_1) == 36, "Unexpected K_{3,3,1} partition")

        r1, _, H1f = f2_rref_cols(H1, [pi for pi, _ in self.X1_1])
        require(r1 == 8 and len(H1f) == 9, f"Expected r1=8 on X1_1, got {r1}")
        x1_all_mask = 0
        for pi, _ in self.X1_1:
            x1_all_mask |= (1 << pi)
        require((H1f[8] & x1_all_mask) == 0, "Row 8 of H1f not zero on X1_1")

        self.h1_syn_col = [0] * P1
        self.h1_chk_col = [0] * P1
        for p in range(P1):
            bit = 1 << p
            ms = 0
            for b in range(8):
                if H1f[b] & bit:
                    ms |= (1 << b)
            self.h1_syn_col[p] = ms
            self.h1_chk_col[p] = 1 if (H1f[8] & bit) else 0
        self.r01_syn = 0
        self.r01_chk = 0
        for p in range(P1):
            if r01[p]:
                self.r01_syn ^= self.h1_syn_col[p]
                self.r01_chk ^= self.h1_chk_col[p]
        self.x1_syn = [self.h1_syn_col[pi] for pi, _ in self.X1_1]
        self.x1_keys = [pk for _, pk in self.X1_1]

        cls2, V2, edges2 = graph((3, 3, 2))
        pairs2, r02 = base_vector((3, 3, 2), edges2)
        free2, cols2, _ = gauge(V2, edges2, pairs2)
        P2 = len(pairs2)
        require(P2 == 120, f"Expected 120 K_{{3,3,2}} pairs, got {P2}")
        G2_rows = [cols2[k] for k in free2]
        rk2, _, H2 = f2_rref_and_nullspace(G2_rows, P2)
        require(rk2 == 84 and len(H2) == 36 and rk2 + len(H2) == P2, f"Bad K_{{3,3,2}} ranks: {rk2}, {len(H2)}")
        for g in G2_rows:
            for h in H2:
                require((g & h).bit_count() % 2 == 0, "G2 @ H2^T != 0 mod 2")
        rk_h2, _, _ = f2_rref_cols(H2, list(range(P2)))
        require(rk_h2 == 36, f"H2 not full rank: {rk_h2}")

        self.p2_by_key = {}
        self.X2_2 = []
        for pi, (ea, eb) in enumerate(pairs2):
            pk = canon_pair((edges2[ea], edges2[eb]))
            self.p2_by_key[pk] = pi
            c_in = [v for v in edges2[ea] + edges2[eb] if cls2[v] == 2]
            if len(c_in) == 2:
                self.X2_2.append(pi)
        require(len(self.X2_2) == 30, f"Expected 30 X_2 pairs, got {len(self.X2_2)}")

        r2, _, H2f = f2_rref_cols(H2, self.X2_2)
        require(r2 == 19 and len(H2f) == 36, f"Expected r2=19 on X2_2, got {r2}")
        x2_all_mask = 0
        for pi in self.X2_2:
            x2_all_mask |= (1 << pi)
        for row_idx in range(19, 36):
            require((H2f[row_idx] & x2_all_mask) == 0, f"Row {row_idx} of H2f not zero on X2_2")

        self.syn_col = [0] * P2
        self.chk_col = [0] * P2
        for p in range(P2):
            bit = 1 << p
            ms = 0
            for b in range(19):
                if H2f[b] & bit:
                    ms |= (1 << b)
            self.syn_col[p] = ms
            mc = 0
            for b in range(17):
                if H2f[19 + b] & bit:
                    mc |= (1 << b)
            self.chk_col[p] = mc

        self.r0_syn = 0
        self.r0_chk = 0
        for p in range(P2):
            if r02[p]:
                self.r0_syn ^= self.syn_col[p]
                self.r0_chk ^= self.chk_col[p]

        self.bit_syn6 = []
        self.bit_chk6 = []
        self.bit_syn7 = []
        self.bit_chk7 = []
        for _, pk in self.X1_1:
            p6 = self.p2_by_key[pk]
            self.bit_syn6.append(self.syn_col[p6])
            self.bit_chk6.append(self.chk_col[p6])
            e1, e2 = pk
            ne1 = tuple(sorted(7 if v == 6 else v for v in e1))
            ne2 = tuple(sorted(7 if v == 6 else v for v in e2))
            p7 = self.p2_by_key[canon_pair((ne1, ne2))]
            self.bit_syn7.append(self.syn_col[p7])
            self.bit_chk7.append(self.chk_col[p7])

        x2_masks = [self.syn_col[p] for p in self.X2_2]
        dist = bytearray([255]) * (1 << 19)
        dist[0] = 0
        frontier = [0]
        d = 0
        while frontier:
            d += 1
            nxt = []
            for s in frontier:
                for m in x2_masks:
                    ns = s ^ m
                    if dist[ns] == 255:
                        dist[ns] = d
                        nxt.append(ns)
            frontier = nxt

        require(dist[0] == 0, "BFS dist[0] != 0")
        for s in range(1, 1 << 19):
            ds = dist[s]
            require(ds < 255, f"Unreached syndrome {s}")
            mn = 255
            for m in x2_masks:
                v = dist[s ^ m]
                if v < mn:
                    mn = v
            require(ds == mn + 1, f"Shortest-path invariant failed at syndrome {s}: {ds} != {mn + 1}")
        self.dist = dist
        print(f"[1/8 PASS] Built & self-certified pure-Python F_2 engine (K_{{3,3,1}} 45+9=54, K_{{3,3,2}} 84+36=120, all 524,288 syndromes exact, max dist={max(dist)}) in {time.time()-t0:.2f}s.", flush=True)

    def enum_states_sorted(self, x0_set, max_w=5):
        syn = self.r01_syn
        chk = self.r01_chk
        for pk in x0_set:
            p1 = self.p1_by_key[pk]
            syn ^= self.h1_syn_col[p1]
            chk ^= self.h1_chk_col[p1]
        require(chk == 0, f"Non-realizable x0_set of size {len(x0_set)}")

        xm = self.x1_syn
        xk = self.x1_keys
        out = []
        if syn == 0:
            out.append((tuple([0] * 36), 0, 0, frozenset()))
        for w in range(1, max_w + 1):
            for comb in itertools.combinations(range(36), w):
                s = 0
                for c in comb:
                    s ^= xm[c]
                if s == syn:
                    m = 0
                    bt = [0] * 36
                    for c in comb:
                        m |= (1 << c)
                        bt[c] = 1
                    sset = frozenset(xk[c] for c in comb)
                    out.append((tuple(bt), w, m, sset))
        out.sort(key=lambda t: t[0])
        return out

    def pair_matrix(self, x0_set, state_masks):
        xm_syn = self.r0_syn
        xm_chk = self.r0_chk
        for pk in x0_set:
            p2 = self.p2_by_key[pk]
            xm_syn ^= self.syn_col[p2]
            xm_chk ^= self.chk_col[p2]
        n = len(state_masks)
        s6 = [0] * n
        s7 = [0] * n
        c6 = [0] * n
        c7 = [0] * n
        bs6, bc6, bs7, bc7 = self.bit_syn6, self.bit_chk6, self.bit_syn7, self.bit_chk7
        for i, m in enumerate(state_masks):
            ms6 = xm_syn
            mc6 = xm_chk
            ms7 = 0
            mc7 = 0
            mm = m
            while mm:
                lsb = mm & -mm
                b = lsb.bit_length() - 1
                ms6 ^= bs6[b]
                mc6 ^= bc6[b]
                ms7 ^= bs7[b]
                mc7 ^= bc7[b]
                mm ^= lsb
            s6[i] = ms6
            c6[i] = mc6
            s7[i] = ms7
            c7[i] = mc7
        dist = self.dist
        M = [[0] * n for _ in range(n)]
        for i in range(n):
            si6 = s6[i]
            ci6 = c6[i]
            row = M[i]
            for j in range(n):
                require(ci6 == c7[j], f"Incompatible state pair ({i}, {j}) in chk rows!")
                row[j] = dist[si6 ^ s7[j]]
        return M


def parity_tags(sset):
    """Exact double-chi parity tags (tA, tB) in {0,1}^2 for X_0 = ((1,4),(2,5))."""
    p_b3 = 0
    p_a0 = 0
    for (e1, e2) in sset:
        for ea, eb in ((e1, e2), (e2, e1)):
            if ea[1] == 3 and eb[1] == 6 and eb[0] in (0, 1, 2) and eb[0] != ea[0]:
                p_b3 ^= 1
            if ea[0] == 0 and ea[1] in (3, 4, 5) and eb[1] == 6 and eb[0] in (3, 4, 5) and eb[0] != ea[1]:
                p_a0 ^= 1
    return (0 if p_b3 == 1 else 1), (0 if p_a0 == 1 else 1)


def dedup_rows_exact(M_sub):
    n = len(M_sub)
    ui = []
    seen = {}
    mems = []
    cls_of = [0] * n
    for i in range(n):
        r = tuple(M_sub[i])
        if r not in seen:
            seen[r] = len(ui)
            ui.append(i)
            mems.append([i])
        else:
            mems[seen[r]].append(i)
        cls_of[i] = seen[r]
    U = len(ui)
    Mu = [[M_sub[ui[a]][ui[b]] for b in range(U)] for a in range(U)]
    for i in range(n):
        ci = cls_of[i]
        for j in range(n):
            require(M_sub[i][j] == Mu[ci][cls_of[j]], f"Non-lossless dedup at ({i},{j})")
    return Mu, ui, mems, cls_of


def eval_mask(m, arr):
    r = 0
    while m:
        lsb = m & -m
        r ^= arr[lsb.bit_length() - 1]
        m ^= lsb
    return r


# =============================================================================
# 2. Exact-Integer SPD Verifier via Congruence G = W M W^T + Strict Diag Dom
# =============================================================================

def verify_exact_int_spd(M_int, name, scale_W=100000000):
    """Prove symmetric integer matrix M_int > 0 using 100% exact Python integers.
    A pure-Python float Cholesky oracle proposes an exact lower-triangular integer matrix W
    with per-row normalization (exact invertible congruence); acceptance requires exact-integer
    strict diagonal dominance G_{ii} - sum_{j != i} |G_{ij}| = s_i > 0 of G = W M_int W^T.
    Returns (W_rows, slacks, min_ratio)."""
    m = len(M_int)
    for i in range(m):
        Mi = M_int[i]
        for j in range(i + 1, m):
            require(Mi[j] == M_int[j][i], f"[{name}] Asymmetric M_int at ({i},{j})")

    # Untrusted pure-Python float Cholesky oracle: M_int ~ L L^T
    L = []
    for i in range(m):
        Mi = M_int[i]
        Li = [0.0] * (i + 1)
        for j in range(i):
            Lj = L[j]
            s = float(Mi[j]) - sum(map(mul, Li[:j], Lj[:j]))
            Li[j] = s / Lj[j]
        diag = float(Mi[i]) - sum(map(mul, Li[:i], Li[:i]))
        require(diag > 0.0, f"[{name}] Oracle Cholesky failed at i={i}: diag={diag}")
        Li[i] = math.sqrt(diag)
        L.append(Li)

    # Lower-triangular inverse Linv = L^{-1} with per-row integer scaling
    W_rows = []
    Linv_cols = [[] for _ in range(m)]
    for i in range(m):
        Li = L[i]
        inv_d = 1.0 / Li[i]
        Wi = [0.0] * (i + 1)
        mx = inv_d
        for j in range(i):
            v = -sum(map(mul, Li[j:i], Linv_cols[j])) * inv_d
            Wi[j] = v
            Linv_cols[j].append(v)
            av = -v if v < 0.0 else v
            if av > mx:
                mx = av
        Wi[i] = inv_d
        Linv_cols[i].append(inv_d)
        sc = float(scale_W) / mx
        W_rows.append([int(round(sc * x)) for x in Wi])

    # 100% EXACT PYTHON INTEGER PROOF: G = W_int @ M_int @ W_int^T strictly diagonally dominant!
    M_cols = [[M_int[r][c] for r in range(m)] for c in range(m)]
    B = []
    for i in range(m):
        wi = W_rows[i]
        li = i + 1
        B.append([sum(map(mul, wi, M_cols[c][:li])) for c in range(m)])

    diag_G = [0] * m
    off_G = [0] * m
    for i in range(m):
        Bi = B[i]
        for j in range(i + 1):
            v = sum(map(mul, Bi[:j + 1], W_rows[j]))
            if i == j:
                diag_G[i] = v
            else:
                av = -v if v < 0 else v
                off_G[i] += av
                off_G[j] += av

    slacks = []
    min_ratio = 1.0
    for i in range(m):
        s_i = diag_G[i] - off_G[i]
        require(s_i > 0, f"[{name}] Exact integer SDD failed at row {i}: diag={diag_G[i]}, off={off_G[i]}")
        r = s_i / diag_G[i]
        if r < min_ratio:
            min_ratio = r
        slacks.append(s_i)
    return W_rows, slacks, min_ratio


# =============================================================================
# 3. Canonical Z_2 x Z_2 Symmetry Basis & Exact Block Reconstruction
# =============================================================================

def build_z2z2_integer_basis(U, ui, cls_of, ssets, pin_c):
    """Build canonical Z_2 x Z_2 stabilizer action gp_ord (ordered [id, g1, g2, g3]) and
    orbit-character sparse congruence maps row_map[c][u] = (col_id, coeff_tilde) for c=0..3,
    explicitly verifying sum_{c=0}^3 T_tilde_c T_raw_c^T == 4 I_U in exact integers."""
    A_v = [0, 1, 2]
    B_v = [3, 4, 5]
    perms = []
    for pa in itertools.permutations(A_v):
        for pb in itertools.permutations(B_v):
            m = {A_v[i]: pa[i] for i in range(3)}
            m.update({B_v[i]: pb[i] for i in range(3)})
            perms.append(m)
            m2 = {A_v[i]: pb[i] for i in range(3)}
            m2.update({B_v[i]: pa[i] for i in range(3)})
            perms.append(m2)
    require(len(perms) == 72, "Expected 72 automorphisms of K_{3,3}")
    stab = [m for m in perms if canon_pair(((m[1], m[4]), (m[2], m[5]))) == pin_c]
    require(len(stab) == 4, f"Expected |Stab|=4, got {len(stab)}")

    sset_to_idx = {ssets[i]: i for i in range(len(ssets))}
    perm_pairs = []
    for m in stab:
        m6 = dict(m)
        m6[6] = 6
        p_u = [0] * U
        for u in range(U):
            orig = ui[u]
            img_s = frozenset(canon_pair(((m6[e1[0]], m6[e1[1]]), (m6[e2[0]], m6[e2[1]]))) for (e1, e2) in ssets[orig])
            p_u[u] = cls_of[sset_to_idx[img_s]]
        perm_pairs.append((tuple(p_u), m6))

    ident = tuple(range(U))
    id_entries = [pair for pair in perm_pairs if pair[0] == ident]
    non_id_entries = sorted([pair for pair in perm_pairs if pair[0] != ident], key=lambda x: x[0])
    require(len(id_entries) == 1 and len(non_id_entries) == 3, "Bad Z_2 x Z_2 stabilizer structure")
    ord_entries = id_entries + non_id_entries
    gp_ord = [p for p, _ in ord_entries]
    stab_m6_ord = [m6 for _, m6 in ord_entries]

    # Verify group multiplication table is Z_2 x Z_2: gp_ord[a][gp_ord[b][u]] == gp_ord[a ^ b][u]!
    for a in range(4):
        for b in range(4):
            pa, pb, pab = gp_ord[a], gp_ord[b], gp_ord[a ^ b]
            for u in range(U):
                require(pa[pb[u]] == pab[u], f"Stabilizer multiplication table mismatch at ({a},{b},{u})")

    chars = [(1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1)]
    visited = [False] * U
    row_map = [[None] * U for _ in range(4)]
    block_dims = [0, 0, 0, 0]
    orbits_U = []
    for u in range(U):
        if visited[u]:
            continue
        orb = [p[u] for p in gp_ord]
        uniq = sorted(set(orb))
        orbits_U.append(uniq)
        for x in uniq:
            visited[x] = True
        for ci, ch in enumerate(chars):
            vals = {}
            for gi, x in enumerate(orb):
                vals[x] = vals.get(x, 0) + ch[gi]
            nz = {x: v for x, v in vals.items() if v != 0}
            if not nz:
                continue
            g = 0
            for v in nz.values():
                g = math.gcd(g, abs(v))
            nz = {x: v // g for x, v in nz.items()}
            nrm2 = sum(v * v for v in nz.values())
            require(4 % nrm2 == 0, f"Unexpected orbit norm^2={nrm2}")
            scale = 4 // nrm2
            col_id = block_dims[ci]
            block_dims[ci] += 1
            for x, v in nz.items():
                require(row_map[ci][x] is None, f"Duplicate orbit assignment at block {ci}, u={x}")
                row_map[ci][x] = (col_id, v * scale)

    # Explicitly verify exact integer resolution of identity: sum_{c=0}^3 T_tilde_c T_raw_c^T == 4 I_U!
    # Since columns are supported on disjoint orbits, it suffices to check every pair (x, y) within each orbit.
    for uniq in orbits_U:
        for x in uniq:
            for y in uniq:
                s = 0
                for ci in range(4):
                    mx = row_map[ci][x]
                    my = row_map[ci][y]
                    if mx is not None and my is not None and mx[0] == my[0]:
                        t_raw_y = 1 if my[1] > 0 else -1
                        s += mx[1] * t_raw_y
                exp = 4 if x == y else 0
                require(s == exp, f"Identity sum T_tilde T_raw^T == 4 I failed at ({x},{y}): got {s} != {exp}")

    return block_dims, row_map, gp_ord, stab_m6_ord


def reconstruct_block_from_free(d_c, pivs, free_c, k_sparse, B_ff_triu, label):
    """Reconstruct exact symmetric integer block B_c (d_c x d_c) from free upper triangle via B_c @ K_c^T == 0,
    explicitly verifying K_c[:, pivs] == I_r, symmetry, and B_c @ K_c^T == 0 in exact Python ints."""
    r_c = len(pivs)
    nf = len(free_c)
    require(r_c == len(k_sparse) and r_c + nf == d_c, f"[{label}] Kernel/free dim mismatch")
    piv_set = set(pivs)
    require(len(piv_set) == r_c and all(isinstance(p, int) and 0 <= p < d_c for p in pivs), f"[{label}] Bad pivs")
    require(free_c == [j for j in range(d_c) if j not in piv_set], f"[{label}] Bad free_cols")
    require(len(B_ff_triu) == nf * (nf + 1) // 2, f"[{label}] Bad B_ff_triu len")

    k_other = []
    for m_i, row_sp in enumerate(k_sparse):
        row_dict = {}
        for col_j, coeff in row_sp:
            require(isinstance(col_j, int) and isinstance(coeff, int) and 0 <= col_j < d_c and col_j not in row_dict,
                    f"[{label}] Bad sparse kernel entry")
            row_dict[col_j] = coeff
        require(row_dict.get(pivs[m_i], 0) == 1, f"[{label}] Kernel row {m_i} pivot != 1")
        for m_j, pj in enumerate(pivs):
            if m_j != m_i:
                require(row_dict.get(pj, 0) == 0, f"[{label}] Kernel row {m_i} nonzero on other pivot {pj}")
        k_other.append([(col_j, coeff) for col_j, coeff in row_dict.items() if col_j != pivs[m_i]])

    B_c = [[0] * d_c for _ in range(d_c)]
    pos = 0
    for ii in range(nf):
        u_i = free_c[ii]
        for jj in range(ii, nf):
            u_j = free_c[jj]
            val = B_ff_triu[pos]
            pos += 1
            require(isinstance(val, int), f"[{label}] Non-int B_ff entry")
            B_c[u_i][u_j] = B_c[u_j][u_i] = val

    for m_i, p_i in enumerate(pivs):
        terms = k_other[m_i]
        for u_j in free_c:
            val = -sum(coeff * B_c[col_j][u_j] for col_j, coeff in terms)
            B_c[p_i][u_j] = B_c[u_j][p_i] = val
    for m_i, p_i in enumerate(pivs):
        t1_terms = k_other[m_i]
        for m_j in range(m_i, r_c):
            p_j = pivs[m_j]
            t2_terms = k_other[m_j]
            val = sum(c1 * c2 * B_c[j1][j2] for j1, c1 in t1_terms for j2, c2 in t2_terms)
            B_c[p_i][p_j] = B_c[p_j][p_i] = val

    for i in range(d_c):
        row_i = B_c[i]
        for j in range(i + 1, d_c):
            require(row_i[j] == B_c[j][i], f"[{label}] Asymmetric B_c at ({i},{j})")
        for m_i, row_sp in enumerate(k_sparse):
            s_val = sum(row_i[col_j] * coeff for col_j, coeff in row_sp)
            require(s_val == 0, f"[{label}] B_c @ K_c^T != 0 at row {i}, ker {m_i}: {s_val}")

    B_ff = [[B_c[u_i][u_j] for u_j in free_c] for u_i in free_c]
    return B_c, B_ff


# =============================================================================
# 4. Main End-to-End Verification
# =============================================================================

def main():
    t_all = time.time()
    pin_c = canon_pair(((1, 4), (2, 5)))
    x0_set = {pin_c}

    # Step 1: Build & self-certify exact pure-Python F_2 engine
    eng = ExactF2Engine()
    dist = eng.dist
    x1_pk_list = eng.x1_keys
    x1_pk_to_bit = {pk: i for i, pk in enumerate(x1_pk_list)}

    base_syn = eng.syn_col[eng.p2_by_key[pin_c]] ^ eng.r0_syn
    base_chk = eng.chk_col[eng.p2_by_key[pin_c]] ^ eng.r0_chk

    # Step 2: Enumerate ALL 1,960 x_1 <= 5 states, deduplicate to M1460, certify v_num & Z_2 x Z_2 + all 2^28 F_2 states!
    t2 = time.time()
    states = eng.enum_states_sorted(x0_set, max_w=5)
    ns = len(states)
    require(ns == 1960, f"Expected 1,960 states with x_1 <= 5, got {ns}")
    wts = [s[1] for s in states]
    masks = [s[2] for s in states]
    ssets = [s[3] for s in states]
    tags = [parity_tags(ss) for ss in ssets]

    grp_counts = {}
    for w, tg in zip(wts, tags):
        grp_counts[(w, tg)] = grp_counts.get((w, tg), 0) + 1
    expected_grps = {
        (2, (0, 0)): 8, (3, (0, 1)): 24, (3, (1, 0)): 24,
        (4, (1, 1)): 96, (4, (0, 0)): 192, (5, (0, 1)): 808, (5, (1, 0)): 808,
    }
    require(grp_counts == expected_grps, f"Unexpected x_1<=5 state counts: {grp_counts}")

    M_raw = eng.pair_matrix(x0_set, masks)
    M1_clip = [[0] * ns for _ in range(ns)]
    min_diag = 999
    for i in range(ns):
        require(M_raw[i][i] >= 6, f"Raw diagonal < 6 at state {i}: {M_raw[i][i]}")
        if M_raw[i][i] < min_diag:
            min_diag = M_raw[i][i]
        M1_clip[i][i] = 6
        for j in range(i + 1, ns):
            require(M_raw[i][j] == M_raw[j][i], f"Asymmetric M_raw at ({i},{j})")
            v = 1 if M_raw[i][j] < 1 else M_raw[i][j]
            M1_clip[i][j] = M1_clip[j][i] = v

    Mu, ui, mems, cls_of = dedup_rows_exact(M1_clip)
    U = len(Mu)
    require(U == 1460, f"Expected U=1460, got {U}")

    cert_path = os.path.join(os.path.dirname(SCRIPT_DIR), "certificates", "k33n_x01_alln_allx1_certs.json.gz")
    if not os.path.exists(cert_path):
        cert_path = os.path.join(SCRIPT_DIR, "k33n_x01_alln_allx1_certs.json.gz")
    with gzip.open(cert_path, "rt", encoding="utf-8") as f:
        certs = json.load(f)

    DEN1 = certs["DEN1"]
    alpha_num = certs["alpha_num"]
    alpha_den = certs["alpha_den"]
    v_den = certs["v_den"]
    v_num = certs["v_num"]
    require(certs["U"] == U == 1460 and len(v_num) == U, "U / v_num mismatch")
    require(alpha_num == 9 and alpha_den == 20 and v_den == 20, "Unexpected alpha / v_den")
    base_den = alpha_den * v_den * v_den
    require(isinstance(DEN1, int) and DEN1 > 0 and DEN1 % base_den == 0, f"Invalid DEN1={DEN1}")

    # Verify v_num bounds on ALL 1,960 states AND v_num[u] >= -20 (-1) EVERYWHERE (critical for x_1 >= 6 in C_K!)
    for u, ms in enumerate(mems):
        vu = v_num[u]
        require(isinstance(vu, int) and vu >= -20, f"v_num[{u}]={vu} < -20")
        for orig in ms:
            w = wts[orig]
            tg = tags[orig]
            if w == 2:
                require(vu == 20, f"S2 state {orig} has v_num={vu} != 20")
            elif w == 3:
                require(vu == 0, f"S3 state {orig} has v_num={vu} != 0")
            elif w == 4 and tg == (1, 1):
                require(vu == -20, f"S4_11 state {orig} has v_num={vu} != -20")
            elif w == 4 and tg == (0, 0):
                require(vu >= 7, f"S4_00 state {orig} has v_num={vu} < 7")
            elif w == 5:
                require(vu >= -5, f"S5 state {orig} has v_num={vu} < -5")
            else:
                raise RuntimeError(f"Unexpected state ({w}, {tg})")

    # Build canonical Z_2 x Z_2 basis and certify exact equivariance across ALL 2^28 states & F_2^{19}!
    block_dims, row_map, gp_ord, stab_m6_ord = build_z2z2_integer_basis(U, ui, cls_of, ssets, pin_c)

    # Exact F_2 linear algebra on ALL 2^28 valid K_{3,3,1} states (ker(H_1), dim 28)
    xm = eng.x1_syn
    x0_mask = masks[0]
    pivs_h1 = {}
    ker_basis = []
    for b in range(36):
        v = xm[b]
        vec = 1 << b
        for p in sorted(pivs_h1.keys(), reverse=True):
            if (v >> p) & 1:
                pv, pvec = pivs_h1[p]
                v ^= pv
                vec ^= pvec
        if v == 0:
            ker_basis.append(vec)
        else:
            pivs_h1[v.bit_length() - 1] = (v, vec)
    require(len(pivs_h1) == 8 and len(ker_basis) == 28, f"Bad ker(H_1) dim: {len(ker_basis)}")

    # Verify all 17 K_{3,3,2} compatibility checks vanish identically across ALL 2^28 x 2^28 pairs!
    require((eval_mask(x0_mask, eng.bit_chk6) ^ eval_mask(x0_mask, eng.bit_chk7) ^ base_chk) == 0, "Base pair chk != 0")
    for v in ker_basis:
        require(eval_mask(v, eng.bit_chk6) == 0, "Nonzero chk6 on ker(H_1)")
        require(eval_mask(v, eng.bit_chk7) == 0, "Nonzero chk7 on ker(H_1)")

    # Verify s6 has full rank 19 on ker(H_1) and ker(s6) subset ker(s7) => s6 uniquely determines s7!
    s6_pivs = {}
    s6_ker_vecs = []
    for v in ker_basis:
        cur_v = v
        cur_s6 = eval_mask(v, eng.bit_syn6)
        cur_s7 = eval_mask(v, eng.bit_syn7)
        for p in sorted(s6_pivs.keys(), reverse=True):
            if (cur_s6 >> p) & 1:
                ps6, ps7, pv = s6_pivs[p]
                cur_s6 ^= ps6
                cur_s7 ^= ps7
                cur_v ^= pv
        if cur_s6 == 0:
            require(cur_s7 == 0, "ker(s6) not contained in ker(s7)")
            s6_ker_vecs.append(cur_v)
        else:
            s6_pivs[cur_s6.bit_length() - 1] = (cur_s6, cur_s7, cur_v)
    require(len(s6_pivs) == 19 and len(s6_ker_vecs) == 9, "s6 does not have full rank 19 on ker(H_1)")

    rref = {}
    for p in sorted(s6_pivs.keys()):
        ps6, ps7, pv = s6_pivs[p]
        for q in list(rref.keys()):
            if (ps6 >> q) & 1:
                qs6, qs7, qv = rref[q]
                ps6 ^= qs6
                ps7 ^= qs7
                pv ^= qv
        rref[p] = (ps6, ps7, pv)
    for p in range(19):
        require(rref[p][0] == (1 << p), "RREF failed for s6")
    rk_s7, _, _ = f2_rref_cols([rref[p][1] for p in range(19)], list(range(19)))
    require(rk_s7 == 19, f"Induced s6->s7 map not bijective: rank={rk_s7}")
    s6_unit_vecs = [rref[p][2] for p in range(19)]
    s6_x0 = eval_mask(x0_mask, eng.bit_syn6)

    # Verify canonical s6 -> M1460 mapping: dist[s6 ^ s7(s6) ^ base] >= 6 for all 1,238 s6 in S_{<=5}!
    s6_1960 = [eval_mask(m, eng.bit_syn6) for m in masks]
    s7_1960 = [eval_mask(m, eng.bit_syn7) for m in masks]
    s6_le5_to_s7 = {}
    for s6, s7 in zip(s6_1960, s7_1960):
        if s6 in s6_le5_to_s7:
            require(s6_le5_to_s7[s6] == s7, "Inconsistent s7 on S_{<=5}")
        else:
            s6_le5_to_s7[s6] = s7
            require(dist[(s6 ^ s7) ^ base_syn] >= 6, f"Self-distance < 6 on S_{{<=5}} s6={s6}")
    s6_le5_set = set(s6_le5_to_s7.keys())
    require(len(s6_le5_set) == 1238, f"Expected 1,238 distinct s6 in S_{{<=5}}, got {len(s6_le5_set)}")
    for u, ms in enumerate(mems):
        require(len({s6_1960[orig] for orig in ms}) == 1, f"Mixed s6 in M1460 dedup class {u}")

    # Verify 4-element Stab(pin) equivariance on M1460, v_num, and F_2^{19}!
    s7b_U = [s7_1960[ui[u]] ^ base_syn for u in range(U)]
    w1_syns = [s for s in range(1 << 19) if dist[s] == 1]
    stab_maps = []
    for k in range(4):
        m6 = stab_m6_ord[k]
        permU = gp_ord[k]
        for i in range(U):
            require(v_num[permU[i]] == v_num[i], f"Stab element {k} broke v_num at {i}")
            Mui = Mu[i]
            Mupi = Mu[permU[i]]
            for j in range(U):
                require(Mupi[permU[j]] == Mui[j], f"Stab element {k} broke M1460 at ({i},{j})")

        def me6(e, mm=m6):
            u, v = mm[e[0]], mm[e[1]]
            return (u, v) if u < v else (v, u)

        bit_perm = [x1_pk_to_bit[canon_pair((me6(e1), me6(e2)))] for e1, e2 in x1_pk_list]

        def apply_g(m, bp=bit_perm):
            m2 = 0
            while m:
                lsb = m & -m
                m2 |= (1 << bp[lsb.bit_length() - 1])
                m ^= lsb
            return m2

        for kv in s6_ker_vecs:
            require(eval_mask(apply_g(kv), eng.bit_syn6) == 0, f"Stab {k} broke ker(s6)")
        L_cols = [eval_mask(apply_g(s6_unit_vecs[b]), eng.bit_syn6) for b in range(19)]
        rk_L, _, _ = f2_rref_cols(L_cols, list(range(19)))
        require(rk_L == 19, f"L_{k} not invertible on F_2^19")

        def apply_L(s, lc=L_cols):
            r = 0
            while s:
                lsb = s & -s
                r ^= lc[lsb.bit_length() - 1]
                s ^= lsb
            return r

        for ws in w1_syns:
            require(dist[apply_L(ws)] == 1, f"L_{k} failed to preserve weight-1 generators")
        c_g = eval_mask(apply_g(x0_mask), eng.bit_syn6) ^ apply_L(s6_x0)
        for u in range(U):
            require(s7b_U[permU[u]] == (c_g ^ apply_L(s7b_U[u])), f"Stab {k} failed s7b equivariance at {u}")
        stab_maps.append((c_g, L_cols))

    print(f"[2/8 PASS] Enumerated 1,960 states -> M1460 (diag>={min_diag}, v_u>=-1), certified 512-to-1 s6->s7 on all 2^28 states (1,238 in S_{{<=5}}) & Stab(pin) equivariance in {time.time()-t2:.2f}s.", flush=True)

    # Step 3: Exact inverted-loop Rule 0 + Stab(pin) orbit decomposition of all 523,050 outside syndromes!
    t3 = time.time()
    B2 = [s for s in range(1 << 19) if dist[s] <= 2]
    s7b_unique = sorted(set(s7b_U))
    require(len(s7b_unique) == 1238, f"Expected 1,238 distinct s7b, got {len(s7b_unique)}")
    non_r0 = set()
    for s7b in s7b_unique:
        for b in B2:
            non_r0.add(s7b ^ b)
    non_r0 -= s6_le5_set
    n_outside = (1 << 19) - len(s6_le5_set)
    n_rule0 = n_outside - len(non_r0)
    require(n_outside == 523050 and n_rule0 == 400693 and len(non_r0) == 122357,
            f"Unexpected Rule 0 counts: outside={n_outside}, r0={n_rule0}, surv={len(non_r0)}")

    def canon_s6(s6):
        best = s6
        for c_g, L_cols in stab_maps:
            r = c_g
            s = s6
            while s:
                lsb = s & -s
                r ^= L_cols[lsb.bit_length() - 1]
                s ^= lsb
            if r < best:
                best = r
        return best

    orbits = {}
    for s6 in non_r0:
        rep = canon_s6(s6)
        orbits.setdefault(rep, []).append(s6)
    orbit_reps = sorted(orbits.keys())
    require(len(orbit_reps) == 30729, f"Expected 30,729 orbits, got {len(orbit_reps)}")

    easy_orbs = certs["easy_orbs_sorted"]
    easy_assign = certs["easy_assign_sorted"]
    tight_w_certs = certs["tight_w_certs"]
    schur4_certs = certs["schur4_certs"]
    easy_set = set(easy_orbs)
    tight_set = set(tc["rep_s6"] for tc in tight_w_certs)
    schur_set = set(sc["rep_s6"] for sc in schur4_certs)
    require(len(easy_orbs) == len(easy_set) == len(easy_assign) == 30693, "Bad easy_orbs count")
    require(len(tight_w_certs) == len(tight_set) == 32, "Bad tight_w_certs count")
    require(len(schur4_certs) == len(schur_set) == 4, "Bad schur4_certs count")
    require(easy_set.isdisjoint(tight_set) and easy_set.isdisjoint(schur_set) and tight_set.isdisjoint(schur_set),
            "Orbit partitions overlap!")
    require((easy_set | tight_set | schur_set) == set(orbit_reps), "Orbit union != all 30,729 surviving orbits!")
    print(f"[3/8 PASS] Exact inverted-loop Rule 0 eliminates {n_rule0:,}/523,050 outside syndromes; remaining {len(non_r0):,} form {len(orbit_reps):,} Stab(pin)-orbits = 30,693 easy + 32 tight/shifted + 4 Schur in {time.time()-t3:.2f}s.", flush=True)

    # Step 4: Verify cert_P1 (4 symmetry blocks, B1_c @ K_c^T == 0, exact-int W B1_ff W^T SDD, P1_int congruence, N1_int >= 0)!
    t4 = time.time()
    p1_blocks_data = certs["p1_blocks"]
    require(len(p1_blocks_data) == 4, "Expected 4 P_1 blocks")
    B1_blocks = []
    W1_list = []
    s1_list = []
    p1_free_cols = []
    p1_k_sparse = []
    p1_piv_cols = []
    min_sdd_p1 = 1.0
    for ci in range(4):
        blk = p1_blocks_data[ci]
        d_c = block_dims[ci]
        require(blk["block_id"] == ci and blk["dim"] == d_c, f"P_1 block {ci} dim mismatch")
        B_c, B_ff = reconstruct_block_from_free(
            d_c, blk["piv_cols"], blk["free_cols"], blk["kernel_rows_sparse"], blk["B_ff_triu"], f"P1_blk{ci}"
        )
        W_rows, slacks, mr = verify_exact_int_spd(B_ff, f"P1_blk{ci}")
        if mr < min_sdd_p1:
            min_sdd_p1 = mr
        B1_blocks.append(B_c)
        W1_list.append(W_rows)
        s1_list.append(slacks)
        p1_free_cols.append(blk["free_cols"])
        p1_k_sparse.append(blk["kernel_rows_sparse"])
        p1_piv_cols.append(blk["piv_cols"])

    # Reconstruct P1_int = sum_{c=0}^3 T_tilde_c B1_c T_tilde_c^T and verify N1_int >= 0 everywhere!
    rm0, rm1, rm2, rm3 = row_map
    B0, B1, B2_b, B3 = B1_blocks
    scale_v1 = (DEN1 // base_den) * alpha_num
    P1_int = [[0] * U for _ in range(U)]
    min_N1 = None
    for i in range(U):
        m0i, m1i, m2i, m3i = rm0[i], rm1[i], rm2[i], rm3[i]
        b0i = B0[m0i[0]] if m0i is not None else None
        c0i = m0i[1] if m0i is not None else 0
        b1i = B1[m1i[0]] if m1i is not None else None
        c1i = m1i[1] if m1i is not None else 0
        b2i = B2_b[m2i[0]] if m2i is not None else None
        c2i = m2i[1] if m2i is not None else 0
        b3i = B3[m3i[0]] if m3i is not None else None
        c3i = m3i[1] if m3i is not None else 0
        Mui = Mu[i]
        vi_sc = scale_v1 * v_num[i]
        Pi = P1_int[i]
        for j in range(i, U):
            s = 0
            if b0i is not None:
                m0j = rm0[j]
                if m0j is not None:
                    s += c0i * m0j[1] * b0i[m0j[0]]
            if b1i is not None:
                m1j = rm1[j]
                if m1j is not None:
                    s += c1i * m1j[1] * b1i[m1j[0]]
            if b2i is not None:
                m2j = rm2[j]
                if m2j is not None:
                    s += c2i * m2j[1] * b2i[m2j[0]]
            if b3i is not None:
                m3j = rm3[j]
                if m3j is not None:
                    s += c3i * m3j[1] * b3i[m3j[0]]
            Pi[j] = s
            P1_int[j][i] = s
            n_ij = DEN1 * (Mui[j] - 3) - vi_sc * v_num[j] - s
            require(n_ij >= 0, f"[P_1] Negative N1_int at ({i},{j}): {n_ij}")
            if min_N1 is None or n_ij < min_N1:
                min_N1 = n_ij

    print(f"[4/8 PASS] Verified cert_P1 (4 blocks, DEN1={DEN1}, min(N1_int)={min_N1}, exact-int SDD min_ratio={min_sdd_p1:.6f}) in {time.time()-t4:.2f}s.", flush=True)

    # Step 5: Verify all 5,220 sparse integer CS certs on P1_int and all 30,693 easy orbits!
    t5 = time.time()
    cs_certs = certs["cs_certs"]
    cs_thresholds = []
    max_lam_cs = Fraction(0)
    for ci, entry in enumerate(cs_certs):
        D_z, nz = entry
        require(isinstance(D_z, int) and D_z > 0 and len(nz) > 0, f"Bad CS cert {ci}")
        w_int = [0] * U
        for idx, val in nz:
            require(isinstance(idx, int) and 0 <= idx < U and isinstance(val, int), f"Bad nz in CS cert {ci}")
            Prow = P1_int[idx]
            if val == 1:
                for u in range(U):
                    w_int[u] += Prow[u]
            elif val == -1:
                for u in range(U):
                    w_int[u] -= Prow[u]
            else:
                for u in range(U):
                    w_int[u] += val * Prow[u]
        lam_num = sum(val * w_int[idx] for idx, val in nz)
        lam_den = DEN1 * D_z * D_z
        # Exact integer check: z^T P_1 z <= 81/20 = 4.05
        require(lam_num >= 0 and 20 * lam_num <= 81 * lam_den, f"CS cert {ci} Lam > 81/20: {lam_num}/{lam_den}")
        lam_fr = Fraction(lam_num, lam_den)
        if lam_fr > max_lam_cs:
            max_lam_cs = lam_fr
        scale = DEN1 * D_z
        th = []
        for u in range(U):
            need_m = 3 - (w_int[u] // scale)
            if need_m >= 2:
                th.append((u, need_m))
        cs_thresholds.append(th)

    n_easy_syns = 0
    for oi, s6 in enumerate(easy_orbs):
        ci = easy_assign[oi]
        require(isinstance(ci, int) and 0 <= ci < len(cs_thresholds), f"Bad CS assign at orbit {oi}")
        for u, need_m in cs_thresholds[ci]:
            d_u = dist[s6 ^ s7b_U[u]]
            m_u = 1 if d_u < 1 else d_u
            require(m_u >= need_m, f"CS cert {ci} failed on s6={s6}, u={u}: m={m_u} < {need_m}")
        n_easy_syns += len(orbits[s6])
    print(f"[5/8 PASS] Verified all {len(cs_certs):,} sparse-int CS certs covering {len(easy_orbs):,} easy orbits ({n_easy_syns:,} syns, max Lam={float(max_lam_cs):.5f} <= 4.05000) in {time.time()-t5:.2f}s.", flush=True)

    # Step 6: Verify all 32 tight-quad / gamma-shifted P_1 orbits in exact Python Fractions via Gershgorin diagonal-slack!
    t6 = time.time()
    quads = certs["quads"]
    piv_28 = certs["piv_28"]
    require(len(quads) == 28 and len(piv_28) == 28, "Expected 28 quads and 28 pivots")
    piv_set = set(piv_28)
    require(len(piv_set) == 28 and all(type(p) is int and 0 <= p < U for p in piv_28), "Bad piv_28")
    free_1432 = [i for i in range(U) if i not in piv_set]
    for qi, q in enumerate(quads):
        require(len(q) == 4 and len(set(q)) == 4 and piv_28[qi] in q, f"Bad quad {qi}")
        require(all(type(u) is int and 0 <= u < U and (u == piv_28[qi] or u not in piv_set) for u in q),
                f"Quad {qi} violates pivot disjointness K[:, piv_28] == I_28")

    # Pre-index T_raw_c sparse lists: for each c, list of (u, col_id, sgn)
    T_raw_entries = []
    for ci in range(4):
        rmc = row_map[ci]
        T_raw_entries.append([(u, m[0], 1 if m[1] > 0 else -1) for u, m in enumerate(rmc) if m is not None])

    n_tight_syns = 0
    max_gamma_used = Fraction(0)
    max_ratio_tight = Fraction(0)
    for tc in tight_w_certs:
        s6 = tc["rep_s6"]
        g_num = tc["gamma_num"]
        g_den = tc["gamma_den"]
        D_w = tc["D_w"]
        w_free = tc["w_free_int"]
        require(isinstance(g_num, int) and isinstance(g_den, int) and g_den > 0 and g_num >= 0, f"Bad gamma on {s6}")
        gamma_fr = Fraction(g_num, g_den)
        require(gamma_fr <= Fraction(1, 10), f"Gamma > 1/10 on {s6}: {gamma_fr}")
        if gamma_fr > max_gamma_used:
            max_gamma_used = gamma_fr
        lam_cap_fr = Fraction(81, 20) - 9 * gamma_fr
        # Verify f(s) = (9/20) s^2 - 3*gamma*s is strictly increasing for s >= 3: f'(3) = 27/10 - 3*gamma > 0!
        require(Fraction(27, 10) - 3 * gamma_fr > 0, f"Monotonicity check failed for gamma={gamma_fr}")

        require(isinstance(D_w, int) and D_w > 0 and len(w_free) == len(free_1432), f"Bad tight cert {s6}")
        w_int = [0] * U
        for ii, u in enumerate(free_1432):
            v = w_free[ii]
            require(isinstance(v, int), f"Non-int w_free on {s6}")
            w_int[u] = v
        for qi, q in enumerate(quads):
            r = piv_28[qi]
            w_int[r] = -sum(w_int[x] for x in q if x != r)
        # Verify w_int[u] / D_w >= a(s6)[u] - (3 * gamma / 2) * (v_num[u] / v_den) in exact integers!
        # Multiply by 2 * g_den * v_den:
        #   2 * g_den * v_den * w_int[u] >= D_w * (2 * g_den * v_den * a_u - 3 * g_num * v_num[u])
        lhs_sc = 2 * g_den * v_den
        for u in range(U):
            d_u = dist[s6 ^ s7b_U[u]]
            a_u = 3 - (1 if d_u < 1 else d_u)
            require(lhs_sc * w_int[u] >= D_w * (lhs_sc * a_u - 3 * g_num * v_num[u]),
                    f"Tight w < D_w * a_eff on s6={s6}, u={u}")

        # Exact Python Fraction Gershgorin completing-the-square:
        #   (DEN1 / (16 * D_w^2)) * sum_{c, i} q_c[i]^2 / s_c[i] <= 81/20 - 9 * gamma
        sum_frac = Fraction(0)
        for ci in range(4):
            w_hat = [0] * block_dims[ci]
            for u, cj, sgn in T_raw_entries[ci]:
                w_hat[cj] += sgn * w_int[u]
            for row_sp in p1_k_sparse[ci]:
                require(sum(cf * w_hat[cj] for cj, cf in row_sp) == 0, f"K_{ci} @ w_hat != 0 on s6={s6}")
            free_c = p1_free_cols[ci]
            w_f = [w_hat[j] for j in free_c]
            W_rows = W1_list[ci]
            slacks = s1_list[ci]
            for i in range(len(free_c)):
                q_i = sum(map(mul, W_rows[i], w_f[:i + 1]))
                sum_frac += Fraction(q_i * q_i, slacks[i])
        lam_bound = sum_frac * Fraction(DEN1, 16 * D_w * D_w)
        require(lam_bound <= lam_cap_fr, f"Tight cert s6={s6} exceeded {lam_cap_fr}: {float(lam_bound):.6f}")
        ratio = lam_bound / lam_cap_fr
        if ratio > max_ratio_tight:
            max_ratio_tight = ratio
        n_tight_syns += len(orbits[s6])
    print(f"[6/8 PASS] Verified all {len(tight_w_certs)} tight/shifted P_1 orbits ({n_tight_syns} syns, max gamma={max_gamma_used}, max Lam/budget={float(max_ratio_tight):.5f} <= 1.00000) in {time.time()-t6:.2f}s.", flush=True)

    # Step 7: Verify all 4 exact-integer 4-block bordered Schur certs (212763, 65672, 66320, 262648; all gamma = 0)!
    t7 = time.time()
    chars_int = ((1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1))
    aug_pivs = [[1 + p for p in p1_piv_cols[ci]] for ci in range(4)]
    aug_free = [[0] + [1 + j for j in p1_free_cols[ci]] for ci in range(4)]
    aug_k_sparse = [[[(1 + cj, cf) for cj, cf in row_sp] for row_sp in p1_k_sparse[ci]] for ci in range(4)]

    n_schur_syns = 0
    max_lam_schur = Fraction(0)
    min_sdd_schur = 1.0
    for sc in schur4_certs:
        s6 = sc["rep_s6"]
        DEN_s = sc["DEN"]
        l20 = sc["lam_num_20"]
        trius = sc["B_ff_trius"]
        require(isinstance(DEN_s, int) and DEN_s > 0 and DEN_s % base_den == 0, f"Bad DEN_s on {s6}")
        require(isinstance(l20, int) and 0 < l20 < 81 and len(trius) == 4, f"Bad lam20={l20} on {s6}")
        lam_fr = Fraction(l20, 20)
        if lam_fr > max_lam_schur:
            max_lam_schur = lam_fr

        Bs = []
        for ci in range(4):
            B_c, B_ff = reconstruct_block_from_free(
                1 + block_dims[ci], aug_pivs[ci], aug_free[ci], aug_k_sparse[ci], trius[ci], f"Schur_{s6}_blk{ci}"
            )
            _, _, mr = verify_exact_int_spd(B_ff, f"Schur_{s6}_blk{ci}")
            if mr < min_sdd_schur:
                min_sdd_schur = mr
            Bs.append(B_c)

        Bs0, Bs1, Bs2, Bs3 = Bs
        lam_int = (DEN_s // 20) * l20
        for k in range(4):
            p_kk = Bs0[0][0] + Bs1[0][0] + Bs2[0][0] + Bs3[0][0]
            require(lam_int - p_kk >= 0, f"[Schur_{s6}] Negative N_orb[{k},{k}]: {lam_int - p_kk}")

        a0_int = [3 - (1 if dist[s6 ^ s7b_U[u]] < 1 else dist[s6 ^ s7b_U[u]]) for u in range(U)]
        for k in range(4):
            ch0, ch1, ch2, ch3 = chars_int[0][k], chars_int[1][k], chars_int[2][k], chars_int[3][k]
            pk_perm = gp_ord[k]
            b00, b10, b20, b30 = Bs0[0], Bs1[0], Bs2[0], Bs3[0]
            for u in range(U):
                s = 0
                m0u = rm0[u]
                if m0u is not None:
                    s += ch0 * m0u[1] * b00[1 + m0u[0]]
                m1u = rm1[u]
                if m1u is not None:
                    s += ch1 * m1u[1] * b10[1 + m1u[0]]
                m2u = rm2[u]
                if m2u is not None:
                    s += ch2 * m2u[1] * b20[1 + m2u[0]]
                m3u = rm3[u]
                if m3u is not None:
                    s += ch3 * m3u[1] * b30[1 + m3u[0]]
                a_ku = a0_int[pk_perm[u]]
                require(DEN_s * (-a_ku) - s >= 0, f"[Schur_{s6}] Negative N_orb[{k}, 4+{u}]")

        scale_vs = (DEN_s // base_den) * alpha_num
        for i in range(U):
            m0i, m1i, m2i, m3i = rm0[i], rm1[i], rm2[i], rm3[i]
            b0i = Bs0[1 + m0i[0]] if m0i is not None else None
            c0i = m0i[1] if m0i is not None else 0
            b1i = Bs1[1 + m1i[0]] if m1i is not None else None
            c1i = m1i[1] if m1i is not None else 0
            b2i = Bs2[1 + m2i[0]] if m2i is not None else None
            c2i = m2i[1] if m2i is not None else 0
            b3i = Bs3[1 + m3i[0]] if m3i is not None else None
            c3i = m3i[1] if m3i is not None else 0
            Mui = Mu[i]
            vi_sc = scale_vs * v_num[i]
            for j in range(i, U):
                s = 0
                if b0i is not None:
                    m0j = rm0[j]
                    if m0j is not None:
                        s += c0i * m0j[1] * b0i[1 + m0j[0]]
                if b1i is not None:
                    m1j = rm1[j]
                    if m1j is not None:
                        s += c1i * m1j[1] * b1i[1 + m1j[0]]
                if b2i is not None:
                    m2j = rm2[j]
                    if m2j is not None:
                        s += c2i * m2j[1] * b2i[1 + m2j[0]]
                if b3i is not None:
                    m3j = rm3[j]
                    if m3j is not None:
                        s += c3i * m3j[1] * b3i[1 + m3j[0]]
                n_ij = DEN_s * (Mui[j] - 3) - vi_sc * v_num[j] - s
                require(n_ij >= 0, f"[Schur_{s6}] Negative N_orb[4+{i}, 4+{j}]: {n_ij}")
        n_schur_syns += len(orbits[s6])
        print(f"    [Schur s6={s6:6d} PASS] orb_size={len(orbits[s6])}, DEN={DEN_s}, Lam={l20}/20 < 81/20, N_orb>=0 & 4-block exact-int SDD verified.", flush=True)

    print(f"[7/8 PASS] Verified all 4 bordered 4-block Schur certs ({n_schur_syns} syns, max Lam={float(max_lam_schur):.2f} < 4.05, min SDD ratio={min_sdd_schur:.6f}) in {time.time()-t7:.2f}s.", flush=True)

    # Step 8: Exact syndrome accounting & exact rational arithmetic closure for BOTH t=0 and t>=1, EVEN and ODD n >= 1!
    require(n_easy_syns + n_tight_syns + n_schur_syns == 122357, "Surviving syndrome count mismatch")
    require(len(s6_le5_set) + n_rule0 + 122357 == (1 << 19), "Total 2^19 syndrome partition mismatch")

    alpha = Fraction(9, 20)
    lam_cap = Fraction(81, 20)
    require(alpha * 9 == lam_cap, "Consistency check alpha * 3^2 == 81/20 failed")

    # Verify t = 0 exact rational margins (> -2):
    require(2 * alpha * 3 - 2 > 0, "t=0 (x_1>=6) monotonicity failed")
    require(alpha * 9 - 2 > -2, "t=0 even (x_1>=6) failed")
    require(alpha * 16 - 4 - 1 > -2, "t=0 odd (x_1>=6) failed")
    require(2 * alpha * 4 - 2 > 0 and alpha * 16 - 8 - 1 > -2, "t=0 Delta>=4 failed")
    boost = Fraction(27, 20)
    for D_even in (1, 2, 3):
        require(alpha * (D_even + boost) ** 2 - 2 * D_even > -2, f"t=0 even boost failed at D={D_even}")
    for D_odd in (2, 3):
        require(alpha * (D_odd + boost) ** 2 - 2 * D_odd - 1 > -2, f"t=0 odd boost failed at D={D_odd}")

    # Verify t >= 1 (S >= 3, max_gamma <= 1/10) exact rational margins (> 0 > -2):
    #   2(iocr - H) >= (9/20) Delta^2 + (9/10 - max_gamma) Delta * S - 2 Delta - odd_pen
    c_cross = 2 * alpha - max_gamma_used
    require(c_cross == Fraction(4, 5) and c_cross * 3 - 2 > 0, f"t>=1 cross slope check failed: {c_cross}")
    even_t1 = alpha * 1 + c_cross * 1 * 3 - 2
    odd_t1 = alpha * 4 + c_cross * 2 * 3 - 4 - 1
    require(even_t1 == Fraction(17, 20) and even_t1 > 0, f"t>=1 even bound mismatch: {even_t1}")
    require(odd_t1 == Fraction(8, 5) and odd_t1 > 0, f"t>=1 odd bound mismatch: {odd_t1}")

    print(f"[8/8 PASS] Exact accounting (1,238 S_{{<=5}} + 400,693 Rule-0 + 122,357 certified = 524,288) & exact rational margins verified: t>=1 gives >= +{even_t1} (even) and >= +{odd_t1} (odd) > -2!", flush=True)
    print(f"Q.E.D.!! Certified iocr(D) >= H(3, 3, n) for EVERY integer n >= 1 (BOTH EVEN AND ODD, ZERO K_{{3,3,n-1}} induction!) and EVERY X_0 = 1 drawing with ARBITRARY x_1 in {{2, ..., 36}} (all 524,288 syndromes exhausted; conditional on x_2 >= 1 for n >= 3 [Lemma 3.2], [SS] Theorem 2 for K_{{6,n}} and K_{{6,t}}, and Theorem 5.19 [verify_k33n_m120_alln.py] for t=0, x_1<=5, Delta<=3, k_{{4,00}}=k_5=0) in {time.time()-t_all:.2f}s total!", flush=True)


if __name__ == "__main__":
    main()
