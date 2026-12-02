r"""Standalone, zero-dependency, exact-integer verifier for the All-Even-n K_{3,3,2r} X_0 = 1
Unrestricted-x_1 iocr Theorem (closing 100% of X_0 = 1 for every even n = 2r >= 4 with ZERO x_1 cap!).

Theorem (Even-Step Inductive iocr Closure at X_0 = 1, ALL x_1 >= 2):
  Let n = 2r >= 4 be ANY even integer, assuming:
    (a) iocr(K_{3,3,2r-1}) >= H(3, 3, 2r - 1) = 6 r^2 - 6 r + 3,
    (b) iocr(K_{3,3,2r-2}) >= H(3, 3, 2r - 2) (or directly x_2(u, v) >= 1 for all pairs {u, v}),
    (c) iocr(K_{6,2r}) >= Z(6, 2r) = 6 r^2 - 6 r  AND  iocr(K_{6,2r-1}) >= Z(6, 2r - 1) = 6 (r - 1)^2
        (both from [SS] Theorem 2),
    (d) iocr(K_{6,3}) >= 6 and Lemma Q (needed only if deriving x_2 >= 1 via Lemma 3.2 from (b)),
    (e) the X_0 = 1, x_1 <= 3 theorem (Theorem 5.5 / M56) for the extremal subcase X_2 = Z(6, 2r).
  Let D be ANY drawing of K_{3,3,2r} with X_0 = 1 (the unique independent K_{3,3} edge pair with
  odd crossing parity, pinned WLOG by Aut(K_{3,3}) transitivity to ((1, 4), (2, 5))), with NO upper
  bound on x_1(c) (all x_1(c) in {2, 3, ..., 36} allowed!). Then:
      iocr(D) >= H(3, 3, 2r) = 6 r^2 + 1.

Proof structure (untrusted floating-point Cholesky oracle with 100% exact-integer acceptance checks,
zero numpy, zero SAT, zero third-party imports, zero assert statements, passes python3 -O):
  Assume for contradiction that iocr(D) <= 6 r^2.
  1. Since n = 2r >= 4 >= 3, Lemma 3.2 (using (b) and (d)) forces x_2(u, v) >= 1 for all pairs
     {u, v} subset C.
  2. By the standard deletion/parity trichotomy (using (a) and (c)):
       - Either X_2 = Z(6, 2r) = 6 r^2 - 6 r: deleting any c from the K_{6,2r} subdrawing gives
         d_2(c) <= Z(6, 2r) - iocr(K_{6,2r-1}) <= 6 r - 6; since avg_c d_2(c) = 2 X_2 / (2r) = 6 r - 6,
         every d_2(c) = 6 r - 6, whence tripartite deletion forces x_1(c) <= 6r^2 - (6r^2 - 6r + 3) - (6r - 6) = 3
         for all c in C, contradicting (e) (M56);
       - Or X_2 = 6 r^2 - 6 r + 1, X_1 = 6 r - 2 (Delta = 3n - X_1 = 2), and EVERY c in C
         satisfies the exact degree identity:
             x_1(c) + d_2(c) = 6 r - 3,   where d_2(c) = sum_{u != c} x_2(c, u).
  3. Across ALL 2^{28} valid F_2 K_{3,3,1} states for pinned X_0 = 1 (all x_1 in {2, ..., 36}),
     exact F_2 linear algebra on the 28-dim kernel ker(H_1) verifies:
       - All 17 zero-on-X_2 compatibility checks of K_{3,3,2} vanish identically on every pair
         of valid K_{3,3,1} states;
       - The 19-bit syndrome map s6(x) has full rank 19 (attaining all 2^{19} = 524,288 values)
         and ker(s6) subset ker(s7), so s6 uniquely determines s7 via a single exact affine map
         across ALL 2^{28} states.
     Exactly 258 syndromes lie in S_{<=4} = {s6(x) : x_1(x) <= 4} (realized by the 344 states
     with x_1 <= 4, which lossless-deduplicate to the 268 rows of M268).
  4. Partition C = C_K u C_D by s6(c) in S_{<=4} vs s6(c) not in S_{<=4}, and let t = |C_D| >= 0,
     n' = |C_K| = 2r - t. Every c in C_D necessarily has x_1(c) >= 5. Since X_1 = 6r - 2 < 5 * 2r,
     n' >= 1 (C_K != empty).
     For every c in C_K, map c to a row u(c) in {0, ..., 267} of M268:
       - If x_1(c) <= 4: its exact deduplicated class in M268 (preserving M_{1,clip} and v_0).
       - If x_1(c) >= 5: any row u(c) in M268 sharing s6(u(c)) = s6(c).
     Define the lumped multiplicity vector y in Z_{>=0}^{268} by y_u = |{c in C_K : u(c) = u}|.
     Let v_0 = 1_{S2} + 1_{S4_00} - 1_{S4_11} in {-1, 0, +1}^{268}. Since every s6 in S_{<=4}
     satisfies dist[s6 ^ s7(s6) ^ base] >= 6 = M268[u, u] and s6 uniquely determines s7:
       (I1)  x_2(c, c') >= M268[u(c), u(c')] for all distinct c, c' in C_K, so
             y^T (M268 - 3 J) y <= 2 X_2(C_K) - (3 (n')^2 - 6 n').
       (I2)  v_0(u(c)) >= 3 - x_1(c) for EVERY c in C_K, with strict excess >= 1 whenever
             x_1(c) >= 5 (since v_0 >= -1 > -2 >= 3 - x_1(c)) or c in S_{4,00} (+2).
  5. Case t = 0 (C_D = empty, n' = 2r):
       - If all c in C have x_1(c) <= 4: closed by cert_M268 (alpha_1 = 47/100) + cert_M120
         (alpha_2 = 13/25), both verified directly in this script.
       - If at least one c in C has x_1(c) >= 5: (I2) gives v_0^T y >= Delta + 1 = 3, so
         cert_M268 gives 2 (iocr(D) - H(3, 3, 2r)) >= (47/100) * 9 - 4 = +23/100 > -2,
         contradiction.
  6. Case t >= 1 (C_D != empty):
     Set S_D := sum_{c in C_D} (x_1(c) - 3) >= 2 t and Q := 2 X_2(C_D) - (3 t^2 - 6 t).
     Summing x_1(c) + d_2(c) = 6r - 3 over c in C_D eliminates r completely:
       - E_cross := sum_{c in C_D, u in C_K} x_2(c, u) = 3 t n' - S_D - Q,
       - y^T (M268 - 3 J) y <= 2 X_2(C_K) - (3 (n')^2 - 6 n') = 2 + 2 S_D + Q,
       - v_0^T y >= sum_{u in C_K} (3 - x_1(u)) = S_D + 2,
       - sum_{c in C_D} a(c)^T y >= 3 t n' - E_cross = S_D + Q,
         where a(c)_u := 3 - max(1, dist[s6(c) ^ s7(u) ^ base]).
     Subcase 6a (S_D + Q <= 0):
       If t = 1 then X_2(C_D) = 0 => Q = +3 => S_D + Q >= 5 > 0, impossible. So t >= 2 and
       S_D >= 4. Then cert_M268 gives (47/100)(S_D + 2)^2 <= 2 + 2 S_D + Q <= S_D + 2,
       contradicting (S_D + 2)(47 S_D - 6) >= 6 * 182 > 0.
     Subcase 6b (S_D + Q > 0):
       By averaging over C_D, some c* in C_D satisfies a(c*)^T y >= (S_D + Q) / t > 0.
       Any dual inequality y^T (M268 - 3 J) y >= alpha_1 (v_0^T y)^2 + (a(c*)^T y)^2 / Lam
       yields (writing u = S_D + Q > 0, using u^2 / (Lam t^2) - u >= -Lam t^2 / 4, and
       monotonicity of alpha_1 (x + 2)^2 - (x + 2) for x >= 2t >= 2 when alpha_1 >= 7/20):
           0 >= (4 alpha_1 - Lam / 4) t^2 + (8 alpha_1 - 2) t + (4 alpha_1 - 2).
       All 524,030 syndromes s6 not in S_{<=4} are exhausted in exact integers (modulo the
       explicitly verified 4-element stabilizer Stab(pin)):
         - Rule 0 (481,420 syndromes): dist[s6 ^ s7(u) ^ base] >= 3 for all u in 0..267, so
           a(c*) <= 0 entrywise, contradicting a(c*)^T y > 0 (since y >= 0).
         - Compact Cauchy-Schwarz cover (10,722 non-tight orbits = 42,534 syndromes):
           using P268 >= 0 (alpha_1 = 47/100), each sparse integer vector z_k with denominator
           D_z satisfies P268 z_k >= a(c*) and z_k^T P268 z_k <= Lam_k < 7.50 < 7.52, so
           Cauchy-Schwarz gives (a(c*)^T y)^2 <= (z_k^T P268 y)^2 <= Lam_k (y^T P268 y) and
           Excess >= (1.88 - 7.50/4) t^2 + 1.76 t - 0.12 = 0.005 t^2 + 1.76 t - 0.12 >= +1.645 > 0.
         - 1-Row Border Schur certs (11 tight-quad orbits = 44 syndromes):
           using P268 (alpha_1 = 47/100), exact 261 x 261 bordered matrix [[P268_FF, w_F], [w_F^T, Lam]] > 0
           with w @ V_0 == 0, w >= a(c*), and Lam <= 7.40 < 7.52 => Excess >= 0.03 t^2 + 1.76 t - 0.12 >= +1.67 > 0.
         - 10 Dedicated Schur-complement certs (10 special orbits = 32 syndromes):
           at alpha_1 = 7/20, exact 269 x 269 matrix X_int >= 0 (X_int @ V0_big == 0, 261 x 261
           free block strictly SPD), N_int = DEN * A0_35 - P_int >= 0, w_int >= DEN * a(c*),
           and Lam <= 5.40 < 5.60 => Excess >= (1.40 - 5.40/4) t^2 + 0.80 t - 0.60 = 0.05 t^2 + 0.80 t - 0.60 >= +0.25 > 0.

Note on exact-integer SPD verification (untrusted floating-point oracle with exact acceptance checks):
  To certify a symmetric integer matrix M in Z^{m x m} is strictly positive definite (M > 0),
  an untrusted float Cholesky routine proposes an exact lower-triangular integer matrix W in Z^{m x m}.
  The proof step uses 100% EXACT Python integer arithmetic to form G = W M W^T and verify
      G_{ii} > sum_{j != i} |G_{ij}|   for all i = 0, ..., m - 1.
  By the elementary identity
      x^T G x = sum_i (G_{ii} - sum_{j != i} |G_{ij}|) x_i^2
              + sum_{i < j} |G_{ij}| (x_i + sgn(G_{ij}) x_j)^2 > 0   (all x != 0),
  G is strictly positive definite, hence W^T x != 0 for all x != 0 (W is invertible), hence
  y^T M y = (W^{-T} y)^T G (W^{-T} y) > 0 for all y != 0. Floating-point calculations propose
  witnesses and can cause oracle failure. Every successful SPD acceptance requires exact-integer checks.
"""
import itertools
import json
import math
import os
import time
from fractions import Fraction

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
        # K_{3,3,1} parity-check system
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

        # K_{3,3,2} parity-check system & exact 524,288-syndrome BFS table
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
        print(f"[1/6 PASS] Built & self-certified pure-Python F_2 engine (K_{{3,3,1}} 45+9=54, K_{{3,3,2}} 84+36=120, all 524,288 syndromes exact, max dist={max(dist)}) in {time.time()-t0:.2f}s.", flush=True)


# =============================================================================
# 2. Exact-Integer SPD Verifier via Congruence G = W M W^T + Strict Diag Dom
# =============================================================================

def verify_exact_int_spd(M_int, name, scale_S=1000000, return_factor=False):
    """Prove M_int > 0 using 100% exact Python integers (float Cholesky used ONLY as untrusted oracle)."""
    n = len(M_int)
    for i in range(n):
        for j in range(i + 1, n):
            require(M_int[i][j] == M_int[j][i], f"[{name}] Matrix asymmetric at ({i},{j})")

    # Untrusted float oracle proposes lower-triangular integer matrix W_int approximating S * L^{-1}
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        Li = L[i]
        Mi = M_int[i]
        for j in range(i):
            Lj = L[j]
            s = float(Mi[j])
            for k in range(j):
                s -= Li[k] * Lj[k]
            Li[j] = s / Lj[j]
        diag = float(Mi[i])
        for k in range(i):
            diag -= Li[k] * Li[k]
        require(diag > 0.0, f"[{name}] Oracle Cholesky failed at i={i}: diag={diag}")
        Li[i] = math.sqrt(diag)

    Wf = [[0.0] * (i + 1) for i in range(n)]
    for i in range(n):
        Wi = Wf[i]
        Li = L[i]
        inv_d = 1.0 / Li[i]
        Wi[i] = inv_d
        for j in range(i):
            s = 0.0
            for k in range(j, i):
                s += Li[k] * Wf[k][j]
            Wi[j] = -s * inv_d

    W_int = [[int(round(Wf[i][j] * scale_S)) for j in range(i + 1)] for i in range(n)]

    # 100% EXACT PYTHON INTEGER PROOF: G = W_int @ M_int @ W_int^T strictly diagonally dominant!
    B = [[0] * n for _ in range(n)]
    for i in range(n):
        Wi = W_int[i]
        Bi = B[i]
        for k in range(i + 1):
            wik = Wi[k]
            if wik:
                Mk = M_int[k]
                for j in range(n):
                    Bi[j] += wik * Mk[j]

    diag_G = [0] * n
    off_G = [0] * n
    for i in range(n):
        Bi = B[i]
        for j in range(i + 1):
            Wj = W_int[j]
            v = 0
            for k in range(j + 1):
                v += Bi[k] * Wj[k]
            if i == j:
                diag_G[i] = v
            else:
                av = -v if v < 0 else v
                off_G[i] += av
                off_G[j] += av

    min_margin = None
    for i in range(n):
        m = diag_G[i] - off_G[i]
        require(m > 0, f"[{name}] Exact integer SDD check failed at row {i}: diag={diag_G[i]}, off={off_G[i]}")
        if min_margin is None or m < min_margin:
            min_margin = m

    if return_factor:
        return min_margin, W_int, diag_G, off_G, L
    return min_margin


def verify_exact_int_border_spd(P_ff, W_260, diag_G260, off_G260, L_260, w_F_int, Lam_int, name, scale_S=1000000):
    """Prove 261x261 bordered matrix [[P_ff, w_F], [w_F^T, Lam_int]] > 0 via 1-row extension of W_260 in exact ints."""
    n = len(P_ff)
    # Untrusted float oracle solves L_260 L_260^T x = w_F_int -> u_int, s_int
    y_f = [0.0] * n
    for i in range(n):
        Li = L_260[i]
        s = float(w_F_int[i])
        for k in range(i):
            s -= Li[k] * y_f[k]
        y_f[i] = s / Li[i]
    lam_w = sum(v * v for v in y_f)
    schur = float(Lam_int) - lam_w
    require(schur > 0.0, f"[{name}] Oracle border Schur <= 0: {schur}")
    x_f = [0.0] * n
    for i in range(n - 1, -1, -1):
        s = y_f[i]
        for k in range(i + 1, n):
            s -= L_260[k][i] * x_f[k]
        x_f[i] = s / L_260[i][i]
    s_int = int(round(scale_S / math.sqrt(schur)))
    require(s_int > 0, f"[{name}] Non-positive s_int")
    u_int = [int(round(-s_int * x_f[i])) for i in range(n)]

    # 100% EXACT PYTHON INTEGER PROOF:
    # W_261 = [[W_260, 0], [u_int^T, s_int]], G_261 = W_261 M_border W_261^T = [[G_260, g], [g^T, d]]
    Pu = [0] * n
    for i in range(n):
        Pi = P_ff[i]
        v = 0
        for j in range(n):
            v += Pi[j] * u_int[j]
        Pu[i] = v
    Pu_sw = [Pu[i] + s_int * w_F_int[i] for i in range(n)]
    g = [0] * n
    for i in range(n):
        Wi = W_260[i]
        v = 0
        for k in range(i + 1):
            v += Wi[k] * Pu_sw[k]
        g[i] = v
    d = s_int * s_int * Lam_int
    for i in range(n):
        d += u_int[i] * (Pu[i] + 2 * s_int * w_F_int[i])

    # Check exact strict diagonal dominance on all n + 1 rows of G_261!
    sum_abs_g = 0
    for i in range(n):
        ag = -g[i] if g[i] < 0 else g[i]
        sum_abs_g += ag
        require(diag_G260[i] - off_G260[i] - ag > 0, f"[{name}] Border SDD failed at row {i}")
    last_m = d - sum_abs_g
    require(last_m > 0, f"[{name}] Border SDD failed at last row: d={d}, sum_abs_g={sum_abs_g}")
    return last_m


def dedup_rows(M_sub):
    n = len(M_sub)
    ui = []
    seen = {}
    mems = []
    for i in range(n):
        r = tuple(M_sub[i])
        if r not in seen:
            seen[r] = len(ui)
            ui.append(i)
            mems.append([i])
        else:
            mems[seen[r]].append(i)
    U = len(ui)
    Mu = [[M_sub[ui[a]][ui[b]] for b in range(U)] for a in range(U)]
    cls_of = [0] * n
    for u, ms in enumerate(mems):
        for orig in ms:
            cls_of[orig] = u
    for i in range(n):
        ci = cls_of[i]
        for j in range(n):
            require(M_sub[i][j] == Mu[ci][cls_of[j]], f"Non-lossless dedup at ({i},{j})")
    return Mu, ui, mems, cls_of


def reconstruct_P_from_free(triu, free_idx, quads, dim):
    nf = len(free_idx)
    require(len(triu) == nf * (nf + 1) // 2, f"Bad triu length {len(triu)} != {nf*(nf+1)//2}")
    P = [[0] * dim for _ in range(dim)]
    pos = 0
    for ii in range(nf):
        u = free_idx[ii]
        for jj in range(ii, nf):
            w = free_idx[jj]
            val = triu[pos]
            pos += 1
            require(isinstance(val, int), "Non-integer P_ff entry")
            P[u][w] = P[w][u] = val
    for q in quads:
        r = q[0]
        others = q[1:]
        for w in free_idx:
            val = -sum(P[u][w] for u in others)
            P[r][w] = P[w][r] = val
    for qi, q1 in enumerate(quads):
        r1 = q1[0]
        o1 = q1[1:]
        for qj in range(qi, len(quads)):
            q2 = quads[qj]
            r2 = q2[0]
            o2 = q2[1:]
            val = sum(P[u][w] for u in o1 for w in o2)
            P[r1][r2] = P[r2][r1] = val
    for i in range(dim):
        for qi, q in enumerate(quads):
            require(sum(P[i][u] for u in q) == 0, f"P @ V0 != 0 at row {i}, quad {qi}")
    return P


def verify_base_cert(Mu, mems, cert, mode, return_factor=False):
    t0 = time.time()
    name = cert["name"]
    U = cert["U"]
    DEN = cert["DEN"]
    alpha_num = cert["alpha_num"]
    alpha_den = cert["alpha_den"]
    v_den = cert["v_den"]
    v_num = cert["v_num"]
    quads = cert["quads"]
    free_idx = cert["free_idx"]
    P_ff_triu = cert["P_ff_triu"]

    require(len(Mu) == U and len(v_num) == U, f"[{name}] Dimension mismatch")
    base_den = alpha_den * v_den * v_den
    require(DEN % base_den == 0 and DEN > 0, f"[{name}] Bad DEN={DEN}")

    if mode == "M268":
        require(alpha_num == 47 and alpha_den == 100 and v_den == 1, f"[{name}] Unexpected M268 params")
        for u, ms in enumerate(mems):
            for orig in ms:
                exp_v = 1 if orig < 8 else (0 if orig < 56 else (-1 if orig < 152 else 1))
                require(v_num[u] == exp_v, f"[{name}] v_num[{u}]={v_num[u]} != {exp_v}")
    elif mode == "M120":
        require(alpha_num == 13 and alpha_den == 25 and v_den == 20, f"[{name}] Unexpected M120 params")
        for u, ms in enumerate(mems):
            for orig in ms:
                require(orig < 152, f"[{name}] Unexpected orig {orig} >= 152")
                lb_num = v_den if orig < 8 else (0 if orig < 56 else -v_den)
                require(isinstance(v_num[u], int) and v_num[u] >= lb_num, f"[{name}] v_num[{u}] < lb")
    else:
        raise RuntimeError(f"Unknown mode {mode}")

    flat_q = []
    dep_idx = []
    for q in quads:
        require(len(q) == 4 and all(isinstance(x, int) and 0 <= x < U for x in q), f"[{name}] Bad quad")
        flat_q.extend(q)
        dep_idx.append(q[0])
    require(len(flat_q) == len(set(flat_q)), f"[{name}] Quads not pairwise disjoint")
    exp_free = [i for i in range(U) if i not in dep_idx]
    require(free_idx == exp_free, f"[{name}] Bad free_idx")

    P_int = reconstruct_P_from_free(P_ff_triu, free_idx, quads, U)
    scale_v = (DEN // base_den) * alpha_num
    min_N = None
    for i in range(U):
        for j in range(U):
            n_ij = DEN * (Mu[i][j] - 3) - scale_v * v_num[i] * v_num[j] - P_int[i][j]
            require(n_ij >= 0, f"[{name}] Negative N_int at ({i},{j}): {n_ij}")
            if min_N is None or n_ij < min_N:
                min_N = n_ij

    P_ff = [[P_int[u][w] for w in free_idx] for u in free_idx]
    res = verify_exact_int_spd(P_ff, name, return_factor=return_factor)
    print(f"    [{name} PASS] U={U}, kernel_dim={len(quads)}, min(N_int)={min_N}, exact-int SDD SPD verified in {time.time()-t0:.2f}s.", flush=True)
    return P_int, P_ff, res


# =============================================================================
# 3. Main End-to-End Verification
# =============================================================================

def eval_mask(m, arr):
    r = 0
    while m:
        lsb = m & -m
        b = lsb.bit_length() - 1
        r ^= arr[b]
        m ^= lsb
    return r


def main():
    t_all = time.time()

    # Step 1: Build & self-certify exact pure-Python F_2 engine
    eng = ExactF2Engine()
    dist = eng.dist
    x1_keys_exact = [(eng.edges1[eng.pairs1[pi][0]], eng.edges1[eng.pairs1[pi][1]]) for pi, _ in eng.X1_1]
    x1_pk_list = [pk for _, pk in eng.X1_1]
    x1_pk_to_bit = {pk: i for i, pk in enumerate(x1_pk_list)}

    pin_pk = canon_pair(((1, 4), (2, 5)))
    target_h1 = eng.h1_syn_col[eng.p1_by_key[pin_pk]] ^ eng.r01_syn
    target_chk = eng.h1_chk_col[eng.p1_by_key[pin_pk]] ^ eng.r01_chk
    require(target_chk == 0, "Pinned X_0 = 1 failed odd-parity check")
    base_syn = eng.syn_col[eng.p2_by_key[pin_pk]] ^ eng.r0_syn
    base_chk = eng.chk_col[eng.p2_by_key[pin_pk]] ^ eng.r0_chk
    xm = [eng.h1_syn_col[pi] for pi, _ in eng.X1_1]

    def state_syns(mask):
        s6 = 0
        s7 = 0
        m = mask
        while m:
            lsb = m & -m
            b = lsb.bit_length() - 1
            s6 ^= eng.bit_syn6[b]
            s7 ^= eng.bit_syn7[b]
            m ^= lsb
        return s6, s7

    def mask_to_sortkey(mask):
        items = []
        m = mask
        while m:
            lsb = m & -m
            items.append(x1_keys_exact[lsb.bit_length() - 1])
            m ^= lsb
        return sorted(items)

    def double_chi(mask):
        tA = 1 - ((sum((mask >> x1_pk_to_bit[canon_pair(((a1, 3), (a2, 6)))]) & 1
                       for a1 in (0, 1, 2) for a2 in (0, 1, 2) if a1 != a2)) & 1)
        tB = 1 - ((sum((mask >> x1_pk_to_bit[canon_pair(((0, b1), (b2, 6)))]) & 1
                       for b1 in (3, 4, 5) for b2 in (3, 4, 5) if b1 != b2)) & 1)
        return (tA, tB)

    # Step 2: Exhaustively enumerate ALL K_{3,3,1} states with x_1 <= 4 & certify base M268 + M120
    t2 = time.time()
    # Verify no states with x_1 in {0, 1}
    require(target_h1 != 0, "Found x_1=0 state for X_0=1")
    for i in range(36):
        require(xm[i] != target_h1, f"Found x_1=1 state at bit {i}")
    s2 = []
    for i in range(36):
        for j in range(i + 1, 36):
            if (xm[i] ^ xm[j]) == target_h1:
                s2.append((1 << i) | (1 << j))
    s2.sort(key=mask_to_sortkey)
    s3_all = []
    for i in range(36):
        mi = xm[i]
        bi = 1 << i
        for j in range(i + 1, 36):
            need = mi ^ xm[j] ^ target_h1
            bij = bi | (1 << j)
            for k in range(j + 1, 36):
                if xm[k] == need:
                    s3_all.append(bij | (1 << k))
    s3_01 = sorted([m for m in s3_all if double_chi(m) == (0, 1)], key=mask_to_sortkey)
    s3_10 = sorted([m for m in s3_all if double_chi(m) == (1, 0)], key=mask_to_sortkey)
    require(len(s3_01) + len(s3_10) == len(s3_all), "Unexpected double_chi for x_1=3")
    s4_all = []
    for i in range(36):
        mi = xm[i]
        bi = 1 << i
        for j in range(i + 1, 36):
            mij = mi ^ xm[j]
            bij = bi | (1 << j)
            for k in range(j + 1, 36):
                need = mij ^ xm[k] ^ target_h1
                bijk = bij | (1 << k)
                for l in range(k + 1, 36):
                    if xm[l] == need:
                        s4_all.append(bijk | (1 << l))
    s4_11 = sorted([m for m in s4_all if double_chi(m) == (1, 1)], key=mask_to_sortkey)
    s4_00 = sorted([m for m in s4_all if double_chi(m) == (0, 0)], key=mask_to_sortkey)
    require(len(s4_11) + len(s4_00) == len(s4_all), "Unexpected double_chi for x_1=4")

    all344 = s2 + s3_01 + s3_10 + s4_11 + s4_00
    require(len(s2) == 8 and len(s3_01) == 24 and len(s3_10) == 24 and len(s4_11) == 96 and len(s4_00) == 192,
            "Unexpected block counts in all344")
    require(len(all344) == 344 and len(set(all344)) == 344, "Duplicate states in all344")

    syns344 = [state_syns(m) for m in all344]
    M344 = [[0] * 344 for _ in range(344)]
    for i in range(344):
        s6i = syns344[i][0]
        for j in range(344):
            d_ij = dist[(s6i ^ syns344[j][1]) ^ base_syn]
            if i == j:
                require(d_ij >= 6, f"Raw diagonal < 6 at state {i}: {d_ij}")
                M344[i][i] = 6
            else:
                M344[i][j] = 1 if d_ij < 1 else d_ij

    for i in range(344):
        for j in range(i + 1, 344):
            require(M344[i][j] == M344[j][i], f"Asymmetric M344 at ({i},{j})")

    M268, u_rep268, mems268, cls_of = dedup_rows(M344)
    U = len(u_rep268)
    require(U == 268, f"Expected U=268, got {U}")
    for u, ms in enumerate(mems268):
        require(len({syns344[orig][0] for orig in ms}) == 1, f"Mixed s6 in M268 dedup class {u}")
    M152 = [row[:152] for row in M344[:152]]
    M120, _, mems120, _ = dedup_rows(M152)
    require(len(M120) == 120, f"Expected U120=120, got {len(M120)}")

    cert_path = os.path.join(os.path.dirname(SCRIPT_DIR), "certificates", "k33n_x01_even_all_certs.json")
    if not os.path.exists(cert_path):
        cert_path = os.path.join(SCRIPT_DIR, "k33n_x01_even_all_certs.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        certs = json.load(f)

    c268 = certs["cert_M268"]
    c120 = certs["cert_M120"]
    P268_int, P268_ff, (_, W_260, diag_G260, off_G260, L_260) = verify_base_cert(
        M268, mems268, c268, "M268", return_factor=True
    )
    verify_base_cert(M120, mems120, c120, "M120", return_factor=False)
    # Exact integer t=0 scalar closures (alpha_120=13/25 at v_0^T y=2, alpha_268=47/100 at v_0^T y>=3)
    require(13 * 4 > 25 * 2 and 47 * 9 > 100 * 2 and 47 * 16 > 100 * 2, "t=0 scalar closure check failed")
    print(f"[2/6 PASS] Exhaustively enumerated all 344 states (x_1<=4) & certified M268 + M120 (closes t=0) in {time.time()-t2:.2f}s.", flush=True)

    # Step 3: Exact F_2 linear algebra on ALL 2^28 valid K_{3,3,1} states + 4-element Stab(pin) equivariance
    t3 = time.time()
    x0 = all344[0]
    pivs = {}
    ker_basis = []
    for b in range(36):
        v = xm[b]
        vec = 1 << b
        for p in sorted(pivs.keys(), reverse=True):
            if (v >> p) & 1:
                pv, pvec = pivs[p]
                v ^= pv
                vec ^= pvec
        if v == 0:
            ker_basis.append(vec)
        else:
            pivs[v.bit_length() - 1] = (v, vec)
    require(len(pivs) == 8 and len(ker_basis) == 28, f"Bad ker(H_1) dim: {len(ker_basis)}")

    # Verify all 17 K_{3,3,2} compatibility checks vanish identically across ALL 2^28 x 2^28 pairs!
    require((eval_mask(x0, eng.bit_chk6) ^ eval_mask(x0, eng.bit_chk7) ^ base_chk) == 0, "Base pair chk != 0")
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
    require(rk_s7 == 19, f"Induced s6->s7 map not bijective: rank(s7)={rk_s7} != 19")
    s6_unit_vecs = [rref[p][2] for p in range(19)]
    s6_x0, _ = state_syns(x0)

    # Verify canonical s6 -> M268 mapping: dist[s6 ^ s7(s6) ^ base] >= 6 for all 258 s6 in S_{<=4}
    s6_le4_to_s7 = {}
    for s6, s7 in syns344:
        if s6 in s6_le4_to_s7:
            require(s6_le4_to_s7[s6] == s7, "Inconsistent s7 on S_{<=4}")
        else:
            s6_le4_to_s7[s6] = s7
            require(dist[(s6 ^ s7) ^ base_syn] >= 6, f"Self-distance < 6 on S_{{<=4}} s6={s6}")
    s6_le4_set = set(s6_le4_to_s7.keys())
    require(len(s6_le4_set) == 258, f"Expected 258 distinct s6 in S_{{<=4}}, got {len(s6_le4_set)}")

    # Explicitly build & certify all 4 elements of Stab(pin) and their equivariance on F_2^{19} and M268!
    v268 = c268["v_num"]
    s7_268 = [syns344[u_rep268[u]][1] for u in range(U)]
    s7b_268 = [s ^ base_syn for s in s7_268]
    state_to_idx = {m: i for i, m in enumerate(all344)}
    w1_syns = [s for s in range(1 << 19) if dist[s] == 1]

    stab_maps = []
    for swap_ab in (False, True):
        for pA in itertools.permutations([0, 1, 2]):
            for pB in itertools.permutations([3, 4, 5]):
                vmap = (
                    {0: pA[0], 1: pA[1], 2: pA[2], 3: pB[0], 4: pB[1], 5: pB[2]}
                    if not swap_ab else
                    {0: pB[0], 1: pB[1], 2: pB[2], 3: pA[0], 4: pA[1], 5: pA[2]}
                )
                def me(e):
                    u, v = vmap[e[0]], vmap[e[1]]
                    return (u, v) if u < v else (v, u)
                if {me((1, 4)), me((2, 5))} != {(1, 4), (2, 5)}:
                    continue
                vmap6 = dict(vmap)
                vmap6[6] = 6
                def me6(e):
                    u, v = vmap6[e[0]], vmap6[e[1]]
                    return (u, v) if u < v else (v, u)
                bit_perm = [x1_pk_to_bit[canon_pair((me6(e1), me6(e2)))] for e1, e2 in x1_pk_list]

                def apply_g(m, bp=bit_perm):
                    m2 = 0
                    while m:
                        lsb = m & -m
                        b = lsb.bit_length() - 1
                        m2 |= (1 << bp[b])
                        m ^= lsb
                    return m2

                # Check bijection on M268 preserving M268 and v268
                perm268 = [cls_of[state_to_idx[apply_g(all344[u_rep268[u]])]] for u in range(U)]
                require(len(set(perm268)) == U, "Stab(pin) did not induce bijection on M268")
                for i in range(U):
                    require(v268[perm268[i]] == v268[i], "Stab(pin) did not preserve v268")
                    for j in range(U):
                        require(M268[perm268[i]][perm268[j]] == M268[i][j], "Stab(pin) did not preserve M268")

                # Induce affine action c_g ^ L_g(s6) and certify ker(s6) invariance + L_g invertible & dist-preserving!
                for kv in s6_ker_vecs:
                    require(eval_mask(apply_g(kv), eng.bit_syn6) == 0, "Stab(pin) broke ker(s6)")
                L_cols = [eval_mask(apply_g(s6_unit_vecs[k]), eng.bit_syn6) for k in range(19)]
                rk_L, _, _ = f2_rref_cols(L_cols, list(range(19)))
                require(rk_L == 19, "L_g not invertible on F_2^19")

                def apply_L(s, lc=L_cols):
                    r = 0
                    while s:
                        lsb = s & -s
                        r ^= lc[lsb.bit_length() - 1]
                        s ^= lsb
                    return r

                for ws in w1_syns:
                    require(dist[apply_L(ws)] == 1, "L_g failed to preserve weight-1 generators")
                c_g = eval_mask(apply_g(x0), eng.bit_syn6) ^ apply_L(s6_x0)
                for u in range(U):
                    require(s7b_268[perm268[u]] == (c_g ^ apply_L(s7b_268[u])), "Stab(pin) failed s7b equivariance")
                stab_maps.append((c_g, L_cols))

    require(len(stab_maps) == 4, f"Expected |Stab(pin)|=4, got {len(stab_maps)}")
    print(f"[3/6 PASS] Certified 512-to-1 state-to-syndrome map & bijective s6->s7 (rank 19, chk=0) + exact 4-element Stab(pin) equivariance in {time.time()-t3:.2f}s.", flush=True)

    # Step 4: Exact inverted-loop Rule 0 partition + exact Stab(pin) orbit decomposition
    t4 = time.time()
    B2 = [s for s in range(1 << 19) if dist[s] <= 2]
    s7b_unique = sorted(set(s7b_268))
    require(len(s7b_unique) == 258, f"Expected 258 distinct s7b, got {len(s7b_unique)}")
    non_r0 = set()
    for s7b in s7b_unique:
        for b in B2:
            non_r0.add(s7b ^ b)
    non_r0 -= s6_le4_set
    n_rule0 = (1 << 19) - len(s6_le4_set) - len(non_r0)
    require(len(non_r0) == 42610 and n_rule0 == 481420, f"Unexpected Rule 0 counts: {n_rule0}, {len(non_r0)}")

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
    require(len(orbit_reps) == 10743, f"Expected 10743 orbits, got {len(orbit_reps)}")
    print(f"[4/6 PASS] Exact inverted-loop Rule 0 eliminates {n_rule0:,}/524,030 syndromes; partitioned remaining {len(non_r0):,} into {len(orbit_reps):,} Stab(pin)-orbits in {time.time()-t4:.2f}s.", flush=True)

    # Step 5: Verify 10,722 non-tight easy orbits (compact sparse integer CS cover) + 11 tight-quad orbits (1-row border SDD)
    t5 = time.time()
    DEN268 = c268["DEN"]
    quads = c268["quads"]
    free = c268["free_idx"]
    nf = len(free)

    schur_certs = certs["schur_certs"]
    tight_certs = certs["tight_quad_certs"]
    cs_certs = certs["cs_certs"]
    easy_assign = certs["easy_orbit_assign"]

    special_reps = sorted(sc["rep_s6"] for sc in schur_certs)
    tight_reps = sorted(tc["rep_s6"] for tc in tight_certs)
    special_set = set(special_reps)
    tight_set = set(tight_reps)
    require(len(special_set) == 10 and len(tight_set) == 11 and special_set.isdisjoint(tight_set),
            "Bad special/tight orbit sets")
    easy_reps = [r for r in orbit_reps if r not in special_set and r not in tight_set]
    require(len(easy_reps) == len(easy_assign) == 10722, f"Expected 10722 non-tight easy orbits, got {len(easy_reps)}")

    # 5A: Verify all sparse integer Cauchy-Schwarz vectors z_k:
    #     z_k^T P268 z_k < (75/10) * DEN268 * D_z^2  (exact integer: 10 * z_k^T P268_int z_k < 75 * DEN268 * D_z^2)
    #     and extract exact integer threshold list theta_k = [(u, 3 - floor((P268_int z_k)_u / (DEN268 * D_z))) >= 2].
    cs_thresholds = []
    max_lam_cs = Fraction(0)
    for ci, entry in enumerate(cs_certs):
        D_z, nz = entry
        require(isinstance(D_z, int) and D_z > 0 and len(nz) > 0, f"Bad CS cert {ci}")
        # Compute w_int = P268_int @ z_int (sparse!)
        w_int = [0] * U
        for idx, val in nz:
            require(isinstance(idx, int) and 0 <= idx < U and isinstance(val, int), f"Bad nz in CS cert {ci}")
            Prow = P268_int[idx]
            for u in range(U):
                w_int[u] += val * Prow[u]
        lam_num = sum(val * w_int[idx] for idx, val in nz)
        lam_den = DEN268 * D_z * D_z
        # Require Lam < 75/10 = 7.50 < 7.52 = 16 * (47/100)
        require(lam_num >= 0 and 10 * lam_num < 75 * lam_den, f"CS cert {ci} Lam >= 7.50: {lam_num}/{lam_den}")
        lam_fr = Fraction(lam_num, lam_den)
        if lam_fr > max_lam_cs:
            max_lam_cs = lam_fr
        scale = DEN268 * D_z
        # Exact floor division in Python int: w_floor = w_int[u] // scale
        # Condition 3 - m[u] <= w_floor  <=>  m[u] >= 3 - w_floor
        th = []
        for u in range(U):
            need_m = 3 - (w_int[u] // scale)
            if need_m >= 2:
                th.append((u, need_m))
        cs_thresholds.append(th)

    # Check every one of the 10,722 non-tight easy orbits against its assigned CS cert!
    n_easy_syns = 0
    for oi, s6 in enumerate(easy_reps):
        ci = easy_assign[oi]
        require(0 <= ci < len(cs_thresholds), f"Bad CS assignment for orbit {oi}")
        for u, need_m in cs_thresholds[ci]:
            d_u = dist[s6 ^ s7b_268[u]]
            m_u = 1 if d_u < 1 else d_u
            require(m_u >= need_m, f"CS cert {ci} failed on easy orbit s6={s6} row u={u}: m={m_u} < {need_m}")
        n_easy_syns += len(orbits[s6])

    # 5B: Verify all 11 tight-quad easy orbits via exact 1-row border SDD on P268_ff!
    n_tight_syns = 0
    max_lam_tight = Fraction(0)
    for tc in tight_certs:
        s6 = tc["rep_s6"]
        require(s6 in orbits and len(orbits[s6]) == tc["orbit_size"], f"Bad tight orbit rep {s6}")
        require(tc["DEN"] == DEN268, f"Tight DEN mismatch on {s6}")
        Lam_int = tc["Lam_int"]
        # Require Lam <= 75/10 < 7.52
        require(10 * Lam_int < 75 * DEN268, f"Tight Lam >= 7.50 on {s6}")
        lam_fr = Fraction(Lam_int, DEN268)
        if lam_fr > max_lam_tight:
            max_lam_tight = lam_fr
        w_F_int = tc["w_F_int"]
        require(len(w_F_int) == nf and all(isinstance(x, int) for x in w_F_int), f"Bad w_F_int on {s6}")
        # Reconstruct full w_int with V0^T w_int == 0 and verify w_int >= DEN268 * a(s6) everywhere!
        w_full = [0] * U
        for ii, u in enumerate(free):
            w_full[u] = w_F_int[ii]
        for q in quads:
            w_full[q[0]] = -sum(w_full[u] for u in q[1:])
        for q in quads:
            require(sum(w_full[u] for u in q) == 0, f"Tight w @ V0 != 0 on {s6}")
        for u in range(U):
            d_u = dist[s6 ^ s7b_268[u]]
            a_u = 3 - (1 if d_u < 1 else d_u)
            require(w_full[u] >= DEN268 * a_u, f"Tight w < DEN*a on s6={s6}, u={u}")
        verify_exact_int_border_spd(P268_ff, W_260, diag_G260, off_G260, L_260, w_F_int, Lam_int, f"tight_{s6}")
        n_tight_syns += len(orbits[s6])

    print(f"[5/6 PASS] Verified {len(cs_certs)} sparse-int CS certs ({len(easy_reps):,} orbits = {n_easy_syns:,} syns, max Lam={float(max_lam_cs):.4f} < 7.52) + {len(tight_certs)} border-SDD tight-quad certs ({n_tight_syns} syns, max Lam={float(max_lam_tight):.4f} < 7.52) in {time.time()-t5:.2f}s.", flush=True)

    # Step 6: Verify all 10 dedicated 269x269 Schur-complement certificates (32 special syndromes) at alpha_1 = 7/20, Lam < 5.60
    t6 = time.time()
    n_special_syns = 0
    free_big = free + [U]
    max_lam_schur = Fraction(0)
    for si, sc in enumerate(schur_certs):
        s6 = sc["rep_s6"]
        require(s6 in orbits and len(orbits[s6]) == sc["orbit_size"], f"Bad schur orbit rep {s6}")
        DEN_S = sc["DEN"]
        a_num = sc["alpha_num"]
        a_den = sc["alpha_den"]
        require(a_num == 7 and a_den == 20 and DEN_S % a_den == 0 and DEN_S > 0, f"Bad schur params on {s6}")
        X_int = reconstruct_P_from_free(sc["X_ff_triu"], free_big, quads, U + 1)
        scale_v = (DEN_S // a_den) * a_num
        # Verify N_int = DEN_S * A0_35 - X_int[:U, :U] >= 0 everywhere
        for i in range(U):
            Mi = M268[i]
            vi = v268[i]
            Xi = X_int[i]
            for j in range(U):
                n_ij = DEN_S * (Mi[j] - 3) - scale_v * vi * v268[j] - Xi[j]
                require(n_ij >= 0, f"[schur_{si}] Negative N_int at ({i},{j}): {n_ij}")
        # Verify w_int = X_int[:U, U] >= DEN_S * a(s6) everywhere
        for u in range(U):
            d_u = dist[s6 ^ s7b_268[u]]
            a_u = 3 - (1 if d_u < 1 else d_u)
            require(X_int[u][U] >= DEN_S * a_u, f"[schur_{si}] w < DEN*a at u={u}")
        # Verify Lam_int < (56/10) * DEN_S (strictly below 16 * 7/20 = 5.60; in fact <= 5.40)
        Lam_int = X_int[U][U]
        require(Lam_int == sc["Lam_int"] and 10 * Lam_int <= 54 * DEN_S, f"[schur_{si}] Lam too high: {Lam_int}/{DEN_S}")
        lam_fr = Fraction(Lam_int, DEN_S)
        if lam_fr > max_lam_schur:
            max_lam_schur = lam_fr
        X_ff = [[X_int[u][w] for w in free_big] for u in free_big]
        verify_exact_int_spd(X_ff, f"schur_{si}_s6_{s6}")
        n_special_syns += len(orbits[s6])

    # Exact accounting & algebraic excess verification in exact Fractions!
    require(n_easy_syns + n_tight_syns + n_special_syns == 42610, "Syndrome count mismatch")
    require(len(s6_le4_set) + n_rule0 + 42610 == (1 << 19), "Total 2^19 syndrome partition mismatch")

    # Verify exact quadratic excess > 0 for all t >= 1 on BOTH regimes (47/100, Lam<=7.50) and (7/20, Lam<=5.40)
    for label, a1, lam_cap in [
        ("easy/tight (P268)", Fraction(47, 100), Fraction(75, 10)),
        ("special (10 Schur)", Fraction(7, 20), Fraction(54, 10)),
    ]:
        c2 = 4 * a1 - lam_cap / 4
        c1 = 8 * a1 - 2
        c0 = 4 * a1 - 2
        # Check derivative of a1*(x+2)^2 - (x+2) at x=2 is > 0 (=> strictly increasing for x >= 2t >= 2)
        require(2 * a1 * 4 - 1 > 0, f"[{label}] Monotonicity check failed")
        require(c2 > 0 and c1 > 0 and c2 + c1 + c0 > 0, f"[{label}] Quadratic excess check failed")

    print(f"[6/6 PASS] Verified all 10 exact-integer 269x269 Schur certs ({n_special_syns} special syns, max Lam={float(max_lam_schur):.5f} < 5.60) in {time.time()-t6:.2f}s.", flush=True)
    print(f"Q.E.D.!! Certified iocr(D) >= H(3, 3, 2r) = 6r^2 + 1 for EVERY even n = 2r >= 4 and EVERY X_0 = 1 drawing with ARBITRARY x_1 >= 2 (all 524,288 syndromes exhausted; conditional on K_{{3,3,2r-1}} >= H, K_{{3,3,2r-2}} >= H [or x_2 >= 1], K_{{6,2r}} >= Z, K_{{6,2r-1}} >= Z, K_{{6,3}} >= 6, Lemma Q, and M56) in {time.time()-t_all:.2f}s total!", flush=True)


if __name__ == "__main__":
    main()
