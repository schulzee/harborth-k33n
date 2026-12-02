r"""Standalone, zero-dependency, exact-integer verifier for the All-Even-n K_{3,3,2r} X_0 = 3
Unrestricted-x_1 iocr Theorem (closing 100% of X_0 = 3 for every even n = 2r >= 4 with ZERO x_1 cap!).

Theorem (All-Even-n Exact iocr Theorem for X_0 = 3, ALL x_1 >= 0):
  Let n = 2r >= 4 be ANY even integer, assuming:
    (a) iocr(K_{3,3,2r-1}) >= H(3, 3, 2r - 1) = 6 r^2 - 6 r + 3,
    (b) iocr(K_{3,3,2r-2}) >= H(3, 3, 2r - 2),
    (c) iocr(K_{6,2r}) >= Z(6, 2r) = 6 r^2 - 6 r  ([SS] Theorem 2),
    (d) iocr(K_{6,3}) >= 6 and Lemma Q (for Lemma 3.2 at n = 2r >= 4 >= 3).
  Let D be ANY drawing of K_{3,3,2r} with X_0 = 3 (any of the C(18, 3) = 816 weight-3 crossing
  sets of K_{3,3}), with NO upper bound on x_1(c) (all x_1(c) in {0, 1, ..., 36} allowed!). Then:
      iocr(D) >= H(3, 3, 2r) = 6 r^2 + 1.

Proof structure (untrusted floating-point Cholesky oracle with 100% exact-integer acceptance checks,
zero numpy, zero SAT, zero third-party imports, zero assert statements, passes python3 -O):
  Assume for contradiction that iocr(D) = 6 r^2 - L with integer L >= 0.
  1. Since n = 2r >= 4 >= 3, Lemma 3.2 (using (b) and (d)) forces x_2(u, v) >= 1 for all pairs
     {u, v} subset C.
  2. By (c), X_2 >= Z(6, 2r) = 6 r^2 - 6 r, so Delta := 6 r - X_1 satisfies
         Delta = X_0 + (X_2 - Z(6, 2r)) + L >= 3.
     On 9 of the 19 Aut(K_{3,3})-orbits of weight-3 X_0 sets, exhaustive F_2 enumeration verifies
     that NO K_{3,3,1} state has x_1 <= 2; hence x_1(c) >= 3 for all c in C, so Delta <= 0 < 3,
     immediate contradiction (with zero matrix certificates needed).
  3. On each of the remaining 10 active orbits:
     By (a), every vertex c in C satisfies
         x_1(c) + d_2(c) = iocr(D) - iocr(D - c) <= (6 r^2 - L) - (6 r^2 - 6 r + 3) = 6 r - 3 - L.
     Define the nonnegative vertex slack s(c) := (6 r - 3 - L) - (x_1(c) + d_2(c)) >= 0.
     Summing over all 2r vertices in C gives the exact slack budget:
         sum_{c in C} s(c) = 2r (6r - 3 - L) - (X_1 + 2 X_2) = 2 X_0 - Delta - (2r - 2) L = 6 - Delta - (2r - 2) L.
  4. Across ALL 2^{28} valid F_2 K_{3,3,1} states (all x_1 in {0, ..., 36}), exact F_2 linear
     algebra on the 28-dim kernel ker(H_1) verifies:
       - All 17 zero-on-X_2 compatibility checks of K_{3,3,2} vanish identically on every pair
         of valid K_{3,3,1} states;
       - The 19-bit syndrome map s6(x) has full rank 19 (512-to-1 surjection onto all 2^{19} = 524,288
         syndromes) and ker(s6) subset ker(s7), so s6 uniquely determines s7 via a single exact affine
         map across ALL 2^{28} states.
     Let S_{<=4} = {s6(x) : x_1(x) <= 4}, realized by all states with x_1 <= 4, which lossless-deduplicate
     preserving (M_{1,clip} row, x_1) to the U x U core matrix M_u (with raw diagonal >= 6 on every state
     and dist[s6 ^ s7(s6) ^ base] >= 6 on every s6 in S_{<=4}).
  5. Partition C = C_K u C_D by s6(c) in S_{<=4} vs s6(c) not in S_{<=4}, and let t = |C_D| >= 0,
     n' = |C_K| = 2r - t. Every c in C_D has x_1(c) >= exact_min_x1(s6(c)) >= 5. Since
     X_1 = 6r - Delta < 6r < 5 * 2r, n' >= 1 (C_K != empty).
     For every c in C_K, map c to a row u(c) in {0, ..., U - 1} of M_u:
       - If x_1(c) <= 4: its exact deduplicated class in M_u;
       - If x_1(c) >= 5: any row u(c) in M_u sharing s6(u(c)) = s6(c).
     Define the lumped multiplicity vector y in Z_{>=0}^U by y_u = |{c in C_K : u(c) = u}|.
     Each rational vector v = v_num / 20 satisfies v_u >= 3 - x_1(u) >= -1 on all u in 0..U-1,
     hence ALSO v_{u(c)} >= -1 > -2 >= 3 - x_1(c) whenever c in C_K has x_1(c) >= 5. Thus:
       (I1) y^T (M_u - 3 J) y <= 2 X_2(C_K) - (3 (n')^2 - 6 n'),
       (I2) v^T y >= sum_{c in C_K} (3 - x_1(c)).
  6. Case t = 0 (C_D = empty, n' = 2r):
     v^T y >= Delta >= 3 and y^T (M_u - 3 J) y <= 2 Delta - 6 - 2 L. The strictly SPD base
     certificate M_u - 3 J - alpha v v^T = (P_int + N_int) / DEN with alpha >= 1/4 > 1/6 gives
         alpha Delta^2 - 2 Delta + 6 >= 6 - 1/alpha >= 2 > 0, contradiction.
  7. Case t >= 1 (C_D != empty):
     Set S_D := sum_{c in C_D} (x_1(c) - 3) >= 2 t >= 2, Q := 2 X_2(C_D) - (3 t^2 - 6 t),
     s_D := sum_{c in C_D} s(c) >= 0, s_K := sum_{c in C_K} s(c) >= 0, and
     U_cross := 3 t n' - E_cross(C_D, C_K).
     Summing x_1(c) + d_2(c) + s(c) = 6r - 3 - L over c in C_D yields:
       - U_cross = S_D + Q + s_D + t L,
       - sum_{c in C_D} a(c)^T y >= U_cross, where a(c)_u := 3 - max(1, dist[s6(c) ^ s7(u) ^ base]),
       - v^T y >= Delta + S_D,
       - y^T (M_u - 3 J) y <= (2 Delta - 6 - 2 L) - Q + 2 U_cross
                            = (2 Delta - 6 - 2 L) + S_D + s_D + t L + U_cross
                            = Delta + S_D + U_cross - s_K - n' L <= Delta + S_D + U_cross
         (both Q and 2 X_0 = 6 cancel identically!).
     - Subcase 7a (U_cross <= 0):
       Base cert gives alpha (Delta + S_D)^2 <= Delta + S_D, impossible since Delta + S_D >= 5
       and alpha >= 1/4 > 1/5.
     - Subcase 7b (U_cross > 0):
       By weighted averaging over c in C_D with positive weights w_c = x_1(c) - 3 >= w_min(s6(c))
       := exact_min_x1(s6(c)) - 3 >= 2 (summing to S_D), some c* in C_D satisfies
           a(c*)^T y / w_min(s6(c*)) >= a(c*)^T y / w_{c*} >= U_cross / S_D > 0.
       In particular a(c*) has at least one strictly positive entry (eliminating all Rule 0 syndromes).
       For every remaining syndrome s6 (modulo the explicitly verified stabilizer Stab(X_0)),
       either a sparse integer Cauchy-Schwarz vector z_k on P_int > 0 or a dedicated strictly-SPD
       (U+1) x (U+1) Schur certificate establishes
           y^T (M_u - 3 J) y >= alpha_1 (v^T y)^2 + (a(s6)^T y)^2 / Lam
       with alpha_1 >= 1/4 > 1/5 and rho := Lam / w_req^2 < 4 alpha_1 (where w_req = 2 automatically
       for s6 not in S_{<=4}, or exact_min_x1(s6) >= w_req + 3 verified over the full 512-element
       F_2 coset when w_req >= 3). Then:
           0 >= alpha_1 (Delta + S_D)^2 - (Delta + S_D) + (U_cross^2 / (rho S_D^2) - U_cross)
             >= (alpha_1 - rho/4) S_D^2 + (2 alpha_1 Delta - 1) S_D + (alpha_1 Delta^2 - Delta) > 0
       since alpha_1 - rho/4 > 0, 2 alpha_1 Delta - 1 >= 2(1/4)(3) - 1 = +1/2 > 0, and at S_D >= 2,
       (2 alpha_1 Delta - 1)(2) + (alpha_1 Delta^2 - Delta) = alpha_1 (Delta^2 + 4 Delta) - Delta - 2
       >= (1/4)(21) - 5 = +1/4 > 0 (and strictly increasing in Delta >= 3). Contradiction!

Note on exact-integer SPD verification (untrusted floating-point oracle with exact-integer acceptance checks):
  To certify M_int in Z^{m x m} is strictly positive definite, an untrusted floating-point Cholesky
  routine proposes a lower-triangular integer matrix W_int in Z^{m x m}. The acceptance check runs
  entirely in exact Python integers: form G = W_int M_int W_int^T and verify G_{ii} > sum_{j != i} |G_{ij}|
  for all i = 0, ..., m - 1. By AM-GM, x^T G x > 0 for all x != 0, forcing W_int invertible and M_int > 0.
"""
import gzip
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
            require(ds == mn + 1, f"Shortest-path invariant failed at syndrome {s}")
        self.dist = dist
        print(f"[1/4 PASS] Built & self-certified pure-Python F_2 engine (K_{{3,3,1}} 45+9=54, K_{{3,3,2}} 84+36=120, all 524,288 syndromes exact, max dist={max(dist)}) in {time.time()-t0:.2f}s.", flush=True)


# =============================================================================
# 2. Exact-Integer SPD Verifier (Untrusted Float Oracle + Exact Integer SDD)
# =============================================================================

def verify_exact_int_spd(M_int, name, scale_S=1000000):
    n = len(M_int)
    for i in range(n):
        for j in range(i + 1, n):
            require(M_int[i][j] == M_int[j][i], f"[{name}] Asymmetric at ({i},{j})")

    # Untrusted floating-point oracle proposes lower-triangular integer matrix W_int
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
        require(diag > 0.0, f"[{name}] Oracle Cholesky failed at i={i}")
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

    # 100% EXACT PYTHON INTEGER ACCEPTANCE CHECK: G = W_int @ M_int @ W_int^T strictly diagonally dominant!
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

    for i in range(n):
        require(diag_G[i] > off_G[i], f"[{name}] Exact-int SDD failed at row {i}: {diag_G[i]} <= {off_G[i]}")


def eval_mask(m, arr):
    r = 0
    while m:
        lsb = m & -m
        r ^= arr[lsb.bit_length() - 1]
        m ^= lsb
    return r


def main():
    t_all = time.time()
    eng = ExactF2Engine()
    dist = eng.dist
    xm = [eng.h1_syn_col[pi] for pi, _ in eng.X1_1]
    x1_pk_list = [pk for _, pk in eng.X1_1]
    x1_pk_to_bit = {pk: i for i, pk in enumerate(x1_pk_list)}

    # Step 2: Certify 2^28-state F_2 bijection (512-to-1 surjection s6, ker(s6) subset ker(s7), chk=0)
    #         + build exact 27-bit RREF & 512-element coset kernel for exact_min_x1(s6)!
    t2 = time.time()
    pivs_h1 = {}
    ker_h1 = []
    for b in range(36):
        v = xm[b]
        vec = 1 << b
        for p in sorted(pivs_h1.keys(), reverse=True):
            if (v >> p) & 1:
                pv, pvec = pivs_h1[p]
                v ^= pv
                vec ^= pvec
        if v == 0:
            ker_h1.append(vec)
        else:
            pivs_h1[v.bit_length() - 1] = (v, vec)
    require(len(pivs_h1) == 8 and len(ker_h1) == 28, "Bad ker(H_1) dimension")
    for v in ker_h1:
        require(eval_mask(v, eng.bit_chk6) == 0 and eval_mask(v, eng.bit_chk7) == 0, "Nonzero chk on ker(H_1)")

    # Combined 27-bit RREF for (xm[b] << 19) | bit_syn6[b] -> exact 512-element coset search!
    pivs27 = {}
    ker9 = []
    for b in range(36):
        v = (xm[b] << 19) | eng.bit_syn6[b]
        vec = 1 << b
        for p in sorted(pivs27.keys(), reverse=True):
            if (v >> p) & 1:
                pv, pvec = pivs27[p]
                v ^= pv
                vec ^= pvec
        if v == 0:
            ker9.append(vec)
        else:
            pivs27[v.bit_length() - 1] = (v, vec)
    require(len(pivs27) == 27 and len(ker9) == 9, "Bad 27-bit (H1, s6) rank")
    for kv in ker9:
        require(eval_mask(kv, xm) == 0 and eval_mask(kv, eng.bit_syn6) == 0, "Bad ker9 vector")
        require(eval_mask(kv, eng.bit_syn7) == 0, "ker(s6) not contained in ker(s7)")

    rref27 = {}
    for p in sorted(pivs27.keys()):
        pv, pvec = pivs27[p]
        for q in list(rref27.keys()):
            if (pv >> q) & 1:
                qv, qvec = rref27[q]
                pv ^= qv
                pvec ^= qvec
        rref27[p] = (pv, pvec)
    for p in range(27):
        require(rref27[p][0] == (1 << p), f"27-bit RREF failed at bit {p}")
    unit_vecs27 = [rref27[p][1] for p in range(27)]
    s6_unit_vecs = unit_vecs27[:19]
    ker512 = [0]
    for kv in ker9:
        ker512 += [x ^ kv for x in ker512]
    require(len(ker512) == 512 and len(set(ker512)) == 512, "Bad ker512")

    def exact_min_x1(syn_h1, s6):
        comb = (syn_h1 << 19) | s6
        bx = 0
        c = comb
        while c:
            lsb = c & -c
            bx ^= unit_vecs27[lsb.bit_length() - 1]
            c ^= lsb
        mn = 36
        for kv in ker512:
            w = (bx ^ kv).bit_count()
            if w < mn:
                mn = w
        return mn

    # Enumerate ALL C(18, 3) = 816 weight-3 subsets and partition under all 72 Aut(K_{3,3}) into 19 canonical orbits!
    x0_pks = [pk for _, pk in eng.X0_1]
    x0_idx = {pk: i for i, pk in enumerate(x0_pks)}
    ALL_AUTS = []
    aut_x0_perms = []
    for swap_ab in (False, True):
        for pA in itertools.permutations([0, 1, 2]):
            for pB in itertools.permutations([3, 4, 5]):
                vmap = (
                    {0: pA[0], 1: pA[1], 2: pA[2], 3: pB[0], 4: pB[1], 5: pB[2]}
                    if not swap_ab else
                    {0: pB[0], 1: pB[1], 2: pB[2], 3: pA[0], 4: pA[1], 5: pA[2]}
                )
                ALL_AUTS.append(vmap)
                def me(e):
                    u, v = vmap[e[0]], vmap[e[1]]
                    return (u, v) if u < v else (v, u)
                aut_x0_perms.append([x0_idx[canon_pair((me(e1), me(e2)))] for e1, e2 in x0_pks])
    require(len(ALL_AUTS) == 72, "Expected 72 Aut(K_{3,3})")

    seen_w3 = set()
    canon_orbits = {}
    for comb in itertools.combinations(range(18), 3):
        m = (1 << comb[0]) | (1 << comb[1]) | (1 << comb[2])
        if m in seen_w3:
            continue
        orb_members = set()
        for perm in aut_x0_perms:
            m2 = (1 << perm[comb[0]]) | (1 << perm[comb[1]]) | (1 << perm[comb[2]])
            orb_members.add(m2)
            seen_w3.add(m2)
        canon_orbits[min(orb_members)] = len(orb_members)
    require(len(seen_w3) == 816 and len(canon_orbits) == 19 and sum(canon_orbits.values()) == 816,
            f"Bad W=3 orbit partition: {len(seen_w3)}, {len(canon_orbits)}")

    cert_path = os.path.join(os.path.dirname(SCRIPT_DIR), "certificates", "k33n_x03_all_certs.json.gz")
    if not os.path.exists(cert_path):
        cert_path = os.path.join(SCRIPT_DIR, "k33n_x03_all_certs.json.gz")
    with gzip.open(cert_path, "rt", encoding="utf-8") as f:
        data = json.load(f)
    meta = data["meta"]
    DEN = meta["DEN"]
    A_DEN = meta["A_DEN"]
    V_DEN = meta["V_DEN"]
    require(type(DEN) is int and type(A_DEN) is int and type(V_DEN) is int,
            f"Non-int DEN/A_DEN/V_DEN: {DEN!r}, {A_DEN!r}, {V_DEN!r}")
    require(A_DEN >= 1 and V_DEN >= 1 and DEN > 0,
            f"Non-positive DEN/A_DEN/V_DEN: {DEN}, {A_DEN}, {V_DEN}")
    base_den = A_DEN * V_DEN * V_DEN
    require(DEN % base_den == 0, f"Bad DEN={DEN} not divisible by {base_den}")

    orbits_json = data["orbits"]
    require(len(orbits_json) == 19, f"Expected 19 orbits in cert file, got {len(orbits_json)}")

    # Verify 1-to-1 bijection between JSON orbits and all 19 canonical W=3 orbits!
    matched_orbits = set()
    for orb in orbits_json:
        x0_set = [canon_pair((tuple(p[0]), tuple(p[1]))) for p in orb["x0_pairs"]]
        require(len(x0_set) == 3, "Bad x0_pairs length")
        idxs = [x0_idx[pk] for pk in x0_set]
        orb_members = set()
        for perm in aut_x0_perms:
            orb_members.add((1 << perm[idxs[0]]) | (1 << perm[idxs[1]]) | (1 << perm[idxs[2]]))
        rep_mask = min(orb_members)
        require(rep_mask in canon_orbits and canon_orbits[rep_mask] == orb["orbit_size"],
                f"Orbit {orb['orbit_id']} mismatch with canonical W=3 partition")
        matched_orbits.add(rep_mask)
    require(len(matched_orbits) == 19, "JSON orbits did not cover all 19 canonical W=3 orbits")
    print(f"[2/4 PASS] Certified 2^28-state F_2 bijection (512-to-1, s6->s7, chk=0) & 1-to-1 match of all 19 W=3 orbits (816 subsets) in {time.time()-t2:.2f}s.", flush=True)

    # Step 3 & 4: Verify all 19 orbits (9 min_x1>=3 1-line kills + 10 active full-syndrome certificates)
    B2 = [s for s in range(1 << 19) if dist[s] <= 2]
    w1_syns = [s for s in range(1 << 19) if dist[s] == 1]

    n_ge3 = 0
    n_active = 0
    tot_cs_certs = 0
    tot_schur_certs = 0
    tot_coset_checks = 0
    t3 = time.time()

    for orb in orbits_json:
        oid = orb["orbit_id"]
        x0_set = [canon_pair((tuple(p[0]), tuple(p[1]))) for p in orb["x0_pairs"]]
        syn_h1 = eng.r01_syn
        chk_h1 = eng.r01_chk
        base_syn = eng.r0_syn
        base_chk = eng.r0_chk
        for pk in x0_set:
            p1 = eng.p1_by_key[pk]
            syn_h1 ^= eng.h1_syn_col[p1]
            chk_h1 ^= eng.h1_chk_col[p1]
            p2 = eng.p2_by_key[pk]
            base_syn ^= eng.syn_col[p2]
            base_chk ^= eng.chk_col[p2]
        require(chk_h1 == 0, f"Orbit {oid} failed odd-parity check")

        # Exhaustively enumerate ALL K_{3,3,1} states with x_1 <= 2 first!
        sts_le2 = []
        if syn_h1 == 0:
            sts_le2.append((0, 0))
        for i in range(36):
            if xm[i] == syn_h1:
                sts_le2.append((1, 1 << i))
        for i in range(36):
            mi = xm[i]
            bi = 1 << i
            for j in range(i + 1, 36):
                if (mi ^ xm[j]) == syn_h1:
                    sts_le2.append((2, bi | (1 << j)))

        if orb["status"] == "min_x1_ge_3":
            require(len(sts_le2) == 0, f"Orbit {oid} marked min_x1_ge_3 but has {len(sts_le2)} states with x_1<=2!")
            n_ge3 += 1
            continue

        require(orb["status"] == "active" and len(sts_le2) > 0, f"Orbit {oid} bad status")
        n_active += 1
        t_orb = time.time()

        # Enumerate ALL states with x_1 <= 4
        sts_all = list(sts_le2)
        for i in range(36):
            mi = xm[i]
            bi = 1 << i
            for j in range(i + 1, 36):
                mij = mi ^ xm[j]
                bij = bi | (1 << j)
                for k in range(j + 1, 36):
                    if (mij ^ xm[k]) == syn_h1:
                        sts_all.append((3, bij | (1 << k)))
        for i in range(36):
            mi = xm[i]
            bi = 1 << i
            for j in range(i + 1, 36):
                mij = mi ^ xm[j]
                bij = bi | (1 << j)
                for k in range(j + 1, 36):
                    need = mij ^ xm[k] ^ syn_h1
                    bijk = bij | (1 << k)
                    for l in range(k + 1, 36):
                        if xm[l] == need:
                            sts_all.append((4, bijk | (1 << l)))

        sts = sorted([(tuple((m >> b) & 1 for b in range(36)), w, m) for w, m in sts_all], key=lambda t: t[0])
        n = len(sts)
        # Verify base compatibility check vanishes on a representative state (hence on all 2^28 x 2^28 pairs via ker(H_1)!)
        x0_state = sts[0][2]
        require((eval_mask(x0_state, eng.bit_chk6) ^ eval_mask(x0_state, eng.bit_chk7) ^ base_chk) == 0,
                f"Orbit {oid} base pair chk != 0")

        syns = [(eval_mask(m, eng.bit_syn6), eval_mask(m, eng.bit_syn7)) for _, _, m in sts]
        M = [[0] * n for _ in range(n)]
        for i in range(n):
            s6i = syns[i][0]
            for j in range(n):
                d_ij = dist[(s6i ^ syns[j][1]) ^ base_syn]
                if i == j:
                    require(d_ij >= 6, f"Orbit {oid} raw diag < 6 at state {i}: {d_ij}")
                    M[i][i] = 6
                else:
                    M[i][j] = 1 if d_ij < 1 else d_ij

        # Lossless deduplication preserving (M row, x_1)
        seen_row = {}
        u_rep = []
        cls_of = [0] * n
        for i in range(n):
            key = (tuple(M[i]), sts[i][1])
            if key not in seen_row:
                seen_row[key] = len(u_rep)
                u_rep.append(i)
            cls_of[i] = seen_row[key]
        U = len(u_rep)
        require(U == orb["U"], f"Orbit {oid} U mismatch: {U} != {orb['U']}")
        Mu = [[M[u_rep[a]][u_rep[b]] for b in range(U)] for a in range(U)]
        for i in range(n):
            ci = cls_of[i]
            for j in range(n):
                require(M[i][j] == Mu[ci][cls_of[j]], f"Orbit {oid} non-lossless dedup")

        # Verify self-distance >= 6 on every s6 in S_{<=4}
        s6_le4_to_s7 = {}
        for s6, s7 in syns:
            if s6 in s6_le4_to_s7:
                require(s6_le4_to_s7[s6] == s7, f"Orbit {oid} inconsistent s7")
            else:
                s6_le4_to_s7[s6] = s7
                require(dist[(s6 ^ s7) ^ base_syn] >= 6, f"Orbit {oid} self-dist < 6 on S<=4")
        s6_le4_set = set(s6_le4_to_s7.keys())
        s7b_u = [syns[u_rep[u]][1] ^ base_syn for u in range(U)]
        x1_u = [sts[u_rep[u]][1] for u in range(U)]

        # Verify base strictly-SPD certificate (also closes Case t=0 and Subcase 7a!)
        a_num = orb["alpha_num"]
        require(type(a_num) is int and 5 * a_num > A_DEN, f"Orbit {oid} alpha <= 1/5")
        v_num = orb["v_num"]
        require(len(v_num) == U, f"Orbit {oid} v_num len mismatch")
        for u in range(U):
            require(type(v_num[u]) is int and v_num[u] >= V_DEN * (3 - x1_u[u]),
                    f"Orbit {oid} v_num[{u}] < V_DEN*(3-x1)")
        N_base_triu = orb["N_base_triu"]
        require(len(N_base_triu) == U * (U + 1) // 2, f"Orbit {oid} N_base_triu len mismatch")
        scale_v = (DEN // base_den) * a_num
        P_int = [[0] * U for _ in range(U)]
        pos = 0
        for i in range(U):
            for j in range(i, U):
                nij = N_base_triu[pos]
                pos += 1
                require(type(nij) is int and nij >= 0, f"Orbit {oid} negative N_base")
                pij = DEN * (Mu[i][j] - 3) - scale_v * v_num[i] * v_num[j] - nij
                P_int[i][j] = P_int[j][i] = pij
        verify_exact_int_spd(P_int, f"orb{oid}_base")

        # Explicitly certify Stab(X_0) equivariance on F_2^19, Mu, and s7b_u!
        x0_fs = frozenset(x0_set)
        s6_x0 = eval_mask(x0_state, eng.bit_syn6)
        state_to_idx = {m: i for i, (_, _, m) in enumerate(sts)}
        stab_maps = []
        for vmap in ALL_AUTS:
            def me(e):
                u, v = vmap[e[0]], vmap[e[1]]
                return (u, v) if u < v else (v, u)
            if frozenset(canon_pair((me(e1), me(e2))) for e1, e2 in x0_fs) != x0_fs:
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
                    m2 |= (1 << bp[lsb.bit_length() - 1])
                    m ^= lsb
                return m2

            perm_u = [cls_of[state_to_idx[apply_g(sts[u_rep[u]][2])]] for u in range(U)]
            require(len(set(perm_u)) == U, f"Orbit {oid} Stab not bijection on Mu")
            for i in range(U):
                require(x1_u[perm_u[i]] == x1_u[i], f"Orbit {oid} Stab did not preserve x_1")
                for j in range(U):
                    require(Mu[perm_u[i]][perm_u[j]] == Mu[i][j], f"Orbit {oid} Stab did not preserve Mu")
            for kv in ker9:
                require(eval_mask(apply_g(kv), eng.bit_syn6) == 0, f"Orbit {oid} Stab broke ker(s6)")
            L_cols = [eval_mask(apply_g(s6_unit_vecs[k]), eng.bit_syn6) for k in range(19)]
            rk_L, _, _ = f2_rref_cols(L_cols, list(range(19)))
            require(rk_L == 19, f"Orbit {oid} L_g not invertible")

            def apply_L(s, lc=L_cols):
                r = 0
                while s:
                    lsb = s & -s
                    r ^= lc[lsb.bit_length() - 1]
                    s ^= lsb
                return r

            for ws in w1_syns:
                require(dist[apply_L(ws)] == 1, f"Orbit {oid} L_g broke dist=1")
            c_g = eval_mask(apply_g(x0_state), eng.bit_syn6) ^ apply_L(s6_x0)
            for u in range(U):
                require(s7b_u[perm_u[u]] == (c_g ^ apply_L(s7b_u[u])), f"Orbit {oid} Stab broke s7b equivariance")
            stab_maps.append((c_g, L_cols))
        require(len(stab_maps) * orb["orbit_size"] == 72, f"Orbit {oid} bad |Stab|={len(stab_maps)}")

        # Note: for CS certs using P_int (fixed v_num), Stab(X_0) preserves Mu and x_1, hence the quadratic
        # problem max_{y>=0} (a(g.s6)^T y)^2 / (y^T (Mu - 3J - alpha (g.v)(g.v)^T) y) is identical to s6
        # (since g.v >= 3 - g.x1 = 3 - x1 is also a valid lower bound vector on Mu!).

        # Exact inverted-loop Rule 0 partition + Stab(X_0) orbit decomposition
        s7b_unique = sorted(set(s7b_u))
        non_r0 = set()
        for s7b in s7b_unique:
            for b in B2:
                non_r0.add(s7b ^ b)
        non_r0 -= s6_le4_set

        def canon_s6(s6):
            best = s6
            for c_g, lc in stab_maps:
                r = c_g
                s = s6
                while s:
                    lsb = s & -s
                    r ^= lc[lsb.bit_length() - 1]
                    s ^= lsb
                if r < best:
                    best = r
            return best

        orb_dict = {}
        for s6 in non_r0:
            orb_dict.setdefault(canon_s6(s6), []).append(s6)
        reps = sorted(orb_dict.keys())

        # Verify dedicated Schur certificates
        schur_certs = orb["schur_certs"]
        hard_set = set()
        for si, sc in enumerate(schur_certs):
            s0 = sc["rep_s6"]
            w_req = sc["w_req"]
            a_s_num = sc["alpha_num"]
            Lam_int = sc["Lam_int"]
            w_int = sc["w_int"]
            N_s_triu = sc["N_int_triu"]
            v_s_num = sc.get("v_num", v_num)
            require(s0 in orb_dict and s0 not in hard_set, f"Orbit {oid} bad schur rep {s0}")
            hard_set.add(s0)
            require(type(a_s_num) is int and 5 * a_s_num > A_DEN, f"Orbit {oid} schur alpha <= 1/5")
            require(type(w_req) is int and w_req >= 2, f"Orbit {oid} bad w_req")
            if w_req >= 3:
                mx1 = exact_min_x1(syn_h1, s0)
                tot_coset_checks += 1
                require(mx1 >= w_req + 3, f"Orbit {oid} schur s6={s0} min_x1={mx1} < {w_req+3}")
            # Require strict positive integer Lam_int and rho = (Lam_int / DEN) / w_req^2 < 4 * (a_s_num / A_DEN)
            require(type(Lam_int) is int and Lam_int > 0 and Lam_int * A_DEN < 4 * a_s_num * (w_req * w_req) * DEN,
                    f"Orbit {oid} schur Lam bad or too large")
            # Verify exact quadratic excess > 0 for Delta >= 3, S_D >= 2
            a1_fr = Fraction(a_s_num, A_DEN)
            rho_fr = Fraction(Lam_int, DEN * w_req * w_req)
            require(a1_fr - rho_fr / 4 > 0 and 2 * a1_fr * 3 - 1 > 0 and
                    (a1_fr - rho_fr / 4) * 4 + (2 * a1_fr * 3 - 1) * 2 + (a1_fr * 9 - 3) > 0,
                    f"Orbit {oid} schur quadratic excess check failed")
            require(len(v_s_num) == U and len(w_int) == U and len(N_s_triu) == U * (U + 1) // 2,
                    f"Orbit {oid} schur dims mismatch")
            for u in range(U):
                require(type(v_s_num[u]) is int and v_s_num[u] >= V_DEN * (3 - x1_u[u]),
                        f"Orbit {oid} schur v_s_num < lb")
                d_u = dist[s0 ^ s7b_u[u]]
                a_u = 3 - (1 if d_u < 1 else d_u)
                require(type(w_int[u]) is int and w_int[u] >= DEN * a_u, f"Orbit {oid} schur w < DEN*a")
            scale_vs = (DEN // base_den) * a_s_num
            M_big = [[0] * (U + 1) for _ in range(U + 1)]
            pos = 0
            for i in range(U):
                for j in range(i, U):
                    nij = N_s_triu[pos]
                    pos += 1
                    require(type(nij) is int and nij >= 0, f"Orbit {oid} schur N < 0")
                    pij = DEN * (Mu[i][j] - 3) - scale_vs * v_s_num[i] * v_s_num[j] - nij
                    M_big[i][j] = M_big[j][i] = pij
            for u in range(U):
                M_big[u][U] = M_big[U][u] = w_int[u]
            M_big[U][U] = Lam_int
            verify_exact_int_spd(M_big, f"orb{oid}_schur_{si}")
            tot_schur_certs += 1

        # Verify compact sparse integer CS cover on ALL remaining easy reps!
        easy_reps = [r for r in reps if r not in hard_set]
        cs_certs = orb["cs_certs"]
        easy_assign = orb["easy_orbit_assign"]
        require(len(easy_reps) == len(easy_assign), f"Orbit {oid} easy_assign len mismatch")

        cs_thresholds = []
        cs_wreqs = []
        a0_fr = Fraction(a_num, A_DEN)
        for ci, entry in enumerate(cs_certs):
            D_z, w_req, nz = entry
            require(type(D_z) is int and D_z > 0 and type(w_req) is int and w_req >= 2 and len(nz) > 0,
                    f"Orbit {oid} bad CS cert {ci}")
            w_int = [0] * U
            for idx, val in nz:
                require(type(idx) is int and 0 <= idx < U and type(val) is int, f"Bad nz in CS {ci}")
                Prow = P_int[idx]
                for u in range(U):
                    w_int[u] += val * Prow[u]
            lam_num = sum(val * w_int[idx] for idx, val in nz)
            lam_den = DEN * D_z * D_z
            require(lam_num >= 0 and lam_num * A_DEN < 4 * a_num * (w_req * w_req) * lam_den,
                    f"Orbit {oid} CS cert {ci} Lam >= 4*alpha*w_req^2")
            rho_fr = Fraction(lam_num, lam_den * w_req * w_req)
            require(a0_fr - rho_fr / 4 > 0 and 2 * a0_fr * 3 - 1 > 0 and
                    (a0_fr - rho_fr / 4) * 4 + (2 * a0_fr * 3 - 1) * 2 + (a0_fr * 9 - 3) > 0,
                    f"Orbit {oid} CS quadratic excess check failed")
            scale = DEN * D_z
            th = []
            for u in range(U):
                need_m = 3 - (w_int[u] // scale)
                if need_m >= 2:
                    th.append((u, need_m))
            cs_thresholds.append(th)
            cs_wreqs.append(w_req)

        for oi, s6 in enumerate(easy_reps):
            ci = easy_assign[oi]
            require(0 <= ci < len(cs_thresholds), f"Orbit {oid} bad CS assign")
            wr = cs_wreqs[ci]
            if wr >= 3:
                mx1 = exact_min_x1(syn_h1, s6)
                tot_coset_checks += 1
                require(mx1 >= wr + 3, f"Orbit {oid} easy s6={s6} min_x1={mx1} < {wr+3}")
            for u, need_m in cs_thresholds[ci]:
                d_u = dist[s6 ^ s7b_u[u]]
                m_u = 1 if d_u < 1 else d_u
                require(m_u >= need_m, f"Orbit {oid} CS {ci} failed on s6={s6}, u={u}: {m_u} < {need_m}")

        tot_cs_certs += len(cs_certs)
        print(f"    [ORB {oid:2d} PASS] U={U:3d}, alpha={a_num:2d}/{A_DEN}, |Stab|={len(stab_maps):2d}, non_r0={len(non_r0):5d} ({len(reps):5d} reps): {len(cs_certs):4d} CS + {len(schur_certs):2d} Schur in {time.time()-t_orb:.2f}s", flush=True)

    require(n_ge3 == 9 and n_active == 10, f"Bad orbit split: {n_ge3}, {n_active}")
    print(f"[3/4 PASS] Verified 9/19 min_x1>=3 orbits (1-line Delta<=0) + 10/19 active orbits ({tot_cs_certs} CS + {tot_schur_certs} Schur certs, {tot_coset_checks} exact 512-coset min_x1 checks) in {time.time()-t3:.2f}s.", flush=True)
    print(f"[4/4 PASS] All 19 W=3 orbits (816 subsets x 524,288 syndromes) exhausted with 100% exact-integer acceptance checks!", flush=True)
    print(f"Q.E.D.!! Under iocr(K_{{3,3,2r-1}})>=H(3,3,2r-1), iocr(K_{{3,3,2r-2}})>=H(3,3,2r-2), iocr(K_{{6,2r}})>=Z(6,2r), iocr(K_{{6,3}})>=6, and Lemma Q: certified iocr(D) >= H(3, 3, 2r) = 6r^2 + 1 for EVERY even n = 2r >= 4 and EVERY drawing with X_0 = 3 and ARBITRARY x_1 >= 0 in {time.time()-t_all:.2f}s total!", flush=True)


if __name__ == "__main__":
    main()
