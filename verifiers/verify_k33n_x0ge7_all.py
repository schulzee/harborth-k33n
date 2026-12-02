r"""Standalone, zero-dependency, exact-integer verifier for the All-Even-n K_{3,3,2r} X_0 >= 7
Unrestricted-x_1 iocr Theorem (closing 100% of ALL odd X_0 in {7, 9, 11, 13, 15, 17} —
all 121,670 subsets across all 1,896 Aut(K_{3,3})-orbits — for every even n = 2r >= 4 with ZERO x_1 cap!).

Theorem (All-Even-n Exact iocr Theorem for ALL odd X_0 >= 7, ALL x_1 >= 0):
  Let n = 2r >= 4 be ANY even integer, assuming:
    (a) iocr(K_{3,3,2r-1}) >= H(3, 3, 2r - 1) = 6 r^2 - 6 r + 3,
    (b) iocr(K_{3,3,2r-2}) >= H(3, 3, 2r - 2),
    (c) iocr(K_{6,2r}) >= Z(6, 2r) = 6 r^2 - 6 r  ([SS] Theorem 2),
    (d) iocr(K_{6,3}) >= 6 and Lemma Q (for Lemma 3.2 at n = 2r >= 4 >= 3).
  Let D be ANY drawing of K_{3,3,2r} with odd X_0 in {7, 9, 11, 13, 15, 17} (any of the
  121,670 odd-weight crossing sets of K_{3,3} of weight >= 7), with NO upper bound on x_1(c)
  (all x_1(c) in {0, 1, ..., 36} allowed!). Then:
      iocr(D) >= H(3, 3, 2r) = 6 r^2 + 1.

Proof structure (untrusted floating-point Cholesky oracle with 100% exact-integer acceptance checks,
zero numpy, zero SAT, zero third-party imports, zero assert statements, passes python3 -O):
  Assume for contradiction that iocr(D) = 6 r^2 - L with integer L >= 0.
  1. Since n = 2r >= 4 >= 3, Lemma 3.2 (using (b) and (d)) forces x_2(u, v) >= 1 for all pairs
     {u, v} subset C.
  2. By (c), X_2 >= Z(6, 2r) = 6 r^2 - 6 r, so Delta := 6 r - X_1 satisfies
         Delta = X_0 + (X_2 - Z(6, 2r)) + L >= X_0 >= 7.
     On 958 of the 1,896 Aut(K_{3,3})-orbits of weight W in {7, 9, 11, 13, 15, 17}, exhaustive F_2
     enumeration verifies that NO K_{3,3,1} state has x_1 <= 2; hence x_1(c) >= 3 for all c in C,
     so Delta <= 0 < 7 <= X_0, immediate contradiction (zero matrix bytes needed).
  3. On each of the remaining 938 active orbits:
     By (a), every vertex c in C satisfies
         x_1(c) + d_2(c) = iocr(D) - iocr(D - c) <= 6 r - 3 - L.
     Define s(c) := (6 r - 3 - L) - (x_1(c) + d_2(c)) >= 0.
  4. Across ALL 2^{28} valid F_2 K_{3,3,1} states (all x_1 in {0, ..., 36}), exact F_2 linear
     algebra on ker(H_1) (dim 28) certifies that all 17 zero-on-X_2 compatibility checks vanish
     identically on every pair of valid states, and s6(x) is a 512-to-1 rank-19 surjection onto
     F_2^{19} with ker(s6) subset ker(s7), so s6 uniquely determines s7 across ALL 2^{28} states.
  5. Let S_core = S_{<=3} u S_extra be the core syndrome set (S_extra = empty on 937 of 938 active
     orbits, and a tiny verified list of 22 total syndromes — all on the one remaining orbit,
     W = 7 mask 4903, with exact_min_x1(s6) = m_e = 4 and self-dist >= 6). Partition C = C_K u C_D by s6(c) in S_core
     vs s6(c) not in S_core, with t = |C_D| >= 0 and n' = |C_K| = 2r - t. Every c in C_D has
     x_1(c) >= exact_min_x1(s6(c)) >= 4, and since X_1 = 6r - Delta < 6r < 4 * 2r, n' >= 1.
     Map every c in C_K to a deduplicated row u(c) in {0, ..., U - 1} of M_u with deficit upper bound
     d_u = 3 - min_x1(u):
       - For c with x_1(c) <= 3: exact class in M_u, so d_{u(c)} = 3 - x_1(c);
       - For c with s6(c) in S_{<=3} and x_1(c) >= 4: any row sharing s6(c), so d_{u(c)} >= 0 > -1 >= 3 - x_1(c);
       - For c with s6(c) in S_extra: exact row of s6(c), where x_1(c) >= exact_min_x1(s6(c)) = m_e => d_{u(c)} = 3 - m_e >= 3 - x_1(c).
     Since dist[s6 ^ s7(s6) ^ base] >= 6 on every s6 in S_core, the lumped multiplicity vector y in Z_{>=0}^U
     satisfies:
       (I1) y^T (M_u - 3 J) y <= 2 X_2(C_K) - (3 (n')^2 - 6 n'),
       (I2) d^T y >= sum_{c in C_K} (3 - x_1(c)).
  6. Case t = 0 (C_D = empty): d^T y >= Delta >= X_0 >= 7 and
     y^T (M_u - 3 J) y <= 2 (X_2 - Z(6, 2r)) = 2 (Delta - X_0 - L) <= 2 Delta - 14.
     With alpha > 1/7 (every certificate satisfies 7 * alpha_num > A_DEN, in fact alpha >= 3/20),
         alpha Delta^2 - 2 Delta + 14 >= 14 - 1/alpha > 7 > 0, contradiction.
  7. Case t >= 1 (C_D != empty):
     Set S_D := sum_{c in C_D} (x_1(c) - 3) >= t >= 1, s_K := sum_{c in C_K} s(c) >= 0, and
     U_cross := 3 t n' - E_cross(C_D, C_K). Summing s(c) over C_K directly gives (with 6r - 3t = 3n'):
       - sum_{c in C_D} a(c)^T y >= U_cross,  a(c)_u := 3 - max(1, dist[s6(c) ^ s7(u) ^ base]),
       - d^T y >= Delta + S_D > 0,
       - y^T (M_u - 3 J) y <= 2 X_2(C_K) - (3 (n')^2 - 6 n') = Delta + S_D + U_cross - s_K - n' L <= Delta + S_D + U_cross.
     - Subcase 7a (U_cross <= 0): alpha (Delta + S_D)^2 <= Delta + S_D, impossible since Delta + S_D >= 8
       and alpha > 1/7 > 1/8.
     - Subcase 7b (U_cross > 0): By weighted averaging over C_D with weights w_c = x_1(c) - 3 >= w_min(s6(c)) >= 1,
       some c* in C_D satisfies a(c*)^T y / w_min(s6(c*)) >= U_cross / S_D > 0.
       Every non-Rule-0 syndrome s6 not in S_core is directly certified by one of:
         * Tier 1 (pdiag, 843 orbits): off-diag(M_u - 3 J - alpha d d^T) >= 0, P = diag(3 - alpha d_u^2) > 0,
           exact integer check sum_{a_u > 0} a_u^2 / p_u < 4 alpha w_min(s6)^2;
         * Tier 2 (p_cI, 95 orbits): P_int - c_int I > 0 (exact-int SDD SPD) gives norm pre-filter
           ||a_+||_2^2 / c < 4 alpha w_min(s6)^2, and every residual syndrome is closed by either
           a sparse integer CS vector z_k on P_int > 0 or a dedicated strictly-SPD (U+1) x (U+1)
           Schur certificate with alpha_1 > 1/7 and rho = Lam / w_req^2 < 4 alpha_1.
       Then 0 >= (alpha_1 - rho/4) S_D^2 + (2 alpha_1 Delta - 1) S_D + (alpha_1 Delta^2 - Delta) > 0
       for all Delta >= 7, S_D >= 1 (since alpha_1 > 1/7 => alpha_1 - rho/4 > 0, 2 alpha_1 Delta - 1 > 1 > 0,
       alpha_1 Delta^2 - Delta > 0). Contradiction!

Note on exact-integer SPD verification (untrusted floating-point oracle with exact-integer acceptance checks):
  An untrusted floating-point Cholesky routine proposes a lower-triangular integer matrix W_int.
  The acceptance check runs entirely in exact Python integers: form G = W_int M_int W_int^T and
  verify G_{ii} > sum_{j != i} |G_{ij}| for all i, proving W_int invertible and M_int > 0 via AM-GM.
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
    def __init__(self):
        t0 = time.time()
        cls1, V1, edges1 = graph((3, 3, 1))
        pairs1, r01 = base_vector((3, 3, 1), edges1)
        free1, cols1, _ = gauge(V1, edges1, pairs1)
        P1 = len(pairs1)
        require(P1 == 54, f"Expected 54 pairs, got {P1}")
        G1_rows = [cols1[k] for k in free1]
        rk1, _, H1 = f2_rref_and_nullspace(G1_rows, P1)
        require(rk1 == 45 and len(H1) == 9, "Bad K_{3,3,1} ranks")
        for g in G1_rows:
            for h in H1:
                require((g & h).bit_count() % 2 == 0, "G1 @ H1^T != 0 mod 2")
        rk_h1, _, _ = f2_rref_cols(H1, list(range(P1)))
        require(rk_h1 == 9, "H1 not full rank")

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
        require(len(self.X0_1) == 18 and len(self.X1_1) == 36, "Bad K_{3,3,1} partition")

        r1, _, H1f = f2_rref_cols(H1, [pi for pi, _ in self.X1_1])
        require(r1 == 8 and len(H1f) == 9, "Bad r1")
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

        xm = [self.h1_syn_col[pi] for pi, _ in self.X1_1]
        self.by_w_syn = {w: [[] for _ in range(256)] for w in range(4)}
        self.by_w_syn[0][0].append(0)
        for i in range(36):
            self.by_w_syn[1][xm[i]].append(1 << i)
        for i in range(36):
            mi = xm[i]
            bi = 1 << i
            for j in range(i + 1, 36):
                self.by_w_syn[2][mi ^ xm[j]].append(bi | (1 << j))
        for i in range(36):
            mi = xm[i]
            bi = 1 << i
            for j in range(i + 1, 36):
                mij = mi ^ xm[j]
                bij = bi | (1 << j)
                for k in range(j + 1, 36):
                    self.by_w_syn[3][mij ^ xm[k]].append(bij | (1 << k))

        cls2, V2, edges2 = graph((3, 3, 2))
        pairs2, r02 = base_vector((3, 3, 2), edges2)
        free2, cols2, _ = gauge(V2, edges2, pairs2)
        P2 = len(pairs2)
        require(P2 == 120, f"Expected 120 pairs, got {P2}")
        G2_rows = [cols2[k] for k in free2]
        rk2, _, H2 = f2_rref_and_nullspace(G2_rows, P2)
        require(rk2 == 84 and len(H2) == 36, "Bad K_{3,3,2} ranks")
        for g in G2_rows:
            for h in H2:
                require((g & h).bit_count() % 2 == 0, "G2 @ H2^T != 0 mod 2")
        rk_h2, _, _ = f2_rref_cols(H2, list(range(P2)))
        require(rk_h2 == 36, "H2 not full rank")

        self.p2_by_key = {}
        self.X2_2 = []
        for pi, (ea, eb) in enumerate(pairs2):
            pk = canon_pair((edges2[ea], edges2[eb]))
            self.p2_by_key[pk] = pi
            c_in = [v for v in edges2[ea] + edges2[eb] if cls2[v] == 2]
            if len(c_in) == 2:
                self.X2_2.append(pi)
        require(len(self.X2_2) == 30, "Bad X2 count")

        r2, _, H2f = f2_rref_cols(H2, self.X2_2)
        require(r2 == 19 and len(H2f) == 36, "Bad r2")
        x2_all_mask = 0
        for pi in self.X2_2:
            x2_all_mask |= (1 << pi)
        for row_idx in range(19, 36):
            require((H2f[row_idx] & x2_all_mask) == 0, f"Row {row_idx} not zero on X2_2")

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
            require(ds == mn + 1, f"Shortest-path invariant failed at {s}")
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

    # Step 2: Certify 2^28-state F_2 bijection + exact 27-bit RREF / 512-coset + all 1,896 W>=7 orbits!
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
    require(len(pivs_h1) == 8 and len(ker_h1) == 28, "Bad ker(H_1)")
    for v in ker_h1:
        require(eval_mask(v, eng.bit_chk6) == 0 and eval_mask(v, eng.bit_chk7) == 0, "Nonzero chk on ker(H_1)")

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
    require(len(pivs27) == 27 and len(ker9) == 9, "Bad 27-bit rank")
    for kv in ker9:
        require(eval_mask(kv, xm) == 0 and eval_mask(kv, eng.bit_syn6) == 0 and eval_mask(kv, eng.bit_syn7) == 0,
                "Bad ker9 / ker(s6) not subset ker(s7)")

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
        require(rref27[p][0] == (1 << p), "27-bit RREF failed")
    unit_vecs27 = [rref27[p][1] for p in range(27)]
    ker512 = [0]
    for kv in ker9:
        ker512 += [x ^ kv for x in ker512]
    require(len(ker512) == 512 and len(set(ker512)) == 512, "Bad ker512")

    def base_x_for(syn_h1, s6):
        comb = (syn_h1 << 19) | s6
        bx = 0
        while comb:
            lsb = comb & -comb
            bx ^= unit_vecs27[lsb.bit_length() - 1]
            comb ^= lsb
        return bx

    def exact_min_x1(syn_h1, s6):
        bx = base_x_for(syn_h1, s6)
        mn = 36
        for kv in ker512:
            w = (bx ^ kv).bit_count()
            if w < mn:
                mn = w
        return mn

    def s6_to_s7(syn_h1, s6):
        return eval_mask(base_x_for(syn_h1, s6), eng.bit_syn7)

    # Enumerate ALL 121,670 odd-weight subsets across W in {7, 9, 11, 13, 15, 17} and partition under all 72 Aut(K_{3,3})!
    x0_pks = [pk for _, pk in eng.X0_1]
    x0_idx = {pk: i for i, pk in enumerate(x0_pks)}
    aut_x0_perms = []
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
                aut_x0_perms.append([x0_idx[canon_pair((me(e1), me(e2)))] for e1, e2 in x0_pks])
    require(len(aut_x0_perms) == 72, "Expected 72 Aut(K_{3,3})")

    all_canon_orbits = []  # (W, rep_mask, orbit_size)
    tot_subsets = 0
    for W in (7, 9, 11, 13, 15, 17):
        seen_w = set()
        orbs_w = []
        for comb in itertools.combinations(range(18), W):
            m = 0
            for c in comb:
                m |= (1 << c)
            if m in seen_w:
                continue
            orb_members = set()
            for perm in aut_x0_perms:
                m2 = 0
                for c in comb:
                    m2 |= (1 << perm[c])
                orb_members.add(m2)
                seen_w.add(m2)
            orbs_w.append((min(orb_members), len(orb_members)))
        orbs_w.sort()
        exp_sub = math.comb(18, W)
        require(len(seen_w) == exp_sub and sum(sz for _, sz in orbs_w) == exp_sub,
                f"Bad W={W} orbit partition: {len(seen_w)} vs {exp_sub}")
        tot_subsets += exp_sub
        for rep_mask, sz in orbs_w:
            all_canon_orbits.append((W, rep_mask, sz))
    require(tot_subsets == 121670 and len(all_canon_orbits) == 1896,
            f"Bad total W>=7 partition: {tot_subsets} subsets, {len(all_canon_orbits)} orbits")

    cert_path = os.path.join(os.path.dirname(SCRIPT_DIR), "certificates", "k33n_x0ge7_all_certs.json.gz")
    if not os.path.exists(cert_path):
        cert_path = os.path.join(SCRIPT_DIR, "k33n_x0ge7_all_certs.json.gz")
    with gzip.open(cert_path, "rt", encoding="utf-8") as f:
        data = json.load(f)
    meta = data["meta"]
    DEN = meta["DEN"]
    A_DEN = meta["A_DEN"]
    V_DEN = meta["V_DEN"]
    base_den = A_DEN * V_DEN * V_DEN
    require(V_DEN >= 1 and DEN % base_den == 0 and DEN > 0,
            f"Bad DEN/A_DEN/V_DEN: {DEN}, {A_DEN}, {V_DEN}")

    pdiag_by_mask = {}
    for k, v in data["pdiag_map"].items():
        mk = int(k)
        require(mk not in pdiag_by_mask and isinstance(v, int), f"Bad pdiag_map key {k}")
        pdiag_by_mask[mk] = v
    pcI_by_mask = {}
    for rec in data["pcI_certs"]:
        mk = rec["rep_mask"]
        require(mk not in pcI_by_mask and mk not in pdiag_by_mask, f"Duplicate/overlapping rep_mask {mk}")
        pcI_by_mask[mk] = rec
    print(f"[2/4 PASS] Certified 2^28-state F_2 bijection (512-to-1, s6->s7, chk=0) & exact Aut(K_{{3,3}}) partition of all 121,670 W>=7 subsets into 1,896 canonical orbits in {time.time()-t2:.2f}s.", flush=True)

    # Step 3 & 4: Exhaustively verify ALL 1,896 canonical orbits!
    t3 = time.time()
    B1 = [s for s in range(1 << 19) if dist[s] <= 1]
    B2_only = [s for s in range(1 << 19) if dist[s] == 2]
    require(len(B1) == 31 and len(B2_only) == 435, f"Bad B1/B2_only sizes: {len(B1)}, {len(B2_only)}")

    cnt_ge3 = 0
    cnt_pdiag = 0
    cnt_pcI = 0
    tot_cs = 0
    tot_schur = 0
    tot_coset = 0
    tot_extra_core = 0
    seen_pdiag = set()
    seen_pcI = set()

    for W, rep_mask, orb_sz in all_canon_orbits:
        x0_set = [x0_pks[i] for i in range(18) if (rep_mask >> i) & 1]
        require(len(x0_set) == W, f"Bad x0_set len for W={W}, mask={rep_mask}")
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
        require(chk_h1 == 0, f"Orbit W={W} m={rep_mask} failed odd-parity check")

        sts_le2 = [(w, m) for w in range(3) for m in eng.by_w_syn[w][syn_h1]]
        if len(sts_le2) == 0:
            # Tier 0: min_x1 >= 3 => Delta <= 0 < 7 <= X_0!
            require(rep_mask not in pdiag_by_mask and rep_mask not in pcI_by_mask,
                    f"Inactive orbit W={W} m={rep_mask} unexpectedly has cert")
            cnt_ge3 += 1
            continue

        # Active orbit: enumerate ALL states with x_1 <= 3 in exact canonical order
        sts_raw = [(tuple((m >> b) & 1 for b in range(36)), w, m)
                   for w in range(4) for m in eng.by_w_syn[w][syn_h1]]
        sts_raw.sort(key=lambda t: t[0])
        x0_state = sts_raw[0][2]
        require((eval_mask(x0_state, eng.bit_chk6) ^ eval_mask(x0_state, eng.bit_chk7) ^ base_chk) == 0,
                f"Orbit W={W} m={rep_mask} base pair chk != 0")

        cur_syns = [(eval_mask(m, eng.bit_syn6), eval_mask(m, eng.bit_syn7)) for _, _, m in sts_raw]
        cur_x1 = [w for _, w, _ in sts_raw]

        if rep_mask in pdiag_by_mask:
            # Tier 1: Zero-matrix diagonal certificate P_diag = diag(3 - alpha d_u^2) > 0!
            seen_pdiag.add(rep_mask)
            cnt_pdiag += 1
            a_num = pdiag_by_mask[rep_mask]
            require(isinstance(a_num, int) and 7 * a_num > A_DEN,
                    f"Orbit W={W} m={rep_mask} pdiag alpha <= 1/7")

            nc = len(cur_syns)
            M = [[0] * nc for _ in range(nc)]
            for i in range(nc):
                s6i = cur_syns[i][0]
                for j in range(nc):
                    d_ij = dist[(s6i ^ cur_syns[j][1]) ^ base_syn]
                    if i == j:
                        require(d_ij >= 6, f"Orbit W={W} m={rep_mask} raw diag < 6")
                        M[i][i] = 6
                    else:
                        M[i][j] = 1 if d_ij < 1 else d_ij

            seen_r = {}
            u_rep = []
            cls_of = [0] * nc
            for i in range(nc):
                key = (tuple(M[i]), cur_x1[i])
                if key not in seen_r:
                    seen_r[key] = len(u_rep)
                    u_rep.append(i)
                cls_of[i] = seen_r[key]
            U = len(u_rep)
            Mu = [[M[u_rep[a]][u_rep[b]] for b in range(U)] for a in range(U)]
            for i in range(nc):
                ci = cls_of[i]
                for j in range(nc):
                    require(M[i][j] == Mu[ci][cls_of[j]], f"Orbit W={W} m={rep_mask} non-lossless dedup")

            s6_core_to_s7 = {}
            for s6, s7 in cur_syns:
                if s6 in s6_core_to_s7:
                    require(s6_core_to_s7[s6] == s7, f"Orbit W={W} m={rep_mask} inconsistent s7")
                else:
                    s6_core_to_s7[s6] = s7
                    require(dist[(s6 ^ s7) ^ base_syn] >= 6, f"Orbit W={W} m={rep_mask} self_dist < 6")
            s6_core_set = set(s6_core_to_s7.keys())
            s7b_u = [cur_syns[u_rep[u]][1] ^ base_syn for u in range(U)]
            d_lb = [3 - cur_x1[u_rep[u]] for u in range(U)]

            p_num = [3 * A_DEN - a_num * d_lb[u] * d_lb[u] for u in range(U)]
            for u in range(U):
                require(p_num[u] > 0, f"Orbit W={W} m={rep_mask} pdiag diag <= 0 at {u}")
                for w in range(u + 1, U):
                    require(A_DEN * (Mu[u][w] - 3) >= a_num * d_lb[u] * d_lb[w],
                            f"Orbit W={W} m={rep_mask} pdiag off-diag < 0 at ({u},{w})")
            p_lcm = math.lcm(*set(p_num))
            wt = [p_lcm // p_num[u] for u in range(U)]
            a_den_sq = A_DEN * A_DEN
            rhs_base = 4 * a_num * p_lcm

            w_by_s7b = {}
            for u in range(U):
                s7b = s7b_u[u]
                w_by_s7b[s7b] = w_by_s7b.get(s7b, 0) + wt[u]
            lhs_acc = {}
            for s7b, wsum in w_by_s7b.items():
                w4 = 4 * wsum
                for b in B1:
                    s = s7b ^ b
                    if s not in s6_core_set:
                        lhs_acc[s] = lhs_acc.get(s, 0) + w4
                for b in B2_only:
                    s = s7b ^ b
                    if s not in s6_core_set:
                        lhs_acc[s] = lhs_acc.get(s, 0) + wsum
            for s6, lhs in lhs_acc.items():
                lhs_s = a_den_sq * lhs
                if lhs_s >= rhs_base:
                    w_min = exact_min_x1(syn_h1, s6) - 3
                    tot_coset += 1
                    require(w_min >= 2 and lhs_s < rhs_base * w_min * w_min,
                            f"Orbit W={W} m={rep_mask} pdiag failed on s6={s6} (w_min={w_min})")
            continue

        # Tier 2: Exact-integer P_int - c_int * I > 0 + sparse CS / Schur certs + optional extra_core
        require(rep_mask in pcI_by_mask, f"Active orbit W={W} m={rep_mask} missing certificate")
        seen_pcI.add(rep_mask)
        cnt_pcI += 1
        rec = pcI_by_mask[rep_mask]
        require(rec["W"] == W, f"Orbit m={rep_mask} W mismatch: {rec['W']} != {W}")
        tag = f"W{W}_m{rep_mask}"

        extra_core = rec.get("extra_core", [])
        for ex_s6, ex_mx1 in extra_core:
            require(isinstance(ex_s6, int) and 0 <= ex_s6 < (1 << 19) and isinstance(ex_mx1, int) and ex_mx1 >= 4,
                    f"{tag} bad extra_core entry")
            actual_mx1 = exact_min_x1(syn_h1, ex_s6)
            tot_coset += 1
            require(actual_mx1 == ex_mx1, f"{tag} extra_core s6={ex_s6} min_x1={actual_mx1} != {ex_mx1}")
            ex_s7 = s6_to_s7(syn_h1, ex_s6)
            require(dist[(ex_s6 ^ ex_s7) ^ base_syn] >= 6, f"{tag} extra_core self_dist < 6")
            cur_syns.append((ex_s6, ex_s7))
            cur_x1.append(ex_mx1)
            tot_extra_core += 1

        nc = len(cur_syns)
        M = [[0] * nc for _ in range(nc)]
        for i in range(nc):
            s6i = cur_syns[i][0]
            for j in range(nc):
                d_ij = dist[(s6i ^ cur_syns[j][1]) ^ base_syn]
                if i == j:
                    require(d_ij >= 6, f"{tag} raw diag < 6")
                    M[i][i] = 6
                else:
                    M[i][j] = 1 if d_ij < 1 else d_ij

        seen_r = {}
        u_rep = []
        cls_of = [0] * nc
        for i in range(nc):
            key = (tuple(M[i]), cur_x1[i])
            if key not in seen_r:
                seen_r[key] = len(u_rep)
                u_rep.append(i)
            cls_of[i] = seen_r[key]
        U = len(u_rep)
        require(U == rec["U"], f"{tag} U mismatch: {U} != {rec['U']}")
        Mu = [[M[u_rep[a]][u_rep[b]] for b in range(U)] for a in range(U)]
        for i in range(nc):
            ci = cls_of[i]
            for j in range(nc):
                require(M[i][j] == Mu[ci][cls_of[j]], f"{tag} non-lossless dedup")

        s6_core_to_s7 = {}
        for s6, s7 in cur_syns:
            if s6 in s6_core_to_s7:
                require(s6_core_to_s7[s6] == s7, f"{tag} inconsistent s7")
            else:
                s6_core_to_s7[s6] = s7
                require(dist[(s6 ^ s7) ^ base_syn] >= 6, f"{tag} self_dist < 6 on S_core")
        s6_core_set = set(s6_core_to_s7.keys())
        s7b_u = [cur_syns[u_rep[u]][1] ^ base_syn for u in range(U)]
        d_lb = [3 - cur_x1[u_rep[u]] for u in range(U)]

        a_num = rec["alpha_num"]
        c_int = rec["c_int"]
        require(isinstance(a_num, int) and 7 * a_num > A_DEN, f"{tag} alpha <= 1/7")
        require(isinstance(c_int, int) and c_int >= 0, f"{tag} bad c_int")
        v_num = rec.get("v_num", [V_DEN * d for d in d_lb])
        require(len(v_num) == U, f"{tag} bad v_num len")
        for u in range(U):
            require(isinstance(v_num[u], int) and v_num[u] >= V_DEN * d_lb[u],
                    f"{tag} v_num[{u}]={v_num[u]} < {V_DEN * d_lb[u]}")

        N_triu = rec["N_base_triu"]
        require(len(N_triu) == U * (U + 1) // 2, f"{tag} bad N_base_triu len")
        scale_v = (DEN // base_den) * a_num
        P_int = [[0] * U for _ in range(U)]
        pos = 0
        for i in range(U):
            for j in range(i, U):
                nij = N_triu[pos]
                pos += 1
                require(isinstance(nij, int) and nij >= 0, f"{tag} negative N_base")
                pij = DEN * (Mu[i][j] - 3) - scale_v * v_num[i] * v_num[j] - nij
                P_int[i][j] = P_int[j][i] = pij

        P_rem = [[P_int[i][j] - (c_int if i == j else 0) for j in range(U)] for i in range(U)]
        verify_exact_int_spd(P_rem, f"{tag}_base")

        # Exact inverted accumulator of ||a_+(s6)||_2^2 across ALL non-Rule-0 syndromes s6 not in s6_core_set!
        cnt_by_s7b = {}
        for s7b in s7b_u:
            cnt_by_s7b[s7b] = cnt_by_s7b.get(s7b, 0) + 1
        n2_acc = {}
        for s7b, cnt in cnt_by_s7b.items():
            c4 = 4 * cnt
            for b in B1:
                s = s7b ^ b
                if s not in s6_core_set:
                    n2_acc[s] = n2_acc.get(s, 0) + c4
            for b in B2_only:
                s = s7b ^ b
                if s not in s6_core_set:
                    n2_acc[s] = n2_acc.get(s, 0) + cnt

        cs_certs = rec["cs_certs"]
        cs_thresholds = []
        cs_wreqs = []
        for ci, entry in enumerate(cs_certs):
            D_z, w_req, nz = entry
            require(isinstance(D_z, int) and D_z > 0 and isinstance(w_req, int) and w_req >= 1 and len(nz) > 0,
                    f"{tag} bad CS {ci}")
            w_int = [0] * U
            for idx, val in nz:
                require(isinstance(idx, int) and 0 <= idx < U and isinstance(val, int), f"{tag} bad nz in CS {ci}")
                Prow = P_int[idx]
                for u in range(U):
                    w_int[u] += val * Prow[u]
            lam_num = sum(val * w_int[idx] for idx, val in nz)
            lam_den = DEN * D_z * D_z
            require(lam_num >= 0 and lam_num * A_DEN < 4 * a_num * (w_req * w_req) * lam_den,
                    f"{tag} CS {ci} Lam >= 4*alpha*w_req^2")
            scale = DEN * D_z
            th = []
            for u in range(U):
                need_m = 3 - (w_int[u] // scale)
                if need_m >= 2:
                    th.append((u, need_m))
            cs_thresholds.append(th)
            cs_wreqs.append(w_req)
        cs_map = {s: ci for s, ci in rec["cs_map"]}

        schur_certs = rec["schur_certs"]
        schur_set = set()
        for si, sc in enumerate(schur_certs):
            s0 = sc["s6"]
            w_req = sc["w_req"]
            a_s_num = sc["alpha_num"]
            Lam_int = sc["Lam_int"]
            w_int = sc["w_int"]
            N_s_triu = sc["N_int_triu"]
            require(s0 in n2_acc and s0 not in schur_set, f"{tag} bad schur s6={s0}")
            schur_set.add(s0)
            require(isinstance(a_s_num, int) and 7 * a_s_num > A_DEN, f"{tag} schur alpha <= 1/7")
            require(isinstance(w_req, int) and w_req >= 1, f"{tag} bad schur w_req")
            if w_req >= 2:
                mx1 = exact_min_x1(syn_h1, s0)
                tot_coset += 1
                require(mx1 >= w_req + 3, f"{tag} schur s6={s0} min_x1={mx1} < {w_req+3}")
            require(Lam_int * A_DEN < 4 * a_s_num * (w_req * w_req) * DEN, f"{tag} schur Lam too large")
            require(len(w_int) == U and len(N_s_triu) == U * (U + 1) // 2, f"{tag} schur dims")
            for u in range(U):
                du = dist[s0 ^ s7b_u[u]]
                au = 3 - (1 if du < 1 else du)
                require(isinstance(w_int[u], int) and w_int[u] >= DEN * au, f"{tag} schur w < DEN*a")
            scale_vs = (DEN // base_den) * a_s_num
            M_big = [[0] * (U + 1) for _ in range(U + 1)]
            pos = 0
            for i in range(U):
                for j in range(i, U):
                    nij = N_s_triu[pos]
                    pos += 1
                    require(isinstance(nij, int) and nij >= 0, f"{tag} schur N < 0")
                    pij = DEN * (Mu[i][j] - 3) - scale_vs * v_num[i] * v_num[j] - nij
                    M_big[i][j] = M_big[j][i] = pij
            for u in range(U):
                M_big[u][U] = M_big[U][u] = w_int[u]
            M_big[U][U] = Lam_int
            verify_exact_int_spd(M_big, f"{tag}_schur_{si}")

        norm_rhs_base = 4 * a_num * c_int
        norm_lhs_scale = A_DEN * DEN
        for s6, n2 in n2_acc.items():
            w_min_cached = None
            if c_int > 0:
                lhs_n = n2 * norm_lhs_scale
                if lhs_n < norm_rhs_base:
                    continue
                w_min_cached = exact_min_x1(syn_h1, s6) - 3
                tot_coset += 1
                if lhs_n < norm_rhs_base * w_min_cached * w_min_cached:
                    continue
            if s6 in schur_set:
                continue
            require(s6 in cs_map, f"{tag} uncovered residual s6={s6}")
            ci = cs_map[s6]
            wr = cs_wreqs[ci]
            if wr >= 2:
                if w_min_cached is None:
                    w_min_cached = exact_min_x1(syn_h1, s6) - 3
                    tot_coset += 1
                require(w_min_cached >= wr, f"{tag} CS s6={s6} w_min={w_min_cached} < {wr}")
            for u, need_m in cs_thresholds[ci]:
                du = dist[s6 ^ s7b_u[u]]
                mu = 1 if du < 1 else du
                require(mu >= need_m, f"{tag} CS {ci} failed on s6={s6}, u={u}")

        tot_cs += len(cs_certs)
        tot_schur += len(schur_certs)

    require(cnt_ge3 + cnt_pdiag + cnt_pcI == 1896, "Did not process all 1,896 orbits")
    require(len(seen_pdiag) == len(pdiag_by_mask) and len(seen_pcI) == len(pcI_by_mask),
            "Unused certificates in JSON")
    print(f"[3/4 PASS] Verified ALL 1,896 W>=7 orbits: {cnt_ge3} min_x1>=3 (1-line) + {cnt_pdiag} zero-matrix pdiag + {cnt_pcI} p_cI ({tot_cs} CS + {tot_schur} Schur certs, {tot_extra_core} extra_core, {tot_coset:,} 512-coset checks) in {time.time()-t3:.2f}s.", flush=True)
    print(f"[4/4 PASS] All 1,896 W>=7 orbits (121,670 subsets x 524,288 syndromes) exhausted with 100% exact-integer acceptance checks!", flush=True)
    print(f"Q.E.D.!! Under iocr(K_{{3,3,2r-1}})>=H(3,3,2r-1), iocr(K_{{3,3,2r-2}})>=H(3,3,2r-2), iocr(K_{{6,2r}})>=Z(6,2r), iocr(K_{{6,3}})>=6, and Lemma Q: certified iocr(D) >= H(3, 3, 2r) = 6r^2 + 1 for EVERY even n = 2r >= 4 and EVERY drawing with odd X_0 in {{7,9,11,13,15,17}} and ARBITRARY x_1 >= 0 in {time.time()-t_all:.2f}s total!", flush=True)


if __name__ == "__main__":
    main()
