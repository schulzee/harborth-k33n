r"""Standalone, zero-dependency, pure-Python stdlib verifier for Lemma 4.1 (M56):
All-n K_{3,3,n} Exact iocr Copositivity for X_0 = 1, x_1 in {2, 3}^n.

Lemma 4.1 (All-n Exact iocr Copositivity for X_0 = 1, x_1 in {2, 3}^n):
  Let n >= 1, and let D be any drawing of K_{3,3,n} with:
    (i)   X_0 = 1 (the unique independent K_{3,3} edge pair with odd crossing parity,
          pinned WLOG by Aut(K_{3,3}) transitivity to ((1, 4), (2, 5))),
    (ii)  x_2(u, v) >= 1 for all pairs {u, v} subset C (automatically forced by Lemma 2.4
          for n >= 3 whenever iocr(D) < H(3, 3, n) and iocr(K_{3,3,n-2}) >= H(3, 3, n-2)),
    (iii) x_1(c) in {2, 3} for every c in C (letting k_2 = |{c in C : x_1(c) = 2}|).
  Then:
      X_2 >= (3 n^2 - 6 n) / 2 + n^2 / 200 + (3 / 10) k_2^2.
  Consequently:
    (1) For EVERY even n = 2r >= 2 and every k_2 >= 0, iocr(D) >= H(3, 3, 2r) = 6 r^2 + 1.
    (2) For EVERY odd n = 2r + 1 >= 23 and every k_2 >= 0, iocr(D) >= H(3, 3, 2r + 1).

Verification (100% pure Python stdlib ONLY; ZERO pysat/SAT, ZERO numpy, ZERO assert,
ZERO temporary files, ZERO floating-point trust, passes `python3 -O -W error`):
  1. Self-certifies the raw F_2 Tutte-Wu parity-check systems for K_{3,3,1} (45 + 9 = 54) and
     K_{3,3,2} (84 + 36 = 120) plus the exact 2^19 = 524,288-syndrome shortest-path table
     over the 30 X_2 generators.
  2. Exhaustively enumerates all exact Z_2 iocr K_{3,3,1} states with pinned X_0 = ((1,4),(2,5))
     and x_1 <= 3 (0 at x_1 = 0, 0 at x_1 = 1, 8 at x_1 = 2, 48 at x_1 = 3; total 56 states)
     and computes their exact raw 56 x 56 K_{3,3,2} pair-crossing matrix M_raw (verifying
     min diag(M_raw) >= 6 and all 17 zero-on-X_2 compatibility checks == 0).
  3. Verifies the exact bijection PERM_M56 matching M_pure (clipped to diag 6, off-diag max(1, M_raw))
     entry-for-entry onto M1_clip in k33n_m56_cert.json while preserving the S_2 block (indices 0..7).
  4. Verifies N_int >= 0 entrywise and certifies
       P_int = 10000 * M1_clip - 30100 * J - 6000 * 1_{S2} 1_{S2}^T - N_int > 0
     via exact fractions.Fraction LDL^T decomposition (all 56/56 pivots strictly positive).
  5. Certifies the final algebraic inequalities in exact Fraction arithmetic.
"""

import itertools
import json
import os
import time
from fractions import Fraction

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))

# Explicit bijection PERM_M56[i_cert] = i_canon mapping k33n_m56_cert.json's ordering
# onto the canonically sorted pure-Python enumeration of the 56 K_{3,3,1} states.
# Verified exhaustively below (bijection, S_2 preservation, and all 56x56 matrix entries).
PERM_M56 = [
    6, 1, 0, 5, 2, 4, 7, 3,
    39, 36, 38, 33, 19, 18, 37, 32,
    25, 35, 34, 24, 28, 16, 29, 26,
    31, 17, 23, 21, 22, 30, 27, 20,
    46, 42, 54, 10, 14, 50, 11, 55,
    51, 15, 43, 47, 53, 44, 45, 41,
    49, 9, 40, 48, 13, 8, 12, 52,
]


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def canon_pair(p):
    e1 = tuple(sorted(p[0]))
    e2 = tuple(sorted(p[1]))
    return (e1, e2) if e1 < e2 else (e2, e1)


# =============================================================================
# Pure-Python Tutte-Wu F_2 Engine (K_{3,3,1} + K_{3,3,2})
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
        e = edges[a]
        for b in range(a + 1, len(edges)):
            f = edges[b]
            if e[0] == f[0] or e[0] == f[1] or e[1] == f[0] or e[1] == f[1]:
                continue
            x = (orient(pts[e[0]], pts[e[1]], pts[f[0]]) != orient(pts[e[0]], pts[e[1]], pts[f[1]])) and \
                (orient(pts[f[0]], pts[f[1]], pts[e[0]]) != orient(pts[f[0]], pts[f[1]], pts[e[1]]))
            pairs.append((a, b))
            r0.append(1 if x else 0)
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
                if e[0] == f[0] or e[0] == f[1] or e[1] == f[0] or e[1] == f[1]:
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
        cls1, V1, edges1 = graph((3, 3, 1))
        pairs1, r01 = base_vector((3, 3, 1), edges1)
        free1, cols1, _ = gauge(V1, edges1, pairs1)
        P1 = len(pairs1)
        require(P1 == 54, f"Expected 54 K_{{3,3,1}} pairs, got {P1}")
        G1_rows = [cols1[k] for k in free1]
        rk1, _, H1 = f2_rref_and_nullspace(G1_rows, P1)
        require(rk1 == 45 and len(H1) == 9 and rk1 + len(H1) == P1, "Bad K_{3,3,1} ranks")
        for g in cols1.values():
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
        self.x1_syn = [self.h1_syn_col[pi] for pi, _ in self.X1_1]

        # K_{3,3,2} parity-check system & exact 524,288-syndrome BFS
        cls2, V2, edges2 = graph((3, 3, 2))
        pairs2, r02 = base_vector((3, 3, 2), edges2)
        free2, cols2, _ = gauge(V2, edges2, pairs2)
        P2 = len(pairs2)
        require(P2 == 120, f"Expected 120 K_{{3,3,2}} pairs, got {P2}")
        G2_rows = [cols2[k] for k in free2]
        rk2, _, H2 = f2_rref_and_nullspace(G2_rows, P2)
        require(rk2 == 84 and len(H2) == 36 and rk2 + len(H2) == P2, "Bad K_{3,3,2} ranks")
        for g in cols2.values():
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

        gens = [self.syn_col[pi] for pi in self.X2_2]
        dist = bytearray([255]) * (1 << 19)
        dist[0] = 0
        frontier = [0]
        step = 0
        reached = 1
        while frontier:
            step += 1
            nxt = []
            for s in frontier:
                for g in gens:
                    ns = s ^ g
                    if dist[ns] == 255:
                        dist[ns] = step
                        nxt.append(ns)
                        reached += 1
            frontier = nxt
        require(reached == (1 << 19), f"BFS reached {reached} != 524288")
        self.dist = dist

    def enumerate_states(self, pin_keys, max_x1=3):
        pin_syn = self.r01_syn
        pin_chk = self.r01_chk
        for pk in pin_keys:
            pi = self.p1_by_key[canon_pair(pk)]
            pin_syn ^= self.h1_syn_col[pi]
            pin_chk ^= self.h1_chk_col[pi]
        require(pin_chk == 0, "Pin fails K_{3,3} odd-parity check")

        x1_syn = self.x1_syn
        out = []
        for w in range(max_x1 + 1):
            for comb in itertools.combinations(range(36), w):
                s = 0
                for idx in comb:
                    s ^= x1_syn[idx]
                if s == pin_syn:
                    out.append((w, comb))
        out.sort()
        return out

    def pair_matrix(self, pin_keys, combs):
        base_syn = self.r0_syn
        base_chk = self.r0_chk
        for pk in pin_keys:
            pi = self.p2_by_key[canon_pair(pk)]
            base_syn ^= self.syn_col[pi]
            base_chk ^= self.chk_col[pi]

        n = len(combs)
        s6 = [0] * n
        c6 = [0] * n
        s7 = [0] * n
        c7 = [0] * n
        bs6, bc6, bs7, bc7 = self.bit_syn6, self.bit_chk6, self.bit_syn7, self.bit_chk7
        for i, comb in enumerate(combs):
            a6 = b6 = a7 = b7 = 0
            for idx in comb:
                a6 ^= bs6[idx]
                b6 ^= bc6[idx]
                a7 ^= bs7[idx]
                b7 ^= bc7[idx]
            s6[i], c6[i], s7[i], c7[i] = a6, b6, a7, b7

        dist = self.dist
        M = [[0] * n for _ in range(n)]
        for i in range(n):
            si6 = base_syn ^ s6[i]
            ci6 = base_chk ^ c6[i]
            Mi = M[i]
            for j in range(i, n):
                require((ci6 ^ c7[j]) == 0, f"Inconsistent K_{{3,3,2}} check bits at ({i}, {j})")
                v = dist[si6 ^ s7[j]]
                Mi[j] = v
                M[j][i] = v
        return M


def main():
    t0 = time.time()
    cert_path = os.path.join(os.path.dirname(SCRIPT_DIR), "certificates", "k33n_m56_cert.json")
    if not os.path.exists(cert_path):
        cert_path = os.path.join(SCRIPT_DIR, "k33n_m56_cert.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    N = cert["N"]
    DEN = cert["DEN"]
    c_J = cert["c_J_num"]
    alpha_S2 = cert["alpha_S2_num"]
    M1_clip = cert["M1_clip"]
    N_upper = cert["N_int_upper"]
    require(N == 56 and DEN == 10000 and c_J == 30100 and alpha_S2 == 6000,
            "Unexpected certificate constants in k33n_m56_cert.json")

    # 1. Pure-Python exhaustive enumeration of all 56 exact K_{3,3,1} states with x_1 <= 3
    eng = ExactF2Engine()
    pin = [canon_pair(((1, 4), (2, 5)))]
    states = eng.enumerate_states(pin, max_x1=3)
    w_counts = {w: sum(1 for sw, _ in states if sw == w) for w in range(4)}
    require(w_counts == {0: 0, 1: 0, 2: 8, 3: 48} and len(states) == 56,
            f"Unexpected K_{{3,3,1}} weight counts: {w_counts}")
    print(f"[1/4 PASS] Pure-Python F_2 engine enumerated all 56 exact K_{{3,3,1}} states "
          f"(x_1=0:0, x_1=1:0, x_1=2:8, x_1=3:48) in {time.time()-t0:.2f}s.", flush=True)

    # 2. Exact K_{3,3,2} pair matrix and bijection check against k33n_m56_cert.json
    t1 = time.time()
    M_raw = eng.pair_matrix(pin, [comb for _, comb in states])
    min_diag = min(M_raw[i][i] for i in range(N))
    require(min_diag >= 6, f"Unexpected raw diagonal minimum < 6: {min_diag}")
    M_pure = [[6 if i == j else max(1, M_raw[i][j]) for j in range(N)] for i in range(N)]

    require(len(PERM_M56) == N and sorted(PERM_M56) == list(range(N)), "PERM_M56 is not a bijection")
    for i in range(8):
        require(states[PERM_M56[i]][0] == 2, f"PERM_M56[{i}] does not map into S_2")
    for i in range(8, N):
        require(states[PERM_M56[i]][0] == 3, f"PERM_M56[{i}] does not map into S_3")

    for i in range(N):
        require(M1_clip[i][i] == 6, f"Expected diag 6 at {i}, got {M1_clip[i][i]}")
        for j in range(N):
            val = M1_clip[i][j]
            require(isinstance(val, int) and val >= 1, "Invalid M1_clip entry")
            require(val == M1_clip[j][i], "M1_clip not symmetric")
            require(M_pure[PERM_M56[i]][PERM_M56[j]] == val,
                    f"Exact M_pure vs M1_clip mismatch at ({i}, {j})")
    print(f"[2/4 PASS] Verified exact 56x56 K_{{3,3,2}} pair matrix (raw min diag={min_diag}) and "
          f"S_2-preserving bijection to k33n_m56_cert.json in {time.time()-t1:.3f}s.", flush=True)

    # 3. Exact rational LDL^T verification (ZERO floating-point arithmetic!)
    t2 = time.time()
    N_int = [[0] * N for _ in range(N)]
    for i in range(N):
        require(len(N_upper[i]) == N - i, f"Bad N_upper row {i}")
        for off, val in enumerate(N_upper[i]):
            require(isinstance(val, int) and val >= 0, f"Negative or non-int N_int at ({i}, {i+off})")
            N_int[i][i + off] = N_int[i + off][i] = val

    P_fr = [[None] * N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            a_ij = DEN * M1_clip[i][j] - c_J - (alpha_S2 if (i < 8 and j < 8) else 0)
            P_fr[i][j] = Fraction(a_ij - N_int[i][j])

    min_piv = None
    for k in range(N):
        piv = P_fr[k][k]
        require(piv > 0, f"Non-positive exact LDL^T pivot at k={k}: {piv}")
        if min_piv is None or piv < min_piv:
            min_piv = piv
        for i in range(k + 1, N):
            if P_fr[k][i] == 0:
                continue
            fac = P_fr[k][i] / piv
            for j in range(i, N):
                P_fr[i][j] -= fac * P_fr[k][j]

    print(f"[3/4 PASS] Exact rational LDL^T verified all 56/56 pivots STRICTLY POSITIVE in "
          f"{time.time()-t2:.3f}s (min pivot / DEN = {float(min_piv)/DEN:.6f}).", flush=True)

    # 4. Exact Fraction verification of the concluding scalar inequalities:
    # min_{k in Z_{>=0}} ((3/10) k^2 - k) = -4/5 (at k = 2; for k >= 4, 3k^2 - 10k >= 8 > 0).
    min_fk = min(Fraction(3, 10) * k * k - k for k in range(5))
    require(min_fk == Fraction(-4, 5), f"Unexpected min_fk: {min_fk}")
    # Even n >= 2: excess over H(3,3,2r) = (3/2)n^2 + 1 is >= n^2/200 - 4/5 >= 4/200 - 4/5 = -39/50 > -1
    require(Fraction(4, 200) + min_fk > Fraction(-1), "Even-n integrality margin failed")
    # Odd n >= 23: excess over H(3,3,2r+1) = (3/2)n^2 + 3/2 is >= 23^2/200 - 1/2 - 4/5 = 269/200 > 0
    require(Fraction(23 * 23, 200) - Fraction(1, 2) + min_fk > Fraction(0), "Odd-n>=23 margin failed")
    print(f"[4/4 PASS] Exact rational scalar bounds certified (even n>=2: > -1, odd n>=23: > 0).", flush=True)
    print(f"Q.E.D.!! Lemma 4.1 (M56) certified 100% SAT-free in {time.time()-t0:.2f}s total.", flush=True)


if __name__ == "__main__":
    main()
