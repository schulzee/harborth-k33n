r"""Standalone, zero-dependency, exact-integer verifier for the All-n (Even AND Odd)
K_{3,3,n} X_0 = 1 M120 Copositivity & Shifted Integer-Cut SOS Theorem.

Theorem (All-n Exact iocr Theorem for X_0 = 1 on M120, and Full All-n Closure for X_0 = 1, x_1 <= 5):
  Let n >= 1 be ANY positive integer (EVEN OR ODD), and let D be ANY drawing of K_{3,3,n} with:
    (i)   X_0 = 1 (the unique K_{3,3} crossing, pinned WLOG to ((1,4),(2,5)) via Aut(K_{3,3})),
    (ii)  x_2(u, v) >= 1 for all pairs {u, v} subset C (automatically forced by Lemma 2.4 for n >= 3
          whenever iocr(D) < H(3, 3, n), iocr(K_{3,3,n-2}) >= H(3, 3, n-2), iocr(K_{6,3}) >= 6, and
          Lemma Q; for n = 1, X_0 = 1 forces x_1(c) >= 2 so iocr(D) >= 3 = H(3, 3, 1); for n = 2,
          X_0 = 1 and Lemma Q [x_1(u) + x_1(v) + x_2(u, v) >= 6] directly give iocr(D) >= 7 = H(3, 3, 2)),
    (iii) every vertex c in C lies in S_2 u S_{3,01} u S_{3,10} u S_{4,11} (152 exact Z_2 iocr
          K_{3,3,1} states: 8 in S_2, 24 in S_{3,01}, 24 in S_{3,10}, 96 in S_{4,11}).
  Then (with NO induction on n and NO external K_{6,n} lower bound required):
      iocr(D) >= H(3, 3, n) = ceil(3 n^2 / 2) + 1   for EVERY n >= 1 (even and odd).

  Corollary (Full All-n Closure for X_0 = 1, x_1 <= 5 — BOTH Even and Odd n >= 1):
    Combined with the M1460 certificate cert_P1 verified by verify_k33n_x01_alln_allx1.py (which
    proves y^T (M1460 - 3 J) y >= (9/20) (v^T y)^2 with v^T y >= Delta + (27/20)(k_{4,00} + k_5)
    for all 1,960 states with x_1 <= 5), EVERY drawing D of K_{3,3,n} with n >= 1 (EVEN OR ODD),
    X_0 = 1, x_2(u, v) >= 1, and x_1(c) <= 5 for all c in C satisfies iocr(D) >= H(3, 3, n):
      - Even n = 2r >= 2: closed by verify_k33n_x01_alln_allx1.py (and Part 1 below on M120).
      - Odd  n = 2r + 1 >= 1: 2(iocr(D) - H(3, 3, 2r+1)) >= y^T(M_{1,clip} - 3 J)y - 2 Delta - 1
        is an even integer, so iocr(D) >= H(3, 3, 2r+1) holds whenever y^T(M_{1,clip} - 3 J)y > 2 Delta - 1.
          * Delta <= 0: M1460 gives >= 0 > -1 >= 2 Delta - 1.
          * Delta >= 4: M1460 gives >= (9/20) Delta^2 > 2 Delta - 1 (since 9 Delta^2 - 40 Delta + 20 >= 4 > 0).
          * Delta in {1, 2, 3} and k_{4,00} + k_5 >= 1: M1460 gives >= (9/20)(Delta + 27/20)^2 > 2 Delta - 1
            (at Delta = 1, 2, 3: 19881/8000 > 1, 40401/8000 > 3, 68121/8000 > 5).
          * Delta in {1, 2, 3} and k_{4,00} + k_5 == 0: every vertex lies in M120, closed below!

Proof structure on M120 (100% exact Python integers, zero numpy, zero SAT, zero third-party imports,
zero assert statements, passes python3 -O):
  Let x in Z_{>= 0}^{152} be the state multiplicity vector across all 152 exact Z_2 iocr K_{3,3,1}
  states in S_2 u S_{3,01} u S_{3,10} u S_{4,11}. Lossless row deduplication partitions these 152
  states into U = 120 identical-row classes, with x_1(i) (and hence d_u = 3 - x_1(i) in {+1, 0, -1})
  verified constant on every class u. Defining the aggregated multiplicity vector y in Z_{>= 0}^{120}
  by y_u = sum_{i in class u} x_i gives 1^T y = n, d^T y = Delta, and y^T M120 y = x^T M_{1,clip} x
  identically. Let A = M120 - 3 J.

  Part 1 (Upgraded Homogeneous Copositivity on M120 at alpha = 3/5):
    Certifies DEN * (A - (3/5) v v^T) = P_0 + N_0 in exact integers (DEN = 10000, v = v_num / 20),
    with v_u >= d_u for all u, v^T 1_{Q_m} = 0 and P_0 1_{Q_m} = 0 on the 4 disjoint Harborth quads
    Q_0..Q_3, N_0 >= 0 entrywise, and P_0[F, F] > 0 (116 x 116) via exact integer Bareiss Sylvester's
    criterion. Consequently y^T A y >= (3/5) (v^T y)^2:
      - Closes ALL even n >= 2: for Delta <= 0, y^T A y >= 0 gives q - 2 Delta >= 0 > -2;
        for Delta > 0, v^T y >= Delta > 0 gives (3/5) Delta^2 - 2 Delta >= -5/3 > -2.
      - Closes ALL odd n >= 1 with Delta <= 0 (0 > -1 >= 2 Delta - 1) OR Delta >= 3
        ((3/5) Delta^2 > 2 Delta - 1 since 3 Delta^2 - 10 Delta + 5 >= 2 > 0 for Delta >= 3).

  Part 2 (Monotone Quad Reduction & Exact Z_2 x Z_2 Symmetry on (M120, d)):
    Verifies directly in exact integers that for all m in {0, 1, 2, 3} and all u in {0, ..., 119}:
        (A 1_{Q_m})_u = sum_{w in Q_m} (M120[u, w] - 3) >= 0    and    d^T 1_{Q_m} = 0.
    Writing y = y_tilde + sum_{m=0}^3 c_m 1_{Q_m} with c_m = min_{u in Q_m} y_u in Z_{>= 0}, we get
    y_tilde in Z_{>= 0}^{120} with d^T y_tilde = Delta, min_{u in Q_m} y_tilde_u = 0 for all m, and
        y^T A y = y_tilde^T A y_tilde + 2 sum_m c_m y_tilde^T (A 1_{Q_m})
                  + sum_{m,m'} c_m c_{m'} 1_{Q_m}^T A 1_{Q_{m'}} >= y_tilde^T A y_tilde.
    - If Delta == 1: d^T y_tilde = 1 forces y_tilde = e_i + z for some i in S_2 (7 states), z in Z_{>= 0}^{120},
      d^T z = 0; if i in Q_m, min_{u in Q_m} y_tilde_u = 0 forces z_{u_0} = 0 for some u_0 in Q_m \ {i}.
      This yields 3 + 4 * 3 = 15 cases, verified to partition into 5 orbits under the 4 exact matrix
      automorphisms perms120 of (M120, d).
    - If Delta == 2: d^T y_tilde = 2 forces y_tilde = e_i + e_j + z for some i <= j in S_2, z in Z_{>= 0}^{120},
      d^T z = 0, with z_{u_0} = 0 (u_0 in Q_m \ {i}) whenever i in Q_m, and z_{u_1} = 0 (u_1 in Q_{m'} \ {j})
      whenever j in Q_{m'} with j != i. This yields 6 + 48 + 54 = 108 cases, verified to partition into
      34 orbits under perms120.

  Part 3 (Exact-Integer Shifted Inhomogeneous SOS + Integer-Cut Certificates for All 39 Orbits):
    For each of the 5 Delta = 1 orbits (T = 1, B_num / DEN = 51/50 > 1) and all 34 Delta = 2 orbits
    (T = 3, B_num / DEN = 151/50 > 3), restricting to the k = 120 - |Z_0| unzeroed coordinates and
    forming the lifted (k + 1) x (k + 1) matrix H_0 = [[y_0^T A y_0, (A y_0)_k^T], [(A y_0)_k, A_k]]
    and d_ext = [0; d_k], the verifier checks in exact integers:
        DEN * H_0 - B_num * E_{00} = P_int + N_int + (w_int d_ext^T + d_ext w_int^T)
                                     + sum_{u=1}^k c_int[u] (2 e_u e_u^T - e_0 e_u^T - e_u e_0^T),
    where B_num > T * DEN, c_int >= 0, N_int >= 0 entrywise, P_int q_m = 0 on every surviving quad
    q_m, and P_int[F, F] > 0 via exact integer Bareiss Sylvester's criterion. Evaluating at
    x_lift = [1; z] for ANY z in Z_{>= 0}^k with d_k^T z = 0 gives:
        DEN * (y_0 + z)^T A (y_0 + z)
          = B_num + x_lift^T P_int x_lift + x_lift^T N_int x_lift
            + 2 (w_int^T x_lift)(d_k^T z) + 2 sum_{u=1}^k c_int[u] z_u (z_u - 1)
          >= B_num > T * DEN,
    since z_u in Z_{>= 0} implies z_u (z_u - 1) >= 0 and d_k^T z = 0!
    Hence y^T A y >= y_tilde^T A y_tilde > 1 (Delta = 1) and > 3 (Delta = 2), closing ALL odd n >= 1!
"""
import gzip
import itertools
import json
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
# Pure-Python Tutte-Wu F_2 Base Vector, Gauge System, and Exact Engine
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
    """Self-certifying pure-Python exact F_2 Tutte-Wu engine for K_{3,3,1} (x_1 <= 4) and K_{3,3,2}."""

    def __init__(self):
        cls1, V1, edges1 = graph((3, 3, 1))
        pairs1, r01 = base_vector((3, 3, 1), edges1)
        free1, cols1, _ = gauge(V1, edges1, pairs1)
        P1 = len(pairs1)
        require(P1 == 54, f"Expected 54 K_{{3,3,1}} pairs, got {P1}")
        G1_rows = [cols1[k] for k in free1]
        rk1, _, H1 = f2_rref_and_nullspace(G1_rows, P1)
        require(rk1 == 45 and len(H1) == 9 and rk1 + len(H1) == P1, f"Bad K_{{3,3,1}} ranks")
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
        self.x1_syn = [self.h1_syn_col[pi] for pi, _ in self.X1_1]
        self.x1_keys = [pk for _, pk in self.X1_1]

        # K_{3,3,2} parity-check system & exact 524,288-syndrome shortest-path BFS
        cls2, V2, edges2 = graph((3, 3, 2))
        pairs2, r02 = base_vector((3, 3, 2), edges2)
        free2, cols2, _ = gauge(V2, edges2, pairs2)
        P2 = len(pairs2)
        require(P2 == 120, f"Expected 120 K_{{3,3,2}} pairs, got {P2}")
        G2_rows = [cols2[k] for k in free2]
        rk2, _, H2 = f2_rref_and_nullspace(G2_rows, P2)
        require(rk2 == 84 and len(H2) == 36 and rk2 + len(H2) == P2, "Bad K_{3,3,2} ranks")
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

        # Exact BFS over 2^19 = 524,288 syndromes with the 30 X_2 generators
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

    def enumerate_states(self, pin_keys, max_x1=4):
        pin_syn = self.r01_syn
        pin_chk = self.r01_chk
        for pk in pin_keys:
            pi = self.p1_by_key[canon_pair(pk)]
            pin_syn ^= self.h1_syn_col[pi]
            pin_chk ^= self.h1_chk_col[pi]
        require(pin_chk == 0, "Pin fails K_{3,3} odd-parity check")

        # Meet-in-the-middle exact enumeration over all 36 X_1 bits up to weight max_x1
        x1_syn = self.x1_syn
        x1_keys = self.x1_keys
        out = []
        for w in range(max_x1 + 1):
            for comb in itertools.combinations(range(36), w):
                s = 0
                for idx in comb:
                    s ^= x1_syn[idx]
                if s == pin_syn:
                    sset = frozenset(x1_keys[idx] for idx in comb)
                    out.append((w, comb, sset))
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
        bs6 = self.bit_syn6
        bc6 = self.bit_chk6
        bs7 = self.bit_syn7
        bc7 = self.bit_chk7
        for i, comb in enumerate(combs):
            a6 = b6 = a7 = b7 = 0
            for idx in comb:
                a6 ^= bs6[idx]
                b6 ^= bc6[idx]
                a7 ^= bs7[idx]
                b7 ^= bc7[idx]
            s6[i] = a6
            c6[i] = b6
            s7[i] = a7
            c7[i] = b7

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


def parity_tags(sset):
    p_b3 = 0
    p_a0 = 0
    for (e1, e2) in sset:
        for ea, eb in ((e1, e2), (e2, e1)):
            if ea[1] == 3 and eb[1] == 6 and eb[0] in (0, 1, 2) and eb[0] != ea[0]:
                p_b3 ^= 1
            if ea[0] == 0 and ea[1] in (3, 4, 5) and eb[1] == 6 and eb[0] in (3, 4, 5) and eb[0] != ea[1]:
                p_a0 ^= 1
    return (0 if p_b3 == 1 else 1), (0 if p_a0 == 1 else 1)


def bareiss_spd_verify(P_rows, label):
    """Exact integer Bareiss Sylvester's criterion: verifies ALL n leading principal minors > 0
    and checks exact divisibility at every Bareiss pivot step.
    """
    n = len(P_rows)
    B = [row[:] for row in P_rows]
    prev = 1
    for k in range(n):
        piv = B[k][k]
        require(piv > 0, f"{label}: non-positive Bareiss minor at k={k} (piv={piv})")
        bk = B[k]
        for i in range(k + 1, n):
            bi = B[i]
            bik = bi[k]
            for j in range(k + 1, n):
                num = piv * bi[j] - bik * bk[j]
                require(num % prev == 0, f"{label}: non-exact Bareiss division at k={k}, ({i},{j})")
                bi[j] = num // prev
        prev = piv
    return n


def reconstruct_P_from_free(n, quads_list, free_idx, triu, label):
    """Reconstruct exact n x n symmetric integer matrix P from its upper triangle on free_idx
    and the exact kernel equations P @ 1_{q} == 0 for every disjoint 4-tuple q in quads_list.
    """
    piv_set = set()
    used = set()
    for q in quads_list:
        require(len(q) == 4 and len(set(q)) == 4, f"{label}: invalid quad {q}")
        for u in q:
            require(0 <= u < n and u not in used, f"{label}: overlapping/out-of-range quad vertex {u}")
            used.add(u)
        piv_set.add(q[0])
    expected_free = [i for i in range(n) if i not in piv_set]
    require(free_idx == expected_free, f"{label}: free_idx mismatch")
    nf = len(free_idx)
    require(len(triu) == nf * (nf + 1) // 2, f"{label}: P_ff_triu length mismatch")

    P = [[0] * n for _ in range(n)]
    pos = 0
    for ii in range(nf):
        u = free_idx[ii]
        Pu = P[u]
        for jj in range(ii, nf):
            w = free_idx[jj]
            val = triu[pos]
            pos += 1
            require(type(val) is int, f"{label}: non-int P_ff_triu entry {val!r}")
            Pu[w] = val
            P[w][u] = val

    for q in quads_list:
        r = q[0]
        others = q[1:]
        Pr = P[r]
        for w in free_idx:
            val = -(P[others[0]][w] + P[others[1]][w] + P[others[2]][w])
            Pr[w] = val
            P[w][r] = val

    for qi in range(len(quads_list)):
        q1 = quads_list[qi]
        r1 = q1[0]
        o1 = q1[1:]
        for qj in range(qi, len(quads_list)):
            q2 = quads_list[qj]
            r2 = q2[0]
            o2 = q2[1:]
            val = 0
            for u in o1:
                Pu = P[u]
                for w in o2:
                    val += Pu[w]
            P[r1][r2] = val
            P[r2][r1] = val

    # Explicitly verify P @ 1_q == 0 identically in Z for every quad q!
    for q in quads_list:
        for i in range(n):
            Pi = P[i]
            require(Pi[q[0]] + Pi[q[1]] + Pi[q[2]] + Pi[q[3]] == 0,
                    f"{label}: P @ 1_q != 0 at row {i} for quad {q}")
    return P


def main():
    t0 = time.time()
    cert_path = os.path.join(os.path.dirname(SCRIPT_DIR), "certificates", "k33n_m120_alln_certs.json.gz")
    if not os.path.exists(cert_path):
        cert_path = os.path.join(SCRIPT_DIR, "k33n_m120_alln_certs.json.gz")
    with gzip.open(cert_path, "rt", encoding="utf-8") as f:
        data = json.load(f)

    # =========================================================================
    # STEP 1: Pure-Python F_2 Tutte-Wu enumeration of M120 (152 -> 120 states)
    # =========================================================================
    t1 = time.time()
    eng = ExactF2Engine()
    pin = [((1, 4), (2, 5))]
    all_x1_le4 = eng.enumerate_states(pin, max_x1=4)
    min_x1 = min(w for w, _, _ in all_x1_le4)
    require(min_x1 == 2, f"Expected min x_1 == 2 for X_0 = 1, got {min_x1}")

    by_grp = {}
    for w, comb, sset in all_x1_le4:
        by_grp.setdefault((w, parity_tags(sset)), []).append((w, comb, sset))

    expected_counts = {
        (2, (0, 0)): 8,
        (3, (0, 1)): 24,
        (3, (1, 0)): 24,
        (4, (1, 1)): 96,
        (4, (0, 0)): 192,
    }
    for key, cnt in expected_counts.items():
        require(len(by_grp.get(key, [])) == cnt, f"Unexpected count for {key}: {len(by_grp.get(key, []))}")
    require(len(all_x1_le4) == 344, f"Expected 344 states with x_1 <= 4, got {len(all_x1_le4)}")

    states152 = []
    for key in [(2, (0, 0)), (3, (0, 1)), (3, (1, 0)), (4, (1, 1))]:
        grp_sorted = sorted(by_grp[key], key=lambda item: sorted(item[2]))
        states152.extend(grp_sorted)
    require(len(states152) == 152, f"Expected 152 M120-sector states, got {len(states152)}")

    M_raw = eng.pair_matrix(pin, [comb for _, comb, _ in states152])
    min_diag = min(M_raw[i][i] for i in range(152))
    require(min_diag >= 6, f"Expected diag(M_raw) >= 6, got {min_diag}")

    # Clip off-diagonal to max(1, M_raw) (Lemma 2.4: x_2 >= 1) and diagonal to 6
    M1 = [[6 if i == j else (M_raw[i][j] if M_raw[i][j] >= 1 else 1) for j in range(152)] for i in range(152)]
    d152 = [3 - w for w, _, _ in states152]

    # Lossless row deduplication 152 -> 120, verifying d is constant on every class
    seen = {}
    ui = []
    class_d = {}
    for i in range(152):
        row_t = tuple(M1[i])
        if row_t not in seen:
            u = len(ui)
            seen[row_t] = u
            ui.append(i)
            class_d[u] = d152[i]
        else:
            u = seen[row_t]
            require(class_d[u] == d152[i], f"Non-constant d in dedup class {u}")
    U = len(ui)
    require(U == 120, f"Expected U = 120 deduplicated states, got {U}")

    M120 = [[M1[ui[i]][ui[j]] for j in range(U)] for i in range(U)]
    A120 = [[M120[i][j] - 3 for j in range(U)] for i in range(U)]
    d120 = [d152[ui[i]] for i in range(U)]
    s2_idx = [u for u in range(U) if d120[u] == 1]
    require(s2_idx == [0, 1, 2, 3, 4, 5, 6], f"Unexpected S2 indices: {s2_idx}")
    print(f"[1/5 PASS] Pure-Python F_2 engine enumerated 152 -> U=120 states (min diag={min_diag}) in {time.time() - t1:.2f}s.", flush=True)

    # =========================================================================
    # STEP 2: Upgraded Homogeneous M120 Certificate (alpha = 3/5 = 0.60)
    # =========================================================================
    t2 = time.time()
    c0 = data["cert_M120_alpha60"]
    DEN0 = c0["DEN"]
    a_num = c0["alpha_num"]
    a_den = c0["alpha_den"]
    v_num = c0["v_num"]
    v_den = c0["v_den"]
    quads = c0["quads"]
    require(type(DEN0) is int and type(a_num) is int and type(a_den) is int and type(v_den) is int,
            "Non-int M120 alpha=3/5 constants")
    require(DEN0 == 10000 and a_num == 3 and a_den == 5 and v_den == 20, "Unexpected M120 alpha=3/5 constants")
    require(len(v_num) == U and len(quads) == 4, "Unexpected M120 dimensions")
    # Exact scale check: (DEN0 * a_num) / (a_den * v_den^2) must be an exact integer
    denom_v = a_den * v_den * v_den
    require((DEN0 * a_num) % denom_v == 0, "Non-integer v v^T coefficient")
    c_vv = (DEN0 * a_num) // denom_v

    for u in range(U):
        require(type(v_num[u]) is int and v_num[u] >= v_den * d120[u], f"v_num[{u}] < v_den * d120[{u}]")
    for q in quads:
        require(sum(v_num[u] for u in q) == 0, f"v^T 1_q != 0 for quad {q}")

    P0 = reconstruct_P_from_free(U, quads, c0["free_idx"], c0["P_ff_triu"], "M120_alpha60")
    min_N0 = None
    for i in range(U):
        Ai = A120[i]
        Pi = P0[i]
        vi = v_num[i]
        for j in range(U):
            val = DEN0 * Ai[j] - c_vv * vi * v_num[j] - Pi[j]
            require(val >= 0, f"M120_alpha60: N0[{i}][{j}] = {val} < 0")
            if min_N0 is None or val < min_N0:
                min_N0 = val
    free0 = c0["free_idx"]
    P0_ff = [[P0[u][w] for w in free0] for u in free0]
    pivs0 = bareiss_spd_verify(P0_ff, "M120_alpha60")

    # Verify arithmetic consequences of alpha = 3/5:
    # Even n: 3*Delta^2 - 10*Delta + 10 > 0 for all real Delta (disc = -20 < 0)
    require(10 * 10 - 4 * 3 * 10 < 0, "Even-n alpha=3/5 discriminant check failed")
    # Odd n, Delta >= 3: 3*Delta^2 - 10*Delta + 5 > 0 for all Delta >= 3 (value at 3 is +2, deriv >= 8 > 0)
    require(3 * 9 - 10 * 3 + 5 > 0 and 6 * 3 - 10 > 0, "Odd-n Delta >= 3 check failed")
    print(f"[2/5 PASS] M120 alpha=3/5 cert verified: min_N0={min_N0}, Bareiss {pivs0}/{len(free0)} minors > 0 in {time.time() - t2:.2f}s.", flush=True)

    # =========================================================================
    # STEP 3: Monotone Quad Reduction & Exact Z_2 x Z_2 Symmetry Coverage
    # =========================================================================
    t3 = time.time()
    min_qrow = None
    for q in quads:
        require(sum(d120[w] for w in q) == 0, f"d^T 1_q != 0 on {q}")
        for u in range(U):
            s = sum(A120[u][w] for w in q)
            require(s >= 0, f"(A 1_q)[{u}] = {s} < 0 on quad {q}")
            if min_qrow is None or s < min_qrow:
                min_qrow = s

    perms120 = data["perms120"]
    require(len(perms120) == 4, f"Expected 4 Z_2 x Z_2 automorphisms, got {len(perms120)}")
    for gi, g in enumerate(perms120):
        require(len(g) == U and set(g) == set(range(U)), f"perm {gi} is not a bijection")
        for u in range(U):
            require(d120[g[u]] == d120[u], f"perm {gi} does not preserve d120 at {u}")
            Mu = M120[u]
            Mgu = M120[g[u]]
            for w in range(U):
                require(Mgu[g[w]] == Mu[w], f"perm {gi} does not preserve M120 at ({u},{w})")

    q_of = {u: qi for qi, q in enumerate(quads) for u in q}
    d1_all = []
    for i in s2_idx:
        if i in q_of:
            for u0 in quads[q_of[i]]:
                if u0 != i:
                    d1_all.append(((i,), (u0,)))
        else:
            d1_all.append(((i,), ()))
    require(len(d1_all) == 15, f"Expected 15 Delta=1 cases, got {len(d1_all)}")

    d2_all = []
    for a in range(len(s2_idx)):
        for b in range(a, len(s2_idx)):
            i, j = s2_idx[a], s2_idx[b]
            zi_opts = [u0 for u0 in quads[q_of[i]] if u0 != i] if i in q_of else [None]
            zj_opts = [u1 for u1 in quads[q_of[j]] if u1 != j] if (j in q_of and j != i) else [None]
            for u0 in zi_opts:
                for u1 in zj_opts:
                    zset = tuple(sorted(x for x in (u0, u1) if x is not None))
                    d2_all.append(((i, j), zset))
    require(len(d2_all) == 108, f"Expected 108 Delta=2 cases, got {len(d2_all)}")

    d1_certs = data["delta1_certs"]
    d2_certs = data["delta2_certs"]
    d1_cert_keys = {(tuple(sorted(c["pair"])), tuple(sorted(c["zero_idx"]))) for c in d1_certs}
    d2_cert_keys = {(tuple(sorted(c["pair"])), tuple(sorted(c["zero_idx"]))) for c in d2_certs}
    require(len(d1_certs) == 5 and len(d1_cert_keys) == 5, "Expected 5 distinct Delta=1 orbit certs")
    require(len(d2_certs) == 34 and len(d2_cert_keys) == 34, "Expected 34 distinct Delta=2 orbit certs")

    for pair, zset in d1_all:
        hit = any((tuple(sorted(g[x] for x in pair)), tuple(sorted(g[x] for x in zset))) in d1_cert_keys for g in perms120)
        require(hit, f"Delta=1 case {(pair, zset)} not covered by any certified orbit")
    for pair, zset in d2_all:
        hit = any((tuple(sorted(g[x] for x in pair)), tuple(sorted(g[x] for x in zset))) in d2_cert_keys for g in perms120)
        require(hit, f"Delta=2 case {(pair, zset)} not covered by any certified orbit")
    print(f"[3/5 PASS] Monotone Quad Reduction (min (A 1_q)_u = {min_qrow} >= 0) & Z_2 x Z_2 coverage of all 15 Delta=1 + 108 Delta=2 cases in {time.time() - t3:.2f}s.", flush=True)

    # =========================================================================
    # STEP 4: Exact-Integer Shifted Inhomogeneous SOS Verification (All 39 Orbits)
    # =========================================================================
    t4 = time.time()
    total_minors = pivs0
    global_min_N = min_N0

    def verify_shifted_cert(c, expected_T, tag):
        nonlocal total_minors, global_min_N
        pair = c["pair"]
        zero_idx = set(c["zero_idx"])
        T = c["target_T"]
        DEN = c["DEN"]
        B_num = c["B_num"]
        surv_quads = c["surv_quads"]
        free_idx = c["free_idx"]
        w_int = c["w_int"]
        c_int = c["c_int"]
        triu = c["P_ff_triu"]

        require(type(T) is int and T == expected_T, f"{tag}: target_T={T} != {expected_T}")
        require(type(DEN) is int and type(B_num) is int and DEN > 0 and B_num > T * DEN,
                f"{tag}: strict int bound failed (B_num={B_num!r}, T*DEN={T*DEN!r})")
        if expected_T == 1:
            require(len(pair) == 1 and pair[0] in s2_idx, f"{tag}: invalid Delta=1 pair {pair}")
        else:
            require(len(pair) == 2 and pair[0] in s2_idx and pair[1] in s2_idx, f"{tag}: invalid Delta=2 pair {pair}")

        y0 = [0] * U
        for idx in pair:
            y0[idx] += 1
        keep = [u for u in range(U) if u not in zero_idx]
        keep_pos = {u: i for i, u in enumerate(keep)}
        k = len(keep)
        n = k + 1
        require(len(w_int) == n and len(c_int) == k, f"{tag}: multiplier vector length mismatch")
        for a in range(n):
            require(type(w_int[a]) is int, f"{tag}: non-int w_int[{a}]={w_int[a]!r}")
        for u in range(k):
            require(type(c_int[u]) is int and c_int[u] >= 0, f"{tag}: bad integer-cut multiplier c_int[{u}]={c_int[u]!r}")

        # Verify surv_quads matches surviving quads of M120
        expected_sq = [[1 + keep_pos[u] for u in q] for q in quads if all(u in keep_pos for u in q)]
        require(surv_quads == expected_sq, f"{tag}: surv_quads mismatch")
        for sq in surv_quads:
            require(sum(w_int[u] for u in sq) == 0, f"{tag}: w_int^T q != 0 on {sq}")
            for u in sq:
                require(c_int[u - 1] == 0, f"{tag}: c_int nonzero on surviving quad {sq}")

        # Build exact lifted integer matrix H0 (n x n) and d_ext (n)
        Ay0 = [sum(A120[u][w] * y0[w] for w in range(U)) for u in range(U)]
        h00 = sum(y0[u] * Ay0[u] for u in range(U))
        bk = [Ay0[u] for u in keep]
        dk = [d120[u] for u in keep]
        d_ext = [0] + dk

        H0 = [[0] * n for _ in range(n)]
        H0[0][0] = h00
        for ii in range(k):
            H0[0][1 + ii] = bk[ii]
            H0[1 + ii][0] = bk[ii]
        for ii in range(k):
            ui_k = keep[ii]
            Aui = A120[ui_k]
            Hi = H0[1 + ii]
            for jj in range(k):
                Hi[1 + jj] = Aui[keep[jj]]

        # Reconstruct exact integer P (n x n) with P @ q_m == 0
        P = reconstruct_P_from_free(n, surv_quads, free_idx, triu, tag)

        # Verify N_int = DEN*H0 - B_num*E00 - (w d_ext^T + d_ext w^T) - C(c_int) - P >= 0 everywhere!
        # Recall C(c_int)[0, 1+u] = -c_int[u], C(c_int)[1+u, 1+u] = +2*c_int[u].
        for a in range(n):
            Ha = H0[a]
            Pa = P[a]
            wa = w_int[a]
            da = d_ext[a]
            for b in range(a, n):
                val = DEN * Ha[b] - (wa * d_ext[b] + da * w_int[b]) - Pa[b]
                if a == 0 and b == 0:
                    val -= B_num
                elif a == 0 and b >= 1:
                    val += c_int[b - 1]
                elif a == b and a >= 1:
                    val -= 2 * c_int[a - 1]
                require(val >= 0, f"{tag}: N_int[{a}][{b}] = {val} < 0")
                if val < global_min_N:
                    global_min_N = val

        # Exact integer Bareiss Sylvester's criterion on P[free_idx, free_idx]
        P_ff = [[P[u][w] for w in free_idx] for u in free_idx]
        pivs = bareiss_spd_verify(P_ff, tag)
        total_minors += pivs

    for idx_c, c in enumerate(d1_certs):
        verify_shifted_cert(c, 1, f"Delta1[{idx_c}] {c['pair']}/{c['zero_idx']}")
    min_B1 = min(Fraction(c["B_num"], c["DEN"]) for c in d1_certs)
    print(f"  Verified all 5/5 Delta=1 orbits (min B = {min_B1} > 1) in {time.time() - t4:.2f}s.", flush=True)

    t4b = time.time()
    for idx_c, c in enumerate(d2_certs):
        verify_shifted_cert(c, 3, f"Delta2[{idx_c}] {c['pair']}/{c['zero_idx']}")
    min_B2 = min(Fraction(c["B_num"], c["DEN"]) for c in d2_certs)
    print(f"[4/5 PASS] Verified all 34/34 Delta=2 orbits (min B = {min_B2} > 3) in {time.time() - t4b:.2f}s (total {total_minors} Bareiss minors > 0, global min N_int = {global_min_N}).", flush=True)

    # =========================================================================
    # STEP 5: Exact Rational Arithmetic Bridge with M1460 (cert_P1 in verify_k33n_x01_alln_allx1.py)
    # =========================================================================
    alpha_1460 = Fraction(9, 20)
    boost_1460 = Fraction(27, 20)
    # Odd n, Delta >= 4: (9/20) Delta^2 > 2 Delta - 1  <=>  9 Delta^2 - 40 Delta + 20 > 0
    require(9 * 16 - 40 * 4 + 20 > 0 and 18 * 4 - 40 > 0, "M1460 odd-n Delta >= 4 check failed")
    # Odd n, Delta in {1, 2, 3} with k_{4,00} + k_5 >= 1:
    for D_val in (1, 2, 3):
        lhs = alpha_1460 * (D_val + boost_1460) ** 2
        rhs = 2 * D_val - 1
        require(lhs > rhs, f"M1460 odd-n boost check failed at Delta={D_val}: {lhs} <= {rhs}")
    print(f"[5/5 PASS] Exact arithmetic bridge with M1460 (alpha=9/20, boost>=27/20) verified for all odd n >= 1.", flush=True)

    print(f"\nALL 5 CHECKS PASSED in {time.time() - t0:.2f}s! "
          f"Certified iocr(D) >= H(3, 3, n) for ALL n >= 1 (EVEN AND ODD) on M120 "
          f"(and combined with cert_P1 in verify_k33n_x01_alln_allx1.py, for ALL n >= 1 even & odd with X_0 = 1, x_1 <= 5)!")


if __name__ == "__main__":
    main()
