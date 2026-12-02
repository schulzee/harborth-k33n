# Harborth's Conjecture for the Complete Tripartite Graph $K_{3,3,n}$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24724222.svg)](https://doi.org/10.5281/zenodo.24724222)
[![Latest Release](https://img.shields.io/github/v/release/schulzee/harborth-k33n)](https://github.com/schulzee/harborth-k33n/releases/latest)

Self-contained, exact-integer verification bundle and standalone LaTeX preprint ([`paper/paper_k33n.pdf`](paper/paper_k33n.pdf) / [`paper/paper_k33n.tex`](paper/paper_k33n.tex)) for **Theorem 1.1**:

> **Theorem 1.1 (Harborth's Conjecture for $K_{3,3,n}$, All $n \ge 1$).**
>
> **(a) Unconditional (Classical Crossing Number):** For every integer $n \ge 1$,
>
> ```math
> \mathrm{cr}(K_{3,3,n}) = H(3, 3, n) = 1 + \left\lceil \frac{3n^2}{2} \right\rceil = \begin{cases} 6r^2 + 1 & (n = 2r), \\ 6r^2 + 6r + 3 & (n = 2r + 1). \end{cases}
> ```
>
> This assertion is **unconditional**, relying exclusively on classical peer-reviewed inputs: Kleitman (1970, $\mathrm{cr}(K_{6,m}) = Z(6,m)$) and Tutte's crossing-parity framework (1970).
>
> **(b) Conditional (Independent Odd Crossing Number):** Assuming $\mathrm{iocr}(K_{6,m}) \ge Z(6,m) = 6\lfloor m/2\rfloor \lfloor (m-1)/2\rfloor$ for all integers $m \ge 1$ (which follows from Schaefer and Štefankovič 2026, `arXiv:2611.21516`, Theorem 2), the identical certificates establish the stronger equality $\mathrm{iocr}(K_{3,3,n}) = H(3, 3, n)$ for every $n \ge 1$.

---

## Reproducing the Entire Proof in One Command

Requirements: **Python 3.10+ standard library only** (zero SAT solvers, zero `numpy`/`scipy`, no third-party packages or custom compiled extensions, zero `assert` statements, zero temporary files).

```bash
python3 -B -O -W error run_all_k33n.py
```

This strictly verifies the `SHA256SUMS` manifest (failing closed if missing, empty, duplicated, or mismatched against the exact 25-file bundle inventory) and runs all **11** standalone verifiers in logical proof order under `python3 -B -O -W error`, checking exit code `0`, zero stderr warnings, and an explicit completion banner on every step.

---

## Repository Structure

```text
harborth-k33n/
├── paper/           # Standalone LaTeX manuscript (paper_k33n.tex) and compiled PDF (paper_k33n.pdf)
├── verifiers/       # 11 standalone pure-Python standard-library verifier scripts
├── certificates/    # 10 exact-integer certificate payloads (21.41 MB total)
├── run_all_k33n.py  # Master runner: checks SHA256SUMS and executes all 11 verifiers
├── SHA256SUMS       # Complete SHA-256 integrity manifest for all 25 other files in the repository
└── README.md
```

---

## Theorem-to-Script Verification Map

All theorem, proposition, and lemma numbers below match [`paper/paper_k33n.tex`](paper/paper_k33n.tex) and [`run_all_k33n.py`](run_all_k33n.py) identically. Total certificate payload: **21.41 MB**.

| # | Result in `paper/paper_k33n.tex` | Verifier Script | Certificate File | Cert Size | Cert SHA-256 (prefix) |
|---:|---|---|---|---:|---|
| 1 | Prop. 2.2 & Lemma 2.3 (3-ray UB, $K_{3,3}$ parity, $n{=}1,2$, Lem. Q, $K_{6,3}{\ge}6$) | [`verify_k33n_base_lemmas.py`](verifiers/verify_k33n_base_lemmas.py) | *(built-in)* | 0 B | — |
| 2 | Lemma 4.1 (`M56`, $X_0=1, x_1 \in \lbrace 2,3\rbrace^n$) | [`verify_k33n_m56.py`](verifiers/verify_k33n_m56.py) | [`k33n_m56_cert.json`](certificates/k33n_m56_cert.json) | 18.7 KB | `b2456eb8c3f09e32` |
| 3 | Theorem 3.1 (`M120`, all-$n$ quad + integer-cut SOS) | [`verify_k33n_m120_alln.py`](verifiers/verify_k33n_m120_alln.py) | [`k33n_m120_alln_certs.json.gz`](certificates/k33n_m120_alln_certs.json.gz) | 667.2 KB | `d2717e2eac4522d7` |
| 4 | Prop. 4.2 (Even step, $X_0=1$, 18 patterns, no $x_1$ cap) | [`verify_k33n_x01_even_all.py`](verifiers/verify_k33n_x01_even_all.py) | [`k33n_x01_even_all_certs.json`](certificates/k33n_x01_even_all_certs.json) | 2.52 MB | `9b0147b8f5f4c915` |
| 5 | Prop. 4.2 (Even step, $X_0=3$, 19 orbits, no $x_1$ cap) | [`verify_k33n_x03_all.py`](verifiers/verify_k33n_x03_all.py) | [`k33n_x03_all_certs.json.gz`](certificates/k33n_x03_all_certs.json.gz) | 5.97 MB | `6aab144299c957f3` |
| 6 | Prop. 4.2 (Even step, $X_0=5$, 144 orbits, no $x_1$ cap) | [`verify_k33n_x05_all.py`](verifiers/verify_k33n_x05_all.py) | [`k33n_x05_all_certs.json.gz`](certificates/k33n_x05_all_certs.json.gz) | 708.8 KB | `06f53a0b5a0403ff` |
| 7 | Prop. 4.2 (Even step, $X_0 \ge 7$, 1,896 orbits, no $x_1$ cap) | [`verify_k33n_x0ge7_all.py`](verifiers/verify_k33n_x0ge7_all.py) | [`k33n_x0ge7_all_certs.json.gz`](certificates/k33n_x0ge7_all_certs.json.gz) | 691.3 KB | `93b4593edd4502e9` |
| 8 | Theorem 3.2 (All-$n$ even & odd, $X_0=1$, no $x_1$ cap) | [`verify_k33n_x01_alln_allx1.py`](verifiers/verify_k33n_x01_alln_allx1.py) | [`k33n_x01_alln_allx1_certs.json.gz`](certificates/k33n_x01_alln_allx1_certs.json.gz) | 4.34 MB | `4185b026bf7392dd` |
| 9 | Theorem 3.3 (Odd step, $X_0=3$, 19 orbits, no $x_1$ cap) | [`verify_k33n_x03_odd_all.py`](verifiers/verify_k33n_x03_odd_all.py) | [`k33n_x03_odd_certs.json.gz`](certificates/k33n_x03_odd_certs.json.gz) | 5.18 MB | `be36fc7ea7b0773e` |
| 10 | Theorem 3.4 (Odd step, $X_0=5$, 144 orbits, no $x_1$ cap) | [`verify_k33n_x05_odd_all.py`](verifiers/verify_k33n_x05_odd_all.py) | [`k33n_x05_odd_certs.json.gz`](certificates/k33n_x05_odd_certs.json.gz) | 410.2 KB | `522ff0bc70f36942` |
| 11 | Theorem 3.4 (Odd step, $X_0 \ge 7$, 1,896 orbits, no $x_1$ cap) | [`verify_k33n_x0ge7_odd_all.py`](verifiers/verify_k33n_x0ge7_odd_all.py) | [`k33n_x0ge7_odd_certs.json.gz`](certificates/k33n_x0ge7_odd_certs.json.gz) | 986.1 KB | `326219210754a2aa` |

*(Note on internal script docstrings and runtime banners: the eight unrestricted-$x_1$ verifier scripts retain their original development-note cross-references in their docstrings and console output: Pair-Positivity `Lemma 3.2` = Lemma 2.4 in `paper/paper_k33n.tex`; `M56` `Theorem 5.5` = Lemma 4.1; `M120` `Theorem 5.19` = Theorem 3.1.)*

---

## Proof Architecture & Scoped Verification Guarantees

1. **Unconditional classical crossing number (Part (a)) & conditional `iocr` (Part (b)):**
   - **Classical peer-reviewed inputs only for Part (a):** Using Kleitman (1970, $\mathrm{cr}(K_{6,m}) = Z(6,m)$, Lemma 2.1) and Tutte's crossing-parity framework (1970) on a crossing-minimal good drawing $D$, the exact same 11 verifiers establish $\mathrm{cr}(K_{3,3,n}) = H(3,3,n)$ for every $n \ge 1$ with **zero dependence on Schaefer–Štefankovič (2026)**. Only the stronger $\mathrm{iocr}(K_{3,3,n}) = H(3,3,n)$ statement in Part (b) invokes $\mathrm{iocr}(K_{6,m}) \ge Z(6,m)$ (from Schaefer–Štefankovič 2026 Theorem 2).
   - **Exact rational geometry + analytic sign-invariance (`verify_k33n_base_lemmas.py`, Proposition 2.2):** Verifies Harborth's 3-ray straight-line drawing `three_line_points((3, 3, n))` in exact `fractions.Fraction` arithmetic for $n = 1,\dots,12$ and checks the non-collinearity intersection points and canonical ray-order templates supporting the analytic all-$n$ upper bound $\mathrm{cr}(K_{3,3,n}) \le H(3, 3, n)$.
   - **Raw $\mathbb{F}_2$ parity-check + meet-in-the-middle (`verify_k33n_base_lemmas.py`, Lemma 2.3):** Directly certifies odd parity of $K_{3,3}$ ($X_0 \in \lbrace 1, 3, \dots, 17\rbrace$), base cases $n = 1, 2$, unrestricted-$X_0$ Lemma Q ($x_1(u) + x_1(v) + x_2(u, v) \ge 6$), and $\mathrm{iocr}(K_{6,3}) = 6$ from raw $\mathbb{F}_2$ Tutte–Wu equations without SAT solvers (and without needing the $524{,}288$-entry BFS table).
2. **Finite-state copositivity (`verify_k33n_m56.py` and `verify_k33n_m120_alln.py`):** Rebuild the raw $K_{3,3,1}$ (`45 + 9 = 54`) and $K_{3,3,2}$ (`84 + 36 = 120`) parity-check systems and the exact $524{,}288$-syndrome BFS distance table for their finite state sets ($x_1 \le 3$ and $x_1 \le 4$), certifying exact `Fraction` $LDL^T$ (`M56`) and exact integer Bareiss Sylvester's criterion (`M120`).
3. **Unrestricted-$x_1$ syndrome-reduction closure across all $2^{17} = 131{,}072$ odd-parity core patterns (all 8 main verifiers):** Each of the eight unrestricted-$x_1$ verifiers rebuilds $G$ and $H$ from raw graph definitions, certifies $G H^T = 0 \pmod 2$ and full rank, certifies all 17 zero-on-$X_2$ compatibility checks vanish identically, certifies the $512$-to-$1$ rank-$19$ syndrome map $s_6 : K_{\mathrm{star}} \to \mathbb{F}_2^{19}$ on the $28$-dimensional homogeneous star kernel $K_{\mathrm{star}} = \ker(H_{1,\mathrm{star}})$ with $\ker(s_6) \subseteq \ker(s_7)$, and builds the exact $524{,}288$-syndrome BFS distance table from scratch.
4. **Zero floating-point proof trust:** Certificate scalars are strictly type-checked as exact Python `int` (rejecting `float` and `bool`), and positive definiteness is certified exclusively in arbitrary-precision Python integers (exact-integer Congruence-SDD $G = W M W^T$ strictly diagonally dominant, exact Bareiss Sylvester's criterion) or exact `fractions.Fraction` $LDL^T$ arithmetic. No script contains `assert` statements or writes temporary files.
5. **Redundant cross-check at even $X_0 = 1$:** Even $n = 2r \ge 4$ at $X_0 = 1$ is closed independently both by `verify_k33n_x01_even_all.py` + `verify_k33n_m56.py` (Proposition 4.2 + Lemma 4.1) and by `verify_k33n_x01_alln_allx1.py` + `verify_k33n_m120_alln.py` (Theorem 3.2 + Theorem 3.1).

---

## AI-Assisted Research & Refereeing Disclosure

This proof architecture, manuscript, and standalone exact-integer verification suite were developed with substantial assistance from automated AI mathematical reasoning systems. Every computational step is self-contained and directly auditable by executing `python3 -B -O -W error run_all_k33n.py` inside this directory. **Neither the manuscript nor the verification bundle has yet been refereed by a human mathematician.** Independent human inspection of both the paper and the standalone verification suite is strongly encouraged.
