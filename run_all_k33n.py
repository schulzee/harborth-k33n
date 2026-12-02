r"""Master standalone runner for the complete K_{3,3,n} Harborth Conjecture
verification bundle (Theorem 1.1 of paper/paper_k33n.tex):

  (a) UNCONDITIONAL (classical crossing number, using only Kleitman 1970 + Tutte 1970):
        cr(K_{3,3,n}) = H(3, 3, n) = 1 + ceil(3 n^2 / 2)   for EVERY integer n >= 1.
  (b) CONDITIONAL on iocr(K_{6, m}) >= Z(6, m) for all m >= 1 (Schaefer-Stefankovic 2026,
      arXiv:2611.21516, Theorem 2):
        iocr(K_{3,3,n}) = H(3, 3, n) = 1 + ceil(3 n^2 / 2) for EVERY integer n >= 1.

Usage:
    python3 -B -O -W error run_all_k33n.py

Executes all 11 pure-Python stdlib verifiers in exact logical proof order
under `sys.executable -B -O -W error` (zero SAT, zero numpy, no third-party
packages or custom compiled extensions, zero assert statements, zero
temporary files), strictly verifies the SHA256SUMS manifest (failing closed if
missing, empty, duplicated, or incomplete), checks exit code 0, zero stderr
warnings, and an explicit completion banner on every verifier, and prints a
complete summary table.
"""

import hashlib
import os
import subprocess
import sys
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))

STEPS = [
    (
        "Prop 2.2, L2.3",
        "Harborth 3-ray UB, K33 parity, n=1,2, Lem Q, K63>=6",
        "verifiers/verify_k33n_base_lemmas.py",
        None,
    ),
    (
        "Lemma 4.1",
        "M56: X0=1, x1 in {2,3}^n (even n>=2, odd n>=23)",
        "verifiers/verify_k33n_m56.py",
        "certificates/k33n_m56_cert.json",
    ),
    (
        "Theorem 3.1",
        "M120: X0=1, S2 u S3 u S4_11 (ALL even & odd n>=1)",
        "verifiers/verify_k33n_m120_alln.py",
        "certificates/k33n_m120_alln_certs.json.gz",
    ),
    (
        "Prop 4.2 (X0=1)",
        "Even step 2r-1->2r: X0=1 (18 patterns, no x1 cap)",
        "verifiers/verify_k33n_x01_even_all.py",
        "certificates/k33n_x01_even_all_certs.json",
    ),
    (
        "Prop 4.2 (X0=3)",
        "Even step 2r-1->2r: X0=3 (19 orb / 816, no x1 cap)",
        "verifiers/verify_k33n_x03_all.py",
        "certificates/k33n_x03_all_certs.json.gz",
    ),
    (
        "Prop 4.2 (X0=5)",
        "Even step 2r-1->2r: X0=5 (144 orb / 8568, no x1 cap)",
        "verifiers/verify_k33n_x05_all.py",
        "certificates/k33n_x05_all_certs.json.gz",
    ),
    (
        "Prop 4.2 (X0>=7)",
        "Even step 2r-1->2r: X0>=7 (1896 orb / 121670, no cap)",
        "verifiers/verify_k33n_x0ge7_all.py",
        "certificates/k33n_x0ge7_all_certs.json.gz",
    ),
    (
        "Theorem 3.2",
        "All-n (even & odd): X0=1 (18 patterns, no x1 cap)",
        "verifiers/verify_k33n_x01_alln_allx1.py",
        "certificates/k33n_x01_alln_allx1_certs.json.gz",
    ),
    (
        "Theorem 3.3",
        "Odd step 2r->2r+1: X0=3 (19 orb / 816, no x1 cap)",
        "verifiers/verify_k33n_x03_odd_all.py",
        "certificates/k33n_x03_odd_certs.json.gz",
    ),
    (
        "Theorem 3.4 (5)",
        "Odd step 2r->2r+1: X0=5 (144 orb / 8568, no x1 cap)",
        "verifiers/verify_k33n_x05_odd_all.py",
        "certificates/k33n_x05_odd_certs.json.gz",
    ),
    (
        "Theorem 3.4 (7+)",
        "Odd step 2r->2r+1: X0>=7 (1896 orb / 121670, no cap)",
        "verifiers/verify_k33n_x0ge7_odd_all.py",
        "certificates/k33n_x0ge7_odd_certs.json.gz",
    ),
]


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def format_size(nbytes):
    if nbytes is None:
        return "0 B"
    if nbytes < 1024:
        return f"{nbytes} B"
    if nbytes < 1024 * 1024:
        return f"{nbytes / 1024:.1f} KB"
    return f"{nbytes / (1024 * 1024):.2f} MB"


EXPECTED_BUNDLE_FILES = frozenset(
    {
        "README.md",
        "run_all_k33n.py",
        "paper/paper_k33n.tex",
        "paper/paper_k33n.pdf",
    }
    | {script for _, _, script, _ in STEPS}
    | {cert for _, _, _, cert in STEPS if cert is not None}
)


def verify_sha256sums():
    sums_path = os.path.join(SCRIPT_DIR, "SHA256SUMS")
    if not os.path.isfile(sums_path):
        raise RuntimeError(
            "Missing SHA256SUMS manifest in bundle root (refusing to skip integrity check)"
        )
    seen = set()
    with open(sums_path, "r", encoding="utf-8") as f:
        for lineno, raw in enumerate(f, 1):
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split(None, 1)
            if len(parts) != 2:
                raise RuntimeError(f"Malformed SHA256SUMS line {lineno}: {line}")
            expected_hex, rel_name = parts[0], parts[1].lstrip("*")
            if len(expected_hex) != 64 or any(c not in "0123456789abcdefABCDEF" for c in expected_hex):
                raise RuntimeError(f"Malformed SHA-256 hex digest on line {lineno}: {expected_hex}")
            if rel_name in seen:
                raise RuntimeError(f"Duplicate entry in SHA256SUMS: {rel_name}")
            seen.add(rel_name)
            fpath = os.path.join(SCRIPT_DIR, rel_name)
            if not os.path.isfile(fpath):
                raise RuntimeError(f"Missing file listed in SHA256SUMS: {rel_name}")
            actual_hex = sha256_file(fpath)
            if actual_hex.lower() != expected_hex.lower():
                raise RuntimeError(
                    f"SHA-256 mismatch for {rel_name}: expected {expected_hex}, got {actual_hex}"
                )
    if not seen:
        raise RuntimeError("Empty SHA256SUMS manifest (refusing to skip integrity check)")
    if seen != EXPECTED_BUNDLE_FILES:
        missing = sorted(EXPECTED_BUNDLE_FILES - seen)
        extra = sorted(seen - EXPECTED_BUNDLE_FILES)
        raise RuntimeError(
            f"SHA256SUMS inventory mismatch: missing={missing}, extra={extra}"
        )
    return len(seen)


def main():
    t_total = time.time()
    print("=" * 98, flush=True)
    print("MASTER VERIFICATION SUITE: Harborth Conjecture for K_{3,3,n} (Theorem 1.1)", flush=True)
    print(f"Python: {sys.version.split()[0]} | Flags: -B -O -W error | Pure stdlib, zero SAT, zero numpy", flush=True)
    print("=" * 98, flush=True)

    sums_checked = verify_sha256sums()
    print(f"[SHA256SUMS] Verified exact {sums_checked}/{sums_checked} bundle file digests OK.\n", flush=True)

    results = []
    total_cert_bytes = 0

    for idx, (label, desc, script, cert) in enumerate(STEPS, 1):
        script_path = os.path.join(SCRIPT_DIR, script)
        if not os.path.isfile(script_path):
            raise RuntimeError(f"Missing verifier script: {script}")

        cert_bytes = None
        cert_sha = "(built-in)"
        if cert is not None:
            cert_path = os.path.join(SCRIPT_DIR, cert)
            if not os.path.isfile(cert_path):
                raise RuntimeError(f"Missing certificate file: {cert}")
            cert_bytes = os.path.getsize(cert_path)
            total_cert_bytes += cert_bytes
            cert_sha = sha256_file(cert_path)[:16]

        print(f"[{idx:02d}/{len(STEPS):02d}] Running {script} ({label}: {desc}) ...", flush=True)
        t0 = time.time()
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-W", "error", script_path],
            cwd=SCRIPT_DIR,
            capture_output=True,
            text=True,
        )
        dt = time.time() - t0
        if proc.returncode != 0:
            print(proc.stdout, flush=True)
            print(proc.stderr, file=sys.stderr, flush=True)
            raise RuntimeError(f"FAILED {script} with exit code {proc.returncode}")
        if proc.stderr.strip():
            print(proc.stderr, file=sys.stderr, flush=True)
            raise RuntimeError(f"Non-empty stderr / warning in {script}")

        last_line = ""
        for ln in reversed(proc.stdout.splitlines()):
            if ln.strip():
                last_line = ln.strip()
                break
        if ("Q.E.D.!!" not in last_line) and ("CHECKS PASSED" not in last_line):
            print(proc.stdout, flush=True)
            raise RuntimeError(f"Missing expected completion banner in {script}: {last_line!r}")
        print(f"       -> PASS in {dt:.2f}s | {last_line}", flush=True)
        results.append((idx, label, script, cert or "-", format_size(cert_bytes), cert_sha, dt))

    elapsed = time.time() - t_total
    print("\n" + "=" * 98, flush=True)
    print(f"{'#':>2}  {'Result':<16} {'Script':<31} {'Cert Size':>9}  {'Cert SHA256[0:16]':<17} {'Time':>7}  Status", flush=True)
    print("-" * 98, flush=True)
    for idx, label, script, cert, csize, csha, dt in results:
        print(f"{idx:2d}  {label:<16} {os.path.basename(script):<31} {csize:>9}  {csha:<17} {dt:6.2f}s  PASS", flush=True)
    print("-" * 98, flush=True)
    print(f"ALL {len(results)}/{len(results)} VERIFIERS PASSED | Total cert payload: {format_size(total_cert_bytes)} | Total runtime: {elapsed:.2f}s", flush=True)
    print("Conclusions (Theorem 1.1 of paper/paper_k33n.tex):", flush=True)
    print("  (a) UNCONDITIONAL (via Kleitman 1970 cr(K_{6,m}) = Z(6,m) and Tutte 1970):", flush=True)
    print("        cr(K_{3,3,n}) = H(3, 3, n) = 1 + ceil(3 n^2 / 2)   for every integer n >= 1.", flush=True)
    print("  (b) CONDITIONAL on iocr(K_{6,m}) >= Z(6,m) for all m >= 1 (Schaefer-Stefankovic 2026 Thm 2):", flush=True)
    print("        iocr(K_{3,3,n}) = H(3, 3, n) = 1 + ceil(3 n^2 / 2) for every integer n >= 1.", flush=True)
    print("=" * 98, flush=True)


if __name__ == "__main__":
    main()
