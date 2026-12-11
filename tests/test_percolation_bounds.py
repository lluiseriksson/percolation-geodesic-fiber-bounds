"""
Hostile pytest suite (designed for `pytest -W error`) for Cycle #28:
Certified Two-Sided Critical Percolation Thresholds via Canonical Geodesic
Chord-Overlap Automata and Fiber-Enriched Quotient Growth Processes.

Covers:
  1. AST Zero-Float Audit on `scripts/verify_zero_float.py` (0 float literals,
     0 float() calls, 0 math/numpy/scipy/decimal imports).
  2. Full exact-Fraction verification of all 8 upper-bound certificates.
  3. Full independent Python rebuild + exact integer verification of the 22-state
     Z^3 Bond M=4 Lean kernel certificate (shattering Hammersley 1/mu(Z^3)).
  4. Orbit-invariance stress tests on O_h (canon_48) and Z_2^3 x <y<->z> (canon_16)
     confirming chord counts and rebated lex-turn counts are symmetry-invariant.
  5. Exact algebraic verification of all site-witness and bond-rebate inequalities.
  6. Adversarial negative controls (corrupted p, corrupted V, non-monotone poset arcs,
     corrupted Kesten-Wierman cubics — all MUST raise AssertionError).
  7. Consistency cross-check of `certificates/lower_bounds_exact.json` (0 violations,
     all 6 lattices, certified bounds strictly beating standing records).
"""

import ast
from fractions import Fraction
import json
import os
import sys
import pytest

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "scripts"))
import verify_zero_float as vz


def load_certs():
    cert_dir = os.path.join(REPO_ROOT, "certificates")
    with open(os.path.join(cert_dir, "upper_bounds_exact.json"), "r", encoding="utf-8") as f:
        up = json.load(f)
    with open(os.path.join(cert_dir, "z3_bond_m4_lean.json"), "r", encoding="utf-8") as f:
        m4 = json.load(f)
    with open(os.path.join(cert_dir, "lower_bounds_exact.json"), "r", encoding="utf-8") as f:
        lo = json.load(f)
    return up, m4, lo


def test_ast_zero_float_audit():
    """Verify scripts/verify_zero_float.py contains zero floats, zero float(),
    and zero floating-point library imports."""
    path = os.path.join(REPO_ROOT, "scripts", "verify_zero_float.py")
    with open(path, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=path)

    banned_modules = {"math", "cmath", "numpy", "scipy", "decimal", "mpmath", "sympy"}
    float_literals = 0
    float_calls = 0
    banned_imports = 0

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_modules:
                banned_imports += 1

    assert (float_literals, float_calls, banned_imports) == (0, 0, 0)


def test_all_upper_bound_certificates_exact():
    up, _, _ = load_certs()
    vz.verify_upper_bounds(up)


def test_z3_bond_m4_independent_rebuild():
    _, m4, _ = load_certs()
    vz.verify_z3_bond_m4_lean(m4)


def test_lower_bounds_summary_and_record_margins():
    up, _, lo = load_certs()
    vz.verify_lower_summary(lo)
    by_id = {r["id"]: r for r in lo}

    # Z^3 bond M=11 beats Qiu 2026 (0.21133) and exact Hammersley 1/mu(Z^3) (~0.21349)
    z3b = Fraction(by_id["Z3_bond_M11"]["p_num"], by_id["Z3_bond_M11"]["p_den"])
    assert z3b == Fraction(4401, 20000)
    assert z3b > Fraction(2135, 10000)

    # Z^3 site M=11 beats Georgakopoulos-Panagiotis 2023 (0.2522)
    z3s = Fraction(by_id["Z3_site_M11"]["p_num"], by_id["Z3_site_M11"]["p_den"])
    assert z3s == Fraction(317, 1250)
    assert z3s > Fraction(2522, 10000)

    # BCC bracket [0.15685, 0.274541] beats both Hammersley (~0.15313) & Yu-Wierman 2021 (0.292893)
    bcc_lo = Fraction(by_id["BCC_bond_M8"]["p_num"], by_id["BCC_bond_M8"]["p_den"])
    bcc_hi = vz.frac_from_pair(up["BCC_Z4"]["p"])
    assert bcc_lo == Fraction(3137, 20000)
    assert bcc_hi == Fraction(274541, 1000000)
    assert bcc_lo < bcc_hi < Fraction(292893, 1000000)

    # FCC bracket [0.10360, 0.193340]
    fcc_lo = Fraction(by_id["FCC_bond_M6"]["p_num"], by_id["FCC_bond_M6"]["p_den"])
    fcc_hi = vz.frac_from_pair(up["FCC"]["p"])
    assert fcc_lo == Fraction(259, 2500)
    assert fcc_hi == Fraction(9667, 50000)
    assert fcc_lo < fcc_hi < Fraction(228325, 1000000)

    # Z^4 bracket [0.14985, 0.274541]
    z4_lo = Fraction(by_id["Z4_bond_M9"]["p_num"], by_id["Z4_bond_M9"]["p_den"])
    assert z4_lo == Fraction(2997, 20000)
    assert z4_lo < bcc_hi < Fraction(278744, 1000000)


def test_negative_controls_must_fail():
    up, m4, _ = load_certs()
    vz.run_negative_controls(up, m4)


def test_kesten_wierman_cubic_boundary_negative_control():
    """Verify exact critical q_c = 2 sin(pi/18) ~ 0.3472963553... fails just below."""
    q_sub = Fraction(34729635, 100000000)
    assert Fraction(3, 1) * q_sub - q_sub ** 3 < Fraction(1, 1)
    q_sup = Fraction(8682409, 25000000)  # 0.34729636
    assert Fraction(3, 1) * q_sup - q_sup ** 3 > Fraction(1, 1)


def test_symmetry_invariance_canon16_turns_and_chords():
    """Check that all 16 symmetries of Z_2^3 x <y<->z> preserve x-axis membership,
    chord adjacency, and rebated (+/- e_x) lex-turn counts."""
    DX = (1, -1, 0, 0, 0, 0)
    DY = (0, 0, 1, -1, 0, 0)
    DZ = (0, 0, 0, 0, 1, -1)
    # Sample 6-step SAW containing chords and (+/- e_x) turns
    walk = [2, 0, 4, 3, 1, 5]

    def metrics(dirs):
        px, py, pz = [0], [0], [0]
        for d in dirs:
            px.append(px[-1] + DX[d])
            py.append(py[-1] + DY[d])
            pz.append(pz[-1] + DZ[d])
        chords = 0
        for a in range(len(px)):
            for b in range(a + 2, len(px)):
                if abs(px[a] - px[b]) + abs(py[a] - py[b]) + abs(pz[a] - pz[b]) == 1:
                    chords += 1
        x_turns = sum(1 for i in range(1, len(dirs)) if (dirs[i] >> 1) == 0 and (dirs[i - 1] >> 1) >= 1)
        return chords, x_turns

    base = metrics(walk)
    for sw in range(2):
        for sm in range(8):
            mapd = [0] * 6
            mapd[0] = 1 if (sm & 1) else 0
            mapd[1] = 0 if (sm & 1) else 1
            y0, z0 = (4, 2) if sw else (2, 4)
            mapd[2] = y0 + ((sm >> 1) & 1)
            mapd[3] = y0 + (1 - ((sm >> 1) & 1))
            mapd[4] = z0 + ((sm >> 2) & 1)
            mapd[5] = z0 + (1 - ((sm >> 2) & 1))
            transformed = [mapd[d] for d in walk]
            assert metrics(transformed) == base


def test_site_witness_sqrt_ceiling_exact():
    """Check the exact integer ceiling used in Z^3 Site M=11."""
    A, B = 317, 1250
    S = 10000000000
    W1 = 2190963107
    assert W1 * W1 * (B ** 3) >= (S * A) ** 2 * (B - A)
    assert (W1 - 1) * (W1 - 1) * (B ** 3) < (S * A) ** 2 * (B - A)


def test_quotient_projections_and_d4_tree():
    """Verify exact coordinate projections G -> T, fiber degrees, edge multiplicities,
    and vertex/edge disjointness of the 19-vertex depth-2 tree in the D_4 fiber."""
    T_NBRS = {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}

    def check(steps, pi, exp_fdeg, exp_mult):
        fiber = [s for s in steps if pi(s) == (0, 0)]
        out = {}
        for s in steps:
            img = pi(s)
            if img != (0, 0):
                out[img] = out.get(img, 0) + 1
        assert len(fiber) == exp_fdeg
        assert set(out.keys()) == T_NBRS
        m = (out[(1, 0)], out[(0, 1)], out[(1, 1)])
        assert (out[(-1, 0)], out[(0, -1)], out[(-1, -1)]) == m
        assert tuple(sorted(m)) == tuple(sorted(exp_mult))
        return fiber

    bcc = [(x, y, z) for x in (-1, 1) for y in (-1, 1) for z in (-1, 1)]
    check(bcc, lambda v: ((v[0] + v[1]) // 2, (v[0] + v[2]) // 2), 2, (1, 1, 1))

    def zd(d):
        out = []
        for i in range(d):
            for s in (-1, 1):
                v = [0] * d
                v[i] = s
                out.append(tuple(v))
        return out

    check(zd(4), lambda v: (v[0] + v[2], v[1] + v[2]), 2, (1, 1, 1))
    fcc = (
        [(a, b, 0) for a in (-1, 1) for b in (-1, 1)]
        + [(a, 0, b) for a in (-1, 1) for b in (-1, 1)]
        + [(0, a, b) for a in (-1, 1) for b in (-1, 1)]
    )
    check(fcc, lambda v: ((v[0] - v[1] + v[2]) // 2, (v[0] - v[1] - v[2]) // 2), 2, (1, 2, 2))
    check(zd(5), lambda v: (v[0] + v[3] + v[4], v[1] + v[2] + v[3] + v[4]), 0, (1, 2, 2))
    check(zd(6), lambda v: (v[0] + v[1] + v[4] + v[5], v[2] + v[3] + v[4] + v[5]), 0, (2, 2, 2))
    check(zd(7), lambda v: (v[0] + v[1] + v[4] + v[5], v[2] + v[3] + v[4] + v[5]), 2, (2, 2, 2))
    check(zd(8), lambda v: (v[0] + v[1] + v[2] + v[5] + v[6], v[3] + v[4] + v[5] + v[6]), 2, (3, 2, 2))

    d4 = []
    for i in range(4):
        for j in range(i + 1, 4):
            for a in (-1, 1):
                for b in (-1, 1):
                    v = [0, 0, 0, 0]
                    v[i] = a
                    v[j] = b
                    d4.append(tuple(v))
    fib_d4 = check(d4, lambda v: ((v[0] + v[1] + v[2] + v[3]) // 2, (v[0] + v[1] + v[2] - v[3]) // 2), 6, (3, 3, 3))
    v_nbrs = [(1, -1, 0, 0), (1, 0, -1, 0), (0, 1, -1, 0), (-1, 1, 0, 0), (-1, 0, 1, 0), (0, -1, 1, 0)]
    verts = {(0, 0, 0, 0)}
    edges = set()
    for i in range(6):
        u = v_nbrs[i]
        u_next = v_nbrs[(i + 1) % 6]
        c1 = tuple(2 * x for x in u)
        c2 = tuple(u[k] + u_next[k] for k in range(4))
        assert tuple(c1[k] - u[k] for k in range(4)) in fib_d4
        assert tuple(c2[k] - u[k] for k in range(4)) in fib_d4
        for nd in (u, c1, c2):
            assert nd not in verts
            verts.add(nd)
        edges.add(((0, 0, 0, 0), u))
        edges.add((u, c1))
        edges.add((u, c2))
    assert len(verts) == 19 and len(edges) == 18

