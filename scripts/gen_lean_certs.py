#!/usr/bin/env python3
"""Generate PercolationBounds/KernelCertificates.lean, PercolationBounds.lean,
and PercolationBounds/AuditAxioms.lean from exact JSON certificates (zero floats)."""

from fractions import Fraction
import json
import os
import sys

sys.set_int_max_str_digits(100000)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_zero_float as vz


def floor_frac(fr):
    return fr.numerator // fr.denominator


def ceil_frac(fr):
    return (fr.numerator + fr.denominator - 1) // fr.denominator


def build_scaled_1d_coupling(mu, nu, scale):
    mu_lb = [floor_frac(scale * x) for x in mu]
    mu_lb[0] += scale - sum(mu_lb)
    nu_ub = [0] + [ceil_frac(scale * nu[j]) for j in range(1, 6)]
    nu_ub[0] = scale - sum(nu_ub[1:])
    assert mu_lb[0] >= 0 and nu_ub[0] >= 0
    assert sum(mu_lb) == scale and sum(nu_ub) == scale
    # Verify conservative direction
    for j in range(1, 6):
        assert Fraction(mu_lb[j], scale) <= mu[j]
        assert Fraction(nu_ub[j], scale) >= nu[j]
    # Greedy northwest-corner integer coupling
    T = [[0] * 6 for _ in range(6)]
    rm = list(mu_lb)
    rn = list(nu_ub)
    a = 0
    b = 0
    while a < 6 and b < 6:
        f = rm[a] if rm[a] <= rn[b] else rn[b]
        if f > 0:
            assert a >= b
            T[a][b] = f
            rm[a] -= f
            rn[b] -= f
        if rm[a] == 0:
            a += 1
        if b < 6 and rn[b] == 0:
            b += 1
    assert all(x == 0 for x in rm) and all(x == 0 for x in rn)
    return mu_lb, nu_ub, T


def format_fin6_fn(name, vals):
    lines = [f"def {name} (i : Fin 6) : Nat :=", "  match i.val with"]
    for i, v in enumerate(vals):
        lines.append(f"  | {i} => {v}")
    lines.append("  | _ => 0")
    return "\n".join(lines)


def format_fin6_mat(name, mat):
    lines = [f"def {name} (a b : Fin 6) : Nat :="]
    lines.append("  match a.val, b.val with")
    for a in range(6):
        for b in range(6):
            if mat[a][b] != 0:
                lines.append(f"  | {a}, {b} => {mat[a][b]}")
    lines.append("  | _, _ => 0")
    return "\n".join(lines)


def main():
    repo = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    with open(os.path.join(repo, "certificates", "z3_bond_m4_lean.json"), "r", encoding="utf-8") as f:
        m4 = json.load(f)
    with open(os.path.join(repo, "certificates", "upper_bounds_exact.json"), "r", encoding="utf-8") as f:
        up = json.load(f)

    # 1. Z^3 bond M=4 weighted edges
    A, B, max_nc = m4["p_num"], m4["p_den"], m4["max_nc"]
    Dtot = B ** (1 + max_nc)
    R_bound = 7999800000000  # strictly < Dtot = 8000000000000
    assert R_bound < Dtot
    V = m4["V"]
    weighted_adj = []
    for u in range(22):
        row = []
        lhs = 0
        for w, nc in m4["adj"][u]:
            wt = A * ((B - A) ** nc) * (B ** (max_nc - nc))
            row.append((w, wt))
            lhs += wt * V[w]
        assert lhs <= R_bound * V[u], f"State {u}: {lhs} > {R_bound * V[u]}"
        weighted_adj.append(row)

    # 2. BCC/Z^4 scaled 6x6 integer coupling (SCALE = 10^12)
    scale = 10 ** 12
    c_bcc = up["BCC_Z4"]
    p_bcc = vz.frac_from_pair(c_bcc["p"])
    q_tri = vz.frac_from_pair(c_bcc["q_tri"])
    fdist_bcc = vz.fiber_1d_dist_lower(p_bcc, c_bcc["Kmax"])
    omp = Fraction(1, 1) - p_bcc
    mu_bcc = [Fraction(0, 1)] * 6
    for k, pk in fdist_bcc.items():
        rk = omp ** k
        po = Fraction(1, 1) - rk
        for j in range(6):
            mu_bcc[j] += pk * vz.comb(5, j) * (po ** j) * (rk ** (5 - j))
    nu_tri = [vz.comb(5, j) * (q_tri ** j) * ((Fraction(1, 1) - q_tri) ** (5 - j)) for j in range(6)]
    bcc_mu, tri_nu, bcc_T = build_scaled_1d_coupling(mu_bcc, nu_tri, scale)

    # 3. D_4 (4D FCC) scaled 6x6 integer coupling (SCALE = 10^12)
    c_d4 = up["D4_4DFCC"]
    p_d4 = vz.frac_from_pair(c_d4["p"])
    fdist_d4 = vz.tree2_2d_T_fiber_dist(p_d4)
    omp_d4 = Fraction(1, 1) - p_d4
    mu_d4 = [Fraction(0, 1)] * 6
    for k, pk in fdist_d4.items():
        rk = omp_d4 ** (3 * k)
        po = Fraction(1, 1) - rk
        for j in range(6):
            mu_d4[j] += pk * vz.comb(5, j) * (po ** j) * (rk ** (5 - j))
    d4_mu, _, d4_T = build_scaled_1d_coupling(mu_d4, nu_tri, scale)

    # Build KernelCertificates.lean
    out = []
    out.append("import PercolationBounds.CollatzWielandt")
    out.append("import PercolationBounds.PosetCoupling\n")
    out.append("/-!")
    out.append("# Kernel-Checked Exact Certificates (`decide`, Zero `native_decide`, Zero `Classical.choice`)")
    out.append("")
    out.append("1. 22-state `O_h`-canonical geodesic chord automaton on `ℤ³` (`M = 4`) at `p = 4271/20000 = 0.21355`,")
    out.append("   shattering the exact Hammersley SAW barrier `1/μ(ℤ³) ≈ 0.21349` inside the Lean 4 kernel.")
    out.append("2. Exact `6 × 6` integer monotone coupling certificates for `BCC`/`ℤ⁴` (`p = 274541/1000000`)")
    out.append("   and `D_4` (`p = 25369/250000`) dominating isotropic `𝕋` (`q_𝕋 = 8682409/25000000`).")
    out.append("-/\n")
    out.append("namespace PercolationBounds.KernelCertificates\n")
    out.append("open PercolationBounds.CollatzWielandt")
    out.append("open PercolationBounds.PosetCoupling\n")

    # Z^3 M=4 definitions
    out.append("def z3M4V (u : Fin 22) : Nat :=")
    out.append("  match u.val with")
    for u, val in enumerate(V):
        out.append(f"  | {u} => {val}")
    out.append("  | _ => 0")
    out.append("")
    out.append("def z3M4Adj (u : Fin 22) : List (Fin 22 × Nat) :=")
    out.append("  match u.val with")
    for u, row in enumerate(weighted_adj):
        items = ", ".join(f"(⟨{w}, by decide⟩, {wt})" for w, wt in row)
        out.append(f"  | {u} => [{items}]")
    out.append("  | _ => []")
    out.append("")
    out.append("def z3M4Den : Nat := 8000000000000  -- 20000^3")
    out.append(f"def z3M4R   : Nat := {R_bound}\n")
    out.append("theorem z3_m4_R_lt_Den : z3M4R < z3M4Den := by decide\n")
    out.append("theorem z3_m4_V_pos : ∀ u : Fin 22, 1 ≤ z3M4V u := by decide\n")
    out.append("theorem z3_m4_subeigen : ∀ u : Fin 22, rowSum z3M4Adj z3M4V u ≤ z3M4R * z3M4V u := by decide\n")
    out.append("/-- Kernel-verified exponential decay for all `n`-step geodesic walks in the `M = 4` `ℤ³` automaton")
    out.append("    at `p = 4271/20000 = 0.21355 > 1/μ(ℤ³)`. -/")
    out.append("theorem z3_bond_m4_exponential_decay (n : Nat) (u : Fin 22) :")
    out.append("    totalPathWeight z3M4Adj n u ≤ z3M4R ^ n * z3M4V u := by")
    out.append("  have h := subeigen_contraction z3M4Adj z3M4V 1 z3M4R z3_m4_V_pos z3_m4_subeigen n u")
    out.append("  simpa only [Nat.mul_one] using h\n")

    # BCC / Z^4 coupling
    out.append(format_fin6_fn("bccMuLB", bcc_mu))
    out.append("")
    out.append(format_fin6_fn("triNuUB", tri_nu))
    out.append("")
    out.append(format_fin6_mat("bccCouplingT", bcc_T))
    out.append("")
    out.append("theorem bcc_T_supp : ∀ a b : Fin 6, 0 < bccCouplingT a b → b.val ≤ a.val := by decide")
    out.append("theorem bcc_T_row  : ∀ a : Fin 6, finSum (fun b => bccCouplingT a b) = bccMuLB a := by decide")
    out.append("theorem bcc_T_col  : ∀ b : Fin 6, finSum (fun a => bccCouplingT a b) = triNuUB b := by decide\n")
    out.append("/-- Kernel-verified stochastic domination of `BCC`/`ℤ⁴` 1D-fiber growth (`p = 274541/1000000`)")
    out.append("    over supercritical isotropic `𝕋` (`q_𝕋 = 8682409/25000000`) for every upper set `U`. -/")
    out.append("theorem bcc_z4_dominates_tri (U : Fin 6 → Bool)")
    out.append("    (hUp : ∀ a b : Fin 6, U b = true → b.val ≤ a.val → U a = true) :")
    out.append("    finSum (fun b => mask (U b) (triNuUB b)) ≤ finSum (fun a => mask (U a) (bccMuLB a)) :=")
    out.append("  monotone_coupling_upper_set_domination (fun x y => x.val ≤ y.val)")
    out.append("    bccMuLB triNuUB bccCouplingT U hUp bcc_T_supp bcc_T_row bcc_T_col\n")

    # D_4 coupling
    out.append(format_fin6_fn("d4MuLB", d4_mu))
    out.append("")
    out.append(format_fin6_mat("d4CouplingT", d4_T))
    out.append("")
    out.append("theorem d4_T_supp : ∀ a b : Fin 6, 0 < d4CouplingT a b → b.val ≤ a.val := by decide")
    out.append("theorem d4_T_row  : ∀ a : Fin 6, finSum (fun b => d4CouplingT a b) = d4MuLB a := by decide")
    out.append("theorem d4_T_col  : ∀ b : Fin 6, finSum (fun a => d4CouplingT a b) = triNuUB b := by decide\n")
    out.append("/-- Kernel-verified stochastic domination of `D_4` 19-vertex depth-2 `𝕋`-fiber tree")
    out.append("    (`p = 25369/250000`) over supercritical isotropic `𝕋` (`q_𝕋 = 8682409/25000000`). -/")
    out.append("theorem d4_dominates_tri (U : Fin 6 → Bool)")
    out.append("    (hUp : ∀ a b : Fin 6, U b = true → b.val ≤ a.val → U a = true) :")
    out.append("    finSum (fun b => mask (U b) (triNuUB b)) ≤ finSum (fun a => mask (U a) (d4MuLB a)) :=")
    out.append("  monotone_coupling_upper_set_domination (fun x y => x.val ≤ y.val)")
    out.append("    d4MuLB triNuUB d4CouplingT U hUp d4_T_supp d4_T_row d4_T_col\n")

    # Kernel check that triNuUB[j] >= ceil(10^12 * Bin(5, j; q_T)) for j = 1..5!
    out.append("/-- Exact kernel check that `triNuUB j` upper-bounds `10^12 * Bin(5, j; q_𝕋)` for `j = 1..5`. -/")
    out.append("def binom5 : Nat → Nat | 0 => 1 | 1 => 5 | 2 => 10 | 3 => 10 | 4 => 5 | _ => 1")
    out.append("theorem triNuUB_valid_upper_bound :")
    out.append("    ∀ j : Fin 6, j.val ≥ 1 →")
    out.append("      1000000000000 * binom5 j.val * (8682409 ^ j.val) * ((25000000 - 8682409) ^ (5 - j.val)) ≤")
    out.append("      triNuUB j * (25000000 ^ 5) := by")
    out.append("  decide\n")
    out.append("end PercolationBounds.KernelCertificates")

    lean_dir = os.path.join(repo, "lean")
    with open(os.path.join(lean_dir, "PercolationBounds", "KernelCertificates.lean"), "w", encoding="utf-8") as f:
        f.write("\n".join(out) + "\n")

    root_lean = """import PercolationBounds.CollatzWielandt
import PercolationBounds.RebatedChords
import PercolationBounds.PosetCoupling
import PercolationBounds.KernelCertificates
"""
    with open(os.path.join(lean_dir, "PercolationBounds.lean"), "w", encoding="utf-8") as f:
        f.write(root_lean)

    audit_lean = """import PercolationBounds

#print axioms PercolationBounds.CollatzWielandt.subeigen_contraction
#print axioms PercolationBounds.CollatzWielandt.strict_power_lt
#print axioms PercolationBounds.RebatedChords.rebated_single_overlap_bound
#print axioms PercolationBounds.RebatedChords.double_overlap_bound
#print axioms PercolationBounds.RebatedChords.site_sqrt_ceiling_sound
#print axioms PercolationBounds.RebatedChords.shift_x_injective
#print axioms PercolationBounds.RebatedChords.edge_endpoint_pigeonhole_two
#print axioms PercolationBounds.PosetCoupling.monotone_coupling_upper_set_domination
#print axioms PercolationBounds.PosetCoupling.kw_isotropic_T
#print axioms PercolationBounds.PosetCoupling.kw_aniso_FCC
#print axioms PercolationBounds.PosetCoupling.kw_aniso_Z8
#print axioms PercolationBounds.PosetCoupling.kw_nofiber_Z5
#print axioms PercolationBounds.PosetCoupling.kw_nofiber_Z6
#print axioms PercolationBounds.KernelCertificates.z3_bond_m4_exponential_decay
#print axioms PercolationBounds.KernelCertificates.bcc_z4_dominates_tri
#print axioms PercolationBounds.KernelCertificates.d4_dominates_tri
#print axioms PercolationBounds.KernelCertificates.triNuUB_valid_upper_bound
"""
    with open(os.path.join(lean_dir, "PercolationBounds", "AuditAxioms.lean"), "w", encoding="utf-8") as f:
        f.write(audit_lean)
    print("Generated KernelCertificates.lean, PercolationBounds.lean, and AuditAxioms.lean successfully.")


if __name__ == "__main__":
    main()
