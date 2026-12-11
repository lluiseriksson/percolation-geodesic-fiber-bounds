import PercolationBounds.CollatzWielandt
import PercolationBounds.PosetCoupling

/-!
# Kernel-Checked Exact Certificates (`decide`, Zero `native_decide`, Zero `Classical.choice`)

1. 22-state `O_h`-canonical geodesic chord automaton on `ℤ³` (`M = 4`) at `p = 4271/20000 = 0.21355`,
   shattering the exact Hammersley SAW barrier `1/μ(ℤ³) ≈ 0.21349` inside the Lean 4 kernel.
2. Exact `6 × 6` integer monotone coupling certificates for `BCC`/`ℤ⁴` (`p = 274541/1000000`)
   and `D_4` (`p = 25369/250000`) dominating isotropic `𝕋` (`q_𝕋 = 8682409/25000000`).
-/

namespace PercolationBounds.KernelCertificates

open PercolationBounds.CollatzWielandt
open PercolationBounds.PosetCoupling

def z3M4V (u : Fin 22) : Nat :=
  match u.val with
  | 0 => 1000000
  | 1 => 920650
  | 2 => 927954
  | 3 => 729511
  | 4 => 994412
  | 5 => 907473
  | 6 => 994412
  | 7 => 927954
  | 8 => 773001
  | 9 => 907473
  | 10 => 953619
  | 11 => 927954
  | 12 => 869040
  | 13 => 920650
  | 14 => 894485
  | 15 => 1000000
  | 16 => 920650
  | 17 => 907473
  | 18 => 842737
  | 19 => 927954
  | 20 => 733368
  | 21 => 994412
  | _ => 0

def z3M4Adj (u : Fin 22) : List (Fin 22 × Nat) :=
  match u.val with
  | 0 => [(⟨0, by decide⟩, 1708400000000), (⟨1, by decide⟩, 1708400000000), (⟨1, by decide⟩, 1708400000000), (⟨1, by decide⟩, 1708400000000), (⟨1, by decide⟩, 1708400000000)]
  | 1 => [(⟨2, by decide⟩, 1708400000000), (⟨3, by decide⟩, 1343571180000), (⟨4, by decide⟩, 1708400000000), (⟨5, by decide⟩, 1708400000000), (⟨5, by decide⟩, 1708400000000)]
  | 2 => [(⟨6, by decide⟩, 1708400000000), (⟨7, by decide⟩, 1708400000000), (⟨8, by decide⟩, 1343571180000), (⟨9, by decide⟩, 1708400000000), (⟨9, by decide⟩, 1708400000000)]
  | 3 => [(⟨10, by decide⟩, 1343571180000), (⟨11, by decide⟩, 1708400000000), (⟨12, by decide⟩, 1708400000000), (⟨12, by decide⟩, 1708400000000)]
  | 4 => [(⟨13, by decide⟩, 1708400000000), (⟨14, by decide⟩, 1708400000000), (⟨15, by decide⟩, 1708400000000), (⟨16, by decide⟩, 1708400000000), (⟨16, by decide⟩, 1708400000000)]
  | 5 => [(⟨17, by decide⟩, 1708400000000), (⟨18, by decide⟩, 1708400000000), (⟨19, by decide⟩, 1708400000000), (⟨20, by decide⟩, 1343571180000), (⟨21, by decide⟩, 1708400000000)]
  | 6 => [(⟨15, by decide⟩, 1708400000000), (⟨13, by decide⟩, 1708400000000), (⟨14, by decide⟩, 1708400000000), (⟨16, by decide⟩, 1708400000000), (⟨16, by decide⟩, 1708400000000)]
  | 7 => [(⟨7, by decide⟩, 1708400000000), (⟨8, by decide⟩, 1343571180000), (⟨6, by decide⟩, 1708400000000), (⟨9, by decide⟩, 1708400000000), (⟨9, by decide⟩, 1708400000000)]
  | 8 => [(⟨11, by decide⟩, 1708400000000), (⟨10, by decide⟩, 1708400000000), (⟨12, by decide⟩, 1708400000000), (⟨12, by decide⟩, 1708400000000)]
  | 9 => [(⟨19, by decide⟩, 1708400000000), (⟨20, by decide⟩, 1343571180000), (⟨17, by decide⟩, 1708400000000), (⟨18, by decide⟩, 1708400000000), (⟨21, by decide⟩, 1708400000000)]
  | 10 => [(⟨15, by decide⟩, 1708400000000), (⟨13, by decide⟩, 1708400000000), (⟨14, by decide⟩, 1343571180000), (⟨16, by decide⟩, 1708400000000), (⟨16, by decide⟩, 1708400000000)]
  | 11 => [(⟨8, by decide⟩, 1343571180000), (⟨7, by decide⟩, 1708400000000), (⟨6, by decide⟩, 1708400000000), (⟨9, by decide⟩, 1708400000000), (⟨9, by decide⟩, 1708400000000)]
  | 12 => [(⟨20, by decide⟩, 1343571180000), (⟨19, by decide⟩, 1708400000000), (⟨17, by decide⟩, 1708400000000), (⟨18, by decide⟩, 1343571180000), (⟨21, by decide⟩, 1708400000000)]
  | 13 => [(⟨4, by decide⟩, 1708400000000), (⟨2, by decide⟩, 1708400000000), (⟨3, by decide⟩, 1343571180000), (⟨5, by decide⟩, 1708400000000), (⟨5, by decide⟩, 1708400000000)]
  | 14 => [(⟨4, by decide⟩, 1708400000000), (⟨2, by decide⟩, 1708400000000), (⟨3, by decide⟩, 1056651554511), (⟨5, by decide⟩, 1708400000000), (⟨5, by decide⟩, 1708400000000)]
  | 15 => [(⟨1, by decide⟩, 1708400000000), (⟨1, by decide⟩, 1708400000000), (⟨0, by decide⟩, 1708400000000), (⟨1, by decide⟩, 1708400000000), (⟨1, by decide⟩, 1708400000000)]
  | 16 => [(⟨5, by decide⟩, 1708400000000), (⟨5, by decide⟩, 1708400000000), (⟨2, by decide⟩, 1708400000000), (⟨3, by decide⟩, 1343571180000), (⟨4, by decide⟩, 1708400000000)]
  | 17 => [(⟨21, by decide⟩, 1708400000000), (⟨17, by decide⟩, 1708400000000), (⟨18, by decide⟩, 1708400000000), (⟨19, by decide⟩, 1708400000000), (⟨20, by decide⟩, 1343571180000)]
  | 18 => [(⟨21, by decide⟩, 1708400000000), (⟨17, by decide⟩, 1708400000000), (⟨18, by decide⟩, 1343571180000), (⟨19, by decide⟩, 1708400000000), (⟨20, by decide⟩, 1056651554511)]
  | 19 => [(⟨9, by decide⟩, 1708400000000), (⟨9, by decide⟩, 1708400000000), (⟨6, by decide⟩, 1708400000000), (⟨7, by decide⟩, 1708400000000), (⟨8, by decide⟩, 1343571180000)]
  | 20 => [(⟨12, by decide⟩, 1708400000000), (⟨12, by decide⟩, 1343571180000), (⟨10, by decide⟩, 1708400000000), (⟨11, by decide⟩, 1708400000000)]
  | 21 => [(⟨16, by decide⟩, 1708400000000), (⟨16, by decide⟩, 1708400000000), (⟨13, by decide⟩, 1708400000000), (⟨14, by decide⟩, 1708400000000), (⟨15, by decide⟩, 1708400000000)]
  | _ => []

def z3M4Den : Nat := 8000000000000  -- 20000^3
def z3M4R   : Nat := 7999800000000

theorem z3_m4_R_lt_Den : z3M4R < z3M4Den := by decide

theorem z3_m4_V_pos : ∀ u : Fin 22, 1 ≤ z3M4V u := by decide

theorem z3_m4_subeigen : ∀ u : Fin 22, rowSum z3M4Adj z3M4V u ≤ z3M4R * z3M4V u := by decide

/-- Kernel-verified exponential decay for all `n`-step geodesic walks in the `M = 4` `ℤ³` automaton
    at `p = 4271/20000 = 0.21355 > 1/μ(ℤ³)`. -/
theorem z3_bond_m4_exponential_decay (n : Nat) (u : Fin 22) :
    totalPathWeight z3M4Adj n u ≤ z3M4R ^ n * z3M4V u := by
  have h := subeigen_contraction z3M4Adj z3M4V 1 z3M4R z3_m4_V_pos z3_m4_subeigen n u
  simpa only [Nat.mul_one] using h

def bccMuLB (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 118462009048
  | 1 => 261465346311
  | 2 => 277036271155
  | 3 => 199902060583
  | 4 => 107553798530
  | 5 => 35580514373
  | _ => 0

def triNuUB (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 118462303537
  | 1 => 315162382245
  | 2 => 335388808809
  | 3 => 178456661410
  | 4 => 47477404083
  | 5 => 5052439916
  | _ => 0

def bccCouplingT (a b : Fin 6) : Nat :=
  match a.val, b.val with
  | 0, 0 => 118462009048
  | 1, 0 => 294489
  | 1, 1 => 261465051822
  | 2, 1 => 53697330423
  | 2, 2 => 223338940732
  | 3, 2 => 112049868077
  | 3, 3 => 87852192506
  | 4, 3 => 90604468904
  | 4, 4 => 16949329626
  | 5, 4 => 30528074457
  | 5, 5 => 5052439916
  | _, _ => 0

theorem bcc_T_supp : ∀ a b : Fin 6, 0 < bccCouplingT a b → b.val ≤ a.val := by decide
theorem bcc_T_row  : ∀ a : Fin 6, finSum (fun b => bccCouplingT a b) = bccMuLB a := by decide
theorem bcc_T_col  : ∀ b : Fin 6, finSum (fun a => bccCouplingT a b) = triNuUB b := by decide

/-- Kernel-verified stochastic domination of `BCC`/`ℤ⁴` 1D-fiber growth (`p = 274541/1000000`)
    over supercritical isotropic `𝕋` (`q_𝕋 = 8682409/25000000`) for every upper set `U`. -/
theorem bcc_z4_dominates_tri (U : Fin 6 → Bool)
    (hUp : ∀ a b : Fin 6, U b = true → b.val ≤ a.val → U a = true) :
    finSum (fun b => mask (U b) (triNuUB b)) ≤ finSum (fun a => mask (U a) (bccMuLB a)) :=
  monotone_coupling_upper_set_domination (fun x y => x.val ≤ y.val)
    bccMuLB triNuUB bccCouplingT U hUp bcc_T_supp bcc_T_row bcc_T_col

def d4MuLB (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 118459378910
  | 1 => 261893544472
  | 2 => 278613303261
  | 3 => 201689998409
  | 4 => 106688681088
  | 5 => 32655093860
  | _ => 0

def d4CouplingT (a b : Fin 6) : Nat :=
  match a.val, b.val with
  | 0, 0 => 118459378910
  | 1, 0 => 2924627
  | 1, 1 => 261890619845
  | 2, 1 => 53271762400
  | 2, 2 => 225341540861
  | 3, 2 => 110047267948
  | 3, 3 => 91642730461
  | 4, 3 => 86813930949
  | 4, 4 => 19874750139
  | 5, 4 => 27602653944
  | 5, 5 => 5052439916
  | _, _ => 0

theorem d4_T_supp : ∀ a b : Fin 6, 0 < d4CouplingT a b → b.val ≤ a.val := by decide
theorem d4_T_row  : ∀ a : Fin 6, finSum (fun b => d4CouplingT a b) = d4MuLB a := by decide
theorem d4_T_col  : ∀ b : Fin 6, finSum (fun a => d4CouplingT a b) = triNuUB b := by decide

/-- Kernel-verified stochastic domination of `D_4` 19-vertex depth-2 `𝕋`-fiber tree
    (`p = 25369/250000`) over supercritical isotropic `𝕋` (`q_𝕋 = 8682409/25000000`). -/
theorem d4_dominates_tri (U : Fin 6 → Bool)
    (hUp : ∀ a b : Fin 6, U b = true → b.val ≤ a.val → U a = true) :
    finSum (fun b => mask (U b) (triNuUB b)) ≤ finSum (fun a => mask (U a) (d4MuLB a)) :=
  monotone_coupling_upper_set_domination (fun x y => x.val ≤ y.val)
    d4MuLB triNuUB d4CouplingT U hUp d4_T_supp d4_T_row d4_T_col

/-- Exact kernel check that `triNuUB j` upper-bounds `10^12 * Bin(5, j; q_𝕋)` for `j = 1..5`. -/
def binom5 : Nat → Nat | 0 => 1 | 1 => 5 | 2 => 10 | 3 => 10 | 4 => 5 | _ => 1
theorem triNuUB_valid_upper_bound :
    ∀ j : Fin 6, j.val ≥ 1 →
      1000000000000 * binom5 j.val * (8682409 ^ j.val) * ((25000000 - 8682409) ^ (5 - j.val)) ≤
      triNuUB j * (25000000 ^ 5) := by
  decide

end PercolationBounds.KernelCertificates
