/-!
# Collatz–Wielandt Positive Sub-Eigenvector Contraction (Pure `Init`, Zero `Classical.choice`)

For any finite weighted directed multigraph `(N, adj)` with nonnegative integer edge weights,
if a strictly positive integer vector `V : Fin N → Nat` (`∀ u, minV ≤ V u`) satisfies
`rowSum adj V u ≤ R * V u` for every state `u`, then the total weight of all length-`n`
directed walks starting from `u` satisfies:
  `totalPathWeight adj n u * minV ≤ R ^ n * V u`.
When `R < S` (where `S` is the common rational denominator), dividing by `S ^ n` yields
strict exponential decay `(R / S) ^ n`, proving subcriticality (`p < p_c`).
-/

namespace PercolationBounds.CollatzWielandt

/-- Sum of `f e` over a list of edges. -/
def listSum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + listSum f xs

theorem listSum_le_of_pointwise {α : Type} (f g : α → Nat) (l : List α)
    (h : ∀ x, f x ≤ g x) : listSum f l ≤ listSum g l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [listSum]
    exact Nat.add_le_add (h x) ih

theorem listSum_mul_right {α : Type} (f : α → Nat) (c : Nat) (l : List α) :
    listSum (fun x => f x * c) l = listSum f l * c := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, ih, Nat.add_mul]

theorem listSum_mul_left {α : Type} (c : Nat) (f : α → Nat) (l : List α) :
    listSum (fun x => c * f x) l = c * listSum f l := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, ih, Nat.mul_add]

/-- Weighted row sum `(A V)_u = ∑_{(w, wt) ∈ adj u} wt * V w`. -/
def rowSum {N : Nat} (adj : Fin N → List (Fin N × Nat)) (V : Fin N → Nat) (u : Fin N) : Nat :=
  listSum (fun e => e.2 * V e.1) (adj u)

/-- Total weight of all length-`n` directed walks starting at state `u`. -/
def totalPathWeight {N : Nat} (adj : Fin N → List (Fin N × Nat)) : Nat → Fin N → Nat
  | 0, _ => 1
  | n + 1, u => listSum (fun e => e.2 * totalPathWeight adj n e.1) (adj u)

/-- Core Collatz–Wielandt contraction theorem over exact `Nat`. -/
theorem subeigen_contraction {N : Nat}
    (adj : Fin N → List (Fin N × Nat))
    (V : Fin N → Nat) (minV R : Nat)
    (hmin : ∀ u : Fin N, minV ≤ V u)
    (hsub : ∀ u : Fin N, rowSum adj V u ≤ R * V u) :
    ∀ (n : Nat) (u : Fin N), totalPathWeight adj n u * minV ≤ R ^ n * V u := by
  intro n
  induction n with
  | zero =>
    intro u
    simp only [totalPathWeight, Nat.pow_zero, Nat.one_mul]
    exact hmin u
  | succ k ih =>
    intro u
    simp only [totalPathWeight]
    rw [← listSum_mul_right]
    have hstep1 :
        listSum (fun e => e.2 * totalPathWeight adj k e.1 * minV) (adj u) ≤
        listSum (fun e => e.2 * (R ^ k * V e.1)) (adj u) := by
      apply listSum_le_of_pointwise
      intro e
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left e.2 (ih e.1)
    have hrearr :
        listSum (fun e => e.2 * (R ^ k * V e.1)) (adj u) =
        R ^ k * rowSum adj V u := by
      simp only [rowSum, ← listSum_mul_left]
      have hfun : (fun e : Fin N × Nat => e.2 * (R ^ k * V e.1)) =
                  (fun e : Fin N × Nat => R ^ k * (e.2 * V e.1)) := by
        funext e
        rw [Nat.mul_left_comm]
      rw [hfun]
    have hstep2 : R ^ k * rowSum adj V u ≤ R ^ k * (R * V u) :=
      Nat.mul_le_mul_left (R ^ k) (hsub u)
    have hpow : R ^ k * (R * V u) = R ^ (k + 1) * V u := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ]
    exact Nat.le_trans hstep1 (by rw [hrearr]; exact Nat.le_trans hstep2 (Nat.le_of_eq hpow))

/-- Strict geometric contraction whenever `R < S` and `n ≥ 1`. -/
theorem strict_power_lt {R S : Nat} (hRS : R < S) : ∀ n : Nat, 0 < n → R ^ n < S ^ n := by
  intro n hn
  induction n with
  | zero => cases hn
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.pow_one, Nat.pow_one]
      exact hRS
    | succ m =>
      have hk : R ^ (m + 1) < S ^ (m + 1) := ih (Nat.succ_pos m)
      have hSpos : 0 < S := Nat.lt_of_le_of_lt (Nat.zero_le R) hRS
      have hpowSpos : 0 < S ^ (m + 1) := Nat.pow_pos hSpos
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : R ^ (m + 1) * R ≤ S ^ (m + 1) * R := Nat.mul_le_mul_right R (Nat.le_of_lt hk)
      have h2 : S ^ (m + 1) * R < S ^ (m + 1) * S := Nat.mul_lt_mul_of_pos_left hRS hpowSpos
      exact Nat.lt_of_le_of_lt h1 h2

end PercolationBounds.CollatzWielandt
