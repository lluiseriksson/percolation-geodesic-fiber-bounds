/-!
# Constructive Finite-Poset Monotone Coupling & Exact Kesten–Wierman Cubics
(Pure `Init`, Zero `Classical.choice`, Zero `sorry`, Zero `native_decide`)

1. Proves that for ANY finite poset `(Fin M, le)` and ANY nonnegative coupling matrix
   `T : Fin M → Fin M → Nat` supported on monotone pairs (`T a b > 0 → le b a`) with
   row marginals `mu` and column marginals `nu`, EVERY upper set `U` satisfies
   `∑_{b ∈ U} nu b ≤ ∑_{a ∈ U} mu a` (constructive Strassen stochastic domination).
2. Kernel-checks (`decide`) the exact Kesten–Wierman critical surface inequalities
   `q1 + q2 + q3 - q1 * q2 * q3 > 1` for every quotient projection used in Theorem 2.
-/

namespace PercolationBounds.PosetCoupling

/-- Sum of `f i` for `i : Fin M`. -/
def finSum : {M : Nat} → (Fin M → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

theorem finSum_le {M : Nat} (f g : Fin M → Nat) (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction M with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [finSum]
    exact Nat.add_le_add (ih _ _ (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSum_congr {M : Nat} (f g : Fin M → Nat) (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction M with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih _ _ (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_add {M : Nat} (f g : Fin M → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction M with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    have h1 : ∀ a b c d : Nat, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d
      rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]
    exact h1 _ _ _ _

theorem finSum_swap {M N : Nat} (f : Fin M → Fin N → Nat) :
    finSum (fun a => finSum (fun b => f a b)) = finSum (fun b => finSum (fun a => f a b)) := by
  induction M with
  | zero =>
    simp only [finSum]
    induction N with
    | zero => rfl
    | succ n ihn =>
      simp only [finSum]
      rw [← ihn (fun a b => f a b.castSucc)]
  | succ m ihm =>
    simp only [finSum]
    rw [ihm (fun a b => f a.castSucc b)]
    rw [← finSum_add]

/-- Indicator multiplier `match flag with | true => x | false => 0`. -/
def mask : Bool → Nat → Nat
  | true, x => x
  | false, _ => 0

theorem mask_finSum {M : Nat} (flag : Bool) (f : Fin M → Nat) :
    mask flag (finSum f) = finSum (fun i => mask flag (f i)) := by
  cases flag with
  | true =>
    rfl
  | false =>
    simp only [mask]
    induction M with
    | zero => rfl
    | succ k ih =>
      simp only [finSum]
      rw [← ih (fun i => f i.castSucc)]

/-- Constructive Finite-Poset Monotone Coupling Theorem:
    Any nonnegative coupling matrix `T` supported on `{(a, b) | le b a}` with marginals
    `mu` (rows) and `nu` (columns) implies upper-set stochastic domination for every
    upward-closed event `U`. -/
theorem monotone_coupling_upper_set_domination {M : Nat}
    (le : Fin M → Fin M → Prop)
    (mu nu : Fin M → Nat)
    (T : Fin M → Fin M → Nat)
    (U : Fin M → Bool)
    (hUp : ∀ a b : Fin M, U b = true → le b a → U a = true)
    (hSupp : ∀ a b : Fin M, 0 < T a b → le b a)
    (hRow : ∀ a : Fin M, finSum (fun b => T a b) = mu a)
    (hCol : ∀ b : Fin M, finSum (fun a => T a b) = nu b) :
    finSum (fun b => mask (U b) (nu b)) ≤ finSum (fun a => mask (U a) (mu a)) := by
  have hLHS :
      finSum (fun b => mask (U b) (nu b)) =
      finSum (fun a => finSum (fun b => mask (U b) (T a b))) := by
    calc
      finSum (fun b => mask (U b) (nu b))
          = finSum (fun b => mask (U b) (finSum (fun a => T a b))) := by
              apply finSum_congr; intro b; rw [hCol b]
      _   = finSum (fun b => finSum (fun a => mask (U b) (T a b))) := by
              apply finSum_congr; intro b; exact mask_finSum (U b) (fun a => T a b)
      _   = finSum (fun a => finSum (fun b => mask (U b) (T a b))) :=
              (finSum_swap (fun a b => mask (U b) (T a b))).symm
  have hRHS :
      finSum (fun a => mask (U a) (mu a)) =
      finSum (fun a => finSum (fun b => mask (U a) (T a b))) := by
    calc
      finSum (fun a => mask (U a) (mu a))
          = finSum (fun a => mask (U a) (finSum (fun b => T a b))) := by
              apply finSum_congr; intro a; rw [hRow a]
      _   = finSum (fun a => finSum (fun b => mask (U a) (T a b))) := by
              apply finSum_congr; intro a; exact mask_finSum (U a) (fun b => T a b)
  rw [hLHS, hRHS]
  apply finSum_le
  intro a
  apply finSum_le
  intro b
  cases hUb : U b with
  | false =>
    simp only [mask]
    exact Nat.zero_le _
  | true =>
    cases hTab : T a b with
    | zero =>
      simp only [mask]
      cases U a <;> exact Nat.le_refl 0
    | succ k =>
      have hpos : 0 < T a b := by rw [hTab]; exact Nat.succ_pos k
      have hle : le b a := hSupp a b hpos
      have hUa : U a = true := hUp a b hUb hle
      rw [hUa, ← hTab]
      simp only [mask]
      exact Nat.le_refl _

/-! ### Kernel-Checked Exact Kesten–Wierman Critical Surface Cubics (`decide`) -/

/-- Exact cleared-denominator check of `q1 + q2 + q3 - q1 * q2 * q3 > 1`
    for rationals `qi = ni / di` with `0 < di`. -/
def kwCubicSupercritical (n1 d1 n2 d2 n3 d3 : Nat) : Bool :=
  let lhs := n1 * d2 * d3 + n2 * d1 * d3 + n3 * d1 * d2
  let rhs := d1 * d2 * d3 + n1 * n2 * n3
  decide (rhs < lhs)

/-- Isotropic triangular lattice `q_T = 8682409 / 25000000` satisfies `3q - q^3 > 1`
    (used for `BCC`, `Z^4`, `Z^7`, `D_4`, and asymptotic `Z^d` Borel theorem). -/
theorem kw_isotropic_T :
    kwCubicSupercritical 8682409 25000000 8682409 25000000 8682409 25000000 = true := by
  decide

/-- Anisotropic FCC quotient `q1 = 243057/1000000`, `q2 = q3 = 3977/10000` satisfies
    `q1 + 2 q2 - q1 q2^2 > 1`. -/
theorem kw_aniso_FCC :
    kwCubicSupercritical 243057 1000000 3977 10000 3977 10000 = true := by
  decide

/-- Anisotropic `Z^8` quotient `q1 = 418477/1000000`, `q2 = q3 = 311/1000` satisfies
    `q1 + 2 q2 - q1 q2^2 > 1`. -/
theorem kw_aniso_Z8 :
    kwCubicSupercritical 418477 1000000 311 1000 311 1000 = true := by
  decide

/-- No-fiber `Z^5` quotient `p = 114163/500000`, `m = (1, 2, 2)`:
    `q1 = p`, `q2 = q3 = 1 - (1 - p)^2` satisfies `q1 + 2 q2 - q1 q2^2 > 1`. -/
theorem kw_nofiber_Z5 :
    let A := 114163
    let B := 500000
    let q2n := B * B - (B - A) * (B - A)
    let q2d := B * B
    kwCubicSupercritical A B q2n q2d q2n q2d = true := by
  decide

/-- No-fiber `Z^6` quotient `p = 1921/10000`, `m = (2, 2, 2)`:
    `q = 1 - (1 - p)^2` satisfies `3 q - q^3 > 1`. -/
theorem kw_nofiber_Z6 :
    let A := 1921
    let B := 10000
    let qn := B * B - (B - A) * (B - A)
    let qd := B * B
    kwCubicSupercritical qn qd qn qd qn qd = true := by
  decide

end PercolationBounds.PosetCoupling
