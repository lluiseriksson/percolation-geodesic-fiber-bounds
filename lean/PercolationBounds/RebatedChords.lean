/-!
# Algebraic Foundations of Theorem 1: Rebated Chord-Overlap & Site-Witness Bounds
(Pure `Init`, Zero `Classical.choice`, Zero `sorry`)

Formalizes the exact integer/rational inequalities underpinning:
1. Bond percolation rebated chord-overlap dominance:
   - `k(e) = 1`: `(1 - p) ≤ √(1 - p^2) / (1 + p)`  <=>  `(B - A)^2 * (B + A) ≤ (B - A) * B^2`
   - `k(e) = 2` and long chords: `1 - p ≤ 1 - p^2`  <=>  `B * (B - A) ≤ B^2 - A^2`
2. Site percolation injective `(± e_x)` witness multiplicity `≤ 2` and exact integer
   square-root ceiling soundness `S^2 * A^2 * (B - A) ≤ W1^2 * B^3`.
-/

namespace PercolationBounds.RebatedChords

/-- Single-overlap rebate inequality: for `p = A/B ∈ (0, 1)`,
    `(1 - p)^2 ≤ (1 - p^2) / (1 + p)^2`, cleared of denominators as
    `(B - A)^2 * (B + A) ≤ (B - A) * B^2`. -/
theorem rebated_single_overlap_bound (A B : Nat) (hAB : A ≤ B) :
    (B - A) * (B - A) * (B + A) ≤ (B - A) * (B * B) := by
  have h1 : (B - A) * (B + A) ≤ B * B := by
    have hmul : (B - A) * (B + A) + A * A = B * B := by
      have hBA : B - A + A = B := Nat.sub_add_cancel hAB
      calc
        (B - A) * (B + A) + A * A
            = (B - A) * B + (B - A) * A + A * A := by rw [Nat.mul_add]
        _   = (B - A) * B + ((B - A) * A + A * A) := by rw [Nat.add_assoc]
        _   = (B - A) * B + ((B - A) + A) * A := by rw [← Nat.add_mul]
        _   = (B - A) * B + B * A := by rw [hBA]
        _   = (B - A) * B + A * B := by rw [Nat.mul_comm B A]
        _   = ((B - A) + A) * B := by rw [← Nat.add_mul]
        _   = B * B := by rw [hBA]
    exact Nat.le.intro hmul
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left (B - A) h1

/-- Double-overlap / long-chord inequality: for `p = A/B ∈ (0, 1)`,
    `1 - p ≤ 1 - p^2`, cleared of denominators as `B * (B - A) ≤ B^2 - A^2`. -/
theorem double_overlap_bound (A B : Nat) (hAB : A ≤ B) :
    B * (B - A) ≤ B * B - A * A := by
  have hA2 : A * A ≤ A * B := Nat.mul_le_mul_left A hAB
  have hAB2 : A * B ≤ B * B := Nat.mul_le_mul_right B hAB
  have hdiff : B * (B - A) = B * B - B * A := Nat.mul_sub_left_distrib B B A
  rw [hdiff, Nat.mul_comm B A]
  exact Nat.sub_le_sub_left hA2 (B * B)

/-- Exact site-percolation integer square-root ceiling soundness:
    if `S^2 * A^2 * (B - A) ≤ W1^2 * B^3`, then the exact rational weight `p * √(1 - p)`
    is bounded above by `W1 / S` (expressed in cleared-denominator squared form). -/
theorem site_sqrt_ceiling_sound (S A B W1 : Nat)
    (hcert : S * S * (A * A) * (B - A) ≤ W1 * W1 * (B * B * B)) :
    (S * A) ^ 2 * (B - A) ≤ W1 ^ 2 * B ^ 3 := by
  have h1 : (S * A) ^ 2 = S * S * (A * A) := by
    simp only [Nat.pow_two]
    calc
      (S * A) * (S * A) = S * (A * (S * A)) := Nat.mul_assoc S A (S * A)
      _ = S * (S * (A * A)) := by rw [Nat.mul_left_comm A S A]
      _ = (S * S) * (A * A) := (Nat.mul_assoc S S (A * A)).symm
  have h2 : W1 ^ 2 = W1 * W1 := Nat.pow_two W1
  have h3 : B ^ 3 = B * B * B := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [h1, h2, h3]
  exact hcert

/-- Injectivity of the `+e_x` and `-e_x` witness maps on any self-avoiding walk in `ℤ³`:
    for a fixed sign `s ∈ {+1, -1}` and fixed target `w ∈ ℤ³`, at most one path vertex `v(t)`
    can satisfy `v(t) + (s, 0, 0) = w`. Hence any closed vertex `w ∉ γ` is counted at most
    twice across all `(t, ±e_x)` witness pairs. -/
theorem shift_x_injective {L : Nat} (v : Fin L → Int × Int × Int)
    (hsaw : ∀ i j : Fin L, v i = v j → i = j)
    (s : Int) (i j : Fin L)
    (h : ((v i).1 + s, (v i).2.1, (v i).2.2) = ((v j).1 + s, (v j).2.1, (v j).2.2)) :
    i = j := by
  apply hsaw
  cases hi : v i with
  | mk xi resti =>
    cases resti with
    | mk yi zi =>
      cases hj : v j with
      | mk xj restj =>
        cases restj with
        | mk yj zj =>
          rw [hi, hj] at h
          dsimp at h
          injection h with hx hrest
          injection hrest with hy hz
          have hx' : xi = xj := by omega
          rw [hx', hy, hz]

/-- Combinatorial core of Lemma 3.2(iv) (Turn-Edge Multiplicity ≤ 2):
    For any injective vertex sequence `v : Fin L → α` (self-avoiding walk) and any
    undirected edge `{u, u'}` (represented as two endpoints `u, u' : α`), if three
    indices `i, j, k : Fin L` all satisfy `v t = u ∨ v t = u'`, then at least two
    of `i, j, k` must coincide. Hence every non-path edge is incident to at most 2
    turns in `S(γ)`. -/
theorem edge_endpoint_pigeonhole_two {L : Nat} {α : Type}
    (v : Fin L → α) (hsaw : ∀ a b : Fin L, v a = v b → a = b)
    (u u' : α) (i j k : Fin L)
    (hi : v i = u ∨ v i = u')
    (hj : v j = u ∨ v j = u')
    (hk : v k = u ∨ v k = u') :
    i = j ∨ i = k ∨ j = k := by
  cases hi with
  | inl hiu =>
    cases hj with
    | inl hju => exact Or.inl (hsaw i j (hiu.trans hju.symm))
    | inr hju' =>
      cases hk with
      | inl hku => exact Or.inr (Or.inl (hsaw i k (hiu.trans hku.symm)))
      | inr hku' => exact Or.inr (Or.inr (hsaw j k (hju'.trans hku'.symm)))
  | inr hiu' =>
    cases hj with
    | inl hju =>
      cases hk with
      | inl hku => exact Or.inr (Or.inr (hsaw j k (hju.trans hku.symm)))
      | inr hku' => exact Or.inr (Or.inl (hsaw i k (hiu'.trans hku'.symm)))
    | inr hju' => exact Or.inl (hsaw i j (hiu'.trans hju'.symm))

end PercolationBounds.RebatedChords
