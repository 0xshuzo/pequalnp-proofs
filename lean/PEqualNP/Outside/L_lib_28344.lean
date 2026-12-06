import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28344

def graph : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [6, 16], [7, 8], [17, 18], [9, 19], [20, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [6, 7], [8, 9, 18], [8, 9], [9, 10], [0, 10, 21], [0, 10]]

def pos (v : ℕ) : ℕ :=
  [0, 11, 12, 1, 13, 14, 2, 3, 4, 15, 5, 16, 6, 7, 17, 18, 8, 19, 9, 20, 21, 10].idxOf v

def rank (k v : ℕ) : ℕ := (pos v + 22 - pos k) % 22

theorem arcs : ∀ k : Fin 11, ∀ v : Fin 22, ∀ w ∈ graph.getD v [],
    w < 22 ∧ (v.val ≠ k.val → v.val ≠ (k.val + 1) % 11 →
      w ≠ k.val → w ≠ (k.val + 1) % 11 → rank k v < rank k w) := by
  decide +kernel

theorem hits (p : ℕ → ℕ) (start : p 0 < 22)
    (step : ∀ i, p (i+1) ∈ graph.getD (p i) []) (k : Fin 11) :
    (∃ i, p i = k.val) ∨ (∃ i, p i = (k.val + 1) % 11) := by
  by_contra! miss
  have bound (i : ℕ) : p i < 22 := by
    induction i with
    | zero => exact start
    | succ i ih => exact (arcs k ⟨p i, ih⟩ _ (step i)).1
  have grows (i : ℕ) : i ≤ rank k (p i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.lt_of_le_of_lt ih ((arcs k ⟨p i, bound i⟩ _ (step i)).2
        (miss.1 i) (miss.2 i) (miss.1 _) (miss.2 _))
  exact (Nat.not_le_of_lt (Nat.mod_lt _ (by decide : 0 < 22))) (grows 22)

end PEqualNP.Outside.L_lib_28344

open PEqualNP.Outside.L_lib_28344

theorem PEqualNP.Outside.L_lib_28344 : (let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [6, 16], [7, 8], [17, 18], [9, 19], [20, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [6, 7], [8, 9, 18], [8, 9], [9, 10], [0, 10, 21], [0, 10]]
¬ (∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 17 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  dsimp only
  rintro ⟨p, q, hp, hq, step, sep⟩
  classical
  let c (v : ℕ) := decide (∃ i, p i = v)
  have disj (v : ℕ) : (∃ i, p i = v) → (∃ j, q j = v) → False := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    exact sep i j (hi.trans hj.symm)
  have flip (k : Fin 11) : c k = !(c ((k.val + 1) % 11)) := by
    have a := hits p (by omega) (fun i => (step i).1) k
    have b := hits q (by omega) (fun i => (step i).2) k
    rcases a with a | a <;> rcases b with b | b
    · exact False.elim (disj _ a b)
    · simp [c, a]
      exact fun i hi => disj _ ⟨i, hi⟩ b
    · simp [c, a]
      exact fun i hi => disj _ ⟨i, hi⟩ b
    · exact False.elim (disj _ a b)
  have loop : c 0 = !(c 0) := by
    calc
      c 0 = !(c 1) := flip 0
      _ = c 2 := by rw [show c 1 = !(c 2) from flip 1]; simp
      _ = !(c 3) := flip 2
      _ = c 4 := by rw [show c 3 = !(c 4) from flip 3]; simp
      _ = !(c 5) := flip 4
      _ = c 6 := by rw [show c 5 = !(c 6) from flip 5]; simp
      _ = !(c 7) := flip 6
      _ = c 8 := by rw [show c 7 = !(c 8) from flip 7]; simp
      _ = !(c 9) := flip 8
      _ = c 10 := by rw [show c 9 = !(c 10) from flip 9]; simp
      _ = !(c 0) := flip 10
  cases h : c 0 <;> simp [h] at loop
