import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27066

def hits (S : ℕ → Prop) : List ℕ → Prop
  | [] => False
  | x :: xs => S x ∨ hits S xs

theorem hit_of_mem {S : ℕ → Prop} {x : ℕ} (hx : S x) {xs : List ℕ}
    (hm : x ∈ xs) : hits S xs := by
  induction xs with
  | nil => cases hm
  | cons y ys ih =>
    rcases List.mem_cons.mp hm with rfl | h
    · exact Or.inl hx
    · exact Or.inr (ih h)

def rows (P Q : ℕ → Prop) (v : ℕ) : List (List ℕ) → Prop
  | [] => True
  | xs :: rest =>
    (P v → ¬ Q v) ∧ (P v → hits P xs) ∧ (Q v → hits Q xs) ∧ rows P Q (v + 1) rest

theorem allRows {P Q : ℕ → Prop} (v : ℕ) (g : List (List ℕ))
    (hd : ∀ x, P x → ¬ Q x)
    (hp : ∀ i, P (v + i) → hits P (g.getD i []))
    (hq : ∀ i, Q (v + i) → hits Q (g.getD i [])) : rows P Q v g := by
  induction g generalizing v with
  | nil => trivial
  | cons xs rest ih =>
    refine ⟨hd v, by simpa using hp 0, by simpa using hq 0, ih (v + 1) ?_ ?_⟩
    · intro i
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hp (i + 1)
    · intro i
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hq (i + 1)

end PEqualNP.Outside.L_lib_27066

open PEqualNP.Outside.L_lib_27066 in
theorem PEqualNP.Outside.L_lib_27066 : (let N : List (List ℕ) := [[2, 4], [2, 9], [3, 4, 5, 6, 7], [0, 5], [1, 5], [0, 8], [3, 5], [5, 10], [1, 2, 7, 11], [2, 3], [4, 6], [0, 9, 10]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hs, hd⟩
  let P := fun x => ∃ i, p i = x
  let Q := fun x => ∃ i, q i = x
  have h : rows P Q 0 N := by
    apply allRows
    · rintro x ⟨i, rfl⟩ ⟨j, hj⟩
      exact hd i j hj.symm
    · intro x
      rw [Nat.zero_add]
      rintro ⟨i, rfl⟩
      exact hit_of_mem (S := P) ⟨i+1, rfl⟩ (hs i).1
    · intro x
      rw [Nat.zero_add]
      rintro ⟨i, rfl⟩
      exact hit_of_mem (S := Q) ⟨i+1, rfl⟩ (hs i).2
  have a : P 0 := ⟨0, hp0⟩
  have b : Q 1 := ⟨0, hq0⟩
  clear hs hd hp0 hq0
  clear_value P Q
  simp only [N, rows, hits, Nat.reduceAdd, or_false, and_true] at h
  grind only
