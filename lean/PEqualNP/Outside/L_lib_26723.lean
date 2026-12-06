import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26723

def nxt (a b : ℕ) : Prop :=
  b ∈ ([[3, 4], [5, 6], [0, 7], [1, 2, 4], [1, 2], [0, 2, 6], [0, 2], [0, 1]] : List (List ℕ)).getD a []

def Walk (w : ℕ → ℕ) : Prop := ∀ i : ℕ, nxt (w i) (w (i + 1))

def V (a : ℕ) (w : ℕ → ℕ) : Prop := ∃ i : ℕ, w i = a

theorem st0 {b : ℕ} (h : nxt 0 b) : b = 3 ∨ b = 4 := by
  have h' : b ∈ ([3, 4] : List ℕ) := h
  simpa using h'

theorem st1 {b : ℕ} (h : nxt 1 b) : b = 5 ∨ b = 6 := by
  have h' : b ∈ ([5, 6] : List ℕ) := h
  simpa using h'

theorem st2 {b : ℕ} (h : nxt 2 b) : b = 0 ∨ b = 7 := by
  have h' : b ∈ ([0, 7] : List ℕ) := h
  simpa using h'

theorem st3 {b : ℕ} (h : nxt 3 b) : b = 1 ∨ b = 2 ∨ b = 4 := by
  have h' : b ∈ ([1, 2, 4] : List ℕ) := h
  simpa using h'

theorem st4 {b : ℕ} (h : nxt 4 b) : b = 1 ∨ b = 2 := by
  have h' : b ∈ ([1, 2] : List ℕ) := h
  simpa using h'

theorem st5 {b : ℕ} (h : nxt 5 b) : b = 0 ∨ b = 2 ∨ b = 6 := by
  have h' : b ∈ ([0, 2, 6] : List ℕ) := h
  simpa using h'

theorem st6 {b : ℕ} (h : nxt 6 b) : b = 0 ∨ b = 2 := by
  have h' : b ∈ ([0, 2] : List ℕ) := h
  simpa using h'

theorem st7 {b : ℕ} (h : nxt 7 b) : b = 0 ∨ b = 1 := by
  have h' : b ∈ ([0, 1] : List ℕ) := h
  simpa using h'

theorem at4 {w : ℕ → ℕ} (hw : Walk w) {i : ℕ} (h : w i = 4) : V 1 w ∨ V 2 w := by
  have hs := hw i
  rw [h] at hs
  rcases st4 hs with h1 | h1
  · exact Or.inl ⟨i + 1, h1⟩
  · exact Or.inr ⟨i + 1, h1⟩

theorem at3 {w : ℕ → ℕ} (hw : Walk w) {i : ℕ} (h : w i = 3) : V 1 w ∨ V 2 w := by
  have hs := hw i
  rw [h] at hs
  rcases st3 hs with h1 | h1 | h1
  · exact Or.inl ⟨i + 1, h1⟩
  · exact Or.inr ⟨i + 1, h1⟩
  · exact at4 hw h1

theorem at6 {w : ℕ → ℕ} (hw : Walk w) {i : ℕ} (h : w i = 6) : V 0 w ∨ V 2 w := by
  have hs := hw i
  rw [h] at hs
  rcases st6 hs with h1 | h1
  · exact Or.inl ⟨i + 1, h1⟩
  · exact Or.inr ⟨i + 1, h1⟩

theorem at5 {w : ℕ → ℕ} (hw : Walk w) {i : ℕ} (h : w i = 5) : V 0 w ∨ V 2 w := by
  have hs := hw i
  rw [h] at hs
  rcases st5 hs with h1 | h1 | h1
  · exact Or.inl ⟨i + 1, h1⟩
  · exact Or.inr ⟨i + 1, h1⟩
  · exact at6 hw h1

theorem at7 {w : ℕ → ℕ} (hw : Walk w) {i : ℕ} (h : w i = 7) : V 0 w ∨ V 1 w := by
  have hs := hw i
  rw [h] at hs
  rcases st7 hs with h1 | h1
  · exact Or.inl ⟨i + 1, h1⟩
  · exact Or.inr ⟨i + 1, h1⟩

def Two (w : ℕ → ℕ) : Prop := (V 0 w ∧ V 1 w) ∨ (V 0 w ∧ V 2 w) ∨ (V 1 w ∧ V 2 w)

theorem at0 {w : ℕ → ℕ} (hw : Walk w) {i : ℕ} (h : w i = 0) : Two w := by
  have hs := hw i
  rw [h] at hs
  have h12 : V 1 w ∨ V 2 w := by
    rcases st0 hs with h1 | h1
    · exact at3 hw h1
    · exact at4 hw h1
  rcases h12 with h1 | h2
  · exact Or.inl ⟨⟨i, h⟩, h1⟩
  · exact Or.inr (Or.inl ⟨⟨i, h⟩, h2⟩)

theorem at1 {w : ℕ → ℕ} (hw : Walk w) {i : ℕ} (h : w i = 1) : Two w := by
  have hs := hw i
  rw [h] at hs
  have h02 : V 0 w ∨ V 2 w := by
    rcases st1 hs with h1 | h1
    · exact at5 hw h1
    · exact at6 hw h1
  rcases h02 with h0 | h2
  · exact Or.inl ⟨h0, ⟨i, h⟩⟩
  · exact Or.inr (Or.inr ⟨⟨i, h⟩, h2⟩)

theorem at2 {w : ℕ → ℕ} (hw : Walk w) {i : ℕ} (h : w i = 2) : Two w := by
  have hs := hw i
  rw [h] at hs
  have h01 : V 0 w ∨ V 1 w := by
    rcases st2 hs with h1 | h1
    · exact Or.inl ⟨i + 1, h1⟩
    · exact at7 hw h1
  rcases h01 with h0 | h1
  · exact Or.inr (Or.inl ⟨h0, ⟨i, h⟩⟩)
  · exact Or.inr (Or.inr ⟨h1, ⟨i, h⟩⟩)

theorem from4 {w : ℕ → ℕ} (hw : Walk w) (h : w 0 = 4) : Two w := by
  have hs := hw 0
  rw [h] at hs
  rcases st4 hs with h1 | h1
  · exact at1 hw h1
  · exact at2 hw h1

theorem from5 {w : ℕ → ℕ} (hw : Walk w) (h : w 0 = 5) : Two w := by
  have hs := hw 0
  rw [h] at hs
  rcases st5 hs with h1 | h1 | h1
  · exact at0 hw h1
  · exact at2 hw h1
  · have hs2 := hw (0 + 1)
    rw [h1] at hs2
    rcases st6 hs2 with h2 | h2
    · exact at0 hw h2
    · exact at2 hw h2

theorem meet {p q : ℕ → ℕ} {a : ℕ} (hp : V a p) (hq : V a q) : ∃ i j : ℕ, p i = q j := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  exact ⟨i, j, hi.trans hj.symm⟩

theorem clash {p q : ℕ → ℕ} (hp : Two p) (hq : Two q) : ∃ i j : ℕ, p i = q j := by
  rcases hp with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hq with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩
  · exact meet a c
  · exact meet a c
  · exact meet b c
  · exact meet a c
  · exact meet a c
  · exact meet b d
  · exact meet a d
  · exact meet b d
  · exact meet a c

end PEqualNP.Outside.L_lib_26723

theorem PEqualNP.Outside.L_lib_26723 : (
  let N : List (List ℕ) := [[3, 4], [5, 6], [0, 7], [1, 2, 4], [1, 2], [0, 2, 6], [0, 2], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have hp : PEqualNP.Outside.L_lib_26723.Walk p := fun i => (hstep i).1
  have hq : PEqualNP.Outside.L_lib_26723.Walk q := fun i => (hstep i).2
  obtain ⟨i, j, hij⟩ := PEqualNP.Outside.L_lib_26723.clash
    (PEqualNP.Outside.L_lib_26723.from4 hp hp0) (PEqualNP.Outside.L_lib_26723.from5 hq hq0)
  exact hdisj i j hij
