import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26971

def nxt (a b : ℕ) : Prop :=
  b ∈ ([[2, 6], [2, 3], [3, 6, 7], [4, 7, 8], [5, 8, 9], [0, 9], [1, 7], [1, 8], [1, 9], [0, 1]] : List (List ℕ)).getD a []

def Walk (w : ℕ → ℕ) : Prop := ∀ i : ℕ, nxt (w i) (w (i + 1))

def V (a : ℕ) (w : ℕ → ℕ) : Prop := ∃ i : ℕ, w i = a

theorem meetF {p q : ℕ → ℕ} {a : ℕ} (hd : ∀ i j : ℕ, p i ≠ q j) (hp : V a p) (hq : V a q) :
    False := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  exact hd i j (hi.trans hj.symm)

theorem st0 {b : ℕ} (h : nxt 0 b) : b = 2 ∨ b = 6 := by
  have h' : b ∈ ([2, 6] : List ℕ) := h
  simpa using h'

theorem st1 {b : ℕ} (h : nxt 1 b) : b = 2 ∨ b = 3 := by
  have h' : b ∈ ([2, 3] : List ℕ) := h
  simpa using h'

theorem st2 {b : ℕ} (h : nxt 2 b) : b = 3 ∨ b = 6 ∨ b = 7 := by
  have h' : b ∈ ([3, 6, 7] : List ℕ) := h
  simpa using h'

theorem st3 {b : ℕ} (h : nxt 3 b) : b = 4 ∨ b = 7 ∨ b = 8 := by
  have h' : b ∈ ([4, 7, 8] : List ℕ) := h
  simpa using h'

theorem st4 {b : ℕ} (h : nxt 4 b) : b = 5 ∨ b = 8 ∨ b = 9 := by
  have h' : b ∈ ([5, 8, 9] : List ℕ) := h
  simpa using h'

theorem st5 {b : ℕ} (h : nxt 5 b) : b = 0 ∨ b = 9 := by
  have h' : b ∈ ([0, 9] : List ℕ) := h
  simpa using h'

theorem st6 {b : ℕ} (h : nxt 6 b) : b = 1 ∨ b = 7 := by
  have h' : b ∈ ([1, 7] : List ℕ) := h
  simpa using h'

theorem st7 {b : ℕ} (h : nxt 7 b) : b = 1 ∨ b = 8 := by
  have h' : b ∈ ([1, 8] : List ℕ) := h
  simpa using h'

theorem st8 {b : ℕ} (h : nxt 8 b) : b = 1 ∨ b = 9 := by
  have h' : b ∈ ([1, 9] : List ℕ) := h
  simpa using h'

theorem st9 {b : ℕ} (h : nxt 9 b) : b = 0 ∨ b = 1 := by
  have h' : b ∈ ([0, 1] : List ℕ) := h
  simpa using h'

theorem c_0v2v6v7v8v9_1v3v4v5 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a2 : V 2 p) (a6 : V 6 p) (a7 : V 7 p) (a8 : V 8 p) (a9 : V 9 p) (b1 : V 1 q) (b3 : V 3 q) (b4 : V 4 q) (b5 : V 5 q) : False := by
  obtain ⟨i, hi⟩ := id b5
  have hs := hq i
  rw [hi] at hs
  rcases st5 hs with h1 | h1
  · exact meetF hd a0 ⟨i + 1, h1⟩
  · exact meetF hd a9 ⟨i + 1, h1⟩

theorem c_0v6v7v8v9_1v2v3v4v5 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a6 : V 6 p) (a7 : V 7 p) (a8 : V 8 p) (a9 : V 9 p) (b1 : V 1 q) (b2 : V 2 q) (b3 : V 3 q) (b4 : V 4 q) (b5 : V 5 q) : False := by
  obtain ⟨i, hi⟩ := id b5
  have hs := hq i
  rw [hi] at hs
  rcases st5 hs with h1 | h1
  · exact meetF hd a0 ⟨i + 1, h1⟩
  · exact meetF hd a9 ⟨i + 1, h1⟩

theorem c_0v2v6v7v8v9_1v3v4 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a2 : V 2 p) (a6 : V 6 p) (a7 : V 7 p) (a8 : V 8 p) (a9 : V 9 p) (b1 : V 1 q) (b3 : V 3 q) (b4 : V 4 q) : False := by
  obtain ⟨i, hi⟩ := id b4
  have hs := hq i
  rw [hi] at hs
  rcases st4 hs with h1 | h1 | h1
  · exact c_0v2v6v7v8v9_1v3v4v5 hp hq hd a0 a2 a6 a7 a8 a9 b1 b3 b4 ⟨i + 1, h1⟩
  · exact meetF hd a8 ⟨i + 1, h1⟩
  · exact meetF hd a9 ⟨i + 1, h1⟩

theorem c_0v2v7v8v9_1v3v4v5 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a2 : V 2 p) (a7 : V 7 p) (a8 : V 8 p) (a9 : V 9 p) (b1 : V 1 q) (b3 : V 3 q) (b4 : V 4 q) (b5 : V 5 q) : False := by
  obtain ⟨i, hi⟩ := id b5
  have hs := hq i
  rw [hi] at hs
  rcases st5 hs with h1 | h1
  · exact meetF hd a0 ⟨i + 1, h1⟩
  · exact meetF hd a9 ⟨i + 1, h1⟩

theorem c_0v6v7v8v9_1v2v3v4 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a6 : V 6 p) (a7 : V 7 p) (a8 : V 8 p) (a9 : V 9 p) (b1 : V 1 q) (b2 : V 2 q) (b3 : V 3 q) (b4 : V 4 q) : False := by
  obtain ⟨i, hi⟩ := id b4
  have hs := hq i
  rw [hi] at hs
  rcases st4 hs with h1 | h1 | h1
  · exact c_0v6v7v8v9_1v2v3v4v5 hp hq hd a0 a6 a7 a8 a9 b1 b2 b3 b4 ⟨i + 1, h1⟩
  · exact meetF hd a8 ⟨i + 1, h1⟩
  · exact meetF hd a9 ⟨i + 1, h1⟩

theorem c_0v6v7v8v9_1v3v4v5 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a6 : V 6 p) (a7 : V 7 p) (a8 : V 8 p) (a9 : V 9 p) (b1 : V 1 q) (b3 : V 3 q) (b4 : V 4 q) (b5 : V 5 q) : False := by
  obtain ⟨i, hi⟩ := id b5
  have hs := hq i
  rw [hi] at hs
  rcases st5 hs with h1 | h1
  · exact meetF hd a0 ⟨i + 1, h1⟩
  · exact meetF hd a9 ⟨i + 1, h1⟩

theorem c_0v2v6v7v8v9_1v3 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a2 : V 2 p) (a6 : V 6 p) (a7 : V 7 p) (a8 : V 8 p) (a9 : V 9 p) (b1 : V 1 q) (b3 : V 3 q) : False := by
  obtain ⟨i, hi⟩ := id b3
  have hs := hq i
  rw [hi] at hs
  rcases st3 hs with h1 | h1 | h1
  · exact c_0v2v6v7v8v9_1v3v4 hp hq hd a0 a2 a6 a7 a8 a9 b1 b3 ⟨i + 1, h1⟩
  · exact meetF hd a7 ⟨i + 1, h1⟩
  · exact meetF hd a8 ⟨i + 1, h1⟩

theorem c_0v2v7v8v9_1v3v4 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a2 : V 2 p) (a7 : V 7 p) (a8 : V 8 p) (a9 : V 9 p) (b1 : V 1 q) (b3 : V 3 q) (b4 : V 4 q) : False := by
  obtain ⟨i, hi⟩ := id b4
  have hs := hq i
  rw [hi] at hs
  rcases st4 hs with h1 | h1 | h1
  · exact c_0v2v7v8v9_1v3v4v5 hp hq hd a0 a2 a7 a8 a9 b1 b3 b4 ⟨i + 1, h1⟩
  · exact meetF hd a8 ⟨i + 1, h1⟩
  · exact meetF hd a9 ⟨i + 1, h1⟩

theorem c_0v6v7v8v9_1v2v3 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a6 : V 6 p) (a7 : V 7 p) (a8 : V 8 p) (a9 : V 9 p) (b1 : V 1 q) (b2 : V 2 q) (b3 : V 3 q) : False := by
  obtain ⟨i, hi⟩ := id b3
  have hs := hq i
  rw [hi] at hs
  rcases st3 hs with h1 | h1 | h1
  · exact c_0v6v7v8v9_1v2v3v4 hp hq hd a0 a6 a7 a8 a9 b1 b2 b3 ⟨i + 1, h1⟩
  · exact meetF hd a7 ⟨i + 1, h1⟩
  · exact meetF hd a8 ⟨i + 1, h1⟩

theorem c_0v6v7v8v9_1v3v4 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a6 : V 6 p) (a7 : V 7 p) (a8 : V 8 p) (a9 : V 9 p) (b1 : V 1 q) (b3 : V 3 q) (b4 : V 4 q) : False := by
  obtain ⟨i, hi⟩ := id b4
  have hs := hq i
  rw [hi] at hs
  rcases st4 hs with h1 | h1 | h1
  · exact c_0v6v7v8v9_1v3v4v5 hp hq hd a0 a6 a7 a8 a9 b1 b3 b4 ⟨i + 1, h1⟩
  · exact meetF hd a8 ⟨i + 1, h1⟩
  · exact meetF hd a9 ⟨i + 1, h1⟩

theorem c_0v2v6v7v8_1v3 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a2 : V 2 p) (a6 : V 6 p) (a7 : V 7 p) (a8 : V 8 p) (b1 : V 1 q) (b3 : V 3 q) : False := by
  obtain ⟨i, hi⟩ := id a8
  have hs := hp i
  rw [hi] at hs
  rcases st8 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b1
  · exact c_0v2v6v7v8v9_1v3 hp hq hd a0 a2 a6 a7 a8 ⟨i + 1, h1⟩ b1 b3

theorem c_0v2v7v8v9_1v3 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a2 : V 2 p) (a7 : V 7 p) (a8 : V 8 p) (a9 : V 9 p) (b1 : V 1 q) (b3 : V 3 q) : False := by
  obtain ⟨i, hi⟩ := id b3
  have hs := hq i
  rw [hi] at hs
  rcases st3 hs with h1 | h1 | h1
  · exact c_0v2v7v8v9_1v3v4 hp hq hd a0 a2 a7 a8 a9 b1 b3 ⟨i + 1, h1⟩
  · exact meetF hd a7 ⟨i + 1, h1⟩
  · exact meetF hd a8 ⟨i + 1, h1⟩

theorem c_0v6v7v8v9_1v2 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a6 : V 6 p) (a7 : V 7 p) (a8 : V 8 p) (a9 : V 9 p) (b1 : V 1 q) (b2 : V 2 q) : False := by
  obtain ⟨i, hi⟩ := id b2
  have hs := hq i
  rw [hi] at hs
  rcases st2 hs with h1 | h1 | h1
  · exact c_0v6v7v8v9_1v2v3 hp hq hd a0 a6 a7 a8 a9 b1 b2 ⟨i + 1, h1⟩
  · exact meetF hd a6 ⟨i + 1, h1⟩
  · exact meetF hd a7 ⟨i + 1, h1⟩

theorem c_0v6v7v8v9_1v3 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a6 : V 6 p) (a7 : V 7 p) (a8 : V 8 p) (a9 : V 9 p) (b1 : V 1 q) (b3 : V 3 q) : False := by
  obtain ⟨i, hi⟩ := id b3
  have hs := hq i
  rw [hi] at hs
  rcases st3 hs with h1 | h1 | h1
  · exact c_0v6v7v8v9_1v3v4 hp hq hd a0 a6 a7 a8 a9 b1 b3 ⟨i + 1, h1⟩
  · exact meetF hd a7 ⟨i + 1, h1⟩
  · exact meetF hd a8 ⟨i + 1, h1⟩

theorem c_0v2v6v7_1v3 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a2 : V 2 p) (a6 : V 6 p) (a7 : V 7 p) (b1 : V 1 q) (b3 : V 3 q) : False := by
  obtain ⟨i, hi⟩ := id a7
  have hs := hp i
  rw [hi] at hs
  rcases st7 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b1
  · exact c_0v2v6v7v8_1v3 hp hq hd a0 a2 a6 a7 ⟨i + 1, h1⟩ b1 b3

theorem c_0v2v7v8_1v3 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a2 : V 2 p) (a7 : V 7 p) (a8 : V 8 p) (b1 : V 1 q) (b3 : V 3 q) : False := by
  obtain ⟨i, hi⟩ := id a8
  have hs := hp i
  rw [hi] at hs
  rcases st8 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b1
  · exact c_0v2v7v8v9_1v3 hp hq hd a0 a2 a7 a8 ⟨i + 1, h1⟩ b1 b3

theorem c_0v6v7v8v9_1 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a6 : V 6 p) (a7 : V 7 p) (a8 : V 8 p) (a9 : V 9 p) (b1 : V 1 q) : False := by
  obtain ⟨i, hi⟩ := id b1
  have hs := hq i
  rw [hi] at hs
  rcases st1 hs with h1 | h1
  · exact c_0v6v7v8v9_1v2 hp hq hd a0 a6 a7 a8 a9 b1 ⟨i + 1, h1⟩
  · exact c_0v6v7v8v9_1v3 hp hq hd a0 a6 a7 a8 a9 b1 ⟨i + 1, h1⟩

theorem c_0v2v6_1v3 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a2 : V 2 p) (a6 : V 6 p) (b1 : V 1 q) (b3 : V 3 q) : False := by
  obtain ⟨i, hi⟩ := id a6
  have hs := hp i
  rw [hi] at hs
  rcases st6 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b1
  · exact c_0v2v6v7_1v3 hp hq hd a0 a2 a6 ⟨i + 1, h1⟩ b1 b3

theorem c_0v2v7_1v3 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a2 : V 2 p) (a7 : V 7 p) (b1 : V 1 q) (b3 : V 3 q) : False := by
  obtain ⟨i, hi⟩ := id a7
  have hs := hp i
  rw [hi] at hs
  rcases st7 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b1
  · exact c_0v2v7v8_1v3 hp hq hd a0 a2 a7 ⟨i + 1, h1⟩ b1 b3

theorem c_0v6v7v8_1 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a6 : V 6 p) (a7 : V 7 p) (a8 : V 8 p) (b1 : V 1 q) : False := by
  obtain ⟨i, hi⟩ := id a8
  have hs := hp i
  rw [hi] at hs
  rcases st8 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b1
  · exact c_0v6v7v8v9_1 hp hq hd a0 a6 a7 a8 ⟨i + 1, h1⟩ b1

theorem c_0v2_1v3 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a2 : V 2 p) (b1 : V 1 q) (b3 : V 3 q) : False := by
  obtain ⟨i, hi⟩ := id a2
  have hs := hp i
  rw [hi] at hs
  rcases st2 hs with h1 | h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b3
  · exact c_0v2v6_1v3 hp hq hd a0 a2 ⟨i + 1, h1⟩ b1 b3
  · exact c_0v2v7_1v3 hp hq hd a0 a2 ⟨i + 1, h1⟩ b1 b3

theorem c_0v6v7_1 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a6 : V 6 p) (a7 : V 7 p) (b1 : V 1 q) : False := by
  obtain ⟨i, hi⟩ := id a7
  have hs := hp i
  rw [hi] at hs
  rcases st7 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b1
  · exact c_0v6v7v8_1 hp hq hd a0 a6 a7 ⟨i + 1, h1⟩ b1

theorem c_0v2_1 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a2 : V 2 p) (b1 : V 1 q) : False := by
  obtain ⟨i, hi⟩ := id b1
  have hs := hq i
  rw [hi] at hs
  rcases st1 hs with h1 | h1
  · exact meetF hd a2 ⟨i + 1, h1⟩
  · exact c_0v2_1v3 hp hq hd a0 a2 b1 ⟨i + 1, h1⟩

theorem c_0v6_1 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a6 : V 6 p) (b1 : V 1 q) : False := by
  obtain ⟨i, hi⟩ := id a6
  have hs := hp i
  rw [hi] at hs
  rcases st6 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b1
  · exact c_0v6v7_1 hp hq hd a0 a6 ⟨i + 1, h1⟩ b1

theorem c_0_1 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (b1 : V 1 q) : False := by
  obtain ⟨i, hi⟩ := id a0
  have hs := hp i
  rw [hi] at hs
  rcases st0 hs with h1 | h1
  · exact c_0v2_1 hp hq hd a0 ⟨i + 1, h1⟩ b1
  · exact c_0v6_1 hp hq hd a0 ⟨i + 1, h1⟩ b1

end PEqualNP.Outside.L_lib_26971

theorem PEqualNP.Outside.L_lib_26971 : (
  let N : List (List ℕ) := [[2, 6], [2, 3], [3, 6, 7], [4, 7, 8], [5, 8, 9], [0, 9], [1, 7], [1, 8], [1, 9], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  exact PEqualNP.Outside.L_lib_26971.c_0_1 (fun i => (hstep i).1) (fun i => (hstep i).2) hdisj ⟨0, hp0⟩ ⟨0, hq0⟩
