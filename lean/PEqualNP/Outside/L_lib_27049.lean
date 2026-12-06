import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27049

def nxt (a b : ℕ) : Prop :=
  b ∈ ([[5, 6], [2, 7], [3, 8], [9, 10], [0, 1], [1, 2, 6], [1, 2], [2, 3], [3, 4], [0, 4, 10], [0, 4]] : List (List ℕ)).getD a []

def Walk (w : ℕ → ℕ) : Prop := ∀ i : ℕ, nxt (w i) (w (i + 1))

def V (a : ℕ) (w : ℕ → ℕ) : Prop := ∃ i : ℕ, w i = a

theorem meetF {p q : ℕ → ℕ} {a : ℕ} (hd : ∀ i j : ℕ, p i ≠ q j) (hp : V a p) (hq : V a q) :
    False := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  exact hd i j (hi.trans hj.symm)

theorem st0 {b : ℕ} (h : nxt 0 b) : b = 5 ∨ b = 6 := by
  have h' : b ∈ ([5, 6] : List ℕ) := h
  simpa using h'

theorem st1 {b : ℕ} (h : nxt 1 b) : b = 2 ∨ b = 7 := by
  have h' : b ∈ ([2, 7] : List ℕ) := h
  simpa using h'

theorem st2 {b : ℕ} (h : nxt 2 b) : b = 3 ∨ b = 8 := by
  have h' : b ∈ ([3, 8] : List ℕ) := h
  simpa using h'

theorem st3 {b : ℕ} (h : nxt 3 b) : b = 9 ∨ b = 10 := by
  have h' : b ∈ ([9, 10] : List ℕ) := h
  simpa using h'

theorem st4 {b : ℕ} (h : nxt 4 b) : b = 0 ∨ b = 1 := by
  have h' : b ∈ ([0, 1] : List ℕ) := h
  simpa using h'

theorem st5 {b : ℕ} (h : nxt 5 b) : b = 1 ∨ b = 2 ∨ b = 6 := by
  have h' : b ∈ ([1, 2, 6] : List ℕ) := h
  simpa using h'

theorem st6 {b : ℕ} (h : nxt 6 b) : b = 1 ∨ b = 2 := by
  have h' : b ∈ ([1, 2] : List ℕ) := h
  simpa using h'

theorem st7 {b : ℕ} (h : nxt 7 b) : b = 2 ∨ b = 3 := by
  have h' : b ∈ ([2, 3] : List ℕ) := h
  simpa using h'

theorem st8 {b : ℕ} (h : nxt 8 b) : b = 3 ∨ b = 4 := by
  have h' : b ∈ ([3, 4] : List ℕ) := h
  simpa using h'

theorem st9 {b : ℕ} (h : nxt 9 b) : b = 0 ∨ b = 4 ∨ b = 10 := by
  have h' : b ∈ ([0, 4, 10] : List ℕ) := h
  simpa using h'

theorem st10 {b : ℕ} (h : nxt 10 b) : b = 0 ∨ b = 4 := by
  have h' : b ∈ ([0, 4] : List ℕ) := h
  simpa using h'

theorem c_1v3v4v6v7v10_0v2v5v8v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (a6 : V 6 p) (a7 : V 7 p) (a10 : V 10 p) (b0 : V 0 q) (b2 : V 2 q) (b5 : V 5 q) (b8 : V 8 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id b8
  have hs := hq i
  rw [hi] at hs
  rcases st8 hs with h1 | h1
  · exact meetF hd a3 ⟨i + 1, h1⟩
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_1v3v4v6v7v10_0v2v5v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (a6 : V 6 p) (a7 : V 7 p) (a10 : V 10 p) (b0 : V 0 q) (b2 : V 2 q) (b5 : V 5 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id b2
  have hs := hq i
  rw [hi] at hs
  rcases st2 hs with h1 | h1
  · exact meetF hd a3 ⟨i + 1, h1⟩
  · exact c_1v3v4v6v7v10_0v2v5v8v9 hp hq hd a1 a3 a4 a6 a7 a10 b0 b2 b5 ⟨i + 1, h1⟩ b9

theorem c_2v4v6v8_0v1v3v5v7v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a4 : V 4 p) (a6 : V 6 p) (a8 : V 8 p) (b0 : V 0 q) (b1 : V 1 q) (b3 : V 3 q) (b5 : V 5 q) (b7 : V 7 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id a4
  have hs := hp i
  rw [hi] at hs
  rcases st4 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b0
  · exact meetF hd ⟨i + 1, h1⟩ b1

theorem c_1v3v6v7v10_0v2v4v5v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a6 : V 6 p) (a7 : V 7 p) (a10 : V 10 p) (b0 : V 0 q) (b2 : V 2 q) (b4 : V 4 q) (b5 : V 5 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id a10
  have hs := hp i
  rw [hi] at hs
  rcases st10 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b0
  · exact meetF hd ⟨i + 1, h1⟩ b4

theorem c_2v6v8_0v1v3v4v5v7v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a6 : V 6 p) (a8 : V 8 p) (b0 : V 0 q) (b1 : V 1 q) (b3 : V 3 q) (b4 : V 4 q) (b5 : V 5 q) (b7 : V 7 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id a8
  have hs := hp i
  rw [hi] at hs
  rcases st8 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b3
  · exact meetF hd ⟨i + 1, h1⟩ b4

theorem c_1v3v6v7_0v2v4v5v9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a6 : V 6 p) (a7 : V 7 p) (b0 : V 0 q) (b2 : V 2 q) (b4 : V 4 q) (b5 : V 5 q) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id a3
  have hs := hp i
  rw [hi] at hs
  rcases st3 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b9
  · exact meetF hd ⟨i + 1, h1⟩ b10

theorem c_1v3v6v7v10_0v2v5v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a6 : V 6 p) (a7 : V 7 p) (a10 : V 10 p) (b0 : V 0 q) (b2 : V 2 q) (b5 : V 5 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id a10
  have hs := hp i
  rw [hi] at hs
  rcases st10 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b0
  · exact c_1v3v4v6v7v10_0v2v5v9 hp hq hd a1 a3 ⟨i + 1, h1⟩ a6 a7 a10 b0 b2 b5 b9

theorem c_2v6v8_0v1v3v5v7v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a6 : V 6 p) (a8 : V 8 p) (b0 : V 0 q) (b1 : V 1 q) (b3 : V 3 q) (b5 : V 5 q) (b7 : V 7 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id a8
  have hs := hp i
  rw [hi] at hs
  rcases st8 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b3
  · exact c_2v4v6v8_0v1v3v5v7v9 hp hq hd a2 ⟨i + 1, h1⟩ a6 a8 b0 b1 b3 b5 b7 b9

theorem c_1v3v6v7_0v2v4v5v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a6 : V 6 p) (a7 : V 7 p) (b0 : V 0 q) (b2 : V 2 q) (b4 : V 4 q) (b5 : V 5 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id a3
  have hs := hp i
  rw [hi] at hs
  rcases st3 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b9
  · exact c_1v3v6v7v10_0v2v4v5v9 hp hq hd a1 a3 a6 a7 ⟨i + 1, h1⟩ b0 b2 b4 b5 b9

theorem c_2v6_0v1v3v4v5v7v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a6 : V 6 p) (b0 : V 0 q) (b1 : V 1 q) (b3 : V 3 q) (b4 : V 4 q) (b5 : V 5 q) (b7 : V 7 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id a2
  have hs := hp i
  rw [hi] at hs
  rcases st2 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b3
  · exact c_2v6v8_0v1v3v4v5v7v9 hp hq hd a2 a6 ⟨i + 1, h1⟩ b0 b1 b3 b4 b5 b7 b9

theorem c_1v3v6v7_0v2v5v9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a6 : V 6 p) (a7 : V 7 p) (b0 : V 0 q) (b2 : V 2 q) (b5 : V 5 q) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id a3
  have hs := hp i
  rw [hi] at hs
  rcases st3 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b9
  · exact meetF hd ⟨i + 1, h1⟩ b10

theorem c_1v6v7_0v2v4v5v9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a6 : V 6 p) (a7 : V 7 p) (b0 : V 0 q) (b2 : V 2 q) (b4 : V 4 q) (b5 : V 5 q) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id a7
  have hs := hp i
  rw [hi] at hs
  rcases st7 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b2
  · exact c_1v3v6v7_0v2v4v5v9v10 hp hq hd a1 ⟨i + 1, h1⟩ a6 a7 b0 b2 b4 b5 b9 b10

theorem c_1v2v4v6v8_0v5v9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a2 : V 2 p) (a4 : V 4 p) (a6 : V 6 p) (a8 : V 8 p) (b0 : V 0 q) (b5 : V 5 q) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id b5
  have hs := hq i
  rw [hi] at hs
  rcases st5 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a2 ⟨i + 1, h1⟩
  · exact meetF hd a6 ⟨i + 1, h1⟩

theorem c_1v3v6v7_0v2v5v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a6 : V 6 p) (a7 : V 7 p) (b0 : V 0 q) (b2 : V 2 q) (b5 : V 5 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id a3
  have hs := hp i
  rw [hi] at hs
  rcases st3 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b9
  · exact c_1v3v6v7v10_0v2v5v9 hp hq hd a1 a3 a6 a7 ⟨i + 1, h1⟩ b0 b2 b5 b9

theorem c_2v6_0v1v3v5v7v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a6 : V 6 p) (b0 : V 0 q) (b1 : V 1 q) (b3 : V 3 q) (b5 : V 5 q) (b7 : V 7 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id a2
  have hs := hp i
  rw [hi] at hs
  rcases st2 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b3
  · exact c_2v6v8_0v1v3v5v7v9 hp hq hd a2 a6 ⟨i + 1, h1⟩ b0 b1 b3 b5 b7 b9

theorem c_1v6v7_0v2v4v5v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a6 : V 6 p) (a7 : V 7 p) (b0 : V 0 q) (b2 : V 2 q) (b4 : V 4 q) (b5 : V 5 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id a7
  have hs := hp i
  rw [hi] at hs
  rcases st7 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b2
  · exact c_1v3v6v7_0v2v4v5v9 hp hq hd a1 ⟨i + 1, h1⟩ a6 a7 b0 b2 b4 b5 b9

theorem c_2v6_0v1v4v5v7v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a6 : V 6 p) (b0 : V 0 q) (b1 : V 1 q) (b4 : V 4 q) (b5 : V 5 q) (b7 : V 7 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id b7
  have hs := hq i
  rw [hi] at hs
  rcases st7 hs with h1 | h1
  · exact meetF hd a2 ⟨i + 1, h1⟩
  · exact c_2v6_0v1v3v4v5v7v9 hp hq hd a2 a6 b0 b1 ⟨i + 1, h1⟩ b4 b5 b7 b9

theorem c_2v6v8_1v3v4v7v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a6 : V 6 p) (a8 : V 8 p) (b1 : V 1 q) (b3 : V 3 q) (b4 : V 4 q) (b7 : V 7 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id a8
  have hs := hp i
  rw [hi] at hs
  rcases st8 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b3
  · exact meetF hd ⟨i + 1, h1⟩ b4

theorem c_1v6v7_0v2v5v9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a6 : V 6 p) (a7 : V 7 p) (b0 : V 0 q) (b2 : V 2 q) (b5 : V 5 q) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id a7
  have hs := hp i
  rw [hi] at hs
  rcases st7 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b2
  · exact c_1v3v6v7_0v2v5v9v10 hp hq hd a1 ⟨i + 1, h1⟩ a6 a7 b0 b2 b5 b9 b10

theorem c_1v6_0v2v4v5v9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a6 : V 6 p) (b0 : V 0 q) (b2 : V 2 q) (b4 : V 4 q) (b5 : V 5 q) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id a1
  have hs := hp i
  rw [hi] at hs
  rcases st1 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b2
  · exact c_1v6v7_0v2v4v5v9v10 hp hq hd a1 a6 ⟨i + 1, h1⟩ b0 b2 b4 b5 b9 b10

theorem c_1v2v4v6v8_0v9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a2 : V 2 p) (a4 : V 4 p) (a6 : V 6 p) (a8 : V 8 p) (b0 : V 0 q) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id b0
  have hs := hq i
  rw [hi] at hs
  rcases st0 hs with h1 | h1
  · exact c_1v2v4v6v8_0v5v9v10 hp hq hd a1 a2 a4 a6 a8 b0 ⟨i + 1, h1⟩ b9 b10
  · exact meetF hd a6 ⟨i + 1, h1⟩

theorem c_1v6v7_0v2v5v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a6 : V 6 p) (a7 : V 7 p) (b0 : V 0 q) (b2 : V 2 q) (b5 : V 5 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id a7
  have hs := hp i
  rw [hi] at hs
  rcases st7 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b2
  · exact c_1v3v6v7_0v2v5v9 hp hq hd a1 ⟨i + 1, h1⟩ a6 a7 b0 b2 b5 b9

theorem c_2v6_0v1v5v7v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a6 : V 6 p) (b0 : V 0 q) (b1 : V 1 q) (b5 : V 5 q) (b7 : V 7 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id b7
  have hs := hq i
  rw [hi] at hs
  rcases st7 hs with h1 | h1
  · exact meetF hd a2 ⟨i + 1, h1⟩
  · exact c_2v6_0v1v3v5v7v9 hp hq hd a2 a6 b0 b1 ⟨i + 1, h1⟩ b5 b7 b9

theorem c_1v6_0v2v4v5v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a6 : V 6 p) (b0 : V 0 q) (b2 : V 2 q) (b4 : V 4 q) (b5 : V 5 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id a1
  have hs := hp i
  rw [hi] at hs
  rcases st1 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b2
  · exact c_1v6v7_0v2v4v5v9 hp hq hd a1 a6 ⟨i + 1, h1⟩ b0 b2 b4 b5 b9

theorem c_2v6_0v1v4v5v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a6 : V 6 p) (b0 : V 0 q) (b1 : V 1 q) (b4 : V 4 q) (b5 : V 5 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id b1
  have hs := hq i
  rw [hi] at hs
  rcases st1 hs with h1 | h1
  · exact meetF hd a2 ⟨i + 1, h1⟩
  · exact c_2v6_0v1v4v5v7v9 hp hq hd a2 a6 b0 b1 b4 b5 ⟨i + 1, h1⟩ b9

theorem c_2v6_1v3v4v7v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a6 : V 6 p) (b1 : V 1 q) (b3 : V 3 q) (b4 : V 4 q) (b7 : V 7 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id a2
  have hs := hp i
  rw [hi] at hs
  rcases st2 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b3
  · exact c_2v6v8_1v3v4v7v9 hp hq hd a2 a6 ⟨i + 1, h1⟩ b1 b3 b4 b7 b9

theorem c_1v6_0v2v5v9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a6 : V 6 p) (b0 : V 0 q) (b2 : V 2 q) (b5 : V 5 q) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id a1
  have hs := hp i
  rw [hi] at hs
  rcases st1 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b2
  · exact c_1v6v7_0v2v5v9v10 hp hq hd a1 a6 ⟨i + 1, h1⟩ b0 b2 b5 b9 b10

theorem c_1v6_0v4v5v9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a6 : V 6 p) (b0 : V 0 q) (b4 : V 4 q) (b5 : V 5 q) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id b5
  have hs := hq i
  rw [hi] at hs
  rcases st5 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact c_1v6_0v2v4v5v9v10 hp hq hd a1 a6 b0 ⟨i + 1, h1⟩ b4 b5 b9 b10
  · exact meetF hd a6 ⟨i + 1, h1⟩

theorem c_2v4v6v8_0v9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a4 : V 4 p) (a6 : V 6 p) (a8 : V 8 p) (b0 : V 0 q) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id a4
  have hs := hp i
  rw [hi] at hs
  rcases st4 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b0
  · exact c_1v2v4v6v8_0v9v10 hp hq hd ⟨i + 1, h1⟩ a2 a4 a6 a8 b0 b9 b10

theorem c_1v6_0v2v5v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a6 : V 6 p) (b0 : V 0 q) (b2 : V 2 q) (b5 : V 5 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id a1
  have hs := hp i
  rw [hi] at hs
  rcases st1 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b2
  · exact c_1v6v7_0v2v5v9 hp hq hd a1 a6 ⟨i + 1, h1⟩ b0 b2 b5 b9

theorem c_2v6_0v1v5v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a6 : V 6 p) (b0 : V 0 q) (b1 : V 1 q) (b5 : V 5 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id b1
  have hs := hq i
  rw [hi] at hs
  rcases st1 hs with h1 | h1
  · exact meetF hd a2 ⟨i + 1, h1⟩
  · exact c_2v6_0v1v5v7v9 hp hq hd a2 a6 b0 b1 b5 ⟨i + 1, h1⟩ b9

theorem c_1v6_0v4v5v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a6 : V 6 p) (b0 : V 0 q) (b4 : V 4 q) (b5 : V 5 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id b5
  have hs := hq i
  rw [hi] at hs
  rcases st5 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact c_1v6_0v2v4v5v9 hp hq hd a1 a6 b0 ⟨i + 1, h1⟩ b4 b5 b9
  · exact meetF hd a6 ⟨i + 1, h1⟩

theorem c_2v6_0v4v5v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a6 : V 6 p) (b0 : V 0 q) (b4 : V 4 q) (b5 : V 5 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id b5
  have hs := hq i
  rw [hi] at hs
  rcases st5 hs with h1 | h1 | h1
  · exact c_2v6_0v1v4v5v9 hp hq hd a2 a6 b0 ⟨i + 1, h1⟩ b4 b5 b9
  · exact meetF hd a2 ⟨i + 1, h1⟩
  · exact meetF hd a6 ⟨i + 1, h1⟩

theorem c_2v6_1v4v7v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a6 : V 6 p) (b1 : V 1 q) (b4 : V 4 q) (b7 : V 7 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id b7
  have hs := hq i
  rw [hi] at hs
  rcases st7 hs with h1 | h1
  · exact meetF hd a2 ⟨i + 1, h1⟩
  · exact c_2v6_1v3v4v7v9 hp hq hd a2 a6 b1 ⟨i + 1, h1⟩ b4 b7 b9

theorem c_1v6_0v5v9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a6 : V 6 p) (b0 : V 0 q) (b5 : V 5 q) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id b5
  have hs := hq i
  rw [hi] at hs
  rcases st5 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact c_1v6_0v2v5v9v10 hp hq hd a1 a6 b0 ⟨i + 1, h1⟩ b5 b9 b10
  · exact meetF hd a6 ⟨i + 1, h1⟩

theorem c_1v6_0v4v9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a6 : V 6 p) (b0 : V 0 q) (b4 : V 4 q) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id b0
  have hs := hq i
  rw [hi] at hs
  rcases st0 hs with h1 | h1
  · exact c_1v6_0v4v5v9v10 hp hq hd a1 a6 b0 b4 ⟨i + 1, h1⟩ b9 b10
  · exact meetF hd a6 ⟨i + 1, h1⟩

theorem c_2v3v6v8_9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a3 : V 3 p) (a6 : V 6 p) (a8 : V 8 p) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id a3
  have hs := hp i
  rw [hi] at hs
  rcases st3 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b9
  · exact meetF hd ⟨i + 1, h1⟩ b10

theorem c_2v4v6v8_9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a4 : V 4 p) (a6 : V 6 p) (a8 : V 8 p) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id b10
  have hs := hq i
  rw [hi] at hs
  rcases st10 hs with h1 | h1
  · exact c_2v4v6v8_0v9v10 hp hq hd a2 a4 a6 a8 ⟨i + 1, h1⟩ b9 b10
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_1v6_0v5v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a6 : V 6 p) (b0 : V 0 q) (b5 : V 5 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id b5
  have hs := hq i
  rw [hi] at hs
  rcases st5 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact c_1v6_0v2v5v9 hp hq hd a1 a6 b0 ⟨i + 1, h1⟩ b5 b9
  · exact meetF hd a6 ⟨i + 1, h1⟩

theorem c_2v6_0v5v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a6 : V 6 p) (b0 : V 0 q) (b5 : V 5 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id b5
  have hs := hq i
  rw [hi] at hs
  rcases st5 hs with h1 | h1 | h1
  · exact c_2v6_0v1v5v9 hp hq hd a2 a6 b0 ⟨i + 1, h1⟩ b5 b9
  · exact meetF hd a2 ⟨i + 1, h1⟩
  · exact meetF hd a6 ⟨i + 1, h1⟩

theorem c_6_0v4v5v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a6 : V 6 p) (b0 : V 0 q) (b4 : V 4 q) (b5 : V 5 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id a6
  have hs := hp i
  rw [hi] at hs
  rcases st6 hs with h1 | h1
  · exact c_1v6_0v4v5v9 hp hq hd ⟨i + 1, h1⟩ a6 b0 b4 b5 b9
  · exact c_2v6_0v4v5v9 hp hq hd ⟨i + 1, h1⟩ a6 b0 b4 b5 b9

theorem c_2v6_1v4v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a6 : V 6 p) (b1 : V 1 q) (b4 : V 4 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id b1
  have hs := hq i
  rw [hi] at hs
  rcases st1 hs with h1 | h1
  · exact meetF hd a2 ⟨i + 1, h1⟩
  · exact c_2v6_1v4v7v9 hp hq hd a2 a6 b1 b4 ⟨i + 1, h1⟩ b9

theorem c_1v6_0v9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a6 : V 6 p) (b0 : V 0 q) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id b0
  have hs := hq i
  rw [hi] at hs
  rcases st0 hs with h1 | h1
  · exact c_1v6_0v5v9v10 hp hq hd a1 a6 b0 ⟨i + 1, h1⟩ b9 b10
  · exact meetF hd a6 ⟨i + 1, h1⟩

theorem c_1v6_4v9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a6 : V 6 p) (b4 : V 4 q) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id b4
  have hs := hq i
  rw [hi] at hs
  rcases st4 hs with h1 | h1
  · exact c_1v6_0v4v9v10 hp hq hd a1 a6 ⟨i + 1, h1⟩ b4 b9 b10
  · exact meetF hd a1 ⟨i + 1, h1⟩

theorem c_2v3v6_9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a3 : V 3 p) (a6 : V 6 p) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id a3
  have hs := hp i
  rw [hi] at hs
  rcases st3 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b9
  · exact meetF hd ⟨i + 1, h1⟩ b10

theorem c_2v6v8_9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a6 : V 6 p) (a8 : V 8 p) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id a8
  have hs := hp i
  rw [hi] at hs
  rcases st8 hs with h1 | h1
  · exact c_2v3v6v8_9v10 hp hq hd a2 ⟨i + 1, h1⟩ a6 a8 b9 b10
  · exact c_2v4v6v8_9v10 hp hq hd a2 ⟨i + 1, h1⟩ a6 a8 b9 b10

theorem c_6_0v5v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a6 : V 6 p) (b0 : V 0 q) (b5 : V 5 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id a6
  have hs := hp i
  rw [hi] at hs
  rcases st6 hs with h1 | h1
  · exact c_1v6_0v5v9 hp hq hd ⟨i + 1, h1⟩ a6 b0 b5 b9
  · exact c_2v6_0v5v9 hp hq hd ⟨i + 1, h1⟩ a6 b0 b5 b9

theorem c_6_0v4v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a6 : V 6 p) (b0 : V 0 q) (b4 : V 4 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id b0
  have hs := hq i
  rw [hi] at hs
  rcases st0 hs with h1 | h1
  · exact c_6_0v4v5v9 hp hq hd a6 b0 b4 ⟨i + 1, h1⟩ b9
  · exact meetF hd a6 ⟨i + 1, h1⟩

theorem c_6_1v4v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a6 : V 6 p) (b1 : V 1 q) (b4 : V 4 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id a6
  have hs := hp i
  rw [hi] at hs
  rcases st6 hs with h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b1
  · exact c_2v6_1v4v9 hp hq hd ⟨i + 1, h1⟩ a6 b1 b4 b9

theorem c_1v6_9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a6 : V 6 p) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id b10
  have hs := hq i
  rw [hi] at hs
  rcases st10 hs with h1 | h1
  · exact c_1v6_0v9v10 hp hq hd a1 a6 ⟨i + 1, h1⟩ b9 b10
  · exact c_1v6_4v9v10 hp hq hd a1 a6 ⟨i + 1, h1⟩ b9 b10

theorem c_2v6_9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a2 : V 2 p) (a6 : V 6 p) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id a2
  have hs := hp i
  rw [hi] at hs
  rcases st2 hs with h1 | h1
  · exact c_2v3v6_9v10 hp hq hd a2 ⟨i + 1, h1⟩ a6 b9 b10
  · exact c_2v6v8_9v10 hp hq hd a2 a6 ⟨i + 1, h1⟩ b9 b10

theorem c_6_0v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a6 : V 6 p) (b0 : V 0 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id b0
  have hs := hq i
  rw [hi] at hs
  rcases st0 hs with h1 | h1
  · exact c_6_0v5v9 hp hq hd a6 b0 ⟨i + 1, h1⟩ b9
  · exact meetF hd a6 ⟨i + 1, h1⟩

theorem c_6_4v9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a6 : V 6 p) (b4 : V 4 q) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id b4
  have hs := hq i
  rw [hi] at hs
  rcases st4 hs with h1 | h1
  · exact c_6_0v4v9 hp hq hd a6 ⟨i + 1, h1⟩ b4 b9
  · exact c_6_1v4v9 hp hq hd a6 ⟨i + 1, h1⟩ b4 b9

theorem c_6_9v10 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a6 : V 6 p) (b9 : V 9 q) (b10 : V 10 q) : False := by
  obtain ⟨i, hi⟩ := id a6
  have hs := hp i
  rw [hi] at hs
  rcases st6 hs with h1 | h1
  · exact c_1v6_9v10 hp hq hd ⟨i + 1, h1⟩ a6 b9 b10
  · exact c_2v6_9v10 hp hq hd ⟨i + 1, h1⟩ a6 b9 b10

theorem c_6_9 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a6 : V 6 p) (b9 : V 9 q) : False := by
  obtain ⟨i, hi⟩ := id b9
  have hs := hq i
  rw [hi] at hs
  rcases st9 hs with h1 | h1 | h1
  · exact c_6_0v9 hp hq hd a6 ⟨i + 1, h1⟩ b9
  · exact c_6_4v9 hp hq hd a6 ⟨i + 1, h1⟩ b9
  · exact c_6_9v10 hp hq hd a6 b9 ⟨i + 1, h1⟩

end PEqualNP.Outside.L_lib_27049

theorem PEqualNP.Outside.L_lib_27049 : (
  let N : List (List ℕ) := [[5, 6], [2, 7], [3, 8], [9, 10], [0, 1], [1, 2, 6], [1, 2], [2, 3], [3, 4], [0, 4, 10], [0, 4]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 9 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  exact PEqualNP.Outside.L_lib_27049.c_6_9 (fun i => (hstep i).1) (fun i => (hstep i).2) hdisj ⟨0, hp0⟩ ⟨0, hq0⟩
