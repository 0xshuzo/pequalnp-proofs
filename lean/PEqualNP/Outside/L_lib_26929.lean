import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26929

def nxt (a b : ℕ) : Prop :=
  b ∈ ([[1, 2, 3], [2, 3, 6], [1, 3, 4], [1, 2], [0, 1], [0, 2, 4], [0, 2, 5, 7], [0, 2, 4, 5]] : List (List ℕ)).getD a []

def Walk (w : ℕ → ℕ) : Prop := ∀ i : ℕ, nxt (w i) (w (i + 1))

def V (a : ℕ) (w : ℕ → ℕ) : Prop := ∃ i : ℕ, w i = a

theorem meetF {p q : ℕ → ℕ} {a : ℕ} (hd : ∀ i j : ℕ, p i ≠ q j) (hp : V a p) (hq : V a q) :
    False := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  exact hd i j (hi.trans hj.symm)

theorem st0 {b : ℕ} (h : nxt 0 b) : b = 1 ∨ b = 2 ∨ b = 3 := by
  have h' : b ∈ ([1, 2, 3] : List ℕ) := h
  simpa using h'

theorem st1 {b : ℕ} (h : nxt 1 b) : b = 2 ∨ b = 3 ∨ b = 6 := by
  have h' : b ∈ ([2, 3, 6] : List ℕ) := h
  simpa using h'

theorem st2 {b : ℕ} (h : nxt 2 b) : b = 1 ∨ b = 3 ∨ b = 4 := by
  have h' : b ∈ ([1, 3, 4] : List ℕ) := h
  simpa using h'

theorem st3 {b : ℕ} (h : nxt 3 b) : b = 1 ∨ b = 2 := by
  have h' : b ∈ ([1, 2] : List ℕ) := h
  simpa using h'

theorem st4 {b : ℕ} (h : nxt 4 b) : b = 0 ∨ b = 1 := by
  have h' : b ∈ ([0, 1] : List ℕ) := h
  simpa using h'

theorem st5 {b : ℕ} (h : nxt 5 b) : b = 0 ∨ b = 2 ∨ b = 4 := by
  have h' : b ∈ ([0, 2, 4] : List ℕ) := h
  simpa using h'

theorem st6 {b : ℕ} (h : nxt 6 b) : b = 0 ∨ b = 2 ∨ b = 5 ∨ b = 7 := by
  have h' : b ∈ ([0, 2, 5, 7] : List ℕ) := h
  simpa using h'

theorem st7 {b : ℕ} (h : nxt 7 b) : b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 5 := by
  have h' : b ∈ ([0, 2, 4, 5] : List ℕ) := h
  simpa using h'

theorem c_0134_2567 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b2 : V 2 q) (b5 : V 5 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id b2
  have hs := hq i
  rw [hi] at hs
  rcases st2 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a3 ⟨i + 1, h1⟩
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_124_03567 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a2 : V 2 p) (a4 : V 4 p) (b0 : V 0 q) (b3 : V 3 q) (b5 : V 5 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id b3
  have hs := hq i
  rw [hi] at hs
  rcases st3 hs with h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a2 ⟨i + 1, h1⟩

theorem c_134_02567 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b0 : V 0 q) (b2 : V 2 q) (b5 : V 5 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id b2
  have hs := hq i
  rw [hi] at hs
  rcases st2 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a3 ⟨i + 1, h1⟩
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_0134_256 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b2 : V 2 q) (b5 : V 5 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id b2
  have hs := hq i
  rw [hi] at hs
  rcases st2 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a3 ⟨i + 1, h1⟩
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_0134_267 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b2 : V 2 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id b2
  have hs := hq i
  rw [hi] at hs
  rcases st2 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a3 ⟨i + 1, h1⟩
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_014_2567 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a1 : V 1 p) (a4 : V 4 p) (b2 : V 2 q) (b5 : V 5 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id a1
  have hs := hp i
  rw [hi] at hs
  rcases st1 hs with h1 | h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b2
  · exact c_0134_2567 hp hq hd a0 a1 ⟨i + 1, h1⟩ a4 b2 b5 b6 b7
  · exact meetF hd ⟨i + 1, h1⟩ b6

theorem c_034_2567 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a3 : V 3 p) (a4 : V 4 p) (b2 : V 2 q) (b5 : V 5 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id a3
  have hs := hp i
  rw [hi] at hs
  rcases st3 hs with h1 | h1
  · exact c_0134_2567 hp hq hd a0 ⟨i + 1, h1⟩ a3 a4 b2 b5 b6 b7
  · exact meetF hd ⟨i + 1, h1⟩ b2

theorem c_124_0356 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a2 : V 2 p) (a4 : V 4 p) (b0 : V 0 q) (b3 : V 3 q) (b5 : V 5 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id b3
  have hs := hq i
  rw [hi] at hs
  rcases st3 hs with h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a2 ⟨i + 1, h1⟩

theorem c_124_0367 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a2 : V 2 p) (a4 : V 4 p) (b0 : V 0 q) (b3 : V 3 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id b3
  have hs := hq i
  rw [hi] at hs
  rcases st3 hs with h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a2 ⟨i + 1, h1⟩

theorem c_124_0567 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a2 : V 2 p) (a4 : V 4 p) (b0 : V 0 q) (b5 : V 5 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id b0
  have hs := hq i
  rw [hi] at hs
  rcases st0 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a2 ⟨i + 1, h1⟩
  · exact c_124_03567 hp hq hd a1 a2 a4 b0 ⟨i + 1, h1⟩ b5 b6 b7

theorem c_134_0256 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b0 : V 0 q) (b2 : V 2 q) (b5 : V 5 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id b2
  have hs := hq i
  rw [hi] at hs
  rcases st2 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a3 ⟨i + 1, h1⟩
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_134_0267 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b0 : V 0 q) (b2 : V 2 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id b2
  have hs := hq i
  rw [hi] at hs
  rcases st2 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a3 ⟨i + 1, h1⟩
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_134_0567 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b0 : V 0 q) (b5 : V 5 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id b0
  have hs := hq i
  rw [hi] at hs
  rcases st0 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact c_134_02567 hp hq hd a1 a3 a4 b0 ⟨i + 1, h1⟩ b5 b6 b7
  · exact meetF hd a3 ⟨i + 1, h1⟩

theorem c_134_2567 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b2 : V 2 q) (b5 : V 5 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id b2
  have hs := hq i
  rw [hi] at hs
  rcases st2 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a3 ⟨i + 1, h1⟩
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_0134_26 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b2 : V 2 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id b2
  have hs := hq i
  rw [hi] at hs
  rcases st2 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a3 ⟨i + 1, h1⟩
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_014_256 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a1 : V 1 p) (a4 : V 4 p) (b2 : V 2 q) (b5 : V 5 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id a1
  have hs := hp i
  rw [hi] at hs
  rcases st1 hs with h1 | h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b2
  · exact c_0134_256 hp hq hd a0 a1 ⟨i + 1, h1⟩ a4 b2 b5 b6
  · exact meetF hd ⟨i + 1, h1⟩ b6

theorem c_034_256 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a3 : V 3 p) (a4 : V 4 p) (b2 : V 2 q) (b5 : V 5 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id a3
  have hs := hp i
  rw [hi] at hs
  rcases st3 hs with h1 | h1
  · exact c_0134_256 hp hq hd a0 ⟨i + 1, h1⟩ a3 a4 b2 b5 b6
  · exact meetF hd ⟨i + 1, h1⟩ b2

theorem c_014_267 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a1 : V 1 p) (a4 : V 4 p) (b2 : V 2 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id a1
  have hs := hp i
  rw [hi] at hs
  rcases st1 hs with h1 | h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b2
  · exact c_0134_267 hp hq hd a0 a1 ⟨i + 1, h1⟩ a4 b2 b6 b7
  · exact meetF hd ⟨i + 1, h1⟩ b6

theorem c_034_267 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a3 : V 3 p) (a4 : V 4 p) (b2 : V 2 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id a3
  have hs := hp i
  rw [hi] at hs
  rcases st3 hs with h1 | h1
  · exact c_0134_267 hp hq hd a0 ⟨i + 1, h1⟩ a3 a4 b2 b6 b7
  · exact meetF hd ⟨i + 1, h1⟩ b2

theorem c_04_2567 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a4 : V 4 p) (b2 : V 2 q) (b5 : V 5 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id a0
  have hs := hp i
  rw [hi] at hs
  rcases st0 hs with h1 | h1 | h1
  · exact c_014_2567 hp hq hd a0 ⟨i + 1, h1⟩ a4 b2 b5 b6 b7
  · exact meetF hd ⟨i + 1, h1⟩ b2
  · exact c_034_2567 hp hq hd a0 ⟨i + 1, h1⟩ a4 b2 b5 b6 b7

theorem c_124_036 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a2 : V 2 p) (a4 : V 4 p) (b0 : V 0 q) (b3 : V 3 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id b3
  have hs := hq i
  rw [hi] at hs
  rcases st3 hs with h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a2 ⟨i + 1, h1⟩

theorem c_124_056 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a2 : V 2 p) (a4 : V 4 p) (b0 : V 0 q) (b5 : V 5 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id b0
  have hs := hq i
  rw [hi] at hs
  rcases st0 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a2 ⟨i + 1, h1⟩
  · exact c_124_0356 hp hq hd a1 a2 a4 b0 ⟨i + 1, h1⟩ b5 b6

theorem c_124_067 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a2 : V 2 p) (a4 : V 4 p) (b0 : V 0 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id b0
  have hs := hq i
  rw [hi] at hs
  rcases st0 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a2 ⟨i + 1, h1⟩
  · exact c_124_0367 hp hq hd a1 a2 a4 b0 ⟨i + 1, h1⟩ b6 b7

theorem c_124_567 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a2 : V 2 p) (a4 : V 4 p) (b5 : V 5 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id b5
  have hs := hq i
  rw [hi] at hs
  rcases st5 hs with h1 | h1 | h1
  · exact c_124_0567 hp hq hd a1 a2 a4 ⟨i + 1, h1⟩ b5 b6 b7
  · exact meetF hd a2 ⟨i + 1, h1⟩
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_134_026 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b0 : V 0 q) (b2 : V 2 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id b2
  have hs := hq i
  rw [hi] at hs
  rcases st2 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a3 ⟨i + 1, h1⟩
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_134_056 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b0 : V 0 q) (b5 : V 5 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id b0
  have hs := hq i
  rw [hi] at hs
  rcases st0 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact c_134_0256 hp hq hd a1 a3 a4 b0 ⟨i + 1, h1⟩ b5 b6
  · exact meetF hd a3 ⟨i + 1, h1⟩

theorem c_134_256 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b2 : V 2 q) (b5 : V 5 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id b2
  have hs := hq i
  rw [hi] at hs
  rcases st2 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a3 ⟨i + 1, h1⟩
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_134_067 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b0 : V 0 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id b0
  have hs := hq i
  rw [hi] at hs
  rcases st0 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact c_134_0267 hp hq hd a1 a3 a4 b0 ⟨i + 1, h1⟩ b6 b7
  · exact meetF hd a3 ⟨i + 1, h1⟩

theorem c_134_267 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b2 : V 2 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id b2
  have hs := hq i
  rw [hi] at hs
  rcases st2 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a3 ⟨i + 1, h1⟩
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_134_567 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b5 : V 5 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id b5
  have hs := hq i
  rw [hi] at hs
  rcases st5 hs with h1 | h1 | h1
  · exact c_134_0567 hp hq hd a1 a3 a4 ⟨i + 1, h1⟩ b5 b6 b7
  · exact c_134_2567 hp hq hd a1 a3 a4 ⟨i + 1, h1⟩ b5 b6 b7
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_014_26 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a1 : V 1 p) (a4 : V 4 p) (b2 : V 2 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id a1
  have hs := hp i
  rw [hi] at hs
  rcases st1 hs with h1 | h1 | h1
  · exact meetF hd ⟨i + 1, h1⟩ b2
  · exact c_0134_26 hp hq hd a0 a1 ⟨i + 1, h1⟩ a4 b2 b6
  · exact meetF hd ⟨i + 1, h1⟩ b6

theorem c_034_26 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a3 : V 3 p) (a4 : V 4 p) (b2 : V 2 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id a3
  have hs := hp i
  rw [hi] at hs
  rcases st3 hs with h1 | h1
  · exact c_0134_26 hp hq hd a0 ⟨i + 1, h1⟩ a3 a4 b2 b6
  · exact meetF hd ⟨i + 1, h1⟩ b2

theorem c_04_256 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a4 : V 4 p) (b2 : V 2 q) (b5 : V 5 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id a0
  have hs := hp i
  rw [hi] at hs
  rcases st0 hs with h1 | h1 | h1
  · exact c_014_256 hp hq hd a0 ⟨i + 1, h1⟩ a4 b2 b5 b6
  · exact meetF hd ⟨i + 1, h1⟩ b2
  · exact c_034_256 hp hq hd a0 ⟨i + 1, h1⟩ a4 b2 b5 b6

theorem c_04_267 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a4 : V 4 p) (b2 : V 2 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id a0
  have hs := hp i
  rw [hi] at hs
  rcases st0 hs with h1 | h1 | h1
  · exact c_014_267 hp hq hd a0 ⟨i + 1, h1⟩ a4 b2 b6 b7
  · exact meetF hd ⟨i + 1, h1⟩ b2
  · exact c_034_267 hp hq hd a0 ⟨i + 1, h1⟩ a4 b2 b6 b7

theorem c_04_567 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a4 : V 4 p) (b5 : V 5 q) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id b5
  have hs := hq i
  rw [hi] at hs
  rcases st5 hs with h1 | h1 | h1
  · exact meetF hd a0 ⟨i + 1, h1⟩
  · exact c_04_2567 hp hq hd a0 a4 ⟨i + 1, h1⟩ b5 b6 b7
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_124_06 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a2 : V 2 p) (a4 : V 4 p) (b0 : V 0 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id b0
  have hs := hq i
  rw [hi] at hs
  rcases st0 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a2 ⟨i + 1, h1⟩
  · exact c_124_036 hp hq hd a1 a2 a4 b0 ⟨i + 1, h1⟩ b6

theorem c_124_56 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a2 : V 2 p) (a4 : V 4 p) (b5 : V 5 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id b5
  have hs := hq i
  rw [hi] at hs
  rcases st5 hs with h1 | h1 | h1
  · exact c_124_056 hp hq hd a1 a2 a4 ⟨i + 1, h1⟩ b5 b6
  · exact meetF hd a2 ⟨i + 1, h1⟩
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_124_67 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a2 : V 2 p) (a4 : V 4 p) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id b7
  have hs := hq i
  rw [hi] at hs
  rcases st7 hs with h1 | h1 | h1 | h1
  · exact c_124_067 hp hq hd a1 a2 a4 ⟨i + 1, h1⟩ b6 b7
  · exact meetF hd a2 ⟨i + 1, h1⟩
  · exact meetF hd a4 ⟨i + 1, h1⟩
  · exact c_124_567 hp hq hd a1 a2 a4 ⟨i + 1, h1⟩ b6 b7

theorem c_134_06 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b0 : V 0 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id b0
  have hs := hq i
  rw [hi] at hs
  rcases st0 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact c_134_026 hp hq hd a1 a3 a4 b0 ⟨i + 1, h1⟩ b6
  · exact meetF hd a3 ⟨i + 1, h1⟩

theorem c_134_26 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b2 : V 2 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id b2
  have hs := hq i
  rw [hi] at hs
  rcases st2 hs with h1 | h1 | h1
  · exact meetF hd a1 ⟨i + 1, h1⟩
  · exact meetF hd a3 ⟨i + 1, h1⟩
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_134_56 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b5 : V 5 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id b5
  have hs := hq i
  rw [hi] at hs
  rcases st5 hs with h1 | h1 | h1
  · exact c_134_056 hp hq hd a1 a3 a4 ⟨i + 1, h1⟩ b5 b6
  · exact c_134_256 hp hq hd a1 a3 a4 ⟨i + 1, h1⟩ b5 b6
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_134_67 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id b7
  have hs := hq i
  rw [hi] at hs
  rcases st7 hs with h1 | h1 | h1 | h1
  · exact c_134_067 hp hq hd a1 a3 a4 ⟨i + 1, h1⟩ b6 b7
  · exact c_134_267 hp hq hd a1 a3 a4 ⟨i + 1, h1⟩ b6 b7
  · exact meetF hd a4 ⟨i + 1, h1⟩
  · exact c_134_567 hp hq hd a1 a3 a4 ⟨i + 1, h1⟩ b6 b7

theorem c_04_26 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a4 : V 4 p) (b2 : V 2 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id a0
  have hs := hp i
  rw [hi] at hs
  rcases st0 hs with h1 | h1 | h1
  · exact c_014_26 hp hq hd a0 ⟨i + 1, h1⟩ a4 b2 b6
  · exact meetF hd ⟨i + 1, h1⟩ b2
  · exact c_034_26 hp hq hd a0 ⟨i + 1, h1⟩ a4 b2 b6

theorem c_04_56 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a4 : V 4 p) (b5 : V 5 q) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id b5
  have hs := hq i
  rw [hi] at hs
  rcases st5 hs with h1 | h1 | h1
  · exact meetF hd a0 ⟨i + 1, h1⟩
  · exact c_04_256 hp hq hd a0 a4 ⟨i + 1, h1⟩ b5 b6
  · exact meetF hd a4 ⟨i + 1, h1⟩

theorem c_04_67 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a4 : V 4 p) (b6 : V 6 q) (b7 : V 7 q) : False := by
  obtain ⟨i, hi⟩ := id b7
  have hs := hq i
  rw [hi] at hs
  rcases st7 hs with h1 | h1 | h1 | h1
  · exact meetF hd a0 ⟨i + 1, h1⟩
  · exact c_04_267 hp hq hd a0 a4 ⟨i + 1, h1⟩ b6 b7
  · exact meetF hd a4 ⟨i + 1, h1⟩
  · exact c_04_567 hp hq hd a0 a4 ⟨i + 1, h1⟩ b6 b7

theorem c_124_6 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a2 : V 2 p) (a4 : V 4 p) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id b6
  have hs := hq i
  rw [hi] at hs
  rcases st6 hs with h1 | h1 | h1 | h1
  · exact c_124_06 hp hq hd a1 a2 a4 ⟨i + 1, h1⟩ b6
  · exact meetF hd a2 ⟨i + 1, h1⟩
  · exact c_124_56 hp hq hd a1 a2 a4 ⟨i + 1, h1⟩ b6
  · exact c_124_67 hp hq hd a1 a2 a4 b6 ⟨i + 1, h1⟩

theorem c_134_6 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a3 : V 3 p) (a4 : V 4 p) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id b6
  have hs := hq i
  rw [hi] at hs
  rcases st6 hs with h1 | h1 | h1 | h1
  · exact c_134_06 hp hq hd a1 a3 a4 ⟨i + 1, h1⟩ b6
  · exact c_134_26 hp hq hd a1 a3 a4 ⟨i + 1, h1⟩ b6
  · exact c_134_56 hp hq hd a1 a3 a4 ⟨i + 1, h1⟩ b6
  · exact c_134_67 hp hq hd a1 a3 a4 b6 ⟨i + 1, h1⟩

theorem c_04_6 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a0 : V 0 p) (a4 : V 4 p) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id b6
  have hs := hq i
  rw [hi] at hs
  rcases st6 hs with h1 | h1 | h1 | h1
  · exact meetF hd a0 ⟨i + 1, h1⟩
  · exact c_04_26 hp hq hd a0 a4 ⟨i + 1, h1⟩ b6
  · exact c_04_56 hp hq hd a0 a4 ⟨i + 1, h1⟩ b6
  · exact c_04_67 hp hq hd a0 a4 b6 ⟨i + 1, h1⟩

theorem c_14_6 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a1 : V 1 p) (a4 : V 4 p) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id a1
  have hs := hp i
  rw [hi] at hs
  rcases st1 hs with h1 | h1 | h1
  · exact c_124_6 hp hq hd a1 ⟨i + 1, h1⟩ a4 b6
  · exact c_134_6 hp hq hd a1 ⟨i + 1, h1⟩ a4 b6
  · exact meetF hd ⟨i + 1, h1⟩ b6

theorem c_4_6 {p q : ℕ → ℕ} (hp : Walk p) (hq : Walk q) (hd : ∀ i j : ℕ, p i ≠ q j)
    (a4 : V 4 p) (b6 : V 6 q) : False := by
  obtain ⟨i, hi⟩ := id a4
  have hs := hp i
  rw [hi] at hs
  rcases st4 hs with h1 | h1
  · exact c_04_6 hp hq hd ⟨i + 1, h1⟩ a4 b6
  · exact c_14_6 hp hq hd ⟨i + 1, h1⟩ a4 b6

end PEqualNP.Outside.L_lib_26929

theorem PEqualNP.Outside.L_lib_26929 : (
  let N : List (List ℕ) := [[1, 2, 3], [2, 3, 6], [1, 3, 4], [1, 2], [0, 1], [0, 2, 4], [0, 2, 5, 7], [0, 2, 4, 5]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  exact PEqualNP.Outside.L_lib_26929.c_4_6 (fun i => (hstep i).1) (fun i => (hstep i).2) hdisj ⟨0, hp0⟩ ⟨0, hq0⟩
