import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25967

def CL : List (List ℕ) := [[1, 3, 4], [7, 9, 11], [12, 15, 1], [17, 19, 20], [20, 22, 25], [26, 29, 12], [31, 11, 33], [17, 51, 11], [35, 36, 7], [15, 38, 0], [3, 18, 17], [18, 23, 20], [7, 10, 31], [4, 17, 8], [41, 42, 34], [26, 44, 47], [13, 48, 42], [48, 4, 36], [0, 39, 3], [47, 45, 42], [47, 43, 41], [45, 13, 43], [21, 25, 33], [29, 15, 13], [9, 17, 10], [53, 54, 20], [52, 55, 51], [52, 54, 56], [53, 55, 58], [61, 62, 56], [60, 63, 59], [60, 62, 64], [61, 63, 66], [69, 70, 64], [68, 71, 67], [68, 70, 72], [69, 71, 72]]

def lv (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != (l % 2 == 1)

theorem CL_three : ∀ d : Fin 37, (CL.getD (d : ℕ) []).length = 3 := by decide

theorem row_of {A : ℕ → Bool} {c : ℕ}
    (H : ∀ d : Fin 37, (d : ℕ) ≠ c → ∃ p : Fin 3, ∃ q : Fin 3,
      lv A ((CL.getD (d : ℕ) []).getD (p : ℕ) 0) ≠ lv A ((CL.getD (d : ℕ) []).getD (q : ℕ) 0)) :
    ∀ d : ℕ, d < 37 → d ≠ c →
      (∃ p : ℕ, p < (CL.getD d []).length ∧ ∃ q : ℕ, q < (CL.getD d []).length ∧
        (A ((CL.getD d []).getD p 0 / 2) != ((CL.getD d []).getD p 0 % 2 == 1)) ≠
        (A ((CL.getD d []).getD q 0 / 2) != ((CL.getD d []).getD q 0 % 2 == 1))) := by
  intro d hd hne
  obtain ⟨p, q, h⟩ := H ⟨d, hd⟩ hne
  have hl : (CL.getD d []).length = 3 := CL_three ⟨d, hd⟩
  refine ⟨↑p, ?_, ↑q, ?_, ?_⟩
  · rw [hl]
    exact p.isLt
  · rw [hl]
    exact q.isLt
  · show lv A ((CL.getD d []).getD ↑p 0) ≠ lv A ((CL.getD d []).getD ↑q 0)
    exact h

end PEqualNP.Outside.L_lib_25967

open PEqualNP.Outside.L_lib_25967

theorem PEqualNP.Outside.L_lib_25967 : (∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 4], [7, 9, 11], [12, 15, 1], [17, 19, 20], [20, 22, 25], [26, 29, 12], [31, 11, 33], [17, 51, 11], [35, 36, 7], [15, 38, 0], [3, 18, 17], [18, 23, 20], [7, 10, 31], [4, 17, 8], [41, 42, 34], [26, 44, 47], [13, 48, 42], [48, 4, 36], [0, 39, 3], [47, 45, 42], [47, 43, 41], [45, 13, 43], [21, 25, 33], [29, 15, 13], [9, 17, 10], [53, 54, 20], [52, 55, 51], [52, 54, 56], [53, 55, 58], [61, 62, 56], [60, 63, 59], [60, 62, 64], [61, 63, 66], [69, 70, 64], [68, 71, 67], [68, 70, 72], [69, 71, 72]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  minl Cl) := by
  intro Cl hCl
  subst hCl
  show ∀ c : ℕ, c < 37 → ∃ A : ℕ → Bool, ∀ d : ℕ, d < 37 → d ≠ c →
    (∃ p : ℕ, p < (CL.getD d []).length ∧ ∃ q : ℕ, q < (CL.getD d []).length ∧
      (A ((CL.getD d []).getD p 0 / 2) != ((CL.getD d []).getD p 0 % 2 == 1)) ≠
      (A ((CL.getD d []).getD q 0 / 2) != ((CL.getD d []).getD q 0 % 2 == 1)))
  intro c hc
  interval_cases c
  · exact ⟨fun v => [0, 1, 4, 5, 6, 9, 11, 12, 15, 17, 20, 22, 24, 27, 31, 35].elem v, row_of (A := fun v => [0, 1, 4, 5, 6, 9, 11, 12, 15, 17, 20, 22, 24, 27, 31, 35].elem v) (c := 0) (by decide)⟩
  · exact ⟨fun v => [0, 1, 2, 6, 9, 10, 11, 12, 15, 17, 20, 24, 25, 26, 31, 35].elem v, row_of (A := fun v => [0, 1, 2, 6, 9, 10, 11, 12, 15, 17, 20, 24, 25, 26, 31, 35].elem v) (c := 1) (by decide)⟩
  · exact ⟨fun v => [1, 4, 5, 6, 9, 11, 12, 15, 17, 20, 22, 24, 27, 31, 35].elem v, row_of (A := fun v => [1, 4, 5, 6, 9, 11, 12, 15, 17, 20, 22, 24, 27, 31, 35].elem v) (c := 2) (by decide)⟩
  · exact ⟨fun v => [0, 1, 2, 5, 6, 8, 9, 11, 12, 15, 17, 20, 24, 27, 31, 35].elem v, row_of (A := fun v => [0, 1, 2, 5, 6, 8, 9, 11, 12, 15, 17, 20, 24, 27, 31, 35].elem v) (c := 3) (by decide)⟩
  · exact ⟨fun v => [1, 3, 9, 10, 11, 13, 14, 16, 18, 21, 22, 23, 25, 26, 31, 35].elem v, row_of (A := fun v => [1, 3, 9, 10, 11, 13, 14, 16, 18, 21, 22, 23, 25, 26, 31, 35].elem v) (c := 4) (by decide)⟩
  · exact ⟨fun v => [0, 2, 3, 6, 7, 8, 13, 16, 19, 23, 24, 27, 31, 35].elem v, row_of (A := fun v => [0, 2, 3, 6, 7, 8, 13, 16, 19, 23, 24, 27, 31, 35].elem v) (c := 5) (by decide)⟩
  · exact ⟨fun v => [0, 2, 5, 6, 7, 8, 15, 16, 17, 19, 20, 24, 27, 31, 35].elem v, row_of (A := fun v => [0, 2, 5, 6, 7, 8, 15, 16, 17, 19, 20, 24, 27, 31, 35].elem v) (c := 6) (by decide)⟩
  · exact ⟨fun v => [0, 2, 5, 6, 7, 8, 10, 15, 17, 19, 20, 24, 25, 26, 31, 35].elem v, row_of (A := fun v => [0, 2, 5, 6, 7, 8, 10, 15, 17, 19, 20, 24, 25, 26, 31, 35].elem v) (c := 7) (by decide)⟩
  · exact ⟨fun v => [0, 2, 3, 6, 7, 8, 16, 17, 19, 20, 24, 27, 31, 35].elem v, row_of (A := fun v => [0, 2, 3, 6, 7, 8, 16, 17, 19, 20, 24, 27, 31, 35].elem v) (c := 8) (by decide)⟩
  · exact ⟨fun v => [0, 2, 3, 8, 13, 14, 16, 19, 21, 23, 27, 31, 35].elem v, row_of (A := fun v => [0, 2, 3, 8, 13, 14, 16, 19, 21, 23, 27, 31, 35].elem v) (c := 9) (by decide)⟩
  · exact ⟨fun v => [0, 1, 2, 3, 6, 8, 13, 14, 16, 23, 24, 27, 31, 35].elem v, row_of (A := fun v => [0, 1, 2, 3, 6, 8, 13, 14, 16, 23, 24, 27, 31, 35].elem v) (c := 10) (by decide)⟩
  · exact ⟨fun v => [4, 5, 7, 11, 12, 15, 17, 19, 20, 22, 24, 27, 31, 35].elem v, row_of (A := fun v => [4, 5, 7, 11, 12, 15, 17, 19, 20, 22, 24, 27, 31, 35].elem v) (c := 11) (by decide)⟩
  · exact ⟨fun v => [4, 5, 7, 16, 17, 19, 20, 22, 24, 27, 31, 35].elem v, row_of (A := fun v => [4, 5, 7, 16, 17, 19, 20, 22, 24, 27, 31, 35].elem v) (c := 12) (by decide)⟩
  · exact ⟨fun v => [0, 1, 2, 4, 5, 6, 9, 11, 12, 15, 17, 20, 24, 27, 31, 35].elem v, row_of (A := fun v => [0, 1, 2, 4, 5, 6, 9, 11, 12, 15, 17, 20, 24, 27, 31, 35].elem v) (c := 13) (by decide)⟩
  · exact ⟨fun v => [1, 4, 5, 9, 11, 12, 13, 14, 15, 17, 18, 21, 23, 27, 31, 35].elem v, row_of (A := fun v => [1, 4, 5, 9, 11, 12, 13, 14, 15, 17, 18, 21, 23, 27, 31, 35].elem v) (c := 14) (by decide)⟩
  · exact ⟨fun v => [0, 2, 3, 6, 7, 8, 16, 19, 21, 23, 27, 31, 35].elem v, row_of (A := fun v => [0, 2, 3, 6, 7, 8, 16, 19, 21, 23, 27, 31, 35].elem v) (c := 15) (by decide)⟩
  · exact ⟨fun v => [1, 4, 5, 9, 11, 12, 13, 14, 15, 21, 23, 24, 27, 31, 35].elem v, row_of (A := fun v => [1, 4, 5, 9, 11, 12, 13, 14, 15, 21, 23, 24, 27, 31, 35].elem v) (c := 16) (by decide)⟩
  · exact ⟨fun v => [0, 2, 3, 6, 7, 8, 16, 17, 18, 19, 20, 24, 27, 31, 35].elem v, row_of (A := fun v => [0, 2, 3, 6, 7, 8, 16, 17, 18, 19, 20, 24, 27, 31, 35].elem v) (c := 17) (by decide)⟩
  · exact ⟨fun v => [0, 2, 3, 8, 13, 14, 16, 21, 23, 27, 31, 35].elem v, row_of (A := fun v => [0, 2, 3, 8, 13, 14, 16, 21, 23, 27, 31, 35].elem v) (c := 18) (by decide)⟩
  · exact ⟨fun v => [0, 2, 3, 6, 7, 8, 16, 19, 21, 27, 31, 35].elem v, row_of (A := fun v => [0, 2, 3, 6, 7, 8, 16, 19, 21, 27, 31, 35].elem v) (c := 19) (by decide)⟩
  · exact ⟨fun v => [1, 4, 5, 9, 11, 12, 13, 14, 15, 17, 18, 20, 21, 23, 27, 31, 35].elem v, row_of (A := fun v => [1, 4, 5, 9, 11, 12, 13, 14, 15, 17, 18, 20, 21, 23, 27, 31, 35].elem v) (c := 20) (by decide)⟩
  · exact ⟨fun v => [0, 2, 3, 6, 7, 8, 16, 19, 21, 22, 27, 31, 35].elem v, row_of (A := fun v => [0, 2, 3, 6, 7, 8, 16, 19, 21, 22, 27, 31, 35].elem v) (c := 21) (by decide)⟩
  · exact ⟨fun v => [4, 5, 7, 15, 17, 18, 19, 20, 22, 27, 31, 35].elem v, row_of (A := fun v => [4, 5, 7, 15, 17, 18, 19, 20, 22, 27, 31, 35].elem v) (c := 22) (by decide)⟩
  · exact ⟨fun v => [0, 2, 3, 6, 7, 8, 13, 14, 16, 19, 21, 23, 27, 31, 35].elem v, row_of (A := fun v => [0, 2, 3, 6, 7, 8, 13, 14, 16, 19, 21, 23, 27, 31, 35].elem v) (c := 23) (by decide)⟩
  · exact ⟨fun v => [0, 1, 2, 5, 6, 9, 11, 12, 15, 17, 20, 24, 27, 31, 35].elem v, row_of (A := fun v => [0, 1, 2, 5, 6, 9, 11, 12, 15, 17, 20, 24, 27, 31, 35].elem v) (c := 24) (by decide)⟩
  · exact ⟨fun v => [4, 7, 16, 17, 19, 20, 22, 24, 25, 26, 31, 35].elem v, row_of (A := fun v => [4, 7, 16, 17, 19, 20, 22, 24, 25, 26, 31, 35].elem v) (c := 25) (by decide)⟩
  · exact ⟨fun v => [0, 2, 5, 6, 7, 8, 10, 15, 17, 19, 20, 24, 26, 31, 35].elem v, row_of (A := fun v => [0, 2, 5, 6, 7, 8, 10, 15, 17, 19, 20, 24, 26, 31, 35].elem v) (c := 26) (by decide)⟩
  · exact ⟨fun v => [3, 6, 7, 16, 17, 18, 19, 20, 24, 25, 31, 35].elem v, row_of (A := fun v => [3, 6, 7, 16, 17, 18, 19, 20, 24, 25, 31, 35].elem v) (c := 27) (by decide)⟩
  · exact ⟨fun v => [4, 6, 7, 16, 17, 19, 20, 24, 25, 28, 29, 30, 35].elem v, row_of (A := fun v => [4, 6, 7, 16, 17, 19, 20, 24, 25, 28, 29, 30, 35].elem v) (c := 28) (by decide)⟩
  · exact ⟨fun v => [3, 6, 7, 16, 17, 18, 19, 20, 24, 25, 28, 31, 35].elem v, row_of (A := fun v => [3, 6, 7, 16, 17, 18, 19, 20, 24, 25, 28, 31, 35].elem v) (c := 29) (by decide)⟩
  · exact ⟨fun v => [3, 6, 7, 16, 17, 18, 19, 20, 24, 25, 28, 30, 35].elem v, row_of (A := fun v => [3, 6, 7, 16, 17, 18, 19, 20, 24, 25, 28, 30, 35].elem v) (c := 30) (by decide)⟩
  · exact ⟨fun v => [3, 13, 14, 16, 18, 21, 23, 25, 28, 35].elem v, row_of (A := fun v => [3, 13, 14, 16, 18, 21, 23, 25, 28, 35].elem v) (c := 31) (by decide)⟩
  · exact ⟨fun v => [3, 13, 14, 16, 18, 21, 23, 25, 28, 32, 33, 34].elem v, row_of (A := fun v => [3, 13, 14, 16, 18, 21, 23, 25, 28, 32, 33, 34].elem v) (c := 32) (by decide)⟩
  · exact ⟨fun v => [4, 7, 16, 17, 19, 20, 22, 24, 25, 28, 32, 35].elem v, row_of (A := fun v => [4, 7, 16, 17, 19, 20, 22, 24, 25, 28, 32, 35].elem v) (c := 33) (by decide)⟩
  · exact ⟨fun v => [4, 7, 16, 17, 19, 20, 22, 24, 25, 28, 32, 34].elem v, row_of (A := fun v => [4, 7, 16, 17, 19, 20, 22, 24, 25, 28, 32, 34].elem v) (c := 34) (by decide)⟩
  · exact ⟨fun v => [4, 7, 16, 17, 18, 19, 20, 22, 25, 28, 32].elem v, row_of (A := fun v => [4, 7, 16, 17, 18, 19, 20, 22, 25, 28, 32].elem v) (c := 35) (by decide)⟩
  · exact ⟨fun v => [4, 7, 16, 17, 18, 19, 20, 22, 25, 28, 32, 36].elem v, row_of (A := fun v => [4, 7, 16, 17, 18, 19, 20, 22, 25, 28, 32, 36].elem v) (c := 36) (by decide)⟩
