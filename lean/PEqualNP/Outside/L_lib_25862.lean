import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25862 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[0, 3, 4], [5, 7, 8], [11, 13, 15], [16, 13, 18], [21, 1, 15], [23, 24, 15], [0, 19, 10], [16, 8, 6], [26, 10, 17], [28, 19, 24], [28, 8, 20], [3, 9, 5], [13, 27, 19], [4, 20, 16], [29, 14, 13], [21, 29, 19], [18, 8, 22], [2, 29, 5]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
    let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
      ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
    let sq : List (List ℕ) → Prop := fun F =>
      (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
      (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
    let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
    ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 36
  ) := by
  intro Cl hCl
  subst hCl
  have nae3 : ∀ (A : ℕ → Bool) (l1 l2 l3 : ℕ),
      (∃ p : ℕ, p < ([l1, l2, l3] : List ℕ).length ∧ ∃ q : ℕ, q < ([l1, l2, l3] : List ℕ).length ∧
        (A (([l1, l2, l3] : List ℕ).getD p 0 / 2) != (([l1, l2, l3] : List ℕ).getD p 0 % 2 == 1)) ≠
        (A (([l1, l2, l3] : List ℕ).getD q 0 / 2) != (([l1, l2, l3] : List ℕ).getD q 0 % 2 == 1))) →
      (((A (l1 / 2) != (l1 % 2 == 1)) == (A (l2 / 2) != (l2 % 2 == 1))) &&
        ((A (l2 / 2) != (l2 % 2 == 1)) == (A (l3 / 2) != (l3 % 2 == 1)))) = false := by
    intro A l1 l2 l3 h
    obtain ⟨p, hp, q, hq, h⟩ := h
    simp only [List.length_cons, List.length_nil] at hp hq
    interval_cases p <;> interval_cases q <;>
      simp only [List.getD_cons_zero, List.getD_cons_succ] at h <;>
      revert h <;>
      generalize (A (l1 / 2) != (l1 % 2 == 1)) = a <;>
      generalize (A (l2 / 2) != (l2 % 2 == 1)) = b <;>
      generalize (A (l3 / 2) != (l3 % 2 == 1)) = c <;>
      cases a <;> cases b <;> cases c <;> decide
  have core :
      ∀ x0 : Bool, ∀ x1 : Bool, ∀ x2 : Bool,
      (((x0 != false) == (x1 != true) && (x1 != true) == (x2 != false)) = false) → ∀ x3 : Bool,
      ∀ x5 : Bool, (((x1 != true) == (x5 != true) && (x5 != true) == (x3 != true)) = false) →
      ∀ x4 : Bool, (((x3 != true) == (x4 != true) && (x4 != true) == (x5 != false)) = false) →
      ∀ x12 : Bool, (((x12 != false) == (x5 != false) && (x5 != false) == (x4 != false)) = false) →
      ∀ x16 : Bool,
      (((x3 != false) == (x16 != false) && (x16 != false) == (x12 != false)) = false) →
      ∀ x21 : Bool, (((x1 != false) == (x21 != true) && (x21 != true) == (x3 != true)) = false) →
      ∀ x14 : Bool, (((x16 != true) == (x21 != true) && (x21 != true) == (x14 != true)) = false) →
      ∀ x8 : Bool, (((x12 != false) == (x8 != true) && (x8 != true) == (x14 != false)) = false) →
      ∀ x20 : Bool, (((x8 != true) == (x20 != true) && (x20 != true) == (x14 != true)) = false) →
      ∀ x6 : Bool, (((x20 != false) == (x6 != false) && (x6 != false) == (x12 != true)) = false) →
      ∀ x10 : Bool, (((x6 != true) == (x8 != true) && (x8 != true) == (x10 != true)) = false) →
      ∀ x22 : Bool, (((x22 != false) == (x5 != false) && (x5 != false) == (x16 != false)) = false) →
      (((x22 != true) == (x10 != false) && (x10 != false) == (x8 != true)) = false) → ∀ x7 : Bool,
      (((x0 != false) == (x14 != true) && (x14 != true) == (x7 != false)) = false) → ∀ x17 : Bool,
      (((x14 != false) == (x5 != false) && (x5 != false) == (x17 != false)) = false) → ∀ x18 : Bool,
      (((x21 != false) == (x14 != true) && (x14 != true) == (x18 != false)) = false) → ∀ x11 : Bool,
      (((x17 != true) == (x18 != false) && (x18 != false) == (x11 != true)) = false) → ∀ x9 : Bool,
      (((x7 != true) == (x9 != true) && (x9 != true) == (x11 != true)) = false) →
      (((x21 != true) == (x11 != false) && (x11 != false) == (x9 != true)) = false) → ∀ x15 : Bool,
      (((x15 != true) == (x0 != true) && (x0 != true) == (x11 != true)) = false) → ∀ x13 : Bool,
      (((x2 != false) == (x15 != false) && (x15 != false) == (x13 != false)) = false) →
      ∀ x19 : Bool, (((x19 != false) == (x7 != false) && (x7 != false) == (x13 != true)) = false) →
      (((x9 != true) == (x19 != true) && (x19 != true) == (x14 != true)) = false) → False := by
    set_option maxRecDepth 100000 in
    set_option synthInstance.maxSize 10000000 in
    set_option synthInstance.maxHeartbeats 0 in
    decide +kernel
  dsimp only
  refine ⟨[[0, 3, 4], [7, 9, 10], [13, 17, 21], [15, 19, 23], [24, 17, 28], [31, 1, 23], [35, 36, 23], [0, 29, 14], [24, 10, 8], [38, 14, 27], [40, 12, 25], [42, 29, 36], [44, 10, 32], [3, 11, 7], [19, 39, 29], [17, 41, 29], [6, 32, 24], [4, 30, 26], [43, 22, 19], [45, 20, 17], [33, 43, 29], [28, 10, 34], [2, 43, 7]],
    fun v => ([0, 2, 4, 4, 6, 8, 10, 10, 12, 12, 14, 14, 16, 16, 18, 20, 20, 22, 24, 26, 26, 28, 28] : List ℕ).getD v 0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · decide
  · rintro ⟨A, hA⟩
    exact core
      (A 0) (A 1) (A 2) (nae3 A 0 3 4 (hA 0 (by decide))) (A 3) (A 5)
      (nae3 A 3 11 7 (hA 13 (by decide))) (A 4) (nae3 A 7 9 10 (hA 1 (by decide))) (A 12)
      (nae3 A 24 10 8 (hA 8 (by decide))) (A 16) (nae3 A 6 32 24 (hA 16 (by decide))) (A 21)
      (nae3 A 2 43 7 (hA 22 (by decide))) (A 14) (nae3 A 33 43 29 (hA 20 (by decide))) (A 8)
      (nae3 A 24 17 28 (hA 4 (by decide))) (A 20) (nae3 A 17 41 29 (hA 15 (by decide))) (A 6)
      (nae3 A 40 12 25 (hA 10 (by decide))) (A 10) (nae3 A 13 17 21 (hA 2 (by decide))) (A 22)
      (nae3 A 44 10 32 (hA 12 (by decide))) (nae3 A 45 20 17 (hA 19 (by decide))) (A 7)
      (nae3 A 0 29 14 (hA 7 (by decide))) (A 17) (nae3 A 28 10 34 (hA 21 (by decide))) (A 18)
      (nae3 A 42 29 36 (hA 11 (by decide))) (A 11) (nae3 A 35 36 23 (hA 6 (by decide))) (A 9)
      (nae3 A 15 19 23 (hA 3 (by decide))) (nae3 A 43 22 19 (hA 18 (by decide))) (A 15)
      (nae3 A 31 1 23 (hA 5 (by decide))) (A 13) (nae3 A 4 30 26 (hA 17 (by decide))) (A 19)
      (nae3 A 38 14 27 (hA 9 (by decide))) (nae3 A 19 39 29 (hA 14 (by decide)))
  · intro c hc
    refine ⟨fun v => (([[false, true, false, true, false, false, false, true, false, false, true, false, true, true, false, true, false, true, false, true, true, true, true], [true, true, true, true, true, false, true, true, true, true, false, false, false, true, true, false, true, true, true, false, false, false, false], [true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, false, false, true, true, false, false, false, true], [true, true, false, true, false, false, false, false, false, false, true, false, true, true, false, true, false, true, false, true, true, true, true], [true, true, false, false, true, false, true, true, false, false, true, false, true, true, true, true, false, true, true, true, true, true, true], [false, true, true, true, false, false, false, true, false, false, true, false, true, true, false, false, false, true, false, true, true, true, true], [false, true, true, true, false, false, false, false, false, false, true, true, true, false, false, true, false, true, false, true, true, true, true], [true, true, false, true, false, false, false, true, false, false, true, false, true, true, false, true, false, true, false, true, true, true, true], [true, true, true, true, false, false, true, true, true, true, false, false, false, true, true, false, true, true, true, false, false, false, false], [false, true, true, true, false, false, false, true, false, false, true, false, true, false, false, true, false, true, false, true, true, true, true], [false, false, true, true, false, false, false, true, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true], [false, true, true, false, true, false, false, false, true, false, true, true, true, false, false, true, true, true, true, true, true, true, true], [true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, false, false, true, true, false, false, false, false], [true, true, true, true, true, true, false, false, false, false, true, true, false, false, true, false, false, false, true, true, true, true, true], [false, true, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, true, false, false, true, true, true], [true, true, false, false, true, true, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false], [true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, false, true, true, true, false, false, false, false], [false, true, true, true, false, false, false, true, false, false, true, false, true, true, false, true, false, true, false, true, true, true, true], [true, true, false, true, false, false, false, false, false, true, true, false, true, true, false, true, false, true, false, true, true, true, true], [true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, false, false, true, true, false, false, false, true], [false, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, false, false, false, false, false, false, false], [false, true, true, true, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, true, true, true, true], [false, false, false, true, false, false, true, true, false, false, false, false, true, true, false, true, false, true, false, true, true, true, true]] : List (List Bool)).getD c []).getD v false, ?_⟩
    revert c
    decide
  · decide
  · decide
