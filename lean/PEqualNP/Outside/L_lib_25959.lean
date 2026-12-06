import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25959

def wt : List (List Bool) := [[false, false, false], [false, false, true], [false, true, false], [false, true, true]]

theorem minW : ∀ c : ℕ, c < ([[0, 2, 4], [0, 2, 5], [0, 3, 4], [1, 2, 4]]).length → ∀ d : ℕ, d < ([[0, 2, 4], [0, 2, 5], [0, 3, 4], [1, 2, 4]]).length → d ≠ c →
    ∃ p : ℕ, p < (([[0, 2, 4], [0, 2, 5], [0, 3, 4], [1, 2, 4]]).getD d []).length ∧ ∃ q : ℕ, q < (([[0, 2, 4], [0, 2, 5], [0, 3, 4], [1, 2, 4]]).getD d []).length ∧
    ((fun v => (wt.getD c []).getD v false) ((([[0, 2, 4], [0, 2, 5], [0, 3, 4], [1, 2, 4]]).getD d []).getD p 0 / 2) != ((([[0, 2, 4], [0, 2, 5], [0, 3, 4], [1, 2, 4]]).getD d []).getD p 0 % 2 == 1)) ≠
    ((fun v => (wt.getD c []).getD v false) ((([[0, 2, 4], [0, 2, 5], [0, 3, 4], [1, 2, 4]]).getD d []).getD q 0 / 2) != ((([[0, 2, 4], [0, 2, 5], [0, 3, 4], [1, 2, 4]]).getD d []).getD q 0 % 2 == 1)) := by
  decide +kernel

end PEqualNP.Outside.L_lib_25959

theorem PEqualNP.Outside.L_lib_25959 :
    ∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [0, 2, 5], [0, 3, 4], [1, 2, 4]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  minl Cl := by
  intro Cl hCl
  subst hCl
  exact fun c hc => ⟨fun v => (PEqualNP.Outside.L_lib_25959.wt.getD c []).getD v false, PEqualNP.Outside.L_lib_25959.minW c hc⟩
