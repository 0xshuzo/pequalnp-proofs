import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25933

def trueVars : List ℕ := [0,1,4,6,9,10,11,12,15,17,20,24,25,26,28,29,30,32,33,34,36,37,38,40,41,42,44,45,46,48,49,50]

def asg (n : ℕ) : Bool := decide (n ∈ trueVars)

end PEqualNP.Outside.L_lib_25933

open PEqualNP.Outside.L_lib_25933 in
set_option maxRecDepth 100000 in

theorem PEqualNP.Outside.L_lib_25933 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[7, 9, 11], [12, 15, 1], [17, 19, 20], [20, 22, 25], [26, 29, 12], [31, 11, 33], [17, 51, 11], [35, 36, 7], [15, 38, 0], [3, 18, 17], [18, 23, 20], [7, 10, 31], [4, 17, 8], [41, 42, 34], [26, 44, 47], [13, 48, 42], [48, 4, 36], [0, 39, 3], [47, 45, 42], [47, 43, 41], [45, 13, 43], [21, 25, 33], [29, 15, 13], [9, 17, 10], [53, 54, 20], [52, 55, 51], [52, 54, 56], [53, 55, 58], [61, 62, 56], [60, 63, 59], [60, 62, 64], [61, 63, 66], [69, 70, 64], [68, 71, 67], [68, 70, 72], [69, 71, 74], [77, 78, 72], [76, 79, 75], [76, 78, 80], [77, 79, 82], [85, 86, 80], [84, 87, 83], [84, 86, 88], [85, 87, 90], [93, 94, 88], [92, 95, 91], [92, 94, 96], [93, 95, 98], [101, 102, 96], [100, 103, 99], [100, 102, 104], [101, 103, 104]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c
  ) := by
  intro Cl h
  subst h
  dsimp only
  refine ⟨asg, ?_⟩
  decide +kernel
