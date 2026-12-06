import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25966

private def rows : List (List Nat) := [[3, 4, 0], [2, 5, 0], [2, 4, 6], [3, 5, 8], [11, 12, 6], [10, 13, 9], [10, 12, 14], [11, 13, 16], [19, 20, 14], [18, 21, 17], [18, 20, 22], [19, 21, 24], [27, 28, 22], [26, 29, 25], [26, 28, 30], [27, 29, 32], [35, 36, 30], [34, 37, 33], [34, 36, 38], [35, 37, 40], [43, 44, 38], [42, 45, 41], [42, 44, 46], [43, 45, 48], [51, 52, 46], [50, 53, 49], [50, 52, 54], [51, 53, 56], [59, 60, 54], [58, 61, 57], [58, 60, 62], [59, 61, 62]]
private def masks : List Nat := [1002159034, 1002159035, 1002159039, 1002159032, 1002159031, 1002159016, 1002159080, 1002158984, 1002158952, 1002158728, 1002159990, 1002158230, 1002157942, 1002154134, 1002174088, 1002145928, 1002141320, 1002080392, 1002399894, 1001949334, 1001875606, 1000900758, 1006016136, 998807176, 997627528, 982029960, 1063872648, 948529288, 929654920, 680093832, 144144008, 1989637768]
private def assignment (c v : Nat) : Bool := (masks.getD c 0).testBit v
private def bit (c d p : Nat) : Bool :=
  let x := (rows.getD d []).getD p 0
  assignment c (x / 2) != (x % 2 == 1)
private def good (c d : Nat) : Bool :=
  decide (d = c) || (decide (1 < (rows.getD d []).length) && (bit c d 0 != bit c d 1)) ||
    (decide (2 < (rows.getD d []).length) && (bit c d 0 != bit c d 2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : (List.range 32).all (fun c => (List.range 32).all (good c)) = true := by decide

end PEqualNP.Outside.L_lib_25966

open PEqualNP.Outside.L_lib_25966

theorem PEqualNP.Outside.L_lib_25966 : ∀ (Cl : List (List ℕ)),
  Cl = [[3, 4, 0], [2, 5, 0], [2, 4, 6], [3, 5, 8], [11, 12, 6], [10, 13, 9], [10, 12, 14], [11, 13, 16], [19, 20, 14], [18, 21, 17], [18, 20, 22], [19, 21, 24], [27, 28, 22], [26, 29, 25], [26, 28, 30], [27, 29, 32], [35, 36, 30], [34, 37, 33], [34, 36, 38], [35, 37, 40], [43, 44, 38], [42, 45, 41], [42, 44, 46], [43, 45, 48], [51, 52, 46], [50, 53, 49], [50, 52, 54], [51, 53, 56], [59, 60, 54], [58, 61, 57], [58, 60, 62], [59, 61, 62]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  minl Cl := by
  intro Cl hCl
  subst Cl
  dsimp only
  intro c hc
  change c < 32 at hc
  refine ⟨assignment c, ?_⟩
  intro d hd hne
  change d < 32 at hd
  have hh := List.all_eq_true.mp (List.all_eq_true.mp checked c (List.mem_range.mpr hc)) d (List.mem_range.mpr hd)
  simp [good, hne] at hh
  change ∃ p, p < (rows.getD d []).length ∧ ∃ q, q < (rows.getD d []).length ∧ bit c d p ≠ bit c d q
  rcases hh with ⟨h, b⟩ | ⟨h, b⟩
  · exact ⟨0, Nat.lt_trans (by decide : 0 < 1) h, 1, h, b⟩
  · exact ⟨0, Nat.lt_trans (by decide : 0 < 2) h, 2, h, b⟩
