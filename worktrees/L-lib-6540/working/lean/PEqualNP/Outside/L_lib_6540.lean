import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6540

private def word (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private def allowed (x : Fin 6 → Bool) : Prop :=
  Nat.testBit ((1379761356 : Nat) + (989371375 : Nat) * 4294967296) (word x) = true
private def contains (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)
private def markedCode : Fin 15 → Nat := ![6, 11, 13, 16, 19, 21, 25, 30, 32, 37, 44, 47, 54, 59, 61]
private def blockerCode : Fin 15 → Fin 15 → Nat :=
  ![![6, 15, 4, 0, 22, 4, 0, 22, 0, 4, 4, 15, 22, 15, 4],
    ![15, 11, 9, 0, 27, 1, 9, 15, 0, 1, 8, 15, 15, 27, 9],
    ![4, 9, 13, 0, 1, 5, 9, 15, 0, 5, 45, 15, 4, 9, 29],
    ![0, 0, 0, 16, 17, 17, 17, 22, 0, 0, 0, 0, 22, 17, 17],
    ![22, 27, 1, 17, 19, 17, 17, 22, 0, 1, 0, 15, 22, 27, 17],
    ![4, 1, 5, 17, 17, 21, 17, 22, 0, 5, 4, 5, 22, 17, 29],
    ![0, 9, 9, 17, 17, 17, 25, 24, 0, 1, 8, 9, 17, 27, 29],
    ![22, 15, 15, 22, 22, 22, 24, 30, 0, 4, 46, 15, 22, 26, 29],
    ![0, 0, 0, 0, 0, 0, 0, 0, 32, 36, 36, 36, 36, 42, 36],
    ![4, 1, 5, 0, 1, 5, 1, 4, 36, 37, 36, 45, 36, 45, 45],
    ![4, 8, 45, 0, 0, 4, 8, 46, 36, 36, 44, 45, 36, 42, 45],
    ![15, 15, 15, 0, 15, 5, 9, 15, 36, 45, 45, 47, 46, 63, 45],
    ![22, 15, 4, 22, 22, 22, 17, 22, 36, 36, 36, 46, 54, 50, 62],
    ![15, 27, 9, 17, 27, 17, 27, 26, 42, 45, 42, 63, 50, 59, 63],
    ![4, 9, 29, 17, 17, 29, 29, 29, 36, 45, 45, 45, 62, 63, 61]]
private def marked (a : Fin 15) (i : Fin 6) : Bool := (markedCode a).testBit i.val
private def blocked (a b : Fin 15) (i : Fin 6) : Bool := (blockerCode a b).testBit i.val

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem inside : ∀ a : Fin 15, allowed (marked a) := by
  unfold allowed
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem outside : ∀ a b : Fin 15, a ≠ b → ¬ allowed (blocked a b) := by
  unfold allowed
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mixture : ∀ (a b : Fin 15) (i : Fin 6),
    blocked a b i = marked a i ∨ blocked a b i = marked b i := by
  decide +kernel

end PEqualNP.Outside.L_lib_6540

open PEqualNP.Outside.L_lib_6540 in
theorem PEqualNP.Outside.L_lib_6540 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1379761356 : Nat) + (989371375 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  classical
  rintro ⟨cover, hcard, hcover⟩
  change ∀ x : Fin 6 → Bool, allowed x ↔ ∃ cube ∈ cover, contains cube x at hcover
  have reached (a : Fin 15) := (hcover (marked a)).mp (inside a)
  choose cube hmem hmark using reached
  let pick (a : Fin 15) : ↥cover := ⟨cube a, hmem a⟩
  have hinj : Function.Injective pick := by
    intro a b same
    by_contra hab
    have sameCube : cube a = cube b := congrArg Subtype.val same
    have hblocked : contains (cube a) (blocked a b) := by
      intro i
      rcases mixture a b i with h | h
      · rw [h]
        exact hmark a i
      · rw [h, sameCube]
        exact hmark b i
    exact outside a b hab ((hcover (blocked a b)).mpr ⟨cube a, hmem a, hblocked⟩)
  have bound : 15 ≤ cover.card := by
    simpa using Fintype.card_le_of_injective pick hinj
  omega
