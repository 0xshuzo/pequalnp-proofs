import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10025.Cover19

def matrix : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
def active : Finset (Fin 25) := {1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24}
def cover : List (Finset (Fin 25) × Finset (Fin 30)) := [
  ({5, 13, 19, 22, 23}, {1, 5, 7, 11, 12, 18, 19, 23, 24, 25}),
  ({6, 11, 14, 19}, {0, 2, 3, 8, 11, 16, 17, 19, 20, 24, 25, 29}),
  ({8, 18, 20}, {1, 2, 4, 8, 9, 10, 13, 14, 16, 17, 20, 22, 23, 25, 27}),
  ({10, 16, 19, 21, 24}, {2, 3, 9, 12, 14, 16, 18, 21, 25, 26}),
  ({1, 14, 20, 21}, {2, 3, 5, 8, 9, 14, 15, 17, 22, 23, 26, 28}),
  ({2, 5, 11}, {3, 4, 5, 6, 8, 10, 11, 14, 16, 18, 19, 20, 24, 28, 29}),
  ({2, 23, 24}, {0, 1, 6, 8, 13, 14, 15, 18, 19, 20, 21, 24, 26, 27, 28}),
  ({1, 3, 6, 10, 13}, {2, 4, 7, 9, 10, 12, 15, 24, 28, 29}),
  ({3, 18, 21, 22}, {0, 4, 6, 9, 10, 11, 16, 17, 22, 24, 26, 27}),
  ({4, 5, 16, 18}, {2, 6, 7, 11, 15, 16, 18, 20, 22, 23, 27, 29}),
  ({4, 10, 14, 22}, {1, 3, 5, 6, 12, 13, 16, 17, 20, 23, 26, 28}),
  ({4, 11, 13, 24}, {0, 2, 7, 8, 10, 13, 16, 18, 21, 22, 26, 28}),
  ({3, 19, 20}, {1, 2, 5, 7, 9, 10, 11, 14, 16, 17, 19, 20, 21, 26, 27}),
  ({6, 8, 23}, {0, 2, 4, 6, 8, 12, 13, 17, 19, 20, 21, 23, 25, 27, 28}),
  ({1, 2, 8, 16}, {0, 4, 5, 9, 13, 14, 18, 19, 20, 23, 27, 29})]
theorem coveredRows : active.card = 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem witness :
    ∃ L : List (Finset (Fin 25) × Finset (Fin 30)), L.length ≤ 15 ∧
        (∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, (matrix.getD i.val 0).testBit j.val = false) ∧
        ∀ i ∈ active, ∀ j : Fin 30, (matrix.getD i.val 0).testBit j.val = false →
          (∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2) := by
  let L := cover
  have sound : ∀ (k : Fin L.length) (i : Fin 25) (j : Fin 30),
      i ∈ (L.get k).1 → j ∈ (L.get k).2 → (matrix.getD i.val 0).testBit j.val = false := by decide +kernel
  have flags : ∀ (i : Fin 25), i ∈ active → ∀ j : Fin 30,
      (matrix.getD i.val 0).testBit j.val = false →
        (∃ k : Fin L.length, i ∈ (L.get k).1 ∧ j ∈ (L.get k).2) := by decide +kernel
  refine ⟨L, by decide, ?_, ?_⟩
  · intro r hr i hi j hj
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
    exact sound k i j hi hj
  · intro i hi j hm
    obtain ⟨k,hp,hl⟩ := flags i hi j hm
    exact ⟨L.get k, List.get_mem L k, hp, hl⟩
end PEqualNP.Outside.L_meta_10025.Cover19
