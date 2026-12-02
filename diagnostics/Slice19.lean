import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10025.Slice19

def matrix : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
def active : Finset (Fin 25) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 23}
def exceptions : Finset (Fin 25 × Fin 30) := {(4, 3), (16, 16), (23, 28)}
def cover : List (Finset (Fin 25) × Finset (Fin 30)) := [
  ({0, 1, 2}, {3, 4, 8, 9, 13, 14, 18, 19, 23, 24, 26, 27, 28, 29}),
  ({0, 3, 4}, {1, 2, 6, 7, 11, 12, 16, 17, 21, 22, 26, 27, 28, 29}),
  ({1, 7, 9, 16}, {0, 3, 5, 7, 9, 13, 14, 15, 18, 22, 27, 29}),
  ({2, 4, 6, 8, 17}, {0, 6, 8, 10, 13, 16, 21, 23, 27, 29}),
  ({1, 3, 6, 8, 15}, {2, 4, 9, 10, 12, 17, 19, 20, 27, 29}),
  ({3, 7, 9, 17, 23}, {0, 1, 5, 7, 14, 15, 17, 21, 24, 27}),
  ({10, 11, 12}, {3, 4, 6, 7, 10, 14, 17, 18, 20, 21, 25, 26, 28, 29}),
  ({10, 13, 14}, {1, 2, 5, 9, 12, 13, 15, 16, 23, 24, 25, 26, 28, 29}),
  ({11, 13}, {0, 2, 4, 5, 7, 8, 10, 11, 13, 16, 18, 19, 21, 22, 24, 25, 26, 28, 29}),
  ({12, 14}, {0, 1, 3, 6, 8, 9, 11, 12, 14, 15, 17, 19, 20, 22, 23, 25, 26, 28, 29}),
  ({2, 4, 7, 15, 23}, {1, 5, 8, 11, 13, 15, 18, 20, 21, 27}),
  ({16, 23}, {0, 2, 4, 5, 6, 7, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 25, 26, 27}),
  ({15, 17}, {1, 3, 4, 5, 6, 8, 10, 12, 13, 15, 17, 19, 21, 22, 24, 25, 26, 27, 29}),
  ({5, 7, 8}, {1, 4, 5, 8, 12, 14, 16, 18, 20, 22, 25, 27, 28, 29}),
  ({5, 6, 9}, {2, 3, 6, 7, 10, 11, 15, 19, 23, 24, 25, 27, 28, 29})]
theorem coveredRows : active.card = 19 := by decide
theorem exceptionCount : exceptions.card = 3 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem witness :
    ∃ L : List (Finset (Fin 25) × Finset (Fin 30)), L.length ≤ 15 ∧
        (∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, (matrix.getD i.val 0).testBit j.val = false) ∧
        ∀ i ∈ active, ∀ j : Fin 30, (matrix.getD i.val 0).testBit j.val = false →
          ((∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2) ↔ (i,j) ∉ exceptions) := by
  let L := cover
  have sound : ∀ (k : Fin L.length) (i : Fin 25) (j : Fin 30),
      i ∈ (L.get k).1 → j ∈ (L.get k).2 → (matrix.getD i.val 0).testBit j.val = false := by decide +kernel
  have flags : ∀ (i : Fin 25), i ∈ active → ∀ j : Fin 30,
      (matrix.getD i.val 0).testBit j.val = false →
        ((∃ k : Fin L.length, i ∈ (L.get k).1 ∧ j ∈ (L.get k).2) ↔ (i,j) ∉ exceptions) := by decide +kernel
  refine ⟨L, by decide, ?_, ?_⟩
  · intro r hr i hi j hj
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
    exact sound k i j hi hj
  · intro i hi j hm
    constructor
    · rintro ⟨r, hr, hp, hl⟩
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
      exact (flags i hi j hm).1 ⟨k,hp,hl⟩
    · intro he
      obtain ⟨k,hp,hl⟩ := (flags i hi j hm).2 he
      exact ⟨L.get k, List.get_mem L k, hp, hl⟩
end PEqualNP.Outside.L_meta_10025.Slice19
