import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.ThreeByThree

def present (m i j : Nat) := m.testBit (3*i+j)
def squareFree (m : Nat) : Bool :=
  (List.range 3).all fun i => (List.range i).all fun r =>
    (List.range 3).all fun j => (List.range j).all fun c =>
      !(present m i j && present m r j && present m i c && present m r c)
def holes (m : Nat) : Nat := ((List.range 9).filter fun k => !m.testBit k).length
def hexagon (m : Nat) : Bool :=
  (List.range 3).all fun i =>
    ((List.range 3).filter fun j => present m i j).length == 2 &&
      ((List.range 3).filter fun j => present m j i).length == 2

def row (start : Nat) : Bool := (List.range 32).all fun offset =>
  let m := start + offset
  !squareFree m || (decide (3 ≤ holes m) && (holes m != 3 || hexagon m))
theorem chunk_0 : row 0 = true := by decide
theorem chunk_1 : row 32 = true := by decide
theorem chunk_2 : row 64 = true := by decide
theorem chunk_3 : row 96 = true := by decide
theorem chunk_4 : row 128 = true := by decide
theorem chunk_5 : row 160 = true := by decide
theorem chunk_6 : row 192 = true := by decide
theorem chunk_7 : row 224 = true := by decide
theorem chunk_8 : row 256 = true := by decide
theorem chunk_9 : row 288 = true := by decide
theorem chunk_10 : row 320 = true := by decide
theorem chunk_11 : row 352 = true := by decide
theorem chunk_12 : row 384 = true := by decide
theorem chunk_13 : row 416 = true := by decide
theorem chunk_14 : row 448 = true := by decide
theorem chunk_15 : row 480 = true := by decide
/-- Every C4-free three-by-three rectangle needs at least three new dyads for
completion. If exactly three suffice, its six true edges form a hexagon. -/
theorem three_holes (m : Fin 512) (free : squareFree m.val = true) :
    3 ≤ holes m.val ∧ (holes m.val = 3 → hexagon m.val = true) := by
  have group : ∀ k : Fin 16, row (32*k.val) = true := by
    intro k
    fin_cases k
    · exact chunk_0
    · exact chunk_1
    · exact chunk_2
    · exact chunk_3
    · exact chunk_4
    · exact chunk_5
    · exact chunk_6
    · exact chunk_7
    · exact chunk_8
    · exact chunk_9
    · exact chunk_10
    · exact chunk_11
    · exact chunk_12
    · exact chunk_13
    · exact chunk_14
    · exact chunk_15

  have sm : m.val/32 < 16 := by omega
  have r := group ⟨m.val/32,sm⟩
  have v := List.all_eq_true.mp r (m.val%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have rep : 32*(m.val/32)+m.val%32 = m.val := by omega
  simpa [rep,free] using v

end PEqualNP.Outside.L_meta_9838.ThreeByThree
