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
  have h : 3 ≤ holes m.val ∧ (¬holes m.val = 3 ∨ hexagon m.val = true) := by
    simpa [rep,free] using v
  exact ⟨h.1,fun e => h.2.resolve_left (fun bad => bad e)⟩

end PEqualNP.Outside.L_meta_9838.ThreeByThree



namespace PEqualNP.Outside.L_meta_9838.RectangleShapes

/-- Four-bit row population and the no-square test for any two rows. -/
def pop (a : Nat) : Nat := ((List.range 4).filter a.testBit).length
def pair (a b : Nat) : Bool := decide (pop (a &&& b) ≤ 1)
def shape (a b c : Nat) : Bool :=
  !(pair a b && pair b c && pair c a) || decide (pop a+pop b+pop c ≤ 7)
def rows (a : Nat) : Bool := (List.range 16).all fun b =>
  (List.range 16).all fun c => shape a b c
theorem chunk_0 : rows 0 = true := by decide
theorem chunk_1 : rows 1 = true := by decide
theorem chunk_2 : rows 2 = true := by decide
theorem chunk_3 : rows 3 = true := by decide
theorem chunk_4 : rows 4 = true := by decide
theorem chunk_5 : rows 5 = true := by decide
theorem chunk_6 : rows 6 = true := by decide
theorem chunk_7 : rows 7 = true := by decide
theorem chunk_8 : rows 8 = true := by decide
theorem chunk_9 : rows 9 = true := by decide
theorem chunk_10 : rows 10 = true := by decide
theorem chunk_11 : rows 11 = true := by decide
theorem chunk_12 : rows 12 = true := by decide
theorem chunk_13 : rows 13 = true := by decide
theorem chunk_14 : rows 14 = true := by decide
theorem chunk_15 : rows 15 = true := by decide

/-- A C4-free 3-by-4 submatrix always has at least five false dyads.
Consequently a rectangle completed by four extras has at most two of one shore
or is at most three by three. -/
theorem three_four (a b c : Fin 16) (h₁ : pair a.val b.val=true)
    (h₂ : pair b.val c.val=true) (h₃ : pair c.val a.val=true) :
    pop a.val+pop b.val+pop c.val ≤ 7 := by
  have r : rows a.val=true := by
    fin_cases a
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

  have rb := List.all_eq_true.mp r b.val (List.mem_range.mpr b.isLt)
  have rc := List.all_eq_true.mp rb c.val (List.mem_range.mpr c.isLt)
  simpa [shape,h₁,h₂,h₃] using rc

end PEqualNP.Outside.L_meta_9838.RectangleShapes
