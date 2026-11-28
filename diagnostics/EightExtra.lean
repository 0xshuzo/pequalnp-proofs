import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9806.GuardLimit

def trueEdges : List (Nat × Nat) := [(0,10),(1,7),(1,9),(1,13),(2,8),(2,12),(2,13),(3,7),(3,11),(3,12),(4,10),(4,11),(4,13),(5,9),(5,10),(5,12),(6,8),(6,9),(6,11)]
def falseEdges : List (Nat × Nat) := [(0,7),(0,8),(0,9),(0,11),(0,12),(0,13),(1,8),(1,10),(1,11),(1,12),(2,7),(2,9),(2,10),(2,11),(3,8),(3,9),(3,10),(3,13),(4,7),(4,8),(4,9),(4,12),(5,7),(5,8),(5,11),(5,13),(6,7),(6,10),(6,12),(6,13)]

/-- A surviving edge in the union of a missing dyad e and an extra d,
when the second missing edge q is also forbidden. -/
def rescue (e q d : Nat × Nat) : Bool :=
  trueEdges.any fun f => f != e && f != q &&
    (f.1 == e.1 || f.1 == d.1) && (f.2 == e.2 || f.2 == d.2)

def possibles (i j : Nat) : List (Nat × Nat) :=
  let e := trueEdges.getD i (0,0)
  let f := trueEdges.getD j (0,0)
  falseEdges.filter fun d => rescue e f d && rescue f e d

def row (i : Nat) : Bool := (List.range 19).all fun j =>
  i == j || decide ((possibles i j).length ≤ 8)
theorem row_0 : row 0 = true := by decide
theorem row_1 : row 1 = true := by decide
theorem row_2 : row 2 = true := by decide
theorem row_3 : row 3 = true := by decide
theorem row_4 : row 4 = true := by decide
theorem row_5 : row 5 = true := by decide
theorem row_6 : row 6 = true := by decide
theorem row_7 : row 7 = true := by decide
theorem row_8 : row 8 = true := by decide
theorem row_9 : row 9 = true := by decide
theorem row_10 : row 10 = true := by decide
theorem row_11 : row 11 = true := by decide
theorem row_12 : row 12 = true := by decide
theorem row_13 : row 13 = true := by decide
theorem row_14 : row 14 = true := by decide
theorem row_15 : row 15 = true := by decide
theorem row_16 : row 16 = true := by decide
theorem row_17 : row 17 = true := by decide
theorem row_18 : row 18 = true := by decide
theorem bound_pair (i j : Fin 19) (ij : i ≠ j) : (possibles i.val j.val).length ≤ 8 := by
  have r : row i.val = true := by
    fin_cases i
    · exact row_0
    · exact row_1
    · exact row_2
    · exact row_3
    · exact row_4
    · exact row_5
    · exact row_6
    · exact row_7
    · exact row_8
    · exact row_9
    · exact row_10
    · exact row_11
    · exact row_12
    · exact row_13
    · exact row_14
    · exact row_15
    · exact row_16
    · exact row_17
    · exact row_18
  have k := List.all_eq_true.mp r j.val (List.mem_range.mpr j.isLt)
  have ne : i.val ≠ j.val := fun h => ij (Fin.ext h)
  simpa [ne] using k

/-- The bound is uniform over all 2^30 choices of spurious cross-shore dyads.
dom is precisely the rescue condition obtained from both missing graph edges. -/
theorem extras_le_eight (i j : Fin 19) (ij : i ≠ j) (D : Finset (Nat × Nat))
    (dom : ∀ d ∈ D, d ∈ possibles i.val j.val) : D.card ≤ 8 := by
  have sub : D ⊆ (possibles i.val j.val).toFinset := by
    intro d hd
    exact List.mem_toFinset.mpr (dom d hd)
  exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans (bound_pair i j ij))

end PEqualNP.Outside.L_meta_9806.GuardLimit
