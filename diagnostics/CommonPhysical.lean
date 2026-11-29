import PEqualNP.Defs

namespace LocalPair
abbrev V := Fin 31
abbrev Cell := V × V
def row : V → Nat := ![1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736]
def blank (x : Cell) : Bool := !(row x.1).testBit x.2.val
def conflict (x y : Cell) : Bool := (row x.1).testBit y.2.val || (row y.1).testBit x.2.val
def hit (R : Nat × Nat) (x : Cell) : Bool := R.1.testBit x.1.val && R.2.testBit x.2.val
def hard : Fin 45 → Cell := ![(2,4),(2,20),(2,26),(2,30),(4,7),(5,5),(5,27),(6,6),(6,20),(6,30),(7,7),(9,7),(10,7),(11,8),(12,6),(12,26),(12,30),(14,7),(15,7),(16,7),(17,7),(20,7),(21,7),(23,7),(24,21),(24,27),(25,3),(25,4),(25,9),(25,10),(25,11),(25,13),(25,15),(25,16),(25,22),(25,25),(25,27),(26,4),(26,6),(26,20),(26,26),(27,5),(28,26),(28,30),(30,7)]
def masks : List Nat := [13486466033888, 412254625920, 2491351589760, 2079091355792, 8797770867208, 17765461660545, 13367429301249, 25291452884015, 7833958121508, 8661397180468, 346852278464, 152605679617, 11003974763048, 279709763743, 17601866382367, 19800889630608, 19663501007888, 552255734018, 155306803201, 2771327762722, 283484733568, 5570874687556, 661995503938, 8882026037832, 10859826315784, 13196301764104, 33535104778514, 13743895611746, 549758046575, 549760279442, 549756454258, 549806280578, 2061586934018, 2748784433410, 2748788244751, 19653774541154, 13743910028546, 13232811346536, 26426951673359, 8933486559752, 11033789924232, 23115581657988, 2405418664897, 2130563829841, 2508328124576]
def graph (i j : Nat) : Bool := (masks.getD i 0).testBit j
def id45 (i : Nat) : Fin 45 := ⟨i%45,Nat.mod_lt _ (by decide)⟩
theorem edge0 : ∀ j : Fin 45, graph 0 j.val = conflict (hard 0) (hard j) := by decide +kernel
theorem edge1 : ∀ j : Fin 45, graph 1 j.val = conflict (hard 1) (hard j) := by decide +kernel
theorem edge2 : ∀ j : Fin 45, graph 2 j.val = conflict (hard 2) (hard j) := by decide +kernel
theorem edge3 : ∀ j : Fin 45, graph 3 j.val = conflict (hard 3) (hard j) := by decide +kernel
theorem edge4 : ∀ j : Fin 45, graph 4 j.val = conflict (hard 4) (hard j) := by decide +kernel
theorem edge5 : ∀ j : Fin 45, graph 5 j.val = conflict (hard 5) (hard j) := by decide +kernel
theorem edge6 : ∀ j : Fin 45, graph 6 j.val = conflict (hard 6) (hard j) := by decide +kernel
theorem edge7 : ∀ j : Fin 45, graph 7 j.val = conflict (hard 7) (hard j) := by decide +kernel
theorem edge8 : ∀ j : Fin 45, graph 8 j.val = conflict (hard 8) (hard j) := by decide +kernel
theorem edge9 : ∀ j : Fin 45, graph 9 j.val = conflict (hard 9) (hard j) := by decide +kernel
theorem edge10 : ∀ j : Fin 45, graph 10 j.val = conflict (hard 10) (hard j) := by decide +kernel
theorem edge11 : ∀ j : Fin 45, graph 11 j.val = conflict (hard 11) (hard j) := by decide +kernel
theorem edge12 : ∀ j : Fin 45, graph 12 j.val = conflict (hard 12) (hard j) := by decide +kernel
theorem edge13 : ∀ j : Fin 45, graph 13 j.val = conflict (hard 13) (hard j) := by decide +kernel
theorem edge14 : ∀ j : Fin 45, graph 14 j.val = conflict (hard 14) (hard j) := by decide +kernel
theorem edge15 : ∀ j : Fin 45, graph 15 j.val = conflict (hard 15) (hard j) := by decide +kernel
theorem edge16 : ∀ j : Fin 45, graph 16 j.val = conflict (hard 16) (hard j) := by decide +kernel
theorem edge17 : ∀ j : Fin 45, graph 17 j.val = conflict (hard 17) (hard j) := by decide +kernel
theorem edge18 : ∀ j : Fin 45, graph 18 j.val = conflict (hard 18) (hard j) := by decide +kernel
theorem edge19 : ∀ j : Fin 45, graph 19 j.val = conflict (hard 19) (hard j) := by decide +kernel
theorem edge20 : ∀ j : Fin 45, graph 20 j.val = conflict (hard 20) (hard j) := by decide +kernel
theorem edge21 : ∀ j : Fin 45, graph 21 j.val = conflict (hard 21) (hard j) := by decide +kernel
theorem edge22 : ∀ j : Fin 45, graph 22 j.val = conflict (hard 22) (hard j) := by decide +kernel
theorem edge23 : ∀ j : Fin 45, graph 23 j.val = conflict (hard 23) (hard j) := by decide +kernel
theorem edge24 : ∀ j : Fin 45, graph 24 j.val = conflict (hard 24) (hard j) := by decide +kernel
theorem edge25 : ∀ j : Fin 45, graph 25 j.val = conflict (hard 25) (hard j) := by decide +kernel
theorem edge26 : ∀ j : Fin 45, graph 26 j.val = conflict (hard 26) (hard j) := by decide +kernel
theorem edge27 : ∀ j : Fin 45, graph 27 j.val = conflict (hard 27) (hard j) := by decide +kernel
theorem edge28 : ∀ j : Fin 45, graph 28 j.val = conflict (hard 28) (hard j) := by decide +kernel
theorem edge29 : ∀ j : Fin 45, graph 29 j.val = conflict (hard 29) (hard j) := by decide +kernel
theorem edge30 : ∀ j : Fin 45, graph 30 j.val = conflict (hard 30) (hard j) := by decide +kernel
theorem edge31 : ∀ j : Fin 45, graph 31 j.val = conflict (hard 31) (hard j) := by decide +kernel
theorem edge32 : ∀ j : Fin 45, graph 32 j.val = conflict (hard 32) (hard j) := by decide +kernel
theorem edge33 : ∀ j : Fin 45, graph 33 j.val = conflict (hard 33) (hard j) := by decide +kernel
theorem edge34 : ∀ j : Fin 45, graph 34 j.val = conflict (hard 34) (hard j) := by decide +kernel
theorem edge35 : ∀ j : Fin 45, graph 35 j.val = conflict (hard 35) (hard j) := by decide +kernel
theorem edge36 : ∀ j : Fin 45, graph 36 j.val = conflict (hard 36) (hard j) := by decide +kernel
theorem edge37 : ∀ j : Fin 45, graph 37 j.val = conflict (hard 37) (hard j) := by decide +kernel
theorem edge38 : ∀ j : Fin 45, graph 38 j.val = conflict (hard 38) (hard j) := by decide +kernel
theorem edge39 : ∀ j : Fin 45, graph 39 j.val = conflict (hard 39) (hard j) := by decide +kernel
theorem edge40 : ∀ j : Fin 45, graph 40 j.val = conflict (hard 40) (hard j) := by decide +kernel
theorem edge41 : ∀ j : Fin 45, graph 41 j.val = conflict (hard 41) (hard j) := by decide +kernel
theorem edge42 : ∀ j : Fin 45, graph 42 j.val = conflict (hard 42) (hard j) := by decide +kernel
theorem edge43 : ∀ j : Fin 45, graph 43 j.val = conflict (hard 43) (hard j) := by decide +kernel
theorem edge44 : ∀ j : Fin 45, graph 44 j.val = conflict (hard 44) (hard j) := by decide +kernel
theorem inrange : ∀ i j : Fin 45, graph i.val j.val = conflict (hard i) (hard j) := by
  intro i
  fin_cases i
  · exact edge0
  · exact edge1
  · exact edge2
  · exact edge3
  · exact edge4
  · exact edge5
  · exact edge6
  · exact edge7
  · exact edge8
  · exact edge9
  · exact edge10
  · exact edge11
  · exact edge12
  · exact edge13
  · exact edge14
  · exact edge15
  · exact edge16
  · exact edge17
  · exact edge18
  · exact edge19
  · exact edge20
  · exact edge21
  · exact edge22
  · exact edge23
  · exact edge24
  · exact edge25
  · exact edge26
  · exact edge27
  · exact edge28
  · exact edge29
  · exact edge30
  · exact edge31
  · exact edge32
  · exact edge33
  · exact edge34
  · exact edge35
  · exact edge36
  · exact edge37
  · exact edge38
  · exact edge39
  · exact edge40
  · exact edge41
  · exact edge42
  · exact edge43
  · exact edge44

theorem getZero (xs : List Nat) (i : Nat) (h : xs.length ≤ i) : xs.getD i 0 = 0 := by
  induction xs generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp at h
    | succ j => exact ih j (by simpa using h)

theorem widths : ∀ i : Fin 45, masks.getD i.val 0 < 2^45 := by decide +kernel
theorem hardObstruction
    (numeric : ∀ f : Nat → Fin 5, ¬ (∀ i j, graph i j = true → f i ≠ f j))
    (c : Fin 45 → Fin 5) : ∃ i j, conflict (hard i) (hard j) = true ∧ c i = c j := by
  by_contra no
  apply numeric (fun i => c (id45 i))
  intro i j edge
  by_cases hi : i < 45
  · by_cases hj : j < 45
    · let a : Fin 45 := ⟨i,hi⟩
      let b : Fin 45 := ⟨j,hj⟩
      have hit : conflict (hard a) (hard b) = true := (inrange a b).symm.trans edge
      intro same
      apply no
      refine ⟨a,b,hit,?_⟩
      simpa [a,b,id45,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using same
    · have w := widths ⟨i,hi⟩
      have falseEdge : (masks.getD i 0).testBit j = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le w (Nat.pow_le_pow_right (by decide) (by omega)))
      exact False.elim (Bool.noConfusion (edge.symm.trans falseEdge))
  · have len : masks.length = 45 := by decide +kernel
    have emp := getZero masks i (by omega)
    simp [graph,emp] at edge

end LocalPair
