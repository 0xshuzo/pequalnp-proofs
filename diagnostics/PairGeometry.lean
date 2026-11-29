import PEqualNP.Defs

namespace LocalPair
abbrev V := Fin 31
abbrev Cell := V × V
def row : V → Nat := ![1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736]
def blank (x : Cell) : Bool := !(row x.1).testBit x.2.val
def conflict (x y : Cell) : Bool := (row x.1).testBit y.2.val || (row y.1).testBit x.2.val
def hit (R : Nat × Nat) (x : Cell) : Bool := R.1.testBit x.1.val && R.2.testBit x.2.val
def hard : Fin 45 → Cell := ![(2,4),(2,20),(2,26),(2,30),(4,7),(5,5),(5,27),(6,6),(6,20),(6,30),(7,7),(9,7),(10,7),(11,8),(12,6),(12,26),(12,30),(14,7),(15,7),(16,7),(17,7),(20,7),(21,7),(23,7),(24,21),(24,27),(25,3),(25,4),(25,9),(25,10),(25,11),(25,13),(25,15),(25,16),(25,22),(25,25),(25,27),(26,4),(26,6),(26,20),(26,26),(27,5),(28,26),(28,30),(30,7)]
def wheel : Fin 6 → Cell := ![(2,7),(9,6),(25,8),(5,1),(28,6),(11,8)]
def oneCover : List (Nat × Nat) := [(83892228, 202375216), (172646948, 1207960736), (916520976, 67642048), (402657376, 1076887872), (51383488, 39846296), (1107329024, 277321860)]
def bothCover : List (Nat × Nat) := [(465054388, 2097312), (33312, 1570111694), (1866681440, 134218112), (805306400, 1683612736)]
def actual (R : List (Nat × Nat)) (y : Cell) (p l : V) : Bool :=
  let x := (p,l)
  let covered := R.any fun b => hit b x
  (!covered || blank x) && (!(blank x && conflict (0,0) x && conflict y x) || covered)

theorem hardCells : ∀ i, blank (hard i) && conflict (0,0) (hard i) && conflict (1,1) (hard i) := by
  decide +kernel
theorem wheelCells : ∀ i, blank (wheel i) && conflict (0,0) (wheel i) && conflict (1,4) (wheel i) := by
  decide +kernel
theorem wheelColors : ∀ a b c d e f : Fin 3,
    a=b ∨ a=c ∨ a=d ∨ a=e ∨ a=f ∨ b=c ∨ c=d ∨ d=e ∨ e=f ∨ f=b := by decide +kernel
theorem wheelPrice (c : Fin 6 → Fin 3) :
    ∃ i j, conflict (wheel i) (wheel j) = true ∧ c i = c j := by
  rcases wheelColors (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) with h|h|h|h|h|h|h|h|h|h
  · exact ⟨0,1,by decide +kernel,h⟩
  · exact ⟨0,2,by decide +kernel,h⟩
  · exact ⟨0,3,by decide +kernel,h⟩
  · exact ⟨0,4,by decide +kernel,h⟩
  · exact ⟨0,5,by decide +kernel,h⟩
  · exact ⟨1,2,by decide +kernel,h⟩
  · exact ⟨2,3,by decide +kernel,h⟩
  · exact ⟨3,4,by decide +kernel,h⟩
  · exact ⟨4,5,by decide +kernel,h⟩
  · exact ⟨5,1,by decide +kernel,h⟩
theorem oneCover0 : ∀ l, actual oneCover (1,1) 0 l = true := by decide +kernel
theorem oneCover1 : ∀ l, actual oneCover (1,1) 1 l = true := by decide +kernel
theorem oneCover2 : ∀ l, actual oneCover (1,1) 2 l = true := by decide +kernel
theorem oneCover3 : ∀ l, actual oneCover (1,1) 3 l = true := by decide +kernel
theorem oneCover4 : ∀ l, actual oneCover (1,1) 4 l = true := by decide +kernel
theorem oneCover5 : ∀ l, actual oneCover (1,1) 5 l = true := by decide +kernel
theorem oneCover6 : ∀ l, actual oneCover (1,1) 6 l = true := by decide +kernel
theorem oneCover7 : ∀ l, actual oneCover (1,1) 7 l = true := by decide +kernel
theorem oneCover8 : ∀ l, actual oneCover (1,1) 8 l = true := by decide +kernel
theorem oneCover9 : ∀ l, actual oneCover (1,1) 9 l = true := by decide +kernel
theorem oneCover10 : ∀ l, actual oneCover (1,1) 10 l = true := by decide +kernel
theorem oneCover11 : ∀ l, actual oneCover (1,1) 11 l = true := by decide +kernel
theorem oneCover12 : ∀ l, actual oneCover (1,1) 12 l = true := by decide +kernel
theorem oneCover13 : ∀ l, actual oneCover (1,1) 13 l = true := by decide +kernel
theorem oneCover14 : ∀ l, actual oneCover (1,1) 14 l = true := by decide +kernel
theorem oneCover15 : ∀ l, actual oneCover (1,1) 15 l = true := by decide +kernel
theorem oneCover16 : ∀ l, actual oneCover (1,1) 16 l = true := by decide +kernel
theorem oneCover17 : ∀ l, actual oneCover (1,1) 17 l = true := by decide +kernel
theorem oneCover18 : ∀ l, actual oneCover (1,1) 18 l = true := by decide +kernel
theorem oneCover19 : ∀ l, actual oneCover (1,1) 19 l = true := by decide +kernel
theorem oneCover20 : ∀ l, actual oneCover (1,1) 20 l = true := by decide +kernel
theorem oneCover21 : ∀ l, actual oneCover (1,1) 21 l = true := by decide +kernel
theorem oneCover22 : ∀ l, actual oneCover (1,1) 22 l = true := by decide +kernel
theorem oneCover23 : ∀ l, actual oneCover (1,1) 23 l = true := by decide +kernel
theorem oneCover24 : ∀ l, actual oneCover (1,1) 24 l = true := by decide +kernel
theorem oneCover25 : ∀ l, actual oneCover (1,1) 25 l = true := by decide +kernel
theorem oneCover26 : ∀ l, actual oneCover (1,1) 26 l = true := by decide +kernel
theorem oneCover27 : ∀ l, actual oneCover (1,1) 27 l = true := by decide +kernel
theorem oneCover28 : ∀ l, actual oneCover (1,1) 28 l = true := by decide +kernel
theorem oneCover29 : ∀ l, actual oneCover (1,1) 29 l = true := by decide +kernel
theorem oneCover30 : ∀ l, actual oneCover (1,1) 30 l = true := by decide +kernel
theorem oneCoverFull : ∀ p l, actual oneCover (1,1) p l = true := by
  intro p
  fin_cases p
  · exact oneCover0
  · exact oneCover1
  · exact oneCover2
  · exact oneCover3
  · exact oneCover4
  · exact oneCover5
  · exact oneCover6
  · exact oneCover7
  · exact oneCover8
  · exact oneCover9
  · exact oneCover10
  · exact oneCover11
  · exact oneCover12
  · exact oneCover13
  · exact oneCover14
  · exact oneCover15
  · exact oneCover16
  · exact oneCover17
  · exact oneCover18
  · exact oneCover19
  · exact oneCover20
  · exact oneCover21
  · exact oneCover22
  · exact oneCover23
  · exact oneCover24
  · exact oneCover25
  · exact oneCover26
  · exact oneCover27
  · exact oneCover28
  · exact oneCover29
  · exact oneCover30
theorem bothCover0 : ∀ l, actual bothCover (1,4) 0 l = true := by decide +kernel
theorem bothCover1 : ∀ l, actual bothCover (1,4) 1 l = true := by decide +kernel
theorem bothCover2 : ∀ l, actual bothCover (1,4) 2 l = true := by decide +kernel
theorem bothCover3 : ∀ l, actual bothCover (1,4) 3 l = true := by decide +kernel
theorem bothCover4 : ∀ l, actual bothCover (1,4) 4 l = true := by decide +kernel
theorem bothCover5 : ∀ l, actual bothCover (1,4) 5 l = true := by decide +kernel
theorem bothCover6 : ∀ l, actual bothCover (1,4) 6 l = true := by decide +kernel
theorem bothCover7 : ∀ l, actual bothCover (1,4) 7 l = true := by decide +kernel
theorem bothCover8 : ∀ l, actual bothCover (1,4) 8 l = true := by decide +kernel
theorem bothCover9 : ∀ l, actual bothCover (1,4) 9 l = true := by decide +kernel
theorem bothCover10 : ∀ l, actual bothCover (1,4) 10 l = true := by decide +kernel
theorem bothCover11 : ∀ l, actual bothCover (1,4) 11 l = true := by decide +kernel
theorem bothCover12 : ∀ l, actual bothCover (1,4) 12 l = true := by decide +kernel
theorem bothCover13 : ∀ l, actual bothCover (1,4) 13 l = true := by decide +kernel
theorem bothCover14 : ∀ l, actual bothCover (1,4) 14 l = true := by decide +kernel
theorem bothCover15 : ∀ l, actual bothCover (1,4) 15 l = true := by decide +kernel
theorem bothCover16 : ∀ l, actual bothCover (1,4) 16 l = true := by decide +kernel
theorem bothCover17 : ∀ l, actual bothCover (1,4) 17 l = true := by decide +kernel
theorem bothCover18 : ∀ l, actual bothCover (1,4) 18 l = true := by decide +kernel
theorem bothCover19 : ∀ l, actual bothCover (1,4) 19 l = true := by decide +kernel
theorem bothCover20 : ∀ l, actual bothCover (1,4) 20 l = true := by decide +kernel
theorem bothCover21 : ∀ l, actual bothCover (1,4) 21 l = true := by decide +kernel
theorem bothCover22 : ∀ l, actual bothCover (1,4) 22 l = true := by decide +kernel
theorem bothCover23 : ∀ l, actual bothCover (1,4) 23 l = true := by decide +kernel
theorem bothCover24 : ∀ l, actual bothCover (1,4) 24 l = true := by decide +kernel
theorem bothCover25 : ∀ l, actual bothCover (1,4) 25 l = true := by decide +kernel
theorem bothCover26 : ∀ l, actual bothCover (1,4) 26 l = true := by decide +kernel
theorem bothCover27 : ∀ l, actual bothCover (1,4) 27 l = true := by decide +kernel
theorem bothCover28 : ∀ l, actual bothCover (1,4) 28 l = true := by decide +kernel
theorem bothCover29 : ∀ l, actual bothCover (1,4) 29 l = true := by decide +kernel
theorem bothCover30 : ∀ l, actual bothCover (1,4) 30 l = true := by decide +kernel
theorem bothCoverFull : ∀ p l, actual bothCover (1,4) p l = true := by
  intro p
  fin_cases p
  · exact bothCover0
  · exact bothCover1
  · exact bothCover2
  · exact bothCover3
  · exact bothCover4
  · exact bothCover5
  · exact bothCover6
  · exact bothCover7
  · exact bothCover8
  · exact bothCover9
  · exact bothCover10
  · exact bothCover11
  · exact bothCover12
  · exact bothCover13
  · exact bothCover14
  · exact bothCover15
  · exact bothCover16
  · exact bothCover17
  · exact bothCover18
  · exact bothCover19
  · exact bothCover20
  · exact bothCover21
  · exact bothCover22
  · exact bothCover23
  · exact bothCover24
  · exact bothCover25
  · exact bothCover26
  · exact bothCover27
  · exact bothCover28
  · exact bothCover29
  · exact bothCover30
end LocalPair
