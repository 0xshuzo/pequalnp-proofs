import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9246.NineBoard
abbrev P := Fin 5
abbrev H := Fin 4
abbrev V := P × H
abbrev X := P → H
def bit (x : X) (r : V) : Bool := decide (x r.1 = r.2)
def onto (x : X) : Bool := (List.finRange 4).all fun h => (List.finRange 5).any fun p => x p == h
def U : Finset X := Finset.univ.filter (fun x => onto x)
def twin (x : X) (r : V) : Bool := (List.finRange 5).any (fun q => decide (q≠r.1) && bit x (q,r.2))
def imm (r : V) := U.filter (fun x => bit x r && twin x r)
def caught : List V → X → Bool
  | [], _ => false
  | r::rs, x => bit x r && (twin x r || caught rs x)
def S (ch : List V) := U.filter (fun x => caught ch x = true)
def canonical : List V := [(0,0),(1,1),(2,2),(3,3)]
def outside : X := ![0,1,3,3,2]
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
theorem total : U.card=240 := by decide +kernel
theorem immediate : (imm (0,0)).card=24 := by decide +kernel
theorem collision : (imm (0,0) ∩ imm (1,0)).card=6 := by decide +kernel
theorem beyond : (S canonical \ imm (0,0)).card=9 := by decide +kernel
theorem witness : outside∈U ∧ outside∉S canonical := by decide +kernel
def price (v : V) := ((S canonical).filter (fun x => bit x v ≠ bit outside v)).card
theorem price0_0 : price (0,0) ≤ 25 := by decide +kernel
theorem price0_1 : price (0,1) ≤ 25 := by decide +kernel
theorem price0_2 : price (0,2) ≤ 25 := by decide +kernel
theorem price0_3 : price (0,3) ≤ 25 := by decide +kernel
theorem price1_0 : price (1,0) ≤ 25 := by decide +kernel
theorem price1_1 : price (1,1) ≤ 25 := by decide +kernel
theorem price1_2 : price (1,2) ≤ 25 := by decide +kernel
theorem price1_3 : price (1,3) ≤ 25 := by decide +kernel
theorem price2_0 : price (2,0) ≤ 25 := by decide +kernel
theorem price2_1 : price (2,1) ≤ 25 := by decide +kernel
theorem price2_2 : price (2,2) ≤ 25 := by decide +kernel
theorem price2_3 : price (2,3) ≤ 25 := by decide +kernel
theorem price3_0 : price (3,0) ≤ 25 := by decide +kernel
theorem price3_1 : price (3,1) ≤ 25 := by decide +kernel
theorem price3_2 : price (3,2) ≤ 25 := by decide +kernel
theorem price3_3 : price (3,3) ≤ 25 := by decide +kernel
theorem price4_0 : price (4,0) ≤ 25 := by decide +kernel
theorem price4_1 : price (4,1) ≤ 25 := by decide +kernel
theorem price4_2 : price (4,2) ≤ 25 := by decide +kernel
theorem price4_3 : price (4,3) ≤ 25 := by decide +kernel
theorem bound (v : V) : price v ≤ 25 := by
  obtain ⟨p,h⟩ := v
  fin_cases p <;> fin_cases h
  · exact price0_0
  · exact price0_1
  · exact price0_2
  · exact price0_3
  · exact price1_0
  · exact price1_1
  · exact price1_2
  · exact price1_3
  · exact price2_0
  · exact price2_1
  · exact price2_2
  · exact price2_3
  · exact price3_0
  · exact price3_1
  · exact price3_2
  · exact price3_3
  · exact price4_0
  · exact price4_1
  · exact price4_2
  · exact price4_3
end PEqualNP.Outside.L_meta_9246.NineBoard
