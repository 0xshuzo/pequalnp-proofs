import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9471.NineBoard
abbrev P := Fin 6
abbrev H := Fin 5
abbrev V := P × H
abbrev X := P → H
def bit (x : X) (r : V) : Bool := decide (x r.1 = r.2)
def onto (x : X) : Bool := (List.finRange 5).all fun h => (List.finRange 6).any fun p => x p == h
def U : Finset X := Finset.univ.filter (fun x => onto x)
def twin (x : X) (r : V) : Bool := (List.finRange 6).any (fun q => decide (q≠r.1) && bit x (q,r.2))
def imm (r : V) := U.filter (fun x => bit x r && twin x r)
def caught : List V → X → Bool
  | [], _ => false
  | r::rs, x => bit x r && (twin x r || caught rs x)
def S (ch : List V) := U.filter (fun x => caught ch x = true)
def canonical : List V := [(0,0),(1,1),(2,2),(3,3),(4,4)]
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
theorem total : U.card=1800 := by decide +kernel
theorem immediate : (imm (0,0)).card=120 := by decide +kernel
theorem collision : (imm (0,0) ∩ imm (1,0)).card=24 := by decide +kernel
theorem beyond : (S canonical \ imm (0,0)).card=33 := by decide +kernel
end PEqualNP.Outside.L_meta_9471.NineBoard
