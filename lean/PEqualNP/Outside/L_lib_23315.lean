import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_23315

end PEqualNP.Outside.L_lib_23315

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 16384 in
theorem PEqualNP.Outside.L_lib_23315 :
let edges : List (Nat × Nat) := [(0,1),(0,4),(0,12),(0,16),(0,18),(0,20),(0,21),(1,3),(1,4),(1,5),(1,8),(1,9),(1,21),(2,9),(2,17),(3,10),(3,13),(3,14),(3,18),(3,20),(4,8),(4,16),(5,12),(5,13),(5,15),(5,20),(6,17),(7,8),(7,9),(7,17),(8,10),(8,14),(8,15),(8,18),(9,20),(10,11),(11,13),(11,15),(11,18),(11,20),(11,21),(12,20),(13,14),(13,16),(13,18),(14,21),(15,17),(15,19),(15,20),(16,19),(16,20),(17,21)]; let x : List Nat := [0,2,1,0,1,0,1,1,0,0,2,0,2,1,2,2,2,0,2,0,1,1]; let verts := List.range 22; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 1 0 13; let middle := swap x 1 0 first; let second := reach edges x 1 0 19; let oldOther := swap x 1 0 second; let aug := (13,19) :: edges; let both := reach aug x 1 0 13; let other := reach aug x 1 0 19; let post := swap x 1 0 both; proper edges x = true ∧ first = [0,2,3,4,5,6,7,8,9,11,13,17,20,21] ∧ second = [19] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [0,2,3,4,5,6,7,8,9,11,13,17,19,20,21] ∧ other = both ∧ post = [1,2,0,1,0,1,0,0,1,1,2,1,2,0,2,2,2,1,2,1,0,0] ∧ proper aug post = true := by
  decide +kernel
