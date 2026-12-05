import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_23335

end PEqualNP.Outside.L_lib_23335

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 16384 in
theorem PEqualNP.Outside.L_lib_23335 :
let edges : List (Nat × Nat) := [(0,11),(0,13),(0,16),(1,8),(1,9),(1,15),(2,3),(2,8),(2,15),(2,18),(3,12),(3,16),(3,17),(3,20),(4,5),(4,10),(4,16),(4,20),(5,16),(5,19),(5,21),(6,7),(6,15),(6,21),(7,11),(7,13),(7,17),(8,13),(8,16),(8,18),(8,19),(9,11),(9,21),(10,14),(10,16),(10,21),(11,14),(11,16),(11,19),(11,21),(13,15),(13,21),(14,21),(15,16),(19,21)]; let x : List Nat := [2,0,0,2,2,0,0,2,2,1,0,0,1,0,1,2,1,1,1,1,0,2]; let verts := List.range 22; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 1 0 19; let middle := swap x 1 0 first; let second := reach edges x 1 0 20; let oldOther := swap x 1 0 second; let aug := (19,20) :: edges; let both := reach aug x 1 0 19; let other := reach aug x 1 0 20; let post := swap x 1 0 both; proper edges x = true ∧ first = [1,5,9,10,11,14,16,19] ∧ second = [20] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [1,5,9,10,11,14,16,19,20] ∧ other = both ∧ post = [2,1,0,2,2,1,0,2,2,0,1,1,1,0,0,2,0,1,1,0,1,2] ∧ proper aug post = true := by
  decide +kernel
