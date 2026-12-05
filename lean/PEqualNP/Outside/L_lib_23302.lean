import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_23302

end PEqualNP.Outside.L_lib_23302

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 16384 in
theorem PEqualNP.Outside.L_lib_23302 :
let edges : List (Nat × Nat) := [(0,7),(0,17),(1,3),(1,9),(1,10),(1,15),(2,3),(2,8),(2,11),(2,16),(3,9),(3,11),(3,12),(3,14),(4,16),(4,21),(5,11),(5,15),(5,16),(5,17),(5,18),(6,10),(6,17),(6,20),(6,21),(7,15),(7,16),(7,19),(8,10),(11,14),(11,18),(11,21),(12,18),(12,19),(12,20),(13,14),(16,17),(18,20),(19,20)]; let x : List Nat := [1,0,0,2,0,0,0,0,2,1,1,1,0,1,0,2,1,2,2,2,1,2]; let verts := List.range 22; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 1 2 16; let middle := swap x 1 2 first; let second := reach edges x 1 2 18; let oldOther := swap x 1 2 second; let aug := (16,18) :: edges; let both := reach aug x 1 2 16; let other := reach aug x 1 2 18; let post := swap x 1 2 both; proper edges x = true ∧ first = [0,16,17] ∧ second = [3,9,11,18,19,20,21] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [0,3,9,11,16,17,18,19,20,21] ∧ other = both ∧ post = [2,0,0,1,0,0,0,0,2,2,1,2,0,1,0,2,2,1,1,1,2,1] ∧ proper aug post = true := by
  decide +kernel
