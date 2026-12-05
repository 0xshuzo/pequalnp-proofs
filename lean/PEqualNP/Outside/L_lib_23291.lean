import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_23291

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_lib_23291

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_23291 :
  (let edges : List (Nat × Nat) := [(0,4),(0,10),(0,12),(0,14),(1,3),(1,4),(1,5),(1,7),(1,9),(1,20),(2,6),(2,7),(2,13),(2,15),(2,19),(2,22),(3,20),(4,5),(5,10),(5,13),(6,11),(6,14),(7,18),(8,22),(9,13),(9,15),(9,18),(9,21),(10,17),(11,22),(13,21),(14,15),(14,21),(16,17),(16,19),(16,20),(18,19),(21,22)]; let x : List Nat := [2,2,1,1,1,0,0,0,0,1,1,1,1,2,1,2,2,0,2,0,0,0,2]; let verts := List.range 23; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 0 1 8; let middle := swap x 0 1 first; let second := reach edges x 0 1 10; let oldOther := swap x 0 1 second; let aug := (8,10) :: edges; let both := reach aug x 0 1 8; let other := reach aug x 0 1 10; let post := swap x 0 1 both; proper edges x = true ∧ first = [8] ∧ second = [4,5,10,17] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [4,5,8,10,17] ∧ other = both ∧ post = [2,2,1,1,0,1,0,0,1,1,0,1,1,2,1,2,2,1,2,0,0,0,2] ∧ proper aug post = true) := by
  decide +kernel
