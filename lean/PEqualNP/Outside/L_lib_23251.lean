import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_23251

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_lib_23251

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_23251 :
  (let edges : List (Nat × Nat) := [(0,2),(0,4),(0,12),(1,4),(1,5),(1,8),(1,15),(1,21),(2,11),(2,15),(2,19),(3,6),(3,8),(3,9),(3,11),(3,15),(4,12),(4,13),(4,19),(5,10),(5,11),(5,15),(5,16),(5,19),(6,14),(7,9),(7,13),(7,15),(8,13),(8,16),(9,18),(10,20),(10,21),(11,14),(13,15),(13,20),(14,15),(15,17),(15,19),(15,21),(16,18),(19,21)]; let x : List Nat := [0,0,1,0,2,1,2,0,2,2,2,2,1,1,0,2,0,1,1,0,0,1]; let verts := List.range 22; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 0 1 19; let middle := swap x 0 1 first; let second := reach edges x 0 1 13; let oldOther := swap x 0 1 second; let aug := (19,13) :: edges; let both := reach aug x 0 1 19; let other := reach aug x 0 1 13; let post := swap x 0 1 both; proper edges x = true ∧ first = [0,1,2,5,12,16,18,19,21] ∧ second = [7,13,20] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [0,1,2,5,7,12,13,16,18,19,20,21] ∧ other = both ∧ post = [1,1,0,0,2,0,2,1,2,2,2,2,0,0,0,2,1,1,0,1,1,0] ∧ proper aug post = true) := by
  decide +kernel
