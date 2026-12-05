import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_23166 : (let edges : List (Nat × Nat) := [(0,2),(0,7),(0,9),(0,20),(0,21),(1,2),(2,4),(2,7),(2,8),(2,9),(2,12),(2,17),(3,4),(3,6),(3,10),(3,15),(3,19),(4,5),(4,8),(4,18),(4,19),(5,12),(5,13),(5,16),(6,13),(7,14),(7,16),(7,20),(8,11),(8,12),(9,11),(9,12),(9,14),(9,18),(9,19),(9,20),(9,21),(10,13),(10,15),(10,18),(10,19),(10,21),(11,15),(11,18),(11,21),(12,17),(12,20),(13,20),(14,18),(16,18),(17,18)]; let x : List Nat := [1,2,0,2,1,0,0,2,2,2,1,1,1,2,1,0,1,2,0,0,0,0]; let verts := List.range 22; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 1 2 4; let middle := swap x 1 2 first; proper edges x = true ∧ first = [0,3,4,7,8,9,10,11,12,13,14,16,17] ∧ middle = [2,2,0,1,2,0,0,1,1,1,2,2,2,1,2,0,2,1,0,0,0,0] ∧ proper edges middle = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
