import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_23257 : (let edges : List (Nat × Nat) := [(0,6),(0,10),(0,13),(0,18),(0,22),(1,7),(1,9),(1,11),(1,16),(2,8),(2,21),(3,4),(3,5),(3,10),(3,14),(3,17),(4,19),(5,8),(5,10),(6,22),(7,10),(9,17),(9,22),(10,16),(11,18),(12,15),(12,21),(12,22),(13,14),(13,15),(13,16),(15,17),(16,20),(16,21),(17,21),(18,20),(19,21)]; let x : List Nat := [1,2,0,0,1,1,0,0,2,0,2,1,1,2,1,0,1,1,0,0,2,2,2]; let verts := List.range 23; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 2 1 1; let middle := swap x 2 1 first; let second := reach edges x 2 1 4; let oldOther := swap x 2 1 second; let aug := (1,4) :: edges; let both := reach aug x 2 1 1; let other := reach aug x 2 1 4; let post := swap x 2 1 both; proper edges x = true ∧ first = [0,1,5,8,10,11,12,13,14,16,17,20,21,22] ∧ second = [4] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [0,1,4,5,8,10,11,12,13,14,16,17,20,21,22] ∧ other = both ∧ post = [2,1,0,0,2,2,0,0,1,0,1,2,2,1,2,0,2,2,0,0,1,1,1] ∧ proper aug post = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
