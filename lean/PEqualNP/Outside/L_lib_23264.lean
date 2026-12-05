import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_23264 : (let edges : List (Nat × Nat) := [(0,2),(0,4),(0,11),(0,13),(0,20),(1,2),(1,3),(1,4),(1,13),(1,16),(1,17),(1,19),(2,3),(2,5),(2,7),(2,9),(2,14),(2,15),(3,6),(3,13),(3,19),(3,20),(4,7),(4,14),(4,16),(4,17),(4,18),(4,21),(5,9),(5,10),(5,11),(5,12),(5,13),(5,15),(5,16),(5,17),(6,8),(6,15),(6,20),(7,19),(8,11),(8,13),(8,19),(8,20),(9,14),(9,18),(9,20),(10,14),(10,21),(11,18),(12,14),(12,21),(14,15),(18,20),(19,21)]; let x : List Nat := [2,2,0,1,0,2,2,1,1,1,0,0,0,0,2,1,1,1,2,0,0,2]; let verts := List.range 22; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 2 1 18; let middle := swap x 2 1 first; let second := reach edges x 2 1 7; let oldOther := swap x 2 1 second; let aug := (18,7) :: edges; let both := reach aug x 2 1 18; let other := reach aug x 2 1 7; let post := swap x 2 1 both; proper edges x = true ∧ first = [1,3,5,6,8,9,14,15,16,17,18] ∧ second = [7] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [1,3,5,6,7,8,9,14,15,16,17,18] ∧ other = both ∧ post = [2,1,0,2,0,1,1,2,2,2,0,0,0,0,1,2,2,2,1,0,0,2] ∧ proper aug post = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
