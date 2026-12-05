import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_23256 : (let edges : List (Nat × Nat) := [(0,5),(0,8),(0,9),(0,19),(0,21),(1,10),(1,14),(1,16),(2,10),(3,14),(3,15),(3,20),(4,9),(4,12),(4,18),(4,21),(5,9),(5,15),(6,9),(6,11),(6,20),(6,21),(7,13),(7,18),(8,10),(9,19),(10,21),(11,14),(11,15),(11,20),(12,13),(12,19),(13,19),(14,21),(15,19),(16,19),(17,19)]; let x : List Nat := [2,2,0,0,1,1,1,1,0,0,1,0,2,0,1,2,0,2,2,1,2,0]; let verts := List.range 22; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 2 0 15; let middle := swap x 2 0 first; let second := reach edges x 2 0 16; let oldOther := swap x 2 0 second; let aug := (15,16) :: edges; let both := reach aug x 2 0 15; let other := reach aug x 2 0 16; let post := swap x 2 0 both; proper edges x = true ∧ first = [3,11,15,20] ∧ second = [1,16] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [1,3,11,15,16,20] ∧ other = both ∧ post = [2,0,0,2,1,1,1,1,0,0,1,2,2,0,1,0,2,2,2,1,0,0] ∧ proper aug post = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
