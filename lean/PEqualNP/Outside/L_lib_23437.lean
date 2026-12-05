import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_23437 : (let edges : List (Nat × Nat) := [(0,10),(0,18),(0,20),(1,15),(2,4),(2,8),(2,11),(2,17),(3,4),(3,6),(3,8),(3,21),(4,5),(4,6),(4,9),(4,20),(5,6),(5,8),(5,13),(5,16),(5,18),(6,10),(6,11),(6,15),(6,19),(7,18),(7,19),(11,18),(11,21),(12,18),(14,17),(14,18),(15,18),(15,19),(16,19),(17,18)]; let x : List Nat := [0,2,2,0,1,0,2,2,1,0,1,0,0,1,2,0,2,0,1,1,2,1]; let verts := List.range 22; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 1 0 4; let middle := swap x 1 0 first; let prior := reach edges x 0 2 7; let merged := reach edges middle 0 2 7; let post := swap middle 0 2 merged; let eligible := fun (y : List Nat) (v : Nat) => y.getD v 3 == 0 || y.getD v 3 == 2; proper edges x = true ∧ first = [0,3,4,5,8,9,10,11,12,13,15,17,18,19,21] ∧ middle = [1,2,2,1,0,1,2,2,0,1,0,1,1,0,2,1,2,1,0,0,2,0] ∧ proper edges middle = true ∧ eligible x 7 = true ∧ eligible x 2 = true ∧ eligible middle 7 = true ∧ eligible middle 2 = true ∧ prior = [7] ∧ prior.contains 2 = false ∧ merged = [2,4,6,7,8,10,14,16,18,19,20] ∧ merged.contains 2 = true ∧ post = [1,2,0,1,2,1,0,0,2,1,2,1,1,0,0,1,0,1,2,2,0,0] ∧ proper edges post = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
