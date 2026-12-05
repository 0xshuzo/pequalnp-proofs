import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_23358 : (let edges : List (Nat × Nat) := [(0,10),(0,15),(0,16),(0,18),(0,20),(1,8),(1,18),(1,22),(2,16),(2,20),(2,22),(3,19),(4,10),(4,11),(4,15),(4,18),(4,22),(5,7),(6,10),(6,21),(7,10),(7,12),(7,19),(8,10),(8,15),(8,21),(9,12),(9,18),(9,21),(9,22),(10,11),(10,17),(11,13),(11,21),(12,22),(13,18),(14,22),(16,21),(18,19),(19,20),(19,22)]; let x : List Nat := [1,0,0,2,1,0,1,1,1,1,0,2,0,0,1,2,2,1,2,0,2,0,2]; let verts := List.range 23; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 0 1 10; let middle := swap x 0 1 first; let prior := reach edges x 1 2 3; let merged := reach edges middle 1 2 3; let post := swap middle 1 2 merged; let eligible := fun (y : List Nat) (v : Nat) => y.getD v 3 == 1 || y.getD v 3 == 2; proper edges x = true ∧ first = [0,1,4,5,6,7,8,9,10,12,17,19,21] ∧ middle = [0,1,0,2,0,1,0,0,0,0,1,2,1,0,1,2,2,0,2,1,2,1,2] ∧ proper edges middle = true ∧ eligible x 3 = true ∧ eligible x 20 = true ∧ eligible middle 3 = true ∧ eligible middle 20 = true ∧ prior = [3] ∧ prior.contains 20 = false ∧ merged = [1,3,12,14,18,19,20,22] ∧ merged.contains 20 = true ∧ post = [0,2,0,1,0,1,0,0,0,0,1,2,2,0,2,2,2,0,1,2,1,1,1] ∧ proper edges post = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
