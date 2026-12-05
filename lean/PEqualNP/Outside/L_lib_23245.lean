import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_23245_aux

set_option maxRecDepth 100000 in
theorem main :
    let edges : List (Nat × Nat) := [(0,6),(0,9),(0,10),(0,22),(1,9),(1,18),(1,19),(2,7),(2,16),(2,22),(3,7),(3,8),(3,12),(3,15),(3,20),(4,5),(4,8),(4,9),(4,16),(4,18),(4,22),(5,14),(5,20),(6,13),(7,10),(7,14),(7,15),(7,17),(7,20),(8,10),(8,11),(8,14),(9,19),(10,15),(10,18),(10,19),(11,18),(11,21),(12,19),(14,17),(14,19),(16,17),(17,19),(17,20),(18,22),(21,22)]; let x : List Nat := [0,1,1,2,1,0,2,0,0,2,2,2,1,0,1,1,0,2,0,0,1,1,2]; let verts := List.range 23; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 2 1 22; let middle := swap x 2 1 first; proper edges x = true ∧ first = [1,2,4,9,11,21,22] ∧ middle = [0,2,2,2,2,0,2,0,0,1,2,1,1,0,1,1,0,2,0,0,1,2,1] ∧ proper edges middle = true := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_lib_23245_aux

theorem PEqualNP.Outside.L_lib_23245 :
    let edges : List (Nat × Nat) := [(0,6),(0,9),(0,10),(0,22),(1,9),(1,18),(1,19),(2,7),(2,16),(2,22),(3,7),(3,8),(3,12),(3,15),(3,20),(4,5),(4,8),(4,9),(4,16),(4,18),(4,22),(5,14),(5,20),(6,13),(7,10),(7,14),(7,15),(7,17),(7,20),(8,10),(8,11),(8,14),(9,19),(10,15),(10,18),(10,19),(11,18),(11,21),(12,19),(14,17),(14,19),(16,17),(17,19),(17,20),(18,22),(21,22)]; let x : List Nat := [0,1,1,2,1,0,2,0,0,2,2,2,1,0,1,1,0,2,0,0,1,1,2]; let verts := List.range 23; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 2 1 22; let middle := swap x 2 1 first; proper edges x = true ∧ first = [1,2,4,9,11,21,22] ∧ middle = [0,2,2,2,2,0,2,0,0,1,2,1,1,0,1,1,0,2,0,0,1,2,1] ∧ proper edges middle = true :=
  PEqualNP.Outside.L_lib_23245_aux.main
