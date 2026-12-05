import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_322 :
  let block := fun i : Nat => if i < 2 then 0 else i-1
  let terms := (List.range 4).flatMap fun i =>
    ((List.range 8).filter fun z => block (z/2) != block i).map fun z => (i,z)
  let edge := fun a b c d : Nat => (a=c ∧ b=d) ∨ (a=d ∧ b=c)
  let common := fun (i z j w : Nat) =>
    let shared := fun a => edge a z (2*j) w ∨ edge a z (2*j+1) w
    (if shared (2*i) then 1 else 0) + (if shared (2*i+1) then 1 else 0)
  let pairs := (terms.flatMap fun t => terms.map fun u => (t,u)).filter fun (t,u) =>
    common t.1 t.2 u.1 u.2 == 1
  pairs.countP (fun (t,u) => (t.1 < 2) == (u.1 < 2)) = 8 ∧
    pairs.countP (fun (t,u) => (t.1 < 2) != (u.1 < 2)) = 32 := by
  decide +kernel
