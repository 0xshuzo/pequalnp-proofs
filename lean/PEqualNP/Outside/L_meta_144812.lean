import PEqualNP.Defs

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_meta_144812 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072277240480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  let C : Circuit := ⟨[⟨.or,[3,2]⟩,⟨.and,[0,6]⟩,⟨.or,[5,7]⟩],8⟩
  refine ⟨C,?_,by decide,?_⟩
  · simp [FanInTwo,C]
  · intro x
    have e : C.eval (List.ofFn x) = ((x 5) || ((x 0) && ((x 3) || (x 2)))) := by
      simp [C,Circuit.eval,Circuit.wires,GateOp.eval,List.ofFn_succ]
    have i : tableIndex x = (if (x 0) then 1 else 0) + (if (x 1) then 2 else 0) + (if (x 2) then 4 else 0) + (if (x 3) then 8 else 0) + (if (x 4) then 16 else 0) + (if (x 5) then 32 else 0) := by
      simp [tableIndex,Fin.sum_univ_succ]
      <;> omega
    change C.eval (List.ofFn x) = (18446744072277240480 : Nat).testBit (tableIndex x)
    rw [e,i]
    have check : ∀ a b c d e f : Bool, (f || (a && (d || c))) = (18446744072277240480 : Nat).testBit ((if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) + (if d then 8 else 0) + (if e then 16 else 0) + (if f then 32 else 0)) := by
      intro a b c d e f
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
    exact check (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
