import PEqualNP.Defs

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_meta_146300 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446556572617277439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let C : Circuit := ⟨[⟨.or,[3,1]⟩,⟨.and,[0,6]⟩,⟨.and,[5,7]⟩,⟨.not,[8]⟩,⟨.or,[4,9]⟩],10⟩
  refine ⟨C,?_,by decide,?_⟩
  · simp [FanInTwo,C]
  · have test : ∀ a b c d e f : Bool, C.eval (List.ofFn (![a,b,c,d,e,f] : Fin 6 → Bool)) =
        (18446556572617277439 : ℕ).testBit (tableIndex (![a,b,c,d,e,f] : Fin 6 → Bool)) := by
      intro a b c d e f
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
    intro x
    have hx : x = ![x 0,x 1,x 2,x 3,x 4,x 5] := by
      apply funext
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))
    exact (congrArg (fun z => C.eval (List.ofFn z)) hx).trans ((test (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)).trans (congrArg (fun z => (18446556572617277439 : ℕ).testBit (tableIndex z)) hx.symm))
