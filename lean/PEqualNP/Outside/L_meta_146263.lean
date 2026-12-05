import PEqualNP.Defs

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_meta_146263 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18394107449637400576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let C : Circuit := ⟨[⟨.not,[0]⟩,⟨.and,[6,5]⟩,⟨.and,[7,1]⟩,⟨.or,[5,2]⟩,⟨.or,[8,3]⟩,⟨.and,[10,9]⟩],11⟩
  refine ⟨C,?_,by decide,?_⟩
  · simp [FanInTwo,C]
  · have test : ∀ a b c d e f : Bool, C.eval (List.ofFn (![a,b,c,d,e,f] : Fin 6 → Bool)) =
        (18394107449637400576 : ℕ).testBit (tableIndex (![a,b,c,d,e,f] : Fin 6 → Bool)) := by
      intro a b c d e f
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
    intro x
    have hx : x = ![x 0,x 1,x 2,x 3,x 4,x 5] := by
      apply funext
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))
    exact (congrArg (fun z => C.eval (List.ofFn z)) hx).trans ((test (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)).trans (congrArg (fun z => (18394107449637400576 : ℕ).testBit (tableIndex z)) hx.symm))
