import PEqualNP.Outside.L_meta_3793

namespace Fano18127.TailCompiler
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_3793

theorem read_debt {n k w : Nat} {C : Circuit} {R S : Type*}
    (rows : R → Fin n → Bool) (cols : S → Fin n → Bool)
    (valid : BinaryEarlier n C.gates) (live : n ≤ C.output) (bound : C.output < n + C.size)
    (single : ((C.output :: C.gates.flatMap Gate.inputs).filter fun i => decide (n ≤ i)).Nodup)
    (input : w < n) (twice : 2 ≤ (C.gates.flatMap Gate.inputs).count w)
    (on : ∀ r, C.eval (List.ofFn (rows r)) = true)
    (off : ∀ c, C.eval (List.ofFn (cols c)) = false)
    (prices : ∀ F : DMFormula n, Positive F →
      (∀ r, F.eval (rows r) = true) → (∀ c, F.eval (cols c) = false) →
      k ≤ F.leaves ∧ (2 ≤ (labels F).count w → k < F.leaves)) : k ≤ C.size := by
  obtain ⟨F,pos,budget,exactEval,_,counts⟩ := exists_formula n C valid live bound single
  have lower := prices F pos (fun r => (exactEval _).trans (on r))
    (fun c => (exactEval _).trans (off c))
  by_contra! small
  have full : F.leaves = C.size+1 := by omega
  have usage := counts full w input
  have bigger := lower.2 (usage.symm ▸ twice)
  omega

theorem pop_or (gs : List Gate) (o a b : Nat) (x : List Bool) :
    (Circuit.mk (⟨GateOp.or,[a,b]⟩::gs) o).eval x =
      (Circuit.mk gs o).eval (x ++ [x.getD a false || x.getD b false]) := by
  simp [Circuit.eval,Circuit.wires,GateOp.eval]
end Fano18127.TailCompiler
