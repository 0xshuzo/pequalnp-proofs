import PEqualNP.Outside.L_meta_3793

namespace Fano18127.TailCompiler
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_3793

theorem prefix_eval (gs hs : List Gate) (o : Nat) (x : List Bool) :
    (Circuit.mk (gs ++ hs) o).eval x =
      (Circuit.mk hs o).eval ((Circuit.mk gs o).wires x) := by
  simp [Circuit.eval, Circuit.wires, List.foldl_append]

theorem vector_debt {n k : Nat} {C : Circuit} {R S : Type*}
    (rows : R → Fin n → Bool) (cols : S → Fin n → Bool) (reads : Fin n → Nat)
    (valid : BinaryEarlier n C.gates) (live : n ≤ C.output) (bound : C.output < n + C.size)
    (single : ((C.output :: C.gates.flatMap Gate.inputs).filter fun i => decide (n ≤ i)).Nodup)
    (physical : ∀ i : Fin n, reads i ≤ (C.gates.flatMap Gate.inputs).count i.val)
    (on : ∀ r, C.eval (List.ofFn (rows r)) = true)
    (off : ∀ c, C.eval (List.ofFn (cols c)) = false)
    (prices : ∀ F : DMFormula n, Positive F →
      (∀ r, F.eval (rows r) = true) → (∀ c, F.eval (cols c) = false) →
      k ≤ F.leaves ∧ ((∀ i : Fin n, reads i ≤ (labels F).count i.val) → k < F.leaves)) :
    k ≤ C.size := by
  obtain ⟨F,pos,budget,exactEval,_,counts⟩ := exists_formula n C valid live bound single
  have lower := prices F pos (fun r => (exactEval _).trans (on r))
    (fun c => (exactEval _).trans (off c))
  by_contra! small
  have full : F.leaves = C.size+1 := by omega
  have bigger := lower.2 (fun i => by rw [counts full i.val i.isLt]; exact physical i)
  omega

end Fano18127.TailCompiler
