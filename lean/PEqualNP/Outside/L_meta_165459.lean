import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165459

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18419984851196243616 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165459

theorem PEqualNP.Outside.L_meta_165459 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18419984851196243616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_165459.witness, PEqualNP.Outside.L_meta_165459.witness_ok, by decide, PEqualNP.Outside.L_meta_165459.witness_eval⟩
