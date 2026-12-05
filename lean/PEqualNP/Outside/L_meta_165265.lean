import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165265

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [2, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 5]⟩], 11⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (12297782469976915968 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165265

theorem PEqualNP.Outside.L_meta_165265 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297782469976915968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_165265.witness, PEqualNP.Outside.L_meta_165265.witness_ok, by decide, PEqualNP.Outside.L_meta_165265.witness_eval⟩
