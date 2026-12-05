import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165136

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [4, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (14757170133961804812 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165136

theorem PEqualNP.Outside.L_meta_165136 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170133961804812 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_165136.witness, PEqualNP.Outside.L_meta_165136.witness_ok, by decide, PEqualNP.Outside.L_meta_165136.witness_eval⟩
