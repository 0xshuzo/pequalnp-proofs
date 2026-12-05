import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165380

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18429010879590494400 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165380

theorem PEqualNP.Outside.L_meta_165380 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18429010879590494400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_165380.witness, PEqualNP.Outside.L_meta_165380.witness_ok, by decide, PEqualNP.Outside.L_meta_165380.witness_eval⟩
