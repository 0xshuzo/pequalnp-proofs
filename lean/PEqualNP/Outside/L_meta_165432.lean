import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165432

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18376374255521689600 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165432

theorem PEqualNP.Outside.L_meta_165432 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18376374255521689600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_165432.witness, PEqualNP.Outside.L_meta_165432.witness_ok, by decide, PEqualNP.Outside.L_meta_165432.witness_eval⟩
