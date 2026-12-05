import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165798

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18446519189221880831 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165798

theorem PEqualNP.Outside.L_meta_165798 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446519189221880831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_165798.witness, PEqualNP.Outside.L_meta_165798.witness_ok, by decide, PEqualNP.Outside.L_meta_165798.witness_eval⟩
