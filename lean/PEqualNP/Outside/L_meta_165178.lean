import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165178

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 0]⟩], 11⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (12297641881380716714 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165178

theorem PEqualNP.Outside.L_meta_165178 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641881380716714 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_165178.witness, PEqualNP.Outside.L_meta_165178.witness_ok, by decide, PEqualNP.Outside.L_meta_165178.witness_eval⟩
