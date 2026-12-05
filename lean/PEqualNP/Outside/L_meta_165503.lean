import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165503

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 10]⟩], 13⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (3689362885269471231 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165503

theorem PEqualNP.Outside.L_meta_165503 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689362885269471231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_165503.witness, PEqualNP.Outside.L_meta_165503.witness_ok, by decide, PEqualNP.Outside.L_meta_165503.witness_eval⟩
