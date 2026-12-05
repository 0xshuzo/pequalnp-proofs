import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170557

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (50397184 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170557

theorem PEqualNP.Outside.L_meta_170557 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (50397184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_170557.witness, PEqualNP.Outside.L_meta_170557.witness_ok, by decide, PEqualNP.Outside.L_meta_170557.witness_eval⟩
