import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167390

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (9223231297202192128 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167390

theorem PEqualNP.Outside.L_meta_167390 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223231297202192128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_167390.witness, PEqualNP.Outside.L_meta_167390.witness_ok, by decide, PEqualNP.Outside.L_meta_167390.witness_eval⟩
