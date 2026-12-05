import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168396

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (1107620934579068767 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_168396

theorem PEqualNP.Outside.L_meta_168396 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107620934579068767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_168396.witness, PEqualNP.Outside.L_meta_168396.witness_ok, by decide, PEqualNP.Outside.L_meta_168396.witness_eval⟩
