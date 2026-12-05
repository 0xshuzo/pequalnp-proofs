import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166782

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [4, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 8]⟩, ⟨.and, [10, 12]⟩], 13⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (70646855942336 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_166782

theorem PEqualNP.Outside.L_meta_166782 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70646855942336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_166782.witness, PEqualNP.Outside.L_meta_166782.witness_ok, by decide, PEqualNP.Outside.L_meta_166782.witness_eval⟩
