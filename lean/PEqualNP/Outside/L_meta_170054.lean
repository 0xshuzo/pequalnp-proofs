import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170054

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [11]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (217020520063786847 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170054

theorem PEqualNP.Outside.L_meta_170054 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217020520063786847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_170054.witness, PEqualNP.Outside.L_meta_170054.witness_ok, by decide, PEqualNP.Outside.L_meta_170054.witness_eval⟩
