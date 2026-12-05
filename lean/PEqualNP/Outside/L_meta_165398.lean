import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165398

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18446687779320557808 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165398

theorem PEqualNP.Outside.L_meta_165398 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779320557808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_165398.witness, PEqualNP.Outside.L_meta_165398.witness_ok, by decide, PEqualNP.Outside.L_meta_165398.witness_eval⟩
