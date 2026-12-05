import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165164

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 0]⟩], 11⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (12295014589755556000 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165164

theorem PEqualNP.Outside.L_meta_165164 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295014589755556000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_165164.witness, PEqualNP.Outside.L_meta_165164.witness_ok, by decide, PEqualNP.Outside.L_meta_165164.witness_eval⟩
