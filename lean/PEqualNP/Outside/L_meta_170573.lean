import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170573

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 6]⟩], 11⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18175679535020571708 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170573

theorem PEqualNP.Outside.L_meta_170573 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18175679535020571708 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_170573.witness, PEqualNP.Outside.L_meta_170573.witness_ok, by decide, PEqualNP.Outside.L_meta_170573.witness_eval⟩
