import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171006

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18424220212937095850 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_171006

theorem PEqualNP.Outside.L_meta_171006 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424220212937095850 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_171006.witness, PEqualNP.Outside.L_meta_171006.witness_ok, by decide, PEqualNP.Outside.L_meta_171006.witness_eval⟩
