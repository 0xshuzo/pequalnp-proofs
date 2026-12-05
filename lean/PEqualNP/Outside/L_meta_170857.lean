import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170857

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [1]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (3746770586168669047 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170857

theorem PEqualNP.Outside.L_meta_170857 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770586168669047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_170857.witness, PEqualNP.Outside.L_meta_170857.witness_ok, by decide, PEqualNP.Outside.L_meta_170857.witness_eval⟩
