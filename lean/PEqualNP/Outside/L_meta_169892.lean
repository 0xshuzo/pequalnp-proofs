import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169892

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18764712129280 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_169892

theorem PEqualNP.Outside.L_meta_169892 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18764712129280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_169892.witness, PEqualNP.Outside.L_meta_169892.witness_ok, by decide, PEqualNP.Outside.L_meta_169892.witness_eval⟩
