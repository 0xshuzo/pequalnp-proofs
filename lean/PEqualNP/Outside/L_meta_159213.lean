import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159213

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (12297794057798680576 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_159213

theorem PEqualNP.Outside.L_meta_159213 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297794057798680576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_159213.witness, PEqualNP.Outside.L_meta_159213.witness_ok, by decide, PEqualNP.Outside.L_meta_159213.witness_eval⟩
