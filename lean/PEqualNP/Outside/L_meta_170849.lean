import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170849

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [11, 8]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (14771749606609846272 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170849

theorem PEqualNP.Outside.L_meta_170849 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771749606609846272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_170849.witness, PEqualNP.Outside.L_meta_170849.witness_ok, by decide, PEqualNP.Outside.L_meta_170849.witness_eval⟩
