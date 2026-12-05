import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159293

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18441975560483573519 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_159293

theorem PEqualNP.Outside.L_meta_159293 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441975560483573519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_159293.witness, PEqualNP.Outside.L_meta_159293.witness_ok, by decide, PEqualNP.Outside.L_meta_159293.witness_eval⟩
