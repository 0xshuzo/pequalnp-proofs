import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153468

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [2, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 1]⟩,
    ⟨.not, [5]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 7]⟩], 12⟩

theorem fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (3435954304 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_153468

theorem PEqualNP.Outside.L_meta_153468 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3435954304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_153468.witness, PEqualNP.Outside.L_meta_153468.fan, ?_, PEqualNP.Outside.L_meta_153468.correct⟩
  decide
