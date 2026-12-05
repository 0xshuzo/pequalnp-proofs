import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144012_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [2, 7]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144012_aux

theorem PEqualNP.Outside.L_meta_144012 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641480329887744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_144012_aux.witness, PEqualNP.Outside.L_meta_144012_aux.basis, by decide, ?_⟩
  decide +kernel
