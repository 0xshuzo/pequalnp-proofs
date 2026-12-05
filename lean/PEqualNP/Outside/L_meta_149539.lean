import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149539_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149539_aux

theorem PEqualNP.Outside.L_meta_149539 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18370447797620047872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_149539_aux.witness, PEqualNP.Outside.L_meta_149539_aux.basis, by decide, ?_⟩
  decide +kernel
