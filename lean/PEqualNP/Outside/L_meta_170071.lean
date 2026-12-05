import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170071_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170071_aux

theorem PEqualNP.Outside.L_meta_170071 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3545177332496138240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170071_aux.C0, PEqualNP.Outside.L_meta_170071_aux.fan, by decide, by decide +kernel⟩
