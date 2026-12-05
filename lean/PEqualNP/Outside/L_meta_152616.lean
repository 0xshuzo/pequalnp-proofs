import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152616_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152616_aux

theorem PEqualNP.Outside.L_meta_152616 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9283467861372010709 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_152616_aux.C0, PEqualNP.Outside.L_meta_152616_aux.fan, by decide, by decide +kernel⟩
