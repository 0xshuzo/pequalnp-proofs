import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149377_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [1]⟩, ⟨.not, [4]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149377_aux

theorem PEqualNP.Outside.L_meta_149377 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361432861676155699 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_149377_aux.C0, PEqualNP.Outside.L_meta_149377_aux.fan, by decide, by decide +kernel⟩
