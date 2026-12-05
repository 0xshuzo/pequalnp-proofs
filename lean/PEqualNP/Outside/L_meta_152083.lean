import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152083_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [0]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152083_aux

theorem PEqualNP.Outside.L_meta_152083 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6173027711383699455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152083_aux.C0, PEqualNP.Outside.L_meta_152083_aux.fan, by decide, by decide +kernel⟩
