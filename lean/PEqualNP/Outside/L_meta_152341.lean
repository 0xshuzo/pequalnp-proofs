import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152341_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [0]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152341_aux

theorem PEqualNP.Outside.L_meta_152341 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12283473939614116471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152341_aux.C0, PEqualNP.Outside.L_meta_152341_aux.fan, by decide, by decide +kernel⟩
