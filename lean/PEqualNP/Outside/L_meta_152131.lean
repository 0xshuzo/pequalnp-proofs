import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152131_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152131_aux

theorem PEqualNP.Outside.L_meta_152131 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3743392010282939187 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_152131_aux.C0, PEqualNP.Outside.L_meta_152131_aux.fan, by decide, by decide +kernel⟩
