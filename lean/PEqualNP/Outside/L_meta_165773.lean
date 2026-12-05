import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165773_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165773_aux

theorem PEqualNP.Outside.L_meta_165773 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757263902546875733 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165773_aux.C0, PEqualNP.Outside.L_meta_165773_aux.fan, by decide, by decide +kernel⟩
