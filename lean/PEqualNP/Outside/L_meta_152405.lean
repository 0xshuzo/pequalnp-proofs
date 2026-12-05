import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152405_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152405_aux

theorem PEqualNP.Outside.L_meta_152405 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (69286412435204 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_152405_aux.C0, PEqualNP.Outside.L_meta_152405_aux.fan, by decide, by decide +kernel⟩
