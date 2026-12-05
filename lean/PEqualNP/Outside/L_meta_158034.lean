import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158034_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158034_aux

theorem PEqualNP.Outside.L_meta_158034 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557417646353547263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158034_aux.C0, PEqualNP.Outside.L_meta_158034_aux.fan, by decide, by decide +kernel⟩
