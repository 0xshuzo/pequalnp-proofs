import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140757_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 3]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140757_aux

theorem PEqualNP.Outside.L_meta_140757 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18388477658300219136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_140757_aux.C0, PEqualNP.Outside.L_meta_140757_aux.fan, by decide, by decide +kernel⟩
