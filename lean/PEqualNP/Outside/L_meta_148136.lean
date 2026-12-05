import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148136_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148136_aux

theorem PEqualNP.Outside.L_meta_148136 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967078458294016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148136_aux.C0, PEqualNP.Outside.L_meta_148136_aux.fan, by decide, by decide +kernel⟩
