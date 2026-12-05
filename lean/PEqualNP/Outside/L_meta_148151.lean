import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148151_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148151_aux

theorem PEqualNP.Outside.L_meta_148151 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684788555041406890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148151_aux.C0, PEqualNP.Outside.L_meta_148151_aux.fan, by decide, by decide +kernel⟩
