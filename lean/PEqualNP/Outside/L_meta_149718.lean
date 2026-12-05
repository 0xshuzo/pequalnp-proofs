import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149718_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 7]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149718_aux

theorem PEqualNP.Outside.L_meta_149718 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297905618142556160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149718_aux.C0, PEqualNP.Outside.L_meta_149718_aux.fan, by decide, by decide +kernel⟩
