import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149490_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149490_aux

theorem PEqualNP.Outside.L_meta_149490 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258963446924 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149490_aux.C0, PEqualNP.Outside.L_meta_149490_aux.fan, by decide, by decide +kernel⟩
