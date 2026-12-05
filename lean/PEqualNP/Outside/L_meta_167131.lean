import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167131_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167131_aux

theorem PEqualNP.Outside.L_meta_167131 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529390972222896880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_167131_aux.C0, PEqualNP.Outside.L_meta_167131_aux.fan, by decide, by decide +kernel⟩
