import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154975_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [4]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [1]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [10, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154975_aux

theorem PEqualNP.Outside.L_meta_154975 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (223338246963 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_154975_aux.C0, PEqualNP.Outside.L_meta_154975_aux.fan, by decide, by decide +kernel⟩
