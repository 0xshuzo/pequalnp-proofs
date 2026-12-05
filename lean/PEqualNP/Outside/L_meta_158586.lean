import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158586_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [3, 1]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158586_aux

theorem PEqualNP.Outside.L_meta_158586 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (857748256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158586_aux.C0, PEqualNP.Outside.L_meta_158586_aux.fan, by decide, by decide +kernel⟩
