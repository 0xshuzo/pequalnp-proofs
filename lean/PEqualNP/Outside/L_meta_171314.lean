import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171314_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 1]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171314_aux

theorem PEqualNP.Outside.L_meta_171314 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557422092705806143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171314_aux.C0, PEqualNP.Outside.L_meta_171314_aux.fan, by decide, by decide +kernel⟩

