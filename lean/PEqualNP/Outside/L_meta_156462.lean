import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156462_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156462_aux

theorem PEqualNP.Outside.L_meta_156462 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250071364765024255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156462_aux.C0, PEqualNP.Outside.L_meta_156462_aux.fan, by decide, by decide +kernel⟩
