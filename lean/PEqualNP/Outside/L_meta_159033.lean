import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159033_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159033_aux

theorem PEqualNP.Outside.L_meta_159033 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148820866530607104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_159033_aux.C0, PEqualNP.Outside.L_meta_159033_aux.fan, by decide, by decide +kernel⟩

