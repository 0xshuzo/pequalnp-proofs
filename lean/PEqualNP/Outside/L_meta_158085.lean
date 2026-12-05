import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158085_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [11, 2]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158085_aux

theorem PEqualNP.Outside.L_meta_158085 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641479796162800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158085_aux.C0, PEqualNP.Outside.L_meta_158085_aux.fan, by decide, by decide +kernel⟩
