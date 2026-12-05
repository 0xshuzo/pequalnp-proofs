import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153777_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153777_aux

theorem PEqualNP.Outside.L_meta_153777 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13245931785228 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_153777_aux.C0, PEqualNP.Outside.L_meta_153777_aux.fan, by decide, by decide +kernel⟩
