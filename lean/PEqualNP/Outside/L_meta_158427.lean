import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158427_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158427_aux

theorem PEqualNP.Outside.L_meta_158427 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6147507297168776669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_158427_aux.C0, PEqualNP.Outside.L_meta_158427_aux.fan, by decide, by decide +kernel⟩
