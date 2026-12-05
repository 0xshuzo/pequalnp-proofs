import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156474_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [7, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156474_aux

theorem PEqualNP.Outside.L_meta_156474 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4674807745115848704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156474_aux.C0, PEqualNP.Outside.L_meta_156474_aux.fan, by decide, by decide +kernel⟩
