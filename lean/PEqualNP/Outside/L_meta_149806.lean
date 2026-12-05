import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149806_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [4]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [6, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149806_aux

theorem PEqualNP.Outside.L_meta_149806 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920424740023697215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_149806_aux.C0, PEqualNP.Outside.L_meta_149806_aux.fan, by decide, by decide +kernel⟩
