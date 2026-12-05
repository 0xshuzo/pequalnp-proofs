import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148255_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148255_aux

theorem PEqualNP.Outside.L_meta_148255 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5836384738671001855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148255_aux.C0, PEqualNP.Outside.L_meta_148255_aux.fan, by decide, by decide +kernel⟩
