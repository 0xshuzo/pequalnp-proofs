import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168872_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [1]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168872_aux

theorem PEqualNP.Outside.L_meta_168872 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814944022576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_168872_aux.C0, PEqualNP.Outside.L_meta_168872_aux.fan, by decide, by decide +kernel⟩
