import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152467_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152467_aux

theorem PEqualNP.Outside.L_meta_152467 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148895926518808576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152467_aux.C0, PEqualNP.Outside.L_meta_152467_aux.fan, by decide, by decide +kernel⟩
