import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152949_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152949_aux

theorem PEqualNP.Outside.L_meta_152949 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829373883099808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_152949_aux.C0, PEqualNP.Outside.L_meta_152949_aux.fan, by decide, by decide +kernel⟩
