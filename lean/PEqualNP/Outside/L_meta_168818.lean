import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168818_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168818_aux

theorem PEqualNP.Outside.L_meta_168818 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170447494414421 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_168818_aux.C0, PEqualNP.Outside.L_meta_168818_aux.fan, by decide, by decide +kernel⟩
