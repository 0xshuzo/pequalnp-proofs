import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170985_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170985_aux

theorem PEqualNP.Outside.L_meta_170985 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (211935161221119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_170985_aux.C0, PEqualNP.Outside.L_meta_170985_aux.fan, by decide, by decide +kernel⟩

