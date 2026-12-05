import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156121_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [1, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156121_aux

theorem PEqualNP.Outside.L_meta_156121 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5497853135491711040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_156121_aux.C0, PEqualNP.Outside.L_meta_156121_aux.fan, by decide, by decide +kernel⟩
