import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147721_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 1]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147721_aux

theorem PEqualNP.Outside.L_meta_147721 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757245141270711500 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_147721_aux.C0, PEqualNP.Outside.L_meta_147721_aux.fan, by decide, by decide +kernel⟩
