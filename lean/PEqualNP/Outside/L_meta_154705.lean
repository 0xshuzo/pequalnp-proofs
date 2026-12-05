import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154705_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 1]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154705_aux

theorem PEqualNP.Outside.L_meta_154705 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451548809035774 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_154705_aux.C0, PEqualNP.Outside.L_meta_154705_aux.fan, by decide, by decide +kernel⟩
