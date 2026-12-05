import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145060_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [4]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 5]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145060_aux

theorem PEqualNP.Outside.L_meta_145060 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (52982716563456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_145060_aux.C0, PEqualNP.Outside.L_meta_145060_aux.fan, by decide, by decide +kernel⟩
