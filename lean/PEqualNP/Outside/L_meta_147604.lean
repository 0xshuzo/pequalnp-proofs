import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147604_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 3]⟩], 8⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147604_aux

theorem PEqualNP.Outside.L_meta_147604 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635877805824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_147604_aux.C0, PEqualNP.Outside.L_meta_147604_aux.fan, by decide, by decide +kernel⟩
