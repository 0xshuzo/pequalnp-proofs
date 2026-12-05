import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165664_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165664_aux

theorem PEqualNP.Outside.L_meta_165664 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787390436185604095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165664_aux.C0, PEqualNP.Outside.L_meta_165664_aux.fan, by decide, by decide +kernel⟩

