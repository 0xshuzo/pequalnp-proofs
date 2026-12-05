import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165685_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 1]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165685_aux

theorem PEqualNP.Outside.L_meta_165685 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3390948835642572 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165685_aux.C0, PEqualNP.Outside.L_meta_165685_aux.fan, by decide, by decide +kernel⟩

