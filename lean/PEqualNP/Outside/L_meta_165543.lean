import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165543_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165543_aux

theorem PEqualNP.Outside.L_meta_165543 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073591097344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165543_aux.C0, PEqualNP.Outside.L_meta_165543_aux.fan, by decide, by decide +kernel⟩
