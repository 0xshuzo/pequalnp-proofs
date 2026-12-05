import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153801_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153801_aux

theorem PEqualNP.Outside.L_meta_153801 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073183223968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_153801_aux.C0, PEqualNP.Outside.L_meta_153801_aux.fan, by decide, by decide +kernel⟩
