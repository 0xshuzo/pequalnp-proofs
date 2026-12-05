import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143127_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 3]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143127_aux

theorem PEqualNP.Outside.L_meta_143127 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073708437418 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_143127_aux.C0, PEqualNP.Outside.L_meta_143127_aux.fan, by decide, by decide +kernel⟩
