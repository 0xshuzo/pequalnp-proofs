import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158900_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [10, 2]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 6]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158900_aux

theorem PEqualNP.Outside.L_meta_158900 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (507788606225254156 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_158900_aux.C0, PEqualNP.Outside.L_meta_158900_aux.fan, by decide, by decide +kernel⟩
