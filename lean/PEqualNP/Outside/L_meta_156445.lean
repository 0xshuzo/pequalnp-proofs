import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156445_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156445_aux

theorem PEqualNP.Outside.L_meta_156445 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223512777349660671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156445_aux.C0, PEqualNP.Outside.L_meta_156445_aux.fan, by decide, by decide +kernel⟩
