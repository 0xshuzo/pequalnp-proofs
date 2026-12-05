import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153137_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153137_aux

theorem PEqualNP.Outside.L_meta_153137 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725381760213247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153137_aux.C0, PEqualNP.Outside.L_meta_153137_aux.fan, by decide, by decide +kernel⟩
