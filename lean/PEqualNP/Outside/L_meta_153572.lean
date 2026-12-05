import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153572_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153572_aux

theorem PEqualNP.Outside.L_meta_153572 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3458817291183988736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153572_aux.C0, PEqualNP.Outside.L_meta_153572_aux.fan, by decide, by decide +kernel⟩
