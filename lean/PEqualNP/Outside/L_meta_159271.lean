import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159271_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159271_aux

theorem PEqualNP.Outside.L_meta_159271 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18360892891788611086 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_159271_aux.C0, PEqualNP.Outside.L_meta_159271_aux.fan, by decide, by decide +kernel⟩
