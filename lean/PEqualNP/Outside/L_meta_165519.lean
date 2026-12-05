import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165519_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165519_aux

theorem PEqualNP.Outside.L_meta_165519 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689048574766752290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165519_aux.C0, PEqualNP.Outside.L_meta_165519_aux.fan, by decide, by decide +kernel⟩
