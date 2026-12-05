import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145716_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [4, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145716_aux

theorem PEqualNP.Outside.L_meta_145716 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432951804142485504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_145716_aux.C0, PEqualNP.Outside.L_meta_145716_aux.fan, by decide, by decide +kernel⟩
