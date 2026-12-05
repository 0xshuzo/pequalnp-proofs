import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145787_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 4]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145787_aux

theorem PEqualNP.Outside.L_meta_145787 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726485818474240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_145787_aux.C0, PEqualNP.Outside.L_meta_145787_aux.fan, by decide, by decide +kernel⟩
