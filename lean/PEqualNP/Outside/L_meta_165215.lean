import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165215_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165215_aux

theorem PEqualNP.Outside.L_meta_165215 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835058058516021440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165215_aux.C0, PEqualNP.Outside.L_meta_165215_aux.fan, by decide, by decide +kernel⟩

