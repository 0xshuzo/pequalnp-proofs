import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143947_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [1, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143947_aux

theorem PEqualNP.Outside.L_meta_143947 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14754004310131998720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_143947_aux.C0, PEqualNP.Outside.L_meta_143947_aux.fan, by decide, by decide +kernel⟩
