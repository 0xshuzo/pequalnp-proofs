import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153712_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [0]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153712_aux

theorem PEqualNP.Outside.L_meta_153712 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3544668472282771696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153712_aux.C0, PEqualNP.Outside.L_meta_153712_aux.fan, by decide, by decide +kernel⟩
