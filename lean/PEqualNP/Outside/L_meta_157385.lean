import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157385_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157385_aux

theorem PEqualNP.Outside.L_meta_157385 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18429010926838546380 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_157385_aux.C0, PEqualNP.Outside.L_meta_157385_aux.fan, by decide, by decide +kernel⟩
