import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156072_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [4, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156072_aux

theorem PEqualNP.Outside.L_meta_156072 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462654567350272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_156072_aux.C0, PEqualNP.Outside.L_meta_156072_aux.fan, by decide, by decide +kernel⟩
