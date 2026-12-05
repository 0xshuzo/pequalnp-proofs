import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165665_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165665_aux

theorem PEqualNP.Outside.L_meta_165665 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12614493498759950080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165665_aux.C0, PEqualNP.Outside.L_meta_165665_aux.fan, by decide, by decide +kernel⟩

