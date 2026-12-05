import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156227_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156227_aux

theorem PEqualNP.Outside.L_meta_156227 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131840881985572815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156227_aux.C0, PEqualNP.Outside.L_meta_156227_aux.fan, by decide, by decide +kernel⟩
