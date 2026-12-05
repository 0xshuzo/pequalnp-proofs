import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164985_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164985_aux

theorem PEqualNP.Outside.L_meta_164985 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3833970658668511232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164985_aux.C0, PEqualNP.Outside.L_meta_164985_aux.fan, by decide, by decide +kernel⟩

