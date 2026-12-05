import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164493_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164493_aux

theorem PEqualNP.Outside.L_meta_164493 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (219043332159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164493_aux.C0, PEqualNP.Outside.L_meta_164493_aux.fan, by decide, by decide +kernel⟩
