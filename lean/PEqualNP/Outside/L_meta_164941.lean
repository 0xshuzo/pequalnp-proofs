import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164941_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [10]⟩, ⟨.and, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164941_aux

theorem PEqualNP.Outside.L_meta_164941 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472328296235020448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_164941_aux.C0, PEqualNP.Outside.L_meta_164941_aux.fan, by decide, by decide +kernel⟩

