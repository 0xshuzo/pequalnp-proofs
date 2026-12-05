import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154714_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 3]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154714_aux

theorem PEqualNP.Outside.L_meta_154714 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699992179229641728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_154714_aux.C0, PEqualNP.Outside.L_meta_154714_aux.fan, by decide, by decide +kernel⟩
