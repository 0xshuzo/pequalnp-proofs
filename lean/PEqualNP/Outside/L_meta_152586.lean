import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152586_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152586_aux

theorem PEqualNP.Outside.L_meta_152586 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085086036830126080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_152586_aux.C0, PEqualNP.Outside.L_meta_152586_aux.fan, by decide, by decide +kernel⟩
