import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171042_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171042_aux

theorem PEqualNP.Outside.L_meta_171042 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740556131335423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_171042_aux.C0, PEqualNP.Outside.L_meta_171042_aux.fan, by decide, by decide +kernel⟩
