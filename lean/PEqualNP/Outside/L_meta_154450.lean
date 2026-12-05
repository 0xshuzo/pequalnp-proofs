import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154450_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154450_aux

theorem PEqualNP.Outside.L_meta_154450 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818700683553450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_154450_aux.C0, PEqualNP.Outside.L_meta_154450_aux.fan, by decide, by decide +kernel⟩
