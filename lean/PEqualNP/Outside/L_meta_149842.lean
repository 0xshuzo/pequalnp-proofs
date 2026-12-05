import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149842_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149842_aux

theorem PEqualNP.Outside.L_meta_149842 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14954993704249589760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_149842_aux.C0, PEqualNP.Outside.L_meta_149842_aux.fan, by decide, by decide +kernel⟩
