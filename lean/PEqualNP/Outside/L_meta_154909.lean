import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154909_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154909_aux

theorem PEqualNP.Outside.L_meta_154909 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361588498416582784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_154909_aux.C0, PEqualNP.Outside.L_meta_154909_aux.fan, by decide, by decide +kernel⟩
