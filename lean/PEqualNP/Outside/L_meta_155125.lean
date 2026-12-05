import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155125_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155125_aux

theorem PEqualNP.Outside.L_meta_155125 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13903456474639564800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_155125_aux.C0, PEqualNP.Outside.L_meta_155125_aux.fan, by decide, by decide +kernel⟩
