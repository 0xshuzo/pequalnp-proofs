import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148863_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148863_aux

theorem PEqualNP.Outside.L_meta_148863 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355223820042240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_148863_aux.C0, PEqualNP.Outside.L_meta_148863_aux.fan, by decide, by decide +kernel⟩
