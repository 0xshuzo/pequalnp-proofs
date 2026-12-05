import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154084_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154084_aux

theorem PEqualNP.Outside.L_meta_154084 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446686902338764800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_154084_aux.C0, PEqualNP.Outside.L_meta_154084_aux.fan, by decide, by decide +kernel⟩
