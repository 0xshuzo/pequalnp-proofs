import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154333_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154333_aux

theorem PEqualNP.Outside.L_meta_154333 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389323178447994879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_154333_aux.C0, PEqualNP.Outside.L_meta_154333_aux.fan, by decide, by decide +kernel⟩
