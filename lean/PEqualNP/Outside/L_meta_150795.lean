import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150795_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 1]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150795_aux

theorem PEqualNP.Outside.L_meta_150795 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687925602077900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_150795_aux.C0, PEqualNP.Outside.L_meta_150795_aux.fan, by decide, by decide +kernel⟩
