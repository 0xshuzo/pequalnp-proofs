import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146961_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146961_aux

theorem PEqualNP.Outside.L_meta_146961 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445335646558682890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146961_aux.C0, PEqualNP.Outside.L_meta_146961_aux.fan, by decide, by decide +kernel⟩
