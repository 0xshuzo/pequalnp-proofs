import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24567

private theorem pack (n : ℕ) (c : Fin n → Fin 3) :
    ∃ z < 3^n, ∀ i : Fin n, (z / 3^i.val) % 3 = (c i).val := by
  induction n with
  | zero => exact ⟨0, by decide, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨tail, small, digit⟩ := ih (fun i => c i.succ)
    let head := (c 0).val
    have hh : head < 3 := (c 0).isLt
    refine ⟨head + 3*tail, ?_, ?_⟩
    · rw [pow_succ]
      omega
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Nat.mod_eq_of_lt hh,head]
      · simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
        have quotient : (head+3*tail)/3 = tail := by omega
        rw [quotient]
        exact digit j

end PEqualNP.Outside.L_lib_24567

open PEqualNP.Outside.L_lib_24567 in
theorem PEqualNP.Outside.L_lib_24567 : ∀ (n m : ℕ) (c : Fin n → Fin 3),
  (∀ u v : Fin n, PEqualNP.UniformTemplate.adj m u.val v.val = true → c u ≠ c v) →
  PEqualNP.UniformTemplate.threeCol n m = true := by
  intro n m c proper
  obtain ⟨z, small, digits⟩ := pack n c
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_range.mpr small, List.all_eq_true.mpr ?_⟩
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  let u : Fin n := ⟨i,List.mem_range.mp hi⟩
  let v : Fin n := ⟨j,List.mem_range.mp hj⟩
  have first : PEqualNP.UniformTemplate.dig 3 z (i+1) = (c u).val := by
    simpa only [PEqualNP.UniformTemplate.dig,Nat.add_sub_cancel] using digits u
  have second : PEqualNP.UniformTemplate.dig 3 z (j+1) = (c v).val := by
    simpa only [PEqualNP.UniformTemplate.dig,Nat.add_sub_cancel] using digits v
  cases h : PEqualNP.UniformTemplate.adj m i j with
  | false => simp [h]
  | true =>
    have diff : (c u).val ≠ (c v).val := fun eq => proper u v h (Fin.ext eq)
    simp [h,first,second,diff]
