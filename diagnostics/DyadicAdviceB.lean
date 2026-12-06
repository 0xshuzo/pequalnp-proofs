import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_171444_aux.DyadicAdvice
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private theorem constSize (n : ℕ) (v : Bool) : HasCircuitSize n (fun _=>v) 1 := by
  cases v with
  | false =>
    refine ⟨⟨[],n⟩,by simp [FanInTwo],by simp [Circuit.size],?_⟩
    intro x
    change (List.ofFn x).getD n false=false
    simp
  | true =>
    refine ⟨⟨[⟨.and,[]⟩],n⟩,by simp [FanInTwo],by simp [Circuit.size],?_⟩
    intro x
    change (List.ofFn x++[true]).getD n false=true
    simpa using (show (List.ofFn x++[true]).getD (List.ofFn x).length false=true from by simp)

theorem finite_advice {n l p s : ℕ} (A : (Fin l→Bool) → ℝ) (range : ∀x,0≤A x ∧ A x≤n)
    (sz : 1≤s) (grid : ∀j : ℕ,j≤n*(4*2^p) → ∃ C : Circuit,FanInTwo C ∧ C.size≤s ∧
      ∀x,((((j:ℝ)+1)/(4*2^p)≤A x) → C.eval (List.ofFn x)=true) ∧
          ((A x≤((j:ℝ)-1)/(4*2^p)) → C.eval (List.ofFn x)=false))
    (b : ℝ) : ∃ C : Circuit,FanInTwo C ∧ C.size≤s ∧ ∀x,
      (b+1/(2:ℝ)^p≤A x → C.eval (List.ofFn x)=true) ∧
      (A x≤b-1/(2:ℝ)^p → C.eval (List.ofFn x)=false) := by
  have hp : 0<(2:ℝ)^p := by positivity
  have hq : 0<(4:ℝ)*2^p := by positivity
  by_cases low : b<0
  · obtain ⟨C,leg,bnd,h⟩:=constSize l true
    refine ⟨C,leg,bnd.trans sz,?_⟩
    intro x
    exact ⟨fun _=>h x,fun e=>False.elim (by have g:=(range x).1;have a:=one_div_pos.mpr hp;linarith)⟩
  by_cases high : (n:ℝ)<b
  · obtain ⟨C,leg,bnd,h⟩:=constSize l false
    refine ⟨C,leg,bnd.trans sz,?_⟩
    intro x
    exact ⟨fun e=>False.elim (by have g:=(range x).2;have a:=one_div_pos.mpr hp;linarith),fun _=>h x⟩
  let j : ℕ := ⌊b*(4*2^p)⌋₊
  have bn : 0≤b := le_of_not_gt low
  have hn : b≤n := le_of_not_gt high
  have ji : (j:ℝ) ≤ b*(4*2^p) := Nat.floor_le (mul_nonneg bn hq.le)
  have jo : b*(4*2^p)<(j:ℝ)+1 := by
    have h:=(Nat.floor_lt (mul_nonneg bn hq.le)).mp (Nat.lt_succ_self j)
    simpa only [Nat.cast_succ] using h
  have lim : j≤n*(4*2^p) := by
    have h:=ji.trans (mul_le_mul_of_nonneg_right hn hq.le)
    exact_mod_cast h
  obtain ⟨C,leg,bnd,ok⟩:=grid j lim
  refine ⟨C,leg,bnd,?_⟩
  intro x
  constructor
  · intro h
    apply (ok x).1
    apply (div_le_iff₀ hq).mpr
    have e:=mul_le_mul_of_nonneg_right h hq.le
    have one : (1/(2:ℝ)^p)*(4*2^p)=4 := by field_simp
    rw [add_mul,one] at e
    linarith
  · intro h
    apply (ok x).2
    apply (le_div_iff₀ hq).mpr
    have e:=mul_le_mul_of_nonneg_right h hq.le
    have one : (1/(2:ℝ)^p)*(4*2^p)=4 := by field_simp
    rw [sub_mul,one] at e
    linarith

end PEqualNP.Outside.L_meta_171444_aux.DyadicAdvice
