import Mathlib
namespace MatchingRectangleFloor.HarmonicLayers

/-- An integral offset selected without floor-square-root conversion. -/
theorem choose_offset (k : ℕ) (large : 64≤k) :
    ∃ s : ℕ, 0<s ∧ s≤k/2 ∧ 16*s^2≤k ∧ k+1≤256*s^2 := by
  have existsAt : ∃ v : ℕ,k<64*v^2 := ⟨k+1,by nlinarith only [Nat.zero_le k,Nat.zero_le (k^2)]⟩
  let v := Nat.find existsAt
  have vg : k<64*v^2 := Nat.find_spec existsAt
  have vp : 1<v := by
    by_contra! e
    have h : v=0 ∨ v=1 := by omega
    rcases h with a|a <;> rw [a] at vg <;> omega
  let s := v-1
  have sv : s+1=v := by dsimp [s];omega
  have sp : 0<s := by omega
  have small : ¬k<64*s^2 := Nat.find_min existsAt (show s<v by omega)
  have big : k+1≤64*(s+1)^2 := by rw [sv];omega
  have ss : s≤s^2 := by nlinarith only [Nat.mul_le_mul_left s sp]
  refine ⟨s,sp,by omega,by omega,?_⟩
  nlinarith only [big,sp,ss]

theorem offcenter_scale (k L : ℕ) (a d C M : ℚ)
    (ap : 0 ≤ a) (dim : d=a*M) (mpos : 0<M) (cpos : 0≤C)
    (center : ((2^k:ℕ):ℚ)^2 ≤ 4*((k+1:ℕ):ℚ)*C^2)
    (drop : 3*C≤4*M) (wide : 1≤64*((k+1:ℕ):ℚ)*a^2)
    (area : a^2*d≤(L:ℚ)) :
    2^k ≤ 4096*(k+1)^2*L := by
  let m := ((k+1:ℕ):ℚ)
  have mp : 0 < m := by dsimp [m];positivity
  have p : a^3*M ≤ (L:ℚ) := by rw [dim] at area;nlinarith only [area]
  have c : C≤2*M := by linarith only [drop,mpos]
  have cc : C^2≤(2*M)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr c) (add_nonneg cpos (by positivity : 0≤2*M))]
  have loc : ((2^k:ℕ):ℚ)^2 ≤ 16*m*M^2 := by nlinarith only [center,mul_le_mul_of_nonneg_left cc (show 0≤4*m by positivity)]
  have cube : (1:ℚ)≤(64*m*a^2)^3 := by
    calc
      (1:ℚ) = 1^3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) wide 3
  have sq : (a^3*M)^2 ≤ (L:ℚ)^2 := by
    apply pow_le_pow_left₀ (by positivity) p
  have mulc := mul_le_mul_of_nonneg_left cube (show 0 ≤ 16*m*M^2 by positivity)
  have muls := mul_le_mul_of_nonneg_right sq (show 0 ≤ 4194304*m^4 by positivity)
  have l2 : ((2^k:ℕ):ℚ)^2≤(4096*m^2*(L:ℚ))^2 := by
    nlinarith only [loc,mulc,muls,show 0 ≤ m^4*(L:ℚ)^2 by positivity]
  have all : ((2^k:ℕ):ℚ) ≤ 4096*m^2*(L:ℚ) := by
    by_contra! h
    have rhs : 0≤4096*m^2*(L:ℚ) := by positivity
    nlinarith only [l2,mul_pos (sub_pos.mpr h) (show 0<((2^k:ℕ):ℚ)+4096*m^2*(L:ℚ) by positivity)]
  dsimp only [m] at all
  exact_mod_cast all

end MatchingRectangleFloor.HarmonicLayers
