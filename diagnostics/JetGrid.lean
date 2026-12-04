import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_236.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 8192
variable {K : Type*} [Field K]

def row (c : Fin 9 → K) (k : ℕ) : K :=
  c 0 * (0:K)^k + c 1 * (1:K)^k + c 2 * (2:K)^k + c 3 * (3:K)^k + c 4 * (4:K)^k + c 5 * (5:K)^k + c 6 * (6:K)^k + c 7 * (7:K)^k + c 8 * (8:K)^k

theorem recover (c : Fin 9 → K) (hp : (40320 : K) ≠ 0)
    (h : ∀ k : Fin 9, row c k.val = 0) : ∀ i, c i=0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  norm_num [row] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have r0 : (40320 : K) * c 0=0 := by
    linear_combination (40320 : K) * h0 + (-109584 : K) * h1 + (118124 : K) * h2 + (-67284 : K) * h3 + (22449 : K) * h4 + (-4536 : K) * h5 + (546 : K) * h6 + (-36 : K) * h7 + (1 : K) * h8
  have r1 : (40320 : K) * c 1=0 := by
    linear_combination (322560 : K) * h1 + (-554112 : K) * h2 + (390880 : K) * h3 + (-147392 : K) * h4 + (32200 : K) * h5 + (-4088 : K) * h6 + (280 : K) * h7 + (-8 : K) * h8
  have r2 : (40320 : K) * c 2=0 := by
    linear_combination (-564480 : K) * h1 + (1251936 : K) * h2 + (-1027768 : K) * h3 + (428092 : K) * h4 + (-100240 : K) * h5 + (13384 : K) * h6 + (-952 : K) * h7 + (28 : K) * h8
  have r3 : (40320 : K) * c 3=0 := by
    linear_combination (752640 : K) * h1 + (-1794688 : K) * h2 + (1606752 : K) * h3 + (-720384 : K) * h4 + (178920 : K) * h5 + (-25032 : K) * h6 + (1848 : K) * h7 + (-56 : K) * h8
  have r4 : (40320 : K) * c 4=0 := by
    linear_combination (-705600 : K) * h1 + (1741320 : K) * h2 + (-1631840 : K) * h3 + (769510 : K) * h4 + (-200480 : K) * h5 + (29260 : K) * h6 + (-2240 : K) * h7 + (70 : K) * h8
  have r5 : (40320 : K) * c 5=0 := by
    linear_combination (451584 : K) * h1 + (-1137024 : K) * h2 + (1095584 : K) * h3 + (-534464 : K) * h4 + (144536 : K) * h5 + (-21896 : K) * h6 + (1736 : K) * h7 + (-56 : K) * h8
  have r6 : (40320 : K) * c 6=0 := by
    linear_combination (-188160 : K) * h1 + (480032 : K) * h2 + (-471240 : K) * h3 + (235452 : K) * h4 + (-65520 : K) * h5 + (10248 : K) * h6 + (-840 : K) * h7 + (28 : K) * h8
  have r7 : (40320 : K) * c 7=0 := by
    linear_combination (46080 : K) * h1 + (-118656 : K) * h2 + (118048 : K) * h3 + (-60032 : K) * h4 + (17080 : K) * h5 + (-2744 : K) * h6 + (232 : K) * h7 + (-8 : K) * h8
  have r8 : (40320 : K) * c 8=0 := by
    linear_combination (-5040 : K) * h1 + (13068 : K) * h2 + (-13132 : K) * h3 + (6769 : K) * h4 + (-1960 : K) * h5 + (322 : K) * h6 + (-28 : K) * h7 + (1 : K) * h8
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp r0).resolve_left hp
  · exact (mul_eq_zero.mp r1).resolve_left hp
  · exact (mul_eq_zero.mp r2).resolve_left hp
  · exact (mul_eq_zero.mp r3).resolve_left hp
  · exact (mul_eq_zero.mp r4).resolve_left hp
  · exact (mul_eq_zero.mp r5).resolve_left hp
  · exact (mul_eq_zero.mp r6).resolve_left hp
  · exact (mul_eq_zero.mp r7).resolve_left hp
  · exact (mul_eq_zero.mp r8).resolve_left hp

def gridCoeff (w : Fin 3 → Fin 3 → K) : ℕ → K
  | 0 => w 0 0^3
  | 1 => 3 * w 0 0^2 * w 0 1 + w 1 0^3
  | 2 => 3 * w 0 0^2 * w 0 2 + 3 * w 0 0 * w 0 1^2 + 3 * w 1 0^2 * w 1 1 + w 2 0^3
  | 3 => 6 * w 0 0 * w 0 1 * w 0 2 + w 0 1^3 + 3 * w 1 0^2 * w 1 2 + 3 * w 1 0 * w 1 1^2 + 3 * w 2 0^2 * w 2 1
  | 4 => 3 * w 0 0 * w 0 2^2 + 3 * w 0 1^2 * w 0 2 + 6 * w 1 0 * w 1 1 * w 1 2 + w 1 1^3 + 3 * w 2 0^2 * w 2 2 + 3 * w 2 0 * w 2 1^2
  | 5 => 3 * w 0 1 * w 0 2^2 + 3 * w 1 0 * w 1 2^2 + 3 * w 1 1^2 * w 1 2 + 6 * w 2 0 * w 2 1 * w 2 2 + w 2 1^3
  | 6 => w 0 2^3 + 3 * w 1 1 * w 1 2^2 + 3 * w 2 0 * w 2 2^2 + 3 * w 2 1^2 * w 2 2
  | 7 => w 1 2^3 + 3 * w 2 1 * w 2 2^2
  | 8 => w 2 2^3
  | _ => 0

/-- On the nine-slot specialization 3j+i, the first nine normalized cube moments
have no projective common root in any field of characteristic zero or greater than seven. -/
theorem basepoint (w : Fin 3 → Fin 3 → K) (hp : (40320 : K) ≠ 0)
    (mom : ∀ k : Fin 9, row (fun j => gridCoeff w j.val) k.val=0) :
    ∀ i j, w i j=0 := by
  have h := recover (fun j : Fin 9 => gridCoeff w j.val) hp mom
  have z0 : w 0 0=0 := by
    have v := h 0
    simpa [gridCoeff] using v
  have z1 : w 1 0=0 := by
    have v := h 1
    simpa [gridCoeff, z0] using v
  have z2 : w 2 0=0 := by
    have v := h 2
    simpa [gridCoeff, z0, z1] using v
  have z3 : w 0 1=0 := by
    have v := h 3
    simpa [gridCoeff, z0, z1, z2] using v
  have z4 : w 1 1=0 := by
    have v := h 4
    simpa [gridCoeff, z0, z1, z2, z3] using v
  have z5 : w 2 1=0 := by
    have v := h 5
    simpa [gridCoeff, z0, z1, z2, z3, z4] using v
  have z6 : w 0 2=0 := by
    have v := h 6
    simpa [gridCoeff, z0, z1, z2, z3, z4, z5] using v
  have z7 : w 1 2=0 := by
    have v := h 7
    simpa [gridCoeff, z0, z1, z2, z3, z4, z5, z6] using v
  have z8 : w 2 2=0 := by
    have v := h 8
    simpa [gridCoeff, z0, z1, z2, z3, z4, z5, z6, z7] using v
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

end PEqualNP.Outside.L_gct_236.Grid
