import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25067_aux

open PEqualNP.UniformTemplate

theorem tb_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4, h2]
    · rw [ih]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4]

theorem maskOf_ext {N : Nat} {p q : Nat → Bool} (h : ∀ t, t < N → p t = q t) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [tb_maskOf, tb_maskOf]
  by_cases ht : t < N
  · simp [ht, h t ht]
  · simp [ht]

theorem and_maskOf (N : Nat) (p q : Nat → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, tb_maskOf, tb_maskOf, tb_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

theorem not_maskOf (N : Nat) (p : Nat → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor, tb_maskOf, tb_maskOf, Nat.testBit_two_pow_sub_one]
  cases decide (t < N) <;> cases p t <;> rfl

def enc (n x y z : Nat) : Nat := x + n * (y + n * z)

theorem dig_enc1 {n x y z : Nat} (hx : x < n) : dig n (enc n x y z) 1 = x := by
  simp [dig, enc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem div_enc {n x y z : Nat} (hx : x < n) : enc n x y z / n = y + n * z := by
  unfold enc
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem dig_enc2 {n x y z : Nat} (hx : x < n) (hy : y < n) : dig n (enc n x y z) 2 = y := by
  have : dig n (enc n x y z) 2 = (enc n x y z / n) % n := by simp [dig]
  rw [this, div_enc hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem dig_enc3 {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    dig n (enc n x y z) 3 = z := by
  have : dig n (enc n x y z) 3 = (enc n x y z / n / n) % n := by
    simp [dig, Nat.div_div_eq_div_mul, pow_two]
  rw [this, div_enc hx, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hy,
    Nat.zero_add, Nat.mod_eq_of_lt hz]

theorem setDig_enc1 {n x y z : Nat} (v : Nat) (hx : x < n) :
    setDig n (enc n x y z) 1 v = enc n v y z := by
  unfold setDig
  rw [dig_enc1 hx]
  simp only [enc, show 1 - 1 = 0 from rfl, pow_zero, mul_one]
  omega

theorem setDig_enc2 {n x y z : Nat} (v : Nat) (hx : x < n) (hy : y < n) :
    setDig n (enc n x y z) 2 v = enc n x v z := by
  unfold setDig
  rw [dig_enc2 hx hy]
  simp only [enc, show 2 - 1 = 1 from rfl, pow_one]
  have h1 : x + n * (y + n * z) = (x + n * n * z) + y * n := by ring
  have h2 : x + n * (v + n * z) = (x + n * n * z) + v * n := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem setDig_enc3 {n x y z : Nat} (v : Nat) (hx : x < n) (hy : y < n) (hz : z < n) :
    setDig n (enc n x y z) 3 v = enc n x y v := by
  unfold setDig
  rw [dig_enc3 hx hy hz]
  simp only [enc, show 3 - 1 = 2 from rfl]
  have h1 : x + n * (y + n * z) = (x + n * y) + z * n ^ 2 := by ring
  have h2 : x + n * (y + n * v) = (x + n * y) + v * n ^ 2 := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem enc_lt {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) : enc n x y z < n ^ 3 := by
  unfold enc
  have h1 : y + n * z ≤ n - 1 + n * (n - 1) := by
    have := Nat.mul_le_mul_left n (show z ≤ n - 1 by omega); omega
  have h2 : x + n * (y + n * z) ≤ n - 1 + n * (n - 1 + n * (n - 1)) := by
    have := Nat.mul_le_mul_left n h1; omega
  have h3 : n - 1 + n * (n - 1 + n * (n - 1)) + 1 = n ^ 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  omega

theorem enc_of_lt {n t : Nat} (ht : t < n ^ 3) :
    ∃ x y z, x < n ∧ y < n ∧ z < n ∧ t = enc n x y z := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  refine ⟨t % n, t / n % n, t / n / n, Nat.mod_lt _ hn, Nat.mod_lt _ hn, ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 3 := ht
      _ = _ := by ring
  · unfold enc
    have e1 := Nat.mod_add_div t n
    have e2 := Nat.mod_add_div (t / n) n
    rw [e2]; exact e1.symm

def mk (n : ℕ) (P : ℕ → ℕ → ℕ → Bool) : ℕ :=
  maskOf (n ^ 3) (fun t => P (dig n t 1) (dig n t 2) (dig n t 3))

theorem tb_mk (n : ℕ) (P : ℕ → ℕ → ℕ → Bool) (t : ℕ) :
    (mk n P).testBit t = (decide (t < n ^ 3) && P (dig n t 1) (dig n t 2) (dig n t 3)) :=
  tb_maskOf _ _ _

theorem and_mk (n : ℕ) (P Q : ℕ → ℕ → ℕ → Bool) :
    mk n P &&& mk n Q = mk n (fun x y z => P x y z && Q x y z) := and_maskOf _ _ _

theorem not_mk (n : ℕ) (P : ℕ → ℕ → ℕ → Bool) :
    (2 ^ (n ^ 3) - 1) ^^^ mk n P = mk n (fun x y z => !P x y z) := not_maskOf _ _

theorem ex1_mk (n : ℕ) (P : ℕ → ℕ → ℕ → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit (mk n P) (setDig n t 1 v)) =
      mk n (fun _x y z => (List.range n).any fun v => P v y z) := by
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  simp only [dig_enc2 hx hy, dig_enc3 hx hy hz]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor <;> rintro ⟨v, hv, h⟩ <;> refine ⟨v, hv, ?_⟩
  · rw [setDig_enc1 v hx, tb_mk, dig_enc1 hv, dig_enc2 hv hy, dig_enc3 hv hy hz] at h
    simpa [enc_lt hv hy hz] using h
  · rw [setDig_enc1 v hx, tb_mk, dig_enc1 hv, dig_enc2 hv hy, dig_enc3 hv hy hz]
    simpa [enc_lt hv hy hz] using h

theorem ex2_mk (n : ℕ) (P : ℕ → ℕ → ℕ → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit (mk n P) (setDig n t 2 v)) =
      mk n (fun x _y z => (List.range n).any fun v => P x v z) := by
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  simp only [dig_enc1 hx, dig_enc3 hx hy hz]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor <;> rintro ⟨v, hv, h⟩ <;> refine ⟨v, hv, ?_⟩
  · rw [setDig_enc2 v hx hy, tb_mk, dig_enc1 hx, dig_enc2 hx hv, dig_enc3 hx hv hz] at h
    simpa [enc_lt hx hv hz] using h
  · rw [setDig_enc2 v hx hy, tb_mk, dig_enc1 hx, dig_enc2 hx hv, dig_enc3 hx hv hz]
    simpa [enc_lt hx hv hz] using h

theorem ex3_mk (n : ℕ) (P : ℕ → ℕ → ℕ → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit (mk n P) (setDig n t 3 v)) =
      mk n (fun x y _z => (List.range n).any fun v => P x y v) := by
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  simp only [dig_enc1 hx, dig_enc2 hx hy]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor <;> rintro ⟨v, hv, h⟩ <;> refine ⟨v, hv, ?_⟩
  · rw [setDig_enc3 v hx hy hz, tb_mk, dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hv] at h
    simpa [enc_lt hx hy hv] using h
  · rw [setDig_enc3 v hx hy hz, tb_mk, dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hv]
    simpa [enc_lt hx hy hv] using h

theorem foldl_take (n r m : ℕ) (prv : List ℕ) (T : List Rule) (X : List ℕ)
    (hlen : X.length = T.length)
    (h : ∀ j, j < T.length → evalRule n r m prv (X.take j) (T.getD j (Rule.prev 0)) = X.getD j 0) :
    ∀ k, k ≤ T.length →
      (T.take k).foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) [] = X.take k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hT : T[k]? = some (T.getD k (Rule.prev 0)) := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem?_eq_getElem (by omega)
    have hX : X[k]? = some (X.getD k 0) := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem?_eq_getElem (by omega)
    rw [List.take_add_one, List.foldl_append, ih (by omega), hT, List.take_add_one, hX]
    simp only [Option.toList_some, List.foldl_cons, List.foldl_nil]
    rw [h k (by omega)]

theorem iter_succ' (n m : Nat) (rl : List Rule) : ∀ k (s : List Nat),
    iter n 3 m rl (k + 1) s = PEqualNP.UniformTemplate.round n 3 m rl (iter n 3 m rl k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (PEqualNP.UniformTemplate.round n 3 m rl s)

def P1 : ℕ → ℕ → ℕ → Bool := fun x y _z => y == x
def P2 : ℕ → ℕ → ℕ → Bool := fun x y z => !(P1 x y z)
def P3 (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y _z => adj m y x
def P4 (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => !(P3 m x y z)
def P5 (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => P2 x y z && P4 m x y z
def P6 : ℕ → ℕ → ℕ → Bool := fun x _y z => decide (z < x)
def P7 : ℕ → ℕ → ℕ → Bool := fun _x y z => y == z
def P8 : ℕ → ℕ → ℕ → Bool := fun x y z => !(P7 x y z)
def P9 (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun _x y z => adj m y z
def P10 (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => !(P9 m x y z)
def P11 (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => P8 x y z && P10 m x y z
def P12 : ℕ → ℕ → ℕ → Bool := fun x _y z => decide (x < z)
def P13 (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => P5 m x y z && P12 x y z
def P14 (n : ℕ) (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun _x y z => (List.range n).any fun v => P13 m v y z
def P15 (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => P6 x y z && P11 m x y z
def P16 (n : ℕ) (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => P14 n m x y z && P15 m x y z
def P17 (n : ℕ) (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y _z => (List.range n).any fun v => P16 n m x y v
def P18 (n : ℕ) (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => P5 m x y z && P17 n m x y z
def P19 (n : ℕ) (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun _x y z => (List.range n).any fun v => P18 n m v y z
def P20 (n : ℕ) (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => !(P19 n m x y z)
def P21 : ℕ → ℕ → ℕ → Bool := fun x y _z => decide (x < y)
def P22 : ℕ → ℕ → ℕ → Bool := fun x y _z => x == y
def P23 : ℕ → ℕ → ℕ → Bool := fun x y z => !(P22 x y z)
def P24 (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y _z => adj m x y
def P25 (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => !(P24 m x y z)
def P26 (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => P23 x y z && P25 m x y z
def P27 : ℕ → ℕ → ℕ → Bool := fun _x y z => decide (z < y)
def P28 : ℕ → ℕ → ℕ → Bool := fun x _y z => x == z
def P29 : ℕ → ℕ → ℕ → Bool := fun x y z => !(P28 x y z)
def P30 (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x _y z => adj m x z
def P31 (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => !(P30 m x y z)
def P32 (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => P29 x y z && P31 m x y z
def P33 : ℕ → ℕ → ℕ → Bool := fun _x y z => decide (y < z)
def P34 (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => P26 m x y z && P33 x y z
def P35 (n : ℕ) (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x _y z => (List.range n).any fun v => P34 m x v z
def P36 (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => P27 x y z && P32 m x y z
def P37 (n : ℕ) (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => P35 n m x y z && P36 m x y z
def P38 (n : ℕ) (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y _z => (List.range n).any fun v => P37 n m x y v
def P39 (n : ℕ) (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => P26 m x y z && P38 n m x y z
def P40 (n : ℕ) (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x _y z => (List.range n).any fun v => P39 n m x v z
def P41 (n : ℕ) (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => !(P40 n m x y z)
def P42 (n : ℕ) (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => P21 x y z && P41 n m x y z
def P43 (n : ℕ) (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun _x y z => (List.range n).any fun v => P42 n m v y z
def P44 (n : ℕ) (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => !(P43 n m x y z)
def P45 (n : ℕ) (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => P20 n m x y z && P44 n m x y z
def P46 (n : ℕ) (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x y z => P5 m x y z && P45 n m x y z
def P47 (n : ℕ) (m : ℕ) : ℕ → ℕ → ℕ → Bool := fun x _y z => (List.range n).any fun v => P46 n m x v z

def T : List Rule := [Rule.eq 2 1, Rule.not 1, Rule.E 2 1, Rule.not 3, Rule.and 2 4, Rule.lt 3 1, Rule.eq 2 3, Rule.not 7, Rule.E 2 3, Rule.not 9, Rule.and 8 10, Rule.lt 1 3, Rule.and 5 12, Rule.ex 1 13, Rule.and 6 11, Rule.and 14 15, Rule.ex 3 16, Rule.and 5 17, Rule.ex 1 18, Rule.not 19, Rule.lt 1 2, Rule.eq 1 2, Rule.not 22, Rule.E 1 2, Rule.not 24, Rule.and 23 25, Rule.lt 3 2, Rule.eq 1 3, Rule.not 28, Rule.E 1 3, Rule.not 30, Rule.and 29 31, Rule.lt 2 3, Rule.and 26 33, Rule.ex 2 34, Rule.and 27 32, Rule.and 35 36, Rule.ex 3 37, Rule.and 26 38, Rule.ex 2 39, Rule.not 40, Rule.and 21 41, Rule.ex 1 42, Rule.not 43, Rule.and 20 44, Rule.and 5 45, Rule.ex 2 46]

def X (n m : ℕ) : List ℕ := [mk n (P1), mk n (P2), mk n (P3 m), mk n (P4 m), mk n (P5 m), mk n (P6), mk n (P7), mk n (P8), mk n (P9 m), mk n (P10 m), mk n (P11 m), mk n (P12), mk n (P13 m), mk n (P14 n m), mk n (P15 m), mk n (P16 n m), mk n (P17 n m), mk n (P18 n m), mk n (P19 n m), mk n (P20 n m), mk n (P21), mk n (P22), mk n (P23), mk n (P24 m), mk n (P25 m), mk n (P26 m), mk n (P27), mk n (P28), mk n (P29), mk n (P30 m), mk n (P31 m), mk n (P32 m), mk n (P33), mk n (P34 m), mk n (P35 n m), mk n (P36 m), mk n (P37 n m), mk n (P38 n m), mk n (P39 n m), mk n (P40 n m), mk n (P41 n m), mk n (P42 n m), mk n (P43 n m), mk n (P44 n m), mk n (P45 n m), mk n (P46 n m), mk n (P47 n m)]

theorem step (n m : ℕ) (prv : List ℕ) : ∀ j, j < T.length →
    evalRule n 3 m prv ((X n m).take j) (T.getD j (Rule.prev 0)) = (X n m).getD j 0 := by
  intro j hj
  have hT : T.length = 47 := rfl
  rw [hT] at hj
  interval_cases j
  · rfl
  · exact not_mk n (P1)
  · rfl
  · exact not_mk n (P3 m)
  · exact and_mk n (P2) (P4 m)
  · rfl
  · rfl
  · exact not_mk n (P7)
  · rfl
  · exact not_mk n (P9 m)
  · exact and_mk n (P8) (P10 m)
  · rfl
  · exact and_mk n (P5 m) (P12)
  · exact ex1_mk n (P13 m)
  · exact and_mk n (P6) (P11 m)
  · exact and_mk n (P14 n m) (P15 m)
  · exact ex3_mk n (P16 n m)
  · exact and_mk n (P5 m) (P17 n m)
  · exact ex1_mk n (P18 n m)
  · exact not_mk n (P19 n m)
  · rfl
  · rfl
  · exact not_mk n (P22)
  · rfl
  · exact not_mk n (P24 m)
  · exact and_mk n (P23) (P25 m)
  · rfl
  · rfl
  · exact not_mk n (P28)
  · rfl
  · exact not_mk n (P30 m)
  · exact and_mk n (P29) (P31 m)
  · rfl
  · exact and_mk n (P26 m) (P33)
  · exact ex2_mk n (P34 m)
  · exact and_mk n (P27) (P32 m)
  · exact and_mk n (P35 n m) (P36 m)
  · exact ex3_mk n (P37 n m)
  · exact and_mk n (P26 m) (P38 n m)
  · exact ex2_mk n (P39 n m)
  · exact not_mk n (P40 n m)
  · exact and_mk n (P21) (P41 n m)
  · exact ex1_mk n (P42 n m)
  · exact not_mk n (P43 n m)
  · exact and_mk n (P20 n m) (P44 n m)
  · exact and_mk n (P5 m) (P45 n m)
  · exact ex2_mk n (P46 n m)

theorem round_X (n m : ℕ) (prv : List ℕ) : PEqualNP.UniformTemplate.round n 3 m T prv = X n m := by
  have h := foldl_take n 3 m prv T (X n m) rfl (step n m prv) T.length le_rfl
  have h1 : T.take T.length = T := List.take_length
  have h2 : (X n m).take T.length = X n m :=
    List.take_of_length_le (le_of_eq (rfl : (X n m).length = T.length))
  rw [h1, h2] at h
  exact h

theorem iter_X (n m k : ℕ) (hk : 1 ≤ k) (s : List ℕ) : iter n 3 m T k s = X n m := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [iter_succ', round_X]

def G (n m c : ℕ) : Bool :=
  (List.range n).any fun v => (!(c == v) && !(adj m c v)) &&
    (List.range n).any fun w => ((List.range n).any fun u => (!(c == u) && !(adj m c u)) && decide (u < w)) &&
      (decide (w < v) && (!(c == w) && !(adj m c w)))

theorem P19_G (n m x y z : ℕ) : P19 n m x y z = G n m y := rfl

theorem P40_G (n m x y z : ℕ) : P40 n m x y z = G n m x := rfl

def H (n m x : ℕ) : Bool :=
  (List.range n).any fun v => (!(v == x) && !(adj m v x)) &&
    (!(G n m v) && !((List.range n).any fun u => decide (u < v) && !(G n m u)))

theorem P47_H (n m x y z : ℕ) : P47 n m x y z = H n m x := rfl

def Qp (n m x : ℕ) : Prop := ∀ a b c : ℕ, c < b → b < a → a < n → a ≠ x → b ≠ x → c ≠ x →
    adj m x a = false → adj m x b = false → adj m x c = false → False

theorem G_iff (n m c : ℕ) : G n m c = true ↔ ∃ a b d, d < b ∧ b < a ∧ a < n ∧ a ≠ c ∧ b ≠ c ∧ d ≠ c ∧
    adj m c a = false ∧ adj m c b = false ∧ adj m c d = false := by
  unfold G
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, ⟨h1, h2⟩, w, hw, ⟨⟨u, hu, ⟨h3, h4⟩, h5⟩, h6, h7, h8⟩⟩
    exact ⟨v, w, u, h5, h6, hv, Ne.symm h1, Ne.symm h7, Ne.symm h3, h2, h8, h4⟩
  · rintro ⟨a, b, d, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨a, h3, ⟨Ne.symm h4, h7⟩, b, by omega, ⟨⟨d, by omega, ⟨Ne.symm h6, h9⟩, h1⟩, h2, Ne.symm h5, h8⟩⟩

theorem Qp_iff (n m x : ℕ) : Qp n m x ↔ G n m x = false := by
  rw [← Bool.not_eq_true, G_iff]
  constructor
  · rintro h ⟨a, b, d, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact h a b d h1 h2 h3 h4 h5 h6 h7 h8 h9
  · intro h a b d h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact h ⟨a, b, d, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem H_iff (n m x : ℕ) : H n m x = true ↔
    ∃ a : ℕ, a < n ∧ Qp n m a ∧ (∀ u : ℕ, u < a → ¬ Qp n m u) ∧ x ≠ a ∧ adj m a x = false := by
  unfold H
  simp only [Qp_iff, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, List.any_eq_false, decide_eq_true_eq, Bool.not_eq_false]
  constructor
  · rintro ⟨v, hv, ⟨h1, h2⟩, h3, h4⟩
    refine ⟨v, hv, h3, fun u hu => ?_, Ne.symm h1, h2⟩
    by_contra hG
    exact h4 u (by omega) ⟨hu, by simpa using hG⟩
  · rintro ⟨a, ha, h3, h4, h1, h2⟩
    refine ⟨a, ha, ⟨Ne.symm h1, h2⟩, h3, fun u _ ⟨hu, hG⟩ => ?_⟩
    simp [h4 u hu] at hG

end PEqualNP.Outside.L_lib_25067_aux

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_25067_aux in
theorem PEqualNP.Outside.L_lib_25067 : (∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 2 1, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.lt 3 1, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 8 10, PEqualNP.UniformTemplate.Rule.lt 1 3, PEqualNP.UniformTemplate.Rule.and 5 12, PEqualNP.UniformTemplate.Rule.ex 1 13, PEqualNP.UniformTemplate.Rule.and 6 11, PEqualNP.UniformTemplate.Rule.and 14 15, PEqualNP.UniformTemplate.Rule.ex 3 16, PEqualNP.UniformTemplate.Rule.and 5 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.not 19, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 22, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 24, PEqualNP.UniformTemplate.Rule.and 23 25, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 28, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.and 29 31, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.and 26 33, PEqualNP.UniformTemplate.Rule.ex 2 34, PEqualNP.UniformTemplate.Rule.and 27 32, PEqualNP.UniformTemplate.Rule.and 35 36, PEqualNP.UniformTemplate.Rule.ex 3 37, PEqualNP.UniformTemplate.Rule.and 26 38, PEqualNP.UniformTemplate.Rule.ex 2 39, PEqualNP.UniformTemplate.Rule.not 40, PEqualNP.UniformTemplate.Rule.and 21 41, PEqualNP.UniformTemplate.Rule.ex 1 42, PEqualNP.UniformTemplate.Rule.not 43, PEqualNP.UniformTemplate.Rule.and 20 44, PEqualNP.UniformTemplate.Rule.and 5 45, PEqualNP.UniformTemplate.Rule.ex 2 46]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
  let Q : ℕ → Prop := fun x => ∀ a b c : ℕ, c < b → b < a → a < n → a ≠ x → b ≠ x → c ≠ x →
    PEqualNP.UniformTemplate.adj m x a = false → PEqualNP.UniformTemplate.adj m x b = false → PEqualNP.UniformTemplate.adj m x c = false → False
  let M : ℕ → Prop := fun x => ∃ a : ℕ, a < n ∧ Q a ∧ (∀ u : ℕ, u < a → ¬ Q u) ∧ x ≠ a ∧ PEqualNP.UniformTemplate.adj m a x = false
  ∀ t : ℕ, t < n ^ 3 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 47) t = true ↔
      M (PEqualNP.UniformTemplate.dig n t 1))) := by
  intro n m k hn hk T s Q M t ht
  have hs : s = X n m := iter_X n m k hk _
  rw [hs]
  show Nat.testBit (mk n (P47 n m)) t = true ↔ M (dig n t 1)
  rw [tb_mk, P47_H]
  simp only [ht, decide_true, Bool.true_and]
  rw [H_iff]
  exact Iff.rfl
