import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25299

open PEqualNP.UniformTemplate

private theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2; simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2; simp at hp; simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

private def pack (n x y z : ℕ) := x + (y + z*n)*n

private theorem packLt {n x y z : ℕ} (hx : x<n) (hy : y<n) (hz : z<n) : pack n x y z < n^3 := by
  have hi := Nat.mul_le_mul_right n (show z+1 ≤ n by omega)
  rw [Nat.add_mul,one_mul] at hi
  have hj := Nat.mul_le_mul_right n (show (y+z*n)+1 ≤ n*n by omega)
  rw [Nat.add_mul,one_mul] at hj
  unfold pack
  rw [show n^3=n*n*n by ring]
  omega

private theorem digPacked1 {n x y z : ℕ} (hx : x<n) : dig n (pack n x y z) 1 = x := by
  simp [dig,pack,Nat.mod_eq_of_lt hx]

private theorem quotient {n x y z : ℕ} (hn : 0<n) (hx : x<n) : pack n x y z / n = y+z*n := by
  simp [pack,Nat.add_mul_div_right _ _ hn,Nat.div_eq_of_lt hx]

private theorem digPacked2 {n x y z : ℕ} (hn : 0<n) (hx : x<n) (hy : y<n) : dig n (pack n x y z) 2 = y := by
  change (pack n x y z / n^1) % n = y
  rw [pow_one,quotient hn hx]
  simp [Nat.mod_eq_of_lt hy]

private theorem digPacked3 {n x y z : ℕ} (hn : 0<n) (hx : x<n) (hy : y<n) (hz : z<n) : dig n (pack n x y z) 3 = z := by
  change (pack n x y z / n^2) % n = z
  rw [pow_two,←Nat.div_div_eq_div_mul,quotient hn hx,Nat.add_mul_div_right _ _ hn,Nat.div_eq_of_lt hy,Nat.zero_add,Nat.mod_eq_of_lt hz]

private theorem packDig {n t : ℕ} (hn : 0<n) (ht : t<n^3) : pack n (dig n t 1) (dig n t 2) (dig n t 3) = t := by
  have hq : t / n / n < n := (Nat.div_lt_iff_lt_mul hn).2 ((Nat.div_lt_iff_lt_mul hn).2 (by simpa only [pow_succ,pow_zero,one_mul] using ht))
  have h1 := Nat.mod_add_div' t n
  have h2 := Nat.mod_add_div' (t/n) n
  simp only [pack,dig,Nat.reduceSub,pow_zero,pow_one,Nat.div_one,pow_two,←Nat.div_div_eq_div_mul,Nat.mod_eq_of_lt hq]
  rw [h2,h1]

private theorem set1 {n x y z : ℕ} (v : ℕ) (hx : x<n) : setDig n (pack n x y z) 1 v = pack n v y z := by
  rw [setDig,digPacked1 hx]
  simp [pack,Nat.add_comm]

private theorem set2 {n x y z : ℕ} (v : ℕ) (hn : 0<n) (hx : x<n) (hy : y<n) : setDig n (pack n x y z) 2 v = pack n x v z := by
  rw [setDig,digPacked2 hn hx hy]
  simp only [Nat.reduceSub,pow_one]
  have e : pack n x y z = (x+z*n*n)+y*n := by unfold pack; ring
  rw [e,Nat.add_sub_cancel]
  unfold pack
  ring

private theorem set3 {n x y z : ℕ} (v : ℕ) (hn : 0<n) (hx : x<n) (hy : y<n) (hz : z<n) : setDig n (pack n x y z) 3 v = pack n x y v := by
  rw [setDig,digPacked3 hn hx hy hz]
  have e : pack n x y z = (x+y*n)+z*n^2 := by unfold pack; ring
  simp only [Nat.reduceSub,e,Nat.add_sub_cancel]
  unfold pack
  ring

private def Piv (n m x : ℕ) : Prop := ∀ u v : ℕ, u < n → v < n → u ≠ x → v ≠ x →
    adj m x u = false → adj m x v = false → adj m u v = false
private def First (n m x : ℕ) : Prop := Piv n m x ∧ ∀ u < x, ¬ Piv n m u
private def Near (n m x : ℕ) : Prop := ∃ a < n, Piv n m a ∧ (∀ u < a, ¬ Piv n m u) ∧ adj m a x = true

private def Sem (n w : ℕ) (p : ℕ → ℕ → ℕ → Prop) := ∀ x y z, x<n → y<n → z<n →
    (w.testBit (pack n x y z) = true ↔ p x y z)
private def existsMask (n a w : ℕ) := maskOf (n^3) fun t =>
    (List.range n).any fun v => w.testBit (setDig n t a v)

private theorem semAnd {n a b : ℕ} {p q : ℕ → ℕ → ℕ → Prop}
    (h : Sem n a p) (j : Sem n b q) : Sem n (a &&& b) (fun x y z => p x y z ∧ q x y z) := by
  intro x y z hx hy hz
  simp only [Nat.testBit_and,Bool.and_eq_true,h x y z hx hy hz,j x y z hx hy hz]
private theorem semOr {n a b : ℕ} {p q : ℕ → ℕ → ℕ → Prop}
    (h : Sem n a p) (j : Sem n b q) : Sem n (a ||| b) (fun x y z => p x y z ∨ q x y z) := by
  intro x y z hx hy hz
  simp only [Nat.testBit_or,Bool.or_eq_true,h x y z hx hy hz,j x y z hx hy hz]
private theorem semNot {n a : ℕ} {p : ℕ → ℕ → ℕ → Prop}
    (h : Sem n a p) : Sem n ((2^(n^3)-1) ^^^ a) (fun x y z => ¬ p x y z) := by
  intro x y z hx hy hz
  change _ ↔ ¬ p x y z
  rw [←h x y z hx hy hz,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
  simp [packLt hx hy hz]
private theorem notBad (n m x : ℕ) :
    (¬ ∃ u < n, ∃ v < n, adj m u v = true ∧ ((x ≠ u ∧ adj m x u = false) ∧ (x ≠ v ∧ adj m x v = false))) ↔ Piv n m x := by
  constructor
  · intro no u v hu hv hux hvx h1 h2
    cases e : adj m u v with
    | false => rfl
    | true => exact False.elim (no ⟨u,hu,v,hv,e,⟨Ne.symm hux,h1⟩,Ne.symm hvx,h2⟩)
  · rintro good ⟨u,hu,v,hv,he,⟨hu',h1⟩,hv',h2⟩
    have hh := good u v hu hv (Ne.symm hu') (Ne.symm hv') h1 h2
    simp [he] at hh
private theorem firstIff {n m x : ℕ} (hx : x<n) : (Piv n m x ∧ ¬ ∃ u < n, u < x ∧ Piv n m u) ↔ First n m x := by
  constructor
  · rintro ⟨px,no⟩
    exact ⟨px,fun u hu p => no ⟨u,lt_trans hu hx,hu,p⟩⟩
  · rintro ⟨px,least⟩
    exact ⟨px,fun ⟨u,_,hu,p⟩ => least u hu p⟩
private theorem nearIff (n m x : ℕ) : (∃ a < n, adj m a x = true ∧ First n m a) ↔ Near n m x := by
  constructor
  · rintro ⟨a,ha,e,p,first⟩
    exact ⟨a,ha,p,first,e⟩
  · rintro ⟨a,ha,p,first,e⟩
    exact ⟨a,ha,e,p,first⟩

private theorem semEx1 {n w : ℕ} {p : ℕ → ℕ → ℕ → Prop} (_hn : 0<n) (h : Sem n w p) :
    Sem n (existsMask n 1 w) (fun _x y z => ∃ v < n, p v y z) := by
  intro x y z hx hy hz
  simp only [existsMask,testBit_maskOf,decide_eq_true (packLt hx hy hz),Bool.true_and,List.any_eq_true,List.mem_range]
  apply exists_congr
  intro v
  apply and_congr_right
  intro hv
  rw [set1 v hx]
  exact h v y z hv hy hz

private theorem semEx2 {n w : ℕ} {p : ℕ → ℕ → ℕ → Prop} (hn : 0<n) (h : Sem n w p) :
    Sem n (existsMask n 2 w) (fun x _y z => ∃ v < n, p x v z) := by
  intro x y z hx hy hz
  simp only [existsMask,testBit_maskOf,decide_eq_true (packLt hx hy hz),Bool.true_and,List.any_eq_true,List.mem_range]
  apply exists_congr
  intro v
  apply and_congr_right
  intro hv
  rw [set2 v hn hx hy]
  exact h x v z hx hv hz

private theorem semEx3 {n w : ℕ} {p : ℕ → ℕ → ℕ → Prop} (hn : 0<n) (h : Sem n w p) :
    Sem n (existsMask n 3 w) (fun x y _z => ∃ v < n, p x y v) := by
  intro x y z hx hy hz
  simp only [existsMask,testBit_maskOf,decide_eq_true (packLt hx hy hz),Bool.true_and,List.any_eq_true,List.mem_range]
  apply exists_congr
  intro v
  apply and_congr_right
  intro hv
  rw [set3 v hn hx hy hz]
  exact h x y v hx hy hv

private def rules : List Rule := [Rule.eq 1 2, Rule.not 1, Rule.E 1 2, Rule.not 3, Rule.and 2 4, Rule.eq 1 3, Rule.not 6, Rule.E 1 3, Rule.not 8, Rule.and 7 9, Rule.E 2 3, Rule.and 5 10, Rule.and 11 12, Rule.ex 3 13, Rule.ex 2 14, Rule.not 15, Rule.lt 2 1, Rule.eq 2 1, Rule.not 18, Rule.E 2 1, Rule.not 20, Rule.and 19 21, Rule.eq 2 3, Rule.not 23, Rule.not 11, Rule.and 24 25, Rule.and 22 26, Rule.and 8 27, Rule.ex 3 28, Rule.ex 1 29, Rule.not 30, Rule.and 17 31, Rule.ex 2 32, Rule.not 33, Rule.and 16 34, Rule.and 3 35, Rule.ex 1 36, Rule.lt 1 2, Rule.and 16 38, Rule.ex 1 39, Rule.not 40, Rule.and 31 41, Rule.and 20 42, Rule.ex 2 43, Rule.and 8 35, Rule.ex 1 45, Rule.and 3 44, Rule.and 37 47, Rule.and 11 46, Rule.and 37 49, Rule.prev 62, Rule.prev 59, Rule.and 23 51, Rule.ex 2 53, Rule.and 23 52, Rule.ex 2 55, Rule.and 50 54, Rule.ex 3 57, Rule.or 48 58, Rule.and 50 56, Rule.ex 3 60, Rule.or 1 61, Rule.and 1 59, Rule.not 63]

private def w1 (n _m : ℕ) (_s : List ℕ) : ℕ := maskOf (n^3) fun t => (dig n t 1 == dig n t 2)

private theorem sem1 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w1 n m s) (fun x y _z => x = y) := by
  intro x y z hx hy hz
  simp [w1,testBit_maskOf,packLt hx hy hz,digPacked1 hx, digPacked2 hn hx hy]

private def w2 (n m : ℕ) (s : List ℕ) : ℕ := (2^(n^3)-1) ^^^ (w1 n m s)

private theorem sem2 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w2 n m s) (fun x y _z => ¬ (x = y)) := semNot (sem1 n m s hn)

private def w3 (n m : ℕ) (_s : List ℕ) : ℕ := maskOf (n^3) fun t => adj m (dig n t 1) (dig n t 2)

private theorem sem3 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w3 n m s) (fun x y _z => adj m x y = true) := by
  intro x y z hx hy hz
  simp [w3,testBit_maskOf,packLt hx hy hz,digPacked1 hx, digPacked2 hn hx hy]

private def w4 (n m : ℕ) (s : List ℕ) : ℕ := (2^(n^3)-1) ^^^ (w3 n m s)

private theorem sem4 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w4 n m s) (fun x y _z => adj m x y = false) := by
  intro x y z hx hy hz
  unfold w4
  have hh := (semNot (sem3 n m s hn)) x y z hx hy hz
  exact by simpa only [Bool.not_eq_true] using hh

private def w5 (n m : ℕ) (s : List ℕ) : ℕ := (w2 n m s) &&& (w4 n m s)

private theorem sem5 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w5 n m s) (fun x y _z => (¬ (x = y)) ∧ (adj m x y = false)) := semAnd (sem2 n m s hn) (sem4 n m s hn)

private def w6 (n _m : ℕ) (_s : List ℕ) : ℕ := maskOf (n^3) fun t => (dig n t 1 == dig n t 3)

private theorem sem6 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w6 n m s) (fun x _y z => x = z) := by
  intro x y z hx hy hz
  simp [w6,testBit_maskOf,packLt hx hy hz,digPacked1 hx, digPacked3 hn hx hy hz]

private def w7 (n m : ℕ) (s : List ℕ) : ℕ := (2^(n^3)-1) ^^^ (w6 n m s)

private theorem sem7 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w7 n m s) (fun x _y z => ¬ (x = z)) := semNot (sem6 n m s hn)

private def w8 (n m : ℕ) (_s : List ℕ) : ℕ := maskOf (n^3) fun t => adj m (dig n t 1) (dig n t 3)

private theorem sem8 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w8 n m s) (fun x _y z => adj m x z = true) := by
  intro x y z hx hy hz
  simp [w8,testBit_maskOf,packLt hx hy hz,digPacked1 hx, digPacked3 hn hx hy hz]

private def w9 (n m : ℕ) (s : List ℕ) : ℕ := (2^(n^3)-1) ^^^ (w8 n m s)

private theorem sem9 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w9 n m s) (fun x _y z => adj m x z = false) := by
  intro x y z hx hy hz
  unfold w9
  have hh := (semNot (sem8 n m s hn)) x y z hx hy hz
  exact by simpa only [Bool.not_eq_true] using hh

private def w10 (n m : ℕ) (s : List ℕ) : ℕ := (w7 n m s) &&& (w9 n m s)

private theorem sem10 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w10 n m s) (fun x _y z => (¬ (x = z)) ∧ (adj m x z = false)) := semAnd (sem7 n m s hn) (sem9 n m s hn)

private def w11 (n m : ℕ) (_s : List ℕ) : ℕ := maskOf (n^3) fun t => adj m (dig n t 2) (dig n t 3)

private theorem sem11 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w11 n m s) (fun _x y z => adj m y z = true) := by
  intro x y z hx hy hz
  simp [w11,testBit_maskOf,packLt hx hy hz,digPacked2 hn hx hy, digPacked3 hn hx hy hz]

private def w12 (n m : ℕ) (s : List ℕ) : ℕ := (w5 n m s) &&& (w10 n m s)

private theorem sem12 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w12 n m s) (fun x y z => ((¬ (x = y)) ∧ (adj m x y = false)) ∧ ((¬ (x = z)) ∧ (adj m x z = false))) := semAnd (sem5 n m s hn) (sem10 n m s hn)

private def w13 (n m : ℕ) (s : List ℕ) : ℕ := (w11 n m s) &&& (w12 n m s)

private theorem sem13 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w13 n m s) (fun x y z => (adj m y z = true) ∧ (((¬ (x = y)) ∧ (adj m x y = false)) ∧ ((¬ (x = z)) ∧ (adj m x z = false)))) := semAnd (sem11 n m s hn) (sem12 n m s hn)

private def w14 (n m : ℕ) (s : List ℕ) : ℕ := existsMask n 3 (w13 n m s)

private theorem sem14 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w14 n m s) (fun x y _z => ∃ u14 < n, (adj m y u14 = true) ∧ (((¬ (x = y)) ∧ (adj m x y = false)) ∧ ((¬ (x = u14)) ∧ (adj m x u14 = false)))) := semEx3 hn (sem13 n m s hn)

private def w15 (n m : ℕ) (s : List ℕ) : ℕ := existsMask n 2 (w14 n m s)

private theorem sem15 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w15 n m s) (fun x _y _z => ∃ u15 < n, ∃ u14 < n, (adj m u15 u14 = true) ∧ (((¬ (x = u15)) ∧ (adj m x u15 = false)) ∧ ((¬ (x = u14)) ∧ (adj m x u14 = false)))) := semEx2 hn (sem14 n m s hn)

private def w16 (n m : ℕ) (s : List ℕ) : ℕ := (2^(n^3)-1) ^^^ (w15 n m s)

private theorem sem16 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w16 n m s) (fun x _y _z => Piv n m x) := by
  intro x y z hx hy hz
  unfold w16
  have hh := (semNot (sem15 n m s hn)) x y z hx hy hz
  exact hh.trans (notBad n m x)

private def w17 (n _m : ℕ) (_s : List ℕ) : ℕ := maskOf (n^3) fun t => decide (dig n t 2 < dig n t 1)

private theorem sem17 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w17 n m s) (fun x y _z => y < x) := by
  intro x y z hx hy hz
  simp [w17,testBit_maskOf,packLt hx hy hz,digPacked1 hx, digPacked2 hn hx hy]

private def w18 (n _m : ℕ) (_s : List ℕ) : ℕ := maskOf (n^3) fun t => (dig n t 2 == dig n t 1)

private theorem sem18 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w18 n m s) (fun x y _z => y = x) := by
  intro x y z hx hy hz
  simp [w18,testBit_maskOf,packLt hx hy hz,digPacked1 hx, digPacked2 hn hx hy]

private def w19 (n m : ℕ) (s : List ℕ) : ℕ := (2^(n^3)-1) ^^^ (w18 n m s)

private theorem sem19 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w19 n m s) (fun x y _z => ¬ (y = x)) := semNot (sem18 n m s hn)

private def w20 (n m : ℕ) (_s : List ℕ) : ℕ := maskOf (n^3) fun t => adj m (dig n t 2) (dig n t 1)

private theorem sem20 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w20 n m s) (fun x y _z => adj m y x = true) := by
  intro x y z hx hy hz
  simp [w20,testBit_maskOf,packLt hx hy hz,digPacked1 hx, digPacked2 hn hx hy]

private def w21 (n m : ℕ) (s : List ℕ) : ℕ := (2^(n^3)-1) ^^^ (w20 n m s)

private theorem sem21 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w21 n m s) (fun x y _z => adj m y x = false) := by
  intro x y z hx hy hz
  unfold w21
  have hh := (semNot (sem20 n m s hn)) x y z hx hy hz
  exact by simpa only [Bool.not_eq_true] using hh

private def w22 (n m : ℕ) (s : List ℕ) : ℕ := (w19 n m s) &&& (w21 n m s)

private theorem sem22 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w22 n m s) (fun x y _z => (¬ (y = x)) ∧ (adj m y x = false)) := semAnd (sem19 n m s hn) (sem21 n m s hn)

private def w23 (n _m : ℕ) (_s : List ℕ) : ℕ := maskOf (n^3) fun t => (dig n t 2 == dig n t 3)

private theorem sem23 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w23 n m s) (fun _x y z => y = z) := by
  intro x y z hx hy hz
  simp [w23,testBit_maskOf,packLt hx hy hz,digPacked2 hn hx hy, digPacked3 hn hx hy hz]

private def w24 (n m : ℕ) (s : List ℕ) : ℕ := (2^(n^3)-1) ^^^ (w23 n m s)

private theorem sem24 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w24 n m s) (fun _x y z => ¬ (y = z)) := semNot (sem23 n m s hn)

private def w25 (n m : ℕ) (s : List ℕ) : ℕ := (2^(n^3)-1) ^^^ (w11 n m s)

private theorem sem25 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w25 n m s) (fun _x y z => adj m y z = false) := by
  intro x y z hx hy hz
  unfold w25
  have hh := (semNot (sem11 n m s hn)) x y z hx hy hz
  exact by simpa only [Bool.not_eq_true] using hh

private def w26 (n m : ℕ) (s : List ℕ) : ℕ := (w24 n m s) &&& (w25 n m s)

private theorem sem26 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w26 n m s) (fun _x y z => (¬ (y = z)) ∧ (adj m y z = false)) := semAnd (sem24 n m s hn) (sem25 n m s hn)

private def w27 (n m : ℕ) (s : List ℕ) : ℕ := (w22 n m s) &&& (w26 n m s)

private theorem sem27 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w27 n m s) (fun x y z => ((¬ (y = x)) ∧ (adj m y x = false)) ∧ ((¬ (y = z)) ∧ (adj m y z = false))) := semAnd (sem22 n m s hn) (sem26 n m s hn)

private def w28 (n m : ℕ) (s : List ℕ) : ℕ := (w8 n m s) &&& (w27 n m s)

private theorem sem28 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w28 n m s) (fun x y z => (adj m x z = true) ∧ (((¬ (y = x)) ∧ (adj m y x = false)) ∧ ((¬ (y = z)) ∧ (adj m y z = false)))) := semAnd (sem8 n m s hn) (sem27 n m s hn)

private def w29 (n m : ℕ) (s : List ℕ) : ℕ := existsMask n 3 (w28 n m s)

private theorem sem29 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w29 n m s) (fun x y _z => ∃ u29 < n, (adj m x u29 = true) ∧ (((¬ (y = x)) ∧ (adj m y x = false)) ∧ ((¬ (y = u29)) ∧ (adj m y u29 = false)))) := semEx3 hn (sem28 n m s hn)

private def w30 (n m : ℕ) (s : List ℕ) : ℕ := existsMask n 1 (w29 n m s)

private theorem sem30 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w30 n m s) (fun _x y _z => ∃ u30 < n, ∃ u29 < n, (adj m u30 u29 = true) ∧ (((¬ (y = u30)) ∧ (adj m y u30 = false)) ∧ ((¬ (y = u29)) ∧ (adj m y u29 = false)))) := semEx1 hn (sem29 n m s hn)

private def w31 (n m : ℕ) (s : List ℕ) : ℕ := (2^(n^3)-1) ^^^ (w30 n m s)

private theorem sem31 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w31 n m s) (fun _x y _z => Piv n m y) := by
  intro x y z hx hy hz
  unfold w31
  have hh := (semNot (sem30 n m s hn)) x y z hx hy hz
  exact hh.trans (notBad n m y)

private def w32 (n m : ℕ) (s : List ℕ) : ℕ := (w17 n m s) &&& (w31 n m s)

private theorem sem32 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w32 n m s) (fun x y _z => (y < x) ∧ (Piv n m y)) := semAnd (sem17 n m s hn) (sem31 n m s hn)

private def w33 (n m : ℕ) (s : List ℕ) : ℕ := existsMask n 2 (w32 n m s)

private theorem sem33 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w33 n m s) (fun x _y _z => ∃ u33 < n, (u33 < x) ∧ (Piv n m u33)) := semEx2 hn (sem32 n m s hn)

private def w34 (n m : ℕ) (s : List ℕ) : ℕ := (2^(n^3)-1) ^^^ (w33 n m s)

private theorem sem34 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w34 n m s) (fun x _y _z => ¬ (∃ u33 < n, (u33 < x) ∧ (Piv n m u33))) := semNot (sem33 n m s hn)

private def w35 (n m : ℕ) (s : List ℕ) : ℕ := (w16 n m s) &&& (w34 n m s)

private theorem sem35 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w35 n m s) (fun x _y _z => First n m x) := by
  intro x y z hx hy hz
  unfold w35
  have hh := (semAnd (sem16 n m s hn) (sem34 n m s hn)) x y z hx hy hz
  exact hh.trans (firstIff hx)

private def w36 (n m : ℕ) (s : List ℕ) : ℕ := (w3 n m s) &&& (w35 n m s)

private theorem sem36 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w36 n m s) (fun x y _z => (adj m x y = true) ∧ (First n m x)) := semAnd (sem3 n m s hn) (sem35 n m s hn)

private def w37 (n m : ℕ) (s : List ℕ) : ℕ := existsMask n 1 (w36 n m s)

private theorem sem37 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w37 n m s) (fun _x y _z => Near n m y) := by
  intro x y z hx hy hz
  unfold w37
  have hh := (semEx1 hn (sem36 n m s hn)) x y z hx hy hz
  exact hh.trans (nearIff n m y)

private def w38 (n _m : ℕ) (_s : List ℕ) : ℕ := maskOf (n^3) fun t => decide (dig n t 1 < dig n t 2)

private def w39 (n m : ℕ) (s : List ℕ) : ℕ := (w16 n m s) &&& (w38 n m s)

private def w40 (n m : ℕ) (s : List ℕ) : ℕ := existsMask n 1 (w39 n m s)

private def w41 (n m : ℕ) (s : List ℕ) : ℕ := (2^(n^3)-1) ^^^ (w40 n m s)

private def w42 (n m : ℕ) (s : List ℕ) : ℕ := (w31 n m s) &&& (w41 n m s)

private def w43 (n m : ℕ) (s : List ℕ) : ℕ := (w20 n m s) &&& (w42 n m s)

private def w44 (n m : ℕ) (s : List ℕ) : ℕ := existsMask n 2 (w43 n m s)

private def w45 (n m : ℕ) (s : List ℕ) : ℕ := (w8 n m s) &&& (w35 n m s)

private theorem sem45 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w45 n m s) (fun x _y z => (adj m x z = true) ∧ (First n m x)) := semAnd (sem8 n m s hn) (sem35 n m s hn)

private def w46 (n m : ℕ) (s : List ℕ) : ℕ := existsMask n 1 (w45 n m s)

private theorem sem46 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w46 n m s) (fun _x _y z => Near n m z) := by
  intro x y z hx hy hz
  unfold w46
  have hh := (semEx1 hn (sem45 n m s hn)) x y z hx hy hz
  exact hh.trans (nearIff n m z)

private def w47 (n m : ℕ) (s : List ℕ) : ℕ := (w3 n m s) &&& (w44 n m s)

private def w48 (n m : ℕ) (s : List ℕ) : ℕ := (w37 n m s) &&& (w47 n m s)

private def w49 (n m : ℕ) (s : List ℕ) : ℕ := (w11 n m s) &&& (w46 n m s)

private theorem sem49 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w49 n m s) (fun _x y z => (adj m y z = true) ∧ (Near n m z)) := semAnd (sem11 n m s hn) (sem46 n m s hn)

private def w50 (n m : ℕ) (s : List ℕ) : ℕ := (w37 n m s) &&& (w49 n m s)

private theorem sem50 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w50 n m s) (fun _x y z => (Near n m y) ∧ ((adj m y z = true) ∧ (Near n m z))) := semAnd (sem37 n m s hn) (sem49 n m s hn)

private def w51 (_n _m : ℕ) (s : List ℕ) : ℕ := getRel s 62

private def w52 (_n _m : ℕ) (s : List ℕ) : ℕ := getRel s 59

private theorem sem52 (n m : ℕ) (s : List ℕ) (_hn : 0<n) : Sem n (w52 n m s) (fun x y z => (getRel s 59).testBit (pack n x y z) = true) := by intro x y z _ _ _; rfl

private def w53 (n m : ℕ) (s : List ℕ) : ℕ := (w23 n m s) &&& (w51 n m s)

private def w54 (n m : ℕ) (s : List ℕ) : ℕ := existsMask n 2 (w53 n m s)

private def w55 (n m : ℕ) (s : List ℕ) : ℕ := (w23 n m s) &&& (w52 n m s)

private theorem sem55 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w55 n m s) (fun x y z => (y = z) ∧ ((getRel s 59).testBit (pack n x y z) = true)) := semAnd (sem23 n m s hn) (sem52 n m s hn)

private def w56 (n m : ℕ) (s : List ℕ) : ℕ := existsMask n 2 (w55 n m s)

private theorem sem56 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w56 n m s) (fun x _y z => (getRel s 59).testBit (pack n x z z) = true) := by
  intro x y z hx hy hz
  unfold w56
  have hh := (semEx2 hn (sem55 n m s hn)) x y z hx hy hz
  exact by
    rw [hh]
    constructor
    · rintro ⟨v,_,rfl,h⟩
      exact h
    · intro h
      exact ⟨z,hz,rfl,h⟩

private def w57 (n m : ℕ) (s : List ℕ) : ℕ := (w50 n m s) &&& (w54 n m s)

private def w58 (n m : ℕ) (s : List ℕ) : ℕ := existsMask n 3 (w57 n m s)

private def w59 (n m : ℕ) (s : List ℕ) : ℕ := (w48 n m s) ||| (w58 n m s)

private def w60 (n m : ℕ) (s : List ℕ) : ℕ := (w50 n m s) &&& (w56 n m s)

private theorem sem60 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w60 n m s) (fun x y z => adj m y z = true ∧ Near n m z ∧ Near n m y ∧ (getRel s 59).testBit (pack n x z z) = true) := by
  intro x y z hx hy hz
  unfold w60
  have hh := (semAnd (sem50 n m s hn) (sem56 n m s hn)) x y z hx hy hz
  exact by rw [hh]; tauto

private def w61 (n m : ℕ) (s : List ℕ) : ℕ := existsMask n 3 (w60 n m s)

private theorem sem61 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w61 n m s) (fun x y _z => ∃ u61 < n, adj m y u61 = true ∧ Near n m u61 ∧ Near n m y ∧ (getRel s 59).testBit (pack n x u61 u61) = true) := semEx3 hn (sem60 n m s hn)

private def w62 (n m : ℕ) (s : List ℕ) : ℕ := (w1 n m s) ||| (w61 n m s)

private theorem sem62 (n m : ℕ) (s : List ℕ) (hn : 0<n) : Sem n (w62 n m s) (fun x y _z => (x = y) ∨ (∃ u61 < n, adj m y u61 = true ∧ Near n m u61 ∧ Near n m y ∧ (getRel s 59).testBit (pack n x u61 u61) = true)) := semOr (sem1 n m s hn) (sem61 n m s hn)

private def w63 (n m : ℕ) (s : List ℕ) : ℕ := (w1 n m s) &&& (w59 n m s)

private def w64 (n m : ℕ) (s : List ℕ) : ℕ := (2^(n^3)-1) ^^^ (w63 n m s)

private theorem read1 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [] (Rule.eq 1 2) = (w1 n m s) := rfl

private theorem read2 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s)] (Rule.not 1) = (w2 n m s) := rfl

private theorem read3 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s)] (Rule.E 1 2) = (w3 n m s) := rfl

private theorem read4 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s)] (Rule.not 3) = (w4 n m s) := rfl

private theorem read5 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s)] (Rule.and 2 4) = (w5 n m s) := rfl

private theorem read6 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s)] (Rule.eq 1 3) = (w6 n m s) := rfl

private theorem read7 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s)] (Rule.not 6) = (w7 n m s) := rfl

private theorem read8 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s)] (Rule.E 1 3) = (w8 n m s) := rfl

private theorem read9 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s)] (Rule.not 8) = (w9 n m s) := rfl

private theorem read10 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s)] (Rule.and 7 9) = (w10 n m s) := rfl

private theorem read11 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s)] (Rule.E 2 3) = (w11 n m s) := rfl

private theorem read12 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s)] (Rule.and 5 10) = (w12 n m s) := rfl

private theorem read13 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s)] (Rule.and 11 12) = (w13 n m s) := rfl

private theorem read14 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s)] (Rule.ex 3 13) = (w14 n m s) := rfl

private theorem read15 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s)] (Rule.ex 2 14) = (w15 n m s) := rfl

private theorem read16 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s)] (Rule.not 15) = (w16 n m s) := rfl

private theorem read17 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s)] (Rule.lt 2 1) = (w17 n m s) := rfl

private theorem read18 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s)] (Rule.eq 2 1) = (w18 n m s) := rfl

private theorem read19 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s)] (Rule.not 18) = (w19 n m s) := rfl

private theorem read20 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s)] (Rule.E 2 1) = (w20 n m s) := rfl

private theorem read21 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s)] (Rule.not 20) = (w21 n m s) := rfl

private theorem read22 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s)] (Rule.and 19 21) = (w22 n m s) := rfl

private theorem read23 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s)] (Rule.eq 2 3) = (w23 n m s) := rfl

private theorem read24 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s)] (Rule.not 23) = (w24 n m s) := rfl

private theorem read25 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s)] (Rule.not 11) = (w25 n m s) := rfl

private theorem read26 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s)] (Rule.and 24 25) = (w26 n m s) := rfl

private theorem read27 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s)] (Rule.and 22 26) = (w27 n m s) := rfl

private theorem read28 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s)] (Rule.and 8 27) = (w28 n m s) := rfl

private theorem read29 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s)] (Rule.ex 3 28) = (w29 n m s) := rfl

private theorem read30 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s)] (Rule.ex 1 29) = (w30 n m s) := rfl

private theorem read31 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s)] (Rule.not 30) = (w31 n m s) := rfl

private theorem read32 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s)] (Rule.and 17 31) = (w32 n m s) := rfl

private theorem read33 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s)] (Rule.ex 2 32) = (w33 n m s) := rfl

private theorem read34 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s)] (Rule.not 33) = (w34 n m s) := rfl

private theorem read35 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s)] (Rule.and 16 34) = (w35 n m s) := rfl

private theorem read36 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s)] (Rule.and 3 35) = (w36 n m s) := rfl

private theorem read37 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s)] (Rule.ex 1 36) = (w37 n m s) := rfl

private theorem read38 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s)] (Rule.lt 1 2) = (w38 n m s) := rfl

private theorem read39 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s)] (Rule.and 16 38) = (w39 n m s) := rfl

private theorem read40 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s)] (Rule.ex 1 39) = (w40 n m s) := rfl

private theorem read41 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s)] (Rule.not 40) = (w41 n m s) := rfl

private theorem read42 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s)] (Rule.and 31 41) = (w42 n m s) := rfl

private theorem read43 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s)] (Rule.and 20 42) = (w43 n m s) := rfl

private theorem read44 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s)] (Rule.ex 2 43) = (w44 n m s) := rfl

private theorem read45 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s)] (Rule.and 8 35) = (w45 n m s) := rfl

private theorem read46 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s)] (Rule.ex 1 45) = (w46 n m s) := rfl

private theorem read47 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s)] (Rule.and 3 44) = (w47 n m s) := rfl

private theorem read48 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s), (w47 n m s)] (Rule.and 37 47) = (w48 n m s) := rfl

private theorem read49 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s), (w47 n m s), (w48 n m s)] (Rule.and 11 46) = (w49 n m s) := rfl

private theorem read50 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s), (w47 n m s), (w48 n m s), (w49 n m s)] (Rule.and 37 49) = (w50 n m s) := rfl

private theorem read51 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s), (w47 n m s), (w48 n m s), (w49 n m s), (w50 n m s)] (Rule.prev 62) = (w51 n m s) := rfl

private theorem read52 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s), (w47 n m s), (w48 n m s), (w49 n m s), (w50 n m s), (w51 n m s)] (Rule.prev 59) = (w52 n m s) := rfl

private theorem read53 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s), (w47 n m s), (w48 n m s), (w49 n m s), (w50 n m s), (w51 n m s), (w52 n m s)] (Rule.and 23 51) = (w53 n m s) := rfl

private theorem read54 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s), (w47 n m s), (w48 n m s), (w49 n m s), (w50 n m s), (w51 n m s), (w52 n m s), (w53 n m s)] (Rule.ex 2 53) = (w54 n m s) := rfl

private theorem read55 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s), (w47 n m s), (w48 n m s), (w49 n m s), (w50 n m s), (w51 n m s), (w52 n m s), (w53 n m s), (w54 n m s)] (Rule.and 23 52) = (w55 n m s) := rfl

private theorem read56 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s), (w47 n m s), (w48 n m s), (w49 n m s), (w50 n m s), (w51 n m s), (w52 n m s), (w53 n m s), (w54 n m s), (w55 n m s)] (Rule.ex 2 55) = (w56 n m s) := rfl

private theorem read57 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s), (w47 n m s), (w48 n m s), (w49 n m s), (w50 n m s), (w51 n m s), (w52 n m s), (w53 n m s), (w54 n m s), (w55 n m s), (w56 n m s)] (Rule.and 50 54) = (w57 n m s) := rfl

private theorem read58 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s), (w47 n m s), (w48 n m s), (w49 n m s), (w50 n m s), (w51 n m s), (w52 n m s), (w53 n m s), (w54 n m s), (w55 n m s), (w56 n m s), (w57 n m s)] (Rule.ex 3 57) = (w58 n m s) := rfl

private theorem read59 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s), (w47 n m s), (w48 n m s), (w49 n m s), (w50 n m s), (w51 n m s), (w52 n m s), (w53 n m s), (w54 n m s), (w55 n m s), (w56 n m s), (w57 n m s), (w58 n m s)] (Rule.or 48 58) = (w59 n m s) := rfl

private theorem read60 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s), (w47 n m s), (w48 n m s), (w49 n m s), (w50 n m s), (w51 n m s), (w52 n m s), (w53 n m s), (w54 n m s), (w55 n m s), (w56 n m s), (w57 n m s), (w58 n m s), (w59 n m s)] (Rule.and 50 56) = (w60 n m s) := rfl

private theorem read61 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s), (w47 n m s), (w48 n m s), (w49 n m s), (w50 n m s), (w51 n m s), (w52 n m s), (w53 n m s), (w54 n m s), (w55 n m s), (w56 n m s), (w57 n m s), (w58 n m s), (w59 n m s), (w60 n m s)] (Rule.ex 3 60) = (w61 n m s) := rfl

private theorem read62 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s), (w47 n m s), (w48 n m s), (w49 n m s), (w50 n m s), (w51 n m s), (w52 n m s), (w53 n m s), (w54 n m s), (w55 n m s), (w56 n m s), (w57 n m s), (w58 n m s), (w59 n m s), (w60 n m s), (w61 n m s)] (Rule.or 1 61) = (w62 n m s) := rfl

private theorem read63 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s), (w47 n m s), (w48 n m s), (w49 n m s), (w50 n m s), (w51 n m s), (w52 n m s), (w53 n m s), (w54 n m s), (w55 n m s), (w56 n m s), (w57 n m s), (w58 n m s), (w59 n m s), (w60 n m s), (w61 n m s), (w62 n m s)] (Rule.and 1 59) = (w63 n m s) := rfl

private theorem read64 (n m : ℕ) (s : List ℕ) : evalRule n 3 m s [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s), (w47 n m s), (w48 n m s), (w49 n m s), (w50 n m s), (w51 n m s), (w52 n m s), (w53 n m s), (w54 n m s), (w55 n m s), (w56 n m s), (w57 n m s), (w58 n m s), (w59 n m s), (w60 n m s), (w61 n m s), (w62 n m s), (w63 n m s)] (Rule.not 63) = (w64 n m s) := rfl

private def validRun (n m : ℕ) (s : List ℕ) : List ℕ → List Rule → List ℕ → Prop
  | _, [], [] => True
  | cur, r :: rs, w :: ws => evalRule n 3 m s cur r = w ∧ validRun n m s (cur ++ [w]) rs ws
  | _, _, _ => False

private theorem run_eq (n m : ℕ) (s cur : List ℕ) (rs : List Rule) (ws : List ℕ)
    (ok : validRun n m s cur rs ws) :
    rs.foldl (fun c r => c ++ [evalRule n 3 m s c r]) cur = cur ++ ws := by
  induction rs generalizing cur ws with
  | nil => cases ws with
           | nil => simp
           | cons _ _ => exact False.elim ok
  | cons r rs ih =>
    cases ws with
    | nil => exact False.elim ok
    | cons w ws =>
      obtain ⟨h,rest⟩ := ok
      rw [List.foldl_cons,h,ih (cur ++ [w]) ws rest]
      simp

private def values (n m : ℕ) (s : List ℕ) : List ℕ := [(w1 n m s), (w2 n m s), (w3 n m s), (w4 n m s), (w5 n m s), (w6 n m s), (w7 n m s), (w8 n m s), (w9 n m s), (w10 n m s), (w11 n m s), (w12 n m s), (w13 n m s), (w14 n m s), (w15 n m s), (w16 n m s), (w17 n m s), (w18 n m s), (w19 n m s), (w20 n m s), (w21 n m s), (w22 n m s), (w23 n m s), (w24 n m s), (w25 n m s), (w26 n m s), (w27 n m s), (w28 n m s), (w29 n m s), (w30 n m s), (w31 n m s), (w32 n m s), (w33 n m s), (w34 n m s), (w35 n m s), (w36 n m s), (w37 n m s), (w38 n m s), (w39 n m s), (w40 n m s), (w41 n m s), (w42 n m s), (w43 n m s), (w44 n m s), (w45 n m s), (w46 n m s), (w47 n m s), (w48 n m s), (w49 n m s), (w50 n m s), (w51 n m s), (w52 n m s), (w53 n m s), (w54 n m s), (w55 n m s), (w56 n m s), (w57 n m s), (w58 n m s), (w59 n m s), (w60 n m s), (w61 n m s), (w62 n m s), (w63 n m s), (w64 n m s)]

set_option maxRecDepth 4096 in
private theorem oneRound (n m : ℕ) (s : List ℕ) : round n 3 m rules s = values n m s := by
  have ok : validRun n m s [] rules (values n m s) := by
    simp only [rules,values,validRun,List.nil_append,List.cons_append]
    exact ⟨read1 n m s, read2 n m s, read3 n m s, read4 n m s, read5 n m s, read6 n m s, read7 n m s, read8 n m s, read9 n m s, read10 n m s, read11 n m s, read12 n m s, read13 n m s, read14 n m s, read15 n m s, read16 n m s, read17 n m s, read18 n m s, read19 n m s, read20 n m s, read21 n m s, read22 n m s, read23 n m s, read24 n m s, read25 n m s, read26 n m s, read27 n m s, read28 n m s, read29 n m s, read30 n m s, read31 n m s, read32 n m s, read33 n m s, read34 n m s, read35 n m s, read36 n m s, read37 n m s, read38 n m s, read39 n m s, read40 n m s, read41 n m s, read42 n m s, read43 n m s, read44 n m s, read45 n m s, read46 n m s, read47 n m s, read48 n m s, read49 n m s, read50 n m s, read51 n m s, read52 n m s, read53 n m s, read54 n m s, read55 n m s, read56 n m s, read57 n m s, read58 n m s, read59 n m s, read60 n m s, read61 n m s, read62 n m s, read63 n m s, read64 n m s,True.intro⟩
  exact run_eq n m s [] rules (values n m s) ok



private theorem next (n m k : ℕ) (s : List ℕ) : iter n 3 m rules (k+1) s = round n 3 m rules (iter n 3 m rules k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (round n 3 m rules s)
private theorem readOut (n m : ℕ) (s : List ℕ) : getRel (round n 3 m rules s) 62 = w62 n m s := by
  rw [oneRound]
  rfl

end PEqualNP.Outside.L_lib_25299

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_25299

theorem PEqualNP.Outside.L_lib_25299 : (∀ n m k : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.and 11 12, PEqualNP.UniformTemplate.Rule.ex 3 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.eq 2 1, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.not 20, PEqualNP.UniformTemplate.Rule.and 19 21, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 24 25, PEqualNP.UniformTemplate.Rule.and 22 26, PEqualNP.UniformTemplate.Rule.and 8 27, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.and 17 31, PEqualNP.UniformTemplate.Rule.ex 2 32, PEqualNP.UniformTemplate.Rule.not 33, PEqualNP.UniformTemplate.Rule.and 16 34, PEqualNP.UniformTemplate.Rule.and 3 35, PEqualNP.UniformTemplate.Rule.ex 1 36, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.and 16 38, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.not 40, PEqualNP.UniformTemplate.Rule.and 31 41, PEqualNP.UniformTemplate.Rule.and 20 42, PEqualNP.UniformTemplate.Rule.ex 2 43, PEqualNP.UniformTemplate.Rule.and 8 35, PEqualNP.UniformTemplate.Rule.ex 1 45, PEqualNP.UniformTemplate.Rule.and 3 44, PEqualNP.UniformTemplate.Rule.and 37 47, PEqualNP.UniformTemplate.Rule.and 11 46, PEqualNP.UniformTemplate.Rule.and 37 49, PEqualNP.UniformTemplate.Rule.prev 62, PEqualNP.UniformTemplate.Rule.prev 59, PEqualNP.UniformTemplate.Rule.and 23 51, PEqualNP.UniformTemplate.Rule.ex 2 53, PEqualNP.UniformTemplate.Rule.and 23 52, PEqualNP.UniformTemplate.Rule.ex 2 55, PEqualNP.UniformTemplate.Rule.and 50 54, PEqualNP.UniformTemplate.Rule.ex 3 57, PEqualNP.UniformTemplate.Rule.or 48 58, PEqualNP.UniformTemplate.Rule.and 50 56, PEqualNP.UniformTemplate.Rule.ex 3 60, PEqualNP.UniformTemplate.Rule.or 1 61, PEqualNP.UniformTemplate.Rule.and 1 59, PEqualNP.UniformTemplate.Rule.not 63]
  let s0 : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
  let s1 : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T (k + 1) (T.map fun _ => 0)
  let P : ℕ → Prop := fun x => ∀ u v : ℕ, u < n → v < n → u ≠ x → v ≠ x →
    PEqualNP.UniformTemplate.adj m x u = false → PEqualNP.UniformTemplate.adj m x v = false → PEqualNP.UniformTemplate.adj m u v = false
  let N : ℕ → Prop := fun x => ∃ a : ℕ, a < n ∧ P a ∧ (∀ u : ℕ, u < a → ¬ P u) ∧ PEqualNP.UniformTemplate.adj m a x = true
  ∀ t : ℕ, t < n ^ 3 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s1 62) t = true ↔
      (PEqualNP.UniformTemplate.dig n t 1 = PEqualNP.UniformTemplate.dig n t 2 ∨
        ∃ z : ℕ, z < n ∧ PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 2) z = true ∧ N z ∧ N (PEqualNP.UniformTemplate.dig n t 2) ∧
          Nat.testBit (PEqualNP.UniformTemplate.getRel s0 59) (PEqualNP.UniformTemplate.dig n t 1 + z * n + z * n ^ 2) = true))) := by

  intro n m k hn
  let s := iter n 3 m rules k (rules.map fun _ => 0)
  change ∀ t < n^3, (getRel (iter n 3 m rules (k+1) _) 62).testBit t = true ↔ _
  rw [next,readOut]
  intro t ht
  have hp : 0 < n := by omega
  have hd : ∀ i, dig n t i < n := fun _ => Nat.mod_lt _ hp
  have h := sem62 n m s hp (dig n t 1) (dig n t 2) (dig n t 3) (hd 1) (hd 2) (hd 3)
  rw [packDig hp ht] at h
  change (w62 n m s).testBit t = true ↔ (dig n t 1 = dig n t 2 ∨ ∃ z < n, adj m (dig n t 2) z = true ∧ Near n m z ∧ Near n m (dig n t 2) ∧ (getRel s 59).testBit (dig n t 1 + z*n + z*n^2) = true)
  simpa only [pack,Nat.add_mul,Nat.mul_assoc,←pow_two,Nat.add_assoc] using h
