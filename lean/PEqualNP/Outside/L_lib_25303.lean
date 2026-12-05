import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25303_aux

open PEqualNP.UniformTemplate

def T : List Rule := [Rule.eq 1 1, Rule.lt 2 1, Rule.ex 2 2, Rule.not 3, Rule.prev 1, Rule.eq 1 2,
  Rule.prev 23, Rule.not 7, Rule.ex 1 8, Rule.not 9, Rule.and 6 7, Rule.ex 1 11, Rule.not 12,
  Rule.and 2 13, Rule.ex 2 14, Rule.not 15, Rule.or 7 16, Rule.and 17 9, Rule.not 1, Rule.and 7 19,
  Rule.and 18 1, Rule.or 20 21, Rule.or 4 22, Rule.prev 41, Rule.not 24, Rule.ex 1 25, Rule.not 26,
  Rule.and 6 24, Rule.ex 1 28, Rule.not 29, Rule.and 2 30, Rule.ex 2 31, Rule.not 32, Rule.or 24 33,
  Rule.and 34 26, Rule.and 1 10, Rule.not 36, Rule.and 24 37, Rule.and 35 36, Rule.or 38 39,
  Rule.or 4 40]

def NOT (n W : ℕ) : ℕ := (2 ^ (n ^ 2) - 1) ^^^ W
def EX (n a W : ℕ) : ℕ :=
  maskOf (n ^ 2) fun t => (List.range n).any fun v => Nat.testBit W (setDig n t a v)

theorem iter_succ' (n m : ℕ) : ∀ (k : ℕ) (s : List ℕ),
    iter n 2 m T (k + 1) s = PEqualNP.UniformTemplate.round n 2 m T (iter n 2 m T k s)
  | 0, _ => rfl
  | k + 1, s => by
    show iter n 2 m T (k + 1) (PEqualNP.UniformTemplate.round n 2 m T s) =
      PEqualNP.UniformTemplate.round n 2 m T (iter n 2 m T k (PEqualNP.UniformTemplate.round n 2 m T s))
    exact iter_succ' n m k _

set_option maxHeartbeats 4000000 in
theorem g26 (n m : ℕ) (s : List ℕ) :
    getRel (PEqualNP.UniformTemplate.round n 2 m T s) 26 = EX n 1 (NOT n (getRel s 41)) := by
  simp only [PEqualNP.UniformTemplate.round, T, List.foldl_cons, List.foldl_nil, List.nil_append,
    List.cons_append, evalRule, getRel, List.getD_cons_succ, List.getD_cons_zero, NOT, EX]

set_option maxHeartbeats 4000000 in
theorem g29 (n m : ℕ) (s : List ℕ) :
    getRel (PEqualNP.UniformTemplate.round n 2 m T s) 29 =
      EX n 1 ((maskOf (n ^ 2) fun t => dig n t 1 == dig n t 2) &&& getRel s 41) := by
  simp only [PEqualNP.UniformTemplate.round, T, List.foldl_cons, List.foldl_nil, List.nil_append,
    List.cons_append, evalRule, getRel, List.getD_cons_succ, List.getD_cons_zero, EX]

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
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
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

/-! coordinates -/

theorem lt_sq {n x y : ℕ} (hx : x < n) (hy : y < n) : x + n * y < n ^ 2 := by
  have h1 : x + n * y < n * (y + 1) := by rw [Nat.mul_succ]; omega
  have h2 : n * (y + 1) ≤ n * n := Nat.mul_le_mul_left n hy
  rw [pow_two]; omega

theorem mod_enc {n x y : ℕ} (hx : x < n) : (x + n * y) % n = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem div_enc {n x y : ℕ} (hx : x < n) : (x + n * y) / n = y := by
  have hn : 0 < n := by omega
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, Nat.zero_add]

theorem dig1 {n x y : ℕ} (hx : x < n) : dig n (x + n * y) 1 = x := by
  simp only [dig, Nat.sub_self, pow_zero, Nat.div_one]; exact mod_enc hx

theorem dig2 {n x y : ℕ} (hx : x < n) (hy : y < n) : dig n (x + n * y) 2 = y := by
  simp only [dig, show 2 - 1 = 1 from rfl, pow_one]
  rw [div_enc hx, Nat.mod_eq_of_lt hy]

theorem setDig1 {n x y v : ℕ} (hx : x < n) : setDig n (x + n * y) 1 v = v + n * y := by
  unfold setDig; rw [dig1 hx]; simp only [Nat.sub_self, pow_zero, Nat.mul_one]; omega

theorem setDig2 {n x y v : ℕ} (hx : x < n) (hy : y < n) : setDig n (x + n * y) 2 v = x + n * v := by
  unfold setDig; rw [dig2 hx hy]; simp only [show 2 - 1 = 1 from rfl, pow_one]
  rw [Nat.mul_comm y n, Nat.mul_comm v n]; omega

def Rep (n W : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ x y, x < n → y < n → (Nat.testBit W (x + n * y) = true ↔ P x y)

theorem rep_maskOf {n : ℕ} (f : ℕ → Bool) (P : ℕ → ℕ → Prop)
    (h : ∀ x y, x < n → y < n → (f (x + n * y) = true ↔ P x y)) : Rep n (maskOf (n ^ 2) f) P := by
  intro x y hx hy
  rw [testBit_maskOf]
  simp only [lt_sq hx hy, decide_true, Bool.true_and]
  exact h x y hx hy

theorem rep_not {n W : ℕ} {P : ℕ → ℕ → Prop} (h : Rep n W P) : Rep n (NOT n W) (fun x y => ¬ P x y) := by
  intro x y hx hy
  unfold NOT
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp only [lt_sq hx hy, decide_true, Bool.true_xor, Bool.not_eq_true']
  rw [← h x y hx hy]; simp

theorem rep_and {n W V : ℕ} {P Q : ℕ → ℕ → Prop} (h1 : Rep n W P) (h2 : Rep n V Q) :
    Rep n (W &&& V) (fun x y => P x y ∧ Q x y) := by
  intro x y hx hy
  rw [Nat.testBit_and, Bool.and_eq_true, h1 x y hx hy, h2 x y hx hy]

theorem rep_or {n W V : ℕ} {P Q : ℕ → ℕ → Prop} (h1 : Rep n W P) (h2 : Rep n V Q) :
    Rep n (W ||| V) (fun x y => P x y ∨ Q x y) := by
  intro x y hx hy
  rw [Nat.testBit_or, Bool.or_eq_true, h1 x y hx hy, h2 x y hx hy]

theorem rep_ex1 {n W : ℕ} {P : ℕ → ℕ → Prop} (h : Rep n W P) :
    Rep n (EX n 1 W) (fun _ y => ∃ v, v < n ∧ P v y) := by
  unfold EX
  apply rep_maskOf
  intro x y hx hy
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, hb⟩
    rw [setDig1 hx] at hb
    exact ⟨v, hv, (h v y hv hy).1 hb⟩
  · rintro ⟨v, hv, hp⟩
    exact ⟨v, hv, by rw [setDig1 hx]; exact (h v y hv hy).2 hp⟩

theorem rep_ex2 {n W : ℕ} {P : ℕ → ℕ → Prop} (h : Rep n W P) :
    Rep n (EX n 2 W) (fun x _ => ∃ v, v < n ∧ P x v) := by
  unfold EX
  apply rep_maskOf
  intro x y hx hy
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, hb⟩
    rw [setDig2 hx hy] at hb
    exact ⟨v, hv, (h x v hx hv).1 hb⟩
  · rintro ⟨v, hv, hp⟩
    exact ⟨v, hv, by rw [setDig2 hx hy]; exact (h x v hx hv).2 hp⟩

theorem rep_congr {n W : ℕ} {P Q : ℕ → ℕ → Prop} (h : Rep n W P)
    (hPQ : ∀ x y, x < n → y < n → (P x y ↔ Q x y)) : Rep n W Q := by
  intro x y hx hy
  rw [h x y hx hy]; exact hPQ x y hx hy

theorem r6 (n : ℕ) : Rep n (maskOf (n ^ 2) fun t => dig n t 1 == dig n t 2) (fun x y => x = y) :=
  rep_maskOf _ _ fun x y hx hy => by rw [dig1 hx, dig2 hx hy]; simp

end PEqualNP.Outside.L_lib_25303_aux

open PEqualNP.Outside.L_lib_25303_aux in
theorem PEqualNP.Outside.L_lib_25303 :
    (∀ n m k : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.ex 2 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.prev 23, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.ex 1 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 2 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.or 7 16, PEqualNP.UniformTemplate.Rule.and 17 9, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.and 18 1, PEqualNP.UniformTemplate.Rule.or 20 21, PEqualNP.UniformTemplate.Rule.or 4 22, PEqualNP.UniformTemplate.Rule.prev 41, PEqualNP.UniformTemplate.Rule.not 24, PEqualNP.UniformTemplate.Rule.ex 1 25, PEqualNP.UniformTemplate.Rule.not 26, PEqualNP.UniformTemplate.Rule.and 6 24, PEqualNP.UniformTemplate.Rule.ex 1 28, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 2 30, PEqualNP.UniformTemplate.Rule.ex 2 31, PEqualNP.UniformTemplate.Rule.not 32, PEqualNP.UniformTemplate.Rule.or 24 33, PEqualNP.UniformTemplate.Rule.and 34 26, PEqualNP.UniformTemplate.Rule.and 1 10, PEqualNP.UniformTemplate.Rule.not 36, PEqualNP.UniformTemplate.Rule.and 24 37, PEqualNP.UniformTemplate.Rule.and 35 36, PEqualNP.UniformTemplate.Rule.or 38 39, PEqualNP.UniformTemplate.Rule.or 4 40]
  let s0 : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
  let s1 : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T (k + 1) (T.map fun _ => 0)
  ∀ S : ℕ → Bool,
    (∀ t : ℕ, t < n ^ 2 → (Nat.testBit (PEqualNP.UniformTemplate.getRel s0 41) t = true ↔ S (PEqualNP.UniformTemplate.dig n t 1) = true)) →
    ∀ t : ℕ, t < n ^ 2 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s1 26) t = true ↔ ∃ u : ℕ, u < n ∧ S u = false) ∧
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s1 29) t = true ↔ S (PEqualNP.UniformTemplate.dig n t 2) = true)) := by
  intro n m k hn
  show ∀ S : ℕ → Bool,
    (∀ t : ℕ, t < n ^ 2 → (Nat.testBit (PEqualNP.UniformTemplate.getRel
      (PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)) 41) t = true ↔
        S (PEqualNP.UniformTemplate.dig n t 1) = true)) →
    ∀ t : ℕ, t < n ^ 2 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel
        (PEqualNP.UniformTemplate.iter n 2 m T (k + 1) (T.map fun _ => 0)) 26) t = true ↔
          ∃ u : ℕ, u < n ∧ S u = false) ∧
      (Nat.testBit (PEqualNP.UniformTemplate.getRel
        (PEqualNP.UniformTemplate.iter n 2 m T (k + 1) (T.map fun _ => 0)) 29) t = true ↔
          S (PEqualNP.UniformTemplate.dig n t 2) = true)
  intro S hS t ht
  rw [iter_succ', g26, g29]
  have q41 : PEqualNP.Outside.L_lib_25303_aux.Rep n (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)) 41) (fun x _ => S x = true) := by
    intro x y hx hy
    rw [hS _ (lt_sq hx hy), dig1 hx]
  have q26 := rep_ex1 (rep_not q41)
  have q29 := rep_ex1 (rep_and (r6 n) q41)
  have hn0 : 0 < n := by omega
  have hy : t / n < n := by
    rw [Nat.div_lt_iff_lt_mul hn0, ← pow_two]; exact ht
  have hx : t % n < n := Nat.mod_lt _ hn0
  have e : t = t % n + n * (t / n) := (Nat.mod_add_div t n).symm
  rw [e, q26 _ _ hx hy, q29 _ _ hx hy, dig2 hx hy]
  constructor
  · constructor
    · rintro ⟨v, hv, h⟩; exact ⟨v, hv, by simpa using h⟩
    · rintro ⟨v, hv, h⟩; exact ⟨v, hv, by simp [h]⟩
  · constructor
    · rintro ⟨v, hv, rfl, h⟩; exact h
    · intro h; exact ⟨t / n, hy, rfl, h⟩
