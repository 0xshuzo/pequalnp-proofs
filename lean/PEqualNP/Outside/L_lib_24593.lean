import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24593

open PEqualNP.UniformTemplate

def myRules : List Rule :=
  [ .E 1 2,
    .E 1 3,
    .E 1 4,
    .E 2 3,
    .E 2 4,
    .E 3 4,
    .and 1 2,
    .and 3 4,
    .and 5 6,
    .and 7 8,
    .and 9 10,
    .not 11
  ]

theorem myRules_wf : WellFormed 4 false myRules = true := by decide

theorem myRules_len : myRules.length ≤ 16 := by decide

theorem testBit_one_of_ne_zero {k : Nat} (hk : k ≠ 0) : (1 : Nat).testBit k = false := by
  cases h : (1 : Nat).testBit k
  · rfl
  · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact absurd h hk

theorem testBit_or_one_shift (acc n' j : Nat) :
    (acc ||| (1 <<< n')).testBit j = (acc.testBit j || decide (j = n')) := by
  rw [Nat.testBit_lor, Nat.testBit_shiftLeft]
  by_cases h : j = n'
  · subst h; simp
  · by_cases hlt : n' ≤ j
    · have h1 : (1 : Nat).testBit (j - n') = false := testBit_one_of_ne_zero (by omega)
      simp [h, hlt, h1]
    · simp [h, hlt]

theorem foldl_or_testBit (l : List Nat) (p : Nat → Bool) (acc v : Nat) :
    (l.foldl (fun a x => if p x then a ||| (1 <<< x) else a) acc).testBit v =
      (acc.testBit v || decide (∃ x ∈ l, p x = true ∧ x = v)) := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hph : p hd = true
    · simp only [hph, ↓reduceIte, testBit_or_one_shift]
      by_cases hv : v = hd
      · subst hv; simp [hph]
      · simp [hv]
    · have hpf : p hd = false := by cases hp : p hd <;> simp_all
      by_cases hv : v = hd
      · subst hv; simp [hpf]
      · simp [hv, hpf]

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  rw [foldl_or_testBit]
  simp only [Nat.zero_testBit, Bool.false_or, List.mem_range]
  by_cases ht : t < N
  · cases hp : p t <;> simp [ht, hp]
  · simp [ht]

theorem iter_myRules_succ (n m k : Nat) (s : List Nat) :
    iter n 4 m myRules (k + 1) s = round n 4 m myRules [] := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (round n 4 m myRules s)

theorem adj_irrefl (m u : Nat) : adj m u u = false := by
  simp [adj]

theorem adj_symm (m u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [bne_comm, Nat.min_comm, Nat.max_comm]

theorem pack4_lt {n a b c d : Nat} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    a + n * (b + n * (c + n * d)) < n ^ 4 := by
  have h1 : c + n * d < n ^ 2 := by
    have : c + n * d < n + n * d := by omega
    have h2 : n + n * d = n * (d + 1) := by ring
    have h3 : n * (d + 1) ≤ n * n := Nat.mul_le_mul_left n hd
    have h4 : n * n = n ^ 2 := by ring
    omega
  have h2 : b + n * (c + n * d) < n ^ 3 := by
    have : b + n * (c + n * d) < n + n * (c + n * d) := by omega
    have e1 : n + n * (c + n * d) = n * ((c + n * d) + 1) := by ring
    have e2 : n * ((c + n * d) + 1) ≤ n * n ^ 2 := Nat.mul_le_mul_left n h1
    have e3 : n * n ^ 2 = n ^ 3 := by ring
    omega
  have h3 : a + n * (b + n * (c + n * d)) < n + n * (b + n * (c + n * d)) := by omega
  have e1 : n + n * (b + n * (c + n * d)) = n * ((b + n * (c + n * d)) + 1) := by ring
  have e2 : n * ((b + n * (c + n * d)) + 1) ≤ n * n ^ 3 := Nat.mul_le_mul_left n h2
  have e3 : n * n ^ 3 = n ^ 4 := by ring
  omega

theorem dig_pack4 {n a b c d : Nat} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    let t := a + n * (b + n * (c + n * d))
    dig n t 1 = a ∧ dig n t 2 = b ∧ dig n t 3 = c ∧ dig n t 4 = d := by
  have hn : 0 < n := by omega
  have hdiv1 : (a + n * (b + n * (c + n * d))) / n = b + n * (c + n * d) := by
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha, Nat.zero_add]
  have hdiv2 : (a + n * (b + n * (c + n * d))) / n ^ 2 = c + n * d := by
    rw [show n ^ 2 = n * n by ring, ← Nat.div_div_eq_div_mul, hdiv1,
      Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
  have hdiv3 : (a + n * (b + n * (c + n * d))) / n ^ 3 = d := by
    rw [show n ^ 3 = n ^ 2 * n by ring, ← Nat.div_div_eq_div_mul, hdiv2,
      Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hc, Nat.zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold dig; simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · unfold dig; simp only [show 2 - 1 = 1 by rfl, pow_one, hdiv1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  · unfold dig; simp only [show 3 - 1 = 2 by rfl, hdiv2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · unfold dig; simp only [show 4 - 1 = 3 by rfl, hdiv3, Nat.mod_eq_of_lt hd]

def isK4 (m a b c d : Nat) : Prop :=
  adj m a b = true ∧ adj m a c = true ∧ adj m a d = true ∧
  adj m b c = true ∧ adj m b d = true ∧ adj m c d = true

theorem answer_myRules_iff {n m : Nat} (hn : 1 ≤ n) :
    answer n 4 m myRules = true ↔
      ¬ ∃ a b c d : Nat, a < n ∧ b < n ∧ c < n ∧ d < n ∧ isK4 m a b c d := by
  have hpos : 0 < myRules.length * n ^ 4 := by
    have hl : myRules.length = 12 := rfl
    rw [hl]
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  obtain ⟨k, hk⟩ : ∃ k, myRules.length * n ^ 4 = k + 1 := ⟨myRules.length * n ^ 4 - 1, by omega⟩
  unfold answer
  rw [hk, iter_myRules_succ]
  simp only [beq_iff_eq]
  have hr12 : getRel (round n 4 m myRules []) myRules.length =
      (2 ^ (n ^ 4) - 1) ^^^
        ((maskOf (n ^ 4) (fun t => adj m (dig n t 2) (dig n t 4)) &&&
          maskOf (n ^ 4) (fun t => adj m (dig n t 3) (dig n t 4))) &&&
        ((maskOf (n ^ 4) (fun t => adj m (dig n t 1) (dig n t 2)) &&&
          maskOf (n ^ 4) (fun t => adj m (dig n t 1) (dig n t 3))) &&&
         (maskOf (n ^ 4) (fun t => adj m (dig n t 1) (dig n t 4)) &&&
          maskOf (n ^ 4) (fun t => adj m (dig n t 2) (dig n t 3))))) := rfl
  rw [hr12]
  constructor
  · intro heq
    rintro ⟨a, b, c, d, ha, hb, hc, hd, h12, h13, h14, h23, h24, h34⟩
    let t := a + n * (b + n * (c + n * d))
    have ht : t < n ^ 4 := pack4_lt ha hb hc hd
    have ⟨hd1, hd2, hd3, hd4⟩ := dig_pack4 ha hb hc hd
    have hbit := congrArg (fun x => x.testBit t) heq
    simp only [t, Nat.testBit_xor, Nat.testBit_and, testBit_maskOf, Nat.testBit_two_pow_sub_one,
      ht, decide_true, Bool.true_and, hd1, hd2, hd3, hd4, h12, h13, h14, h23, h24, h34] at hbit
    exact absurd hbit (by decide)
  · intro hno
    apply Nat.eq_of_testBit_eq
    intro t
    simp only [Nat.testBit_xor, Nat.testBit_and, testBit_maskOf, Nat.testBit_two_pow_sub_one]
    by_cases ht : t < n ^ 4
    · simp only [ht, decide_true, Bool.true_and]
      have hfalse :
          ((adj m (dig n t 2) (dig n t 4) && adj m (dig n t 3) (dig n t 4)) &&
           ((adj m (dig n t 1) (dig n t 2) && adj m (dig n t 1) (dig n t 3)) &&
            (adj m (dig n t 1) (dig n t 4) && adj m (dig n t 2) (dig n t 3)))) = false := by
        cases h : ((adj m (dig n t 2) (dig n t 4) && adj m (dig n t 3) (dig n t 4)) &&
            ((adj m (dig n t 1) (dig n t 2) && adj m (dig n t 1) (dig n t 3)) &&
             (adj m (dig n t 1) (dig n t 4) && adj m (dig n t 2) (dig n t 3))))
        · rfl
        · exfalso
          simp only [Bool.and_eq_true] at h
          have hn0 : 0 < n := by omega
          exact hno ⟨dig n t 1, dig n t 2, dig n t 3, dig n t 4,
            Nat.mod_lt _ hn0, Nat.mod_lt _ hn0, Nat.mod_lt _ hn0, Nat.mod_lt _ hn0,
            h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2, h.1.1, h.1.2⟩
      rw [hfalse]; rfl
    · simp [ht]

def encodeCol : ∀ n : Nat, (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + 3 * encodeCol n (fun i => f i.succ)

theorem encodeCol_lt : ∀ (n : Nat) (f : Fin n → Nat),
    (∀ i, f i < 3) → encodeCol n f < 3 ^ n := by
  intro n
  induction n with
  | zero => intro _ _; simp [encodeCol]
  | succ n ih =>
    intro f hf
    have h0 : f 0 < 3 := hf 0
    have htl : encodeCol n (fun i => f i.succ) < 3 ^ n := ih _ (fun i => hf i.succ)
    unfold encodeCol
    rw [pow_succ']
    omega

theorem dig_encodeCol : ∀ (n : Nat) (f : Fin n → Nat),
    (∀ i, f i < 3) → ∀ i : Fin n, dig 3 (encodeCol n f) (i.val + 1) = f i := by
  intro n
  induction n with
  | zero => intro _ _ i; exact Fin.elim0 i
  | succ n ih =>
    intro f hf i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · unfold encodeCol dig
      simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    · unfold encodeCol dig
      have hdiv : (f 0 + 3 * encodeCol n (fun k => f k.succ)) / 3 ^ (j.val + 1) =
          encodeCol n (fun k => f k.succ) / 3 ^ j.val := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt (hf 0), Nat.zero_add]
      simp only [Fin.val_succ, Nat.add_sub_cancel, hdiv]
      exact ih (fun k => f k.succ) (fun k => hf k.succ) j

theorem threeCol_iff (n m : Nat) :
    threeCol n m = true ↔
      ∃ f : Fin n → Nat, (∀ i, f i < 3) ∧
        ∀ u v : Fin n, adj m u.val v.val = true → f u ≠ f v := by
  unfold threeCol
  simp only [List.any_eq_true, List.mem_range, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨c, _, hc⟩
    refine ⟨fun i => dig 3 c (i.val + 1), fun i => Nat.mod_lt _ (by omega), ?_⟩
    intro u v huv
    rcases hc u.val u.isLt v.val v.isLt with h | h
    · rw [huv] at h; exact absurd h (by decide)
    · exact h
  · rintro ⟨f, hf, hprop⟩
    refine ⟨encodeCol n f, encodeCol_lt n f hf, ?_⟩
    intro u hu v hv
    by_cases huv : adj m u v = true
    · right
      rw [dig_encodeCol n f hf ⟨u, hu⟩, dig_encodeCol n f hf ⟨v, hv⟩]
      exact hprop ⟨u, hu⟩ ⟨v, hv⟩ huv
    · left
      cases h : adj m u v <;> simp_all

def P4Free {n : Nat} (E : Fin n → Fin n → Prop) : Prop :=
  ∀ a b c d : Fin n, a ≠ c → b ≠ d → a ≠ d → E a b → E b c → E c d →
    E a c ∨ E b d ∨ E a d

theorem p4Free_compl {n : Nat} {E : Fin n → Fin n → Prop}
    (hsym : ∀ x y, E x y → E y x) (hpf : P4Free E) :
    P4Free (fun x y => x ≠ y ∧ ¬ E x y) := by
  intro a b c d hac hbd had hab hbc hcd
  by_contra h
  have h1 : E a c := by by_contra hnc; exact h (Or.inl ⟨hac, hnc⟩)
  have h2 : E b d := by by_contra hnb; exact h (Or.inr (Or.inl ⟨hbd, hnb⟩))
  have h3 : E a d := by by_contra hna; exact h (Or.inr (Or.inr ⟨had, hna⟩))
  rcases hpf c a d b hcd.1 hab.1 hbc.1.symm (hsym a c h1) h3 (hsym b d h2) with hc1 | hc2 | hc3
  · exact hcd.2 hc1
  · exact hab.2 hc2
  · exact hbc.2 (hsym c b hc3)

def Reach {n : Nat} (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) (x y : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ E a b) x y

theorem reach_mem_left {n : Nat} {E : Fin n → Fin n → Prop} {S A B : Finset (Fin n)}
    (_hdisj : Disjoint A B) (hun : A ∪ B = S) (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b)
    {x y : Fin n} (hxy : Reach E S x y) : x ∈ A → y ∈ A := by
  induction hxy with
  | refl => exact id
  | tail _ hstep ih =>
    intro hx
    have h1 := ih hx
    have h2 : _ ∈ A ∪ B := hun.symm ▸ hstep.2.1
    rcases Finset.mem_union.mp h2 with hA | hB
    · exact hA
    · exact absurd hstep.2.2 (hno _ h1 _ hB)

theorem reach_mem_left_rev {n : Nat} {E : Fin n → Fin n → Prop} {S A B : Finset (Fin n)}
    (hsym : ∀ x y, E x y → E y x)
    (_hdisj : Disjoint A B) (hun : A ∪ B = S) (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b)
    {x y : Fin n} (hxy : Reach E S x y) : y ∈ A → x ∈ A := by
  induction hxy with
  | refl => exact id
  | tail _ hstep ih =>
    intro hy
    apply ih
    have h1 : _ ∈ A ∪ B := hun.symm ▸ hstep.1
    rcases Finset.mem_union.mp h1 with hA | hB
    · exact hA
    · exact absurd (hsym _ _ hstep.2.2) (hno _ hy _ hB)

theorem propagate_adj {n : Nat} {E : Fin n → Fin n → Prop}
    (hsym : ∀ x y, E x y → E y x) (hpf : P4Free E)
    {S A B : Finset (Fin n)} {v b : Fin n}
    (hv : v ∉ S) (hdisj : Disjoint A B) (hun : A ∪ B = S)
    (hno : ∀ a ∈ A, ∀ b' ∈ B, ¬ E a b')
    (hb : b ∈ B) (hvb : E v b)
    {x y : Fin n} (hxA : x ∈ A) (hvx : E v x) (hxy : Reach E S x y) :
    E v y := by
  induction hxy with
  | refl => exact hvx
  | @tail u w _ hstep ih =>
    have hvu : E v u := ih
    have huA : u ∈ A := reach_mem_left hdisj hun hno ‹Reach E S x u› hxA
    have hwA : w ∈ A := by
      have hwS : w ∈ A ∪ B := hun.symm ▸ hstep.2.1
      rcases Finset.mem_union.mp hwS with hA | hB
      · exact hA
      · exact absurd hstep.2.2 (hno u huA w hB)
    by_contra hnv
    have hwu : E w u := hsym u w hstep.2.2
    have huv : E u v := hsym v u hvu
    have hw_ne_v : w ≠ v := fun h => hv (h ▸ hstep.2.1)
    have hu_ne_b : u ≠ b := fun h => Finset.disjoint_left.mp hdisj huA (h ▸ hb)
    have hw_ne_b : w ≠ b := fun h => Finset.disjoint_left.mp hdisj hwA (h ▸ hb)
    rcases hpf w u v b hw_ne_v hu_ne_b hw_ne_b hwu huv hvb with h1 | h2 | h3
    · exact hnv (hsym w v h1)
    · exact hno u huA b hb h2
    · exact hno w hwA b hb h3

theorem seinsche_step {n : Nat} {E : Fin n → Fin n → Prop}
    (hsym : ∀ x y, E x y → E y x) (hpf : P4Free E)
    {S' A B : Finset (Fin n)} {v : Fin n} (hv : v ∉ S')
    (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B) (hun : A ∪ B = S')
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b) :
    ∃ S1 S2 : Finset (Fin n), S1.Nonempty ∧ S2.Nonempty ∧ Disjoint S1 S2 ∧
      S1 ∪ S2 = insert v S' ∧
      ((∀ x ∈ S1, ∀ y ∈ S2, ¬ E x y) ∨ (∀ x ∈ S1, ∀ y ∈ S2, E x y)) := by
  open Classical in
  let X : Finset (Fin n) := S'.filter (fun x => ∃ a ∈ S', E v a ∧ Reach E S' a x)
  let Y : Finset (Fin n) := S' \ X
  by_cases hY : Y.Nonempty
  · refine ⟨insert v X, Y, Finset.insert_nonempty v X, hY, ?_, ?_, Or.inl ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx hy
      have ⟨hyS, hyX⟩ := Finset.mem_sdiff.mp hy
      rcases Finset.mem_insert.mp hx with rfl | hxX
      · exact hv hyS
      · exact hyX hxX
    · ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, X, Y, Finset.mem_filter]
      constructor
      · rintro ((rfl | ⟨hx, _⟩) | ⟨hx, _⟩)
        · exact Or.inl rfl
        · exact Or.inr hx
        · exact Or.inr hx
      · rintro (rfl | hx)
        · exact Or.inl (Or.inl rfl)
        · by_cases h : ∃ a ∈ S', E v a ∧ Reach E S' a x
          · exact Or.inl (Or.inr ⟨hx, h⟩)
          · exact Or.inr ⟨hx, fun h' => h h'.2⟩
    · intro x hx y hy hxy
      have ⟨hyS, hyX⟩ := Finset.mem_sdiff.mp hy
      rcases Finset.mem_insert.mp hx with rfl | hxX
      · exact hyX (Finset.mem_filter.mpr ⟨hyS, y, hyS, hxy, Relation.ReflTransGen.refl⟩)
      · have ⟨hxS, a, haS, hva, hax⟩ := Finset.mem_filter.mp hxX
        exact hyX (Finset.mem_filter.mpr ⟨hyS, a, haS, hva,
          Relation.ReflTransGen.tail hax ⟨hxS, hyS, hxy⟩⟩)
  · have hX_all : ∀ x ∈ S', ∃ a ∈ S', E v a ∧ Reach E S' a x := by
      intro x hxS
      have hxX : x ∈ X := by
        by_contra hnx
        exact hY ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hnx⟩⟩
      exact (Finset.mem_filter.mp hxX).2
    obtain ⟨a0, ha0⟩ := hA
    obtain ⟨b0, hb0⟩ := hB
    have ha0S : a0 ∈ S' := hun ▸ Finset.mem_union_left B ha0
    have hb0S : b0 ∈ S' := hun ▸ Finset.mem_union_right A hb0
    obtain ⟨a, haS, hva, haa0⟩ := hX_all a0 ha0S
    obtain ⟨b, hbS, hvb, hbb0⟩ := hX_all b0 hb0S
    have haA : a ∈ A := reach_mem_left_rev hsym hdisj hun hno haa0 ha0
    have hdisj' : Disjoint B A := hdisj.symm
    have hun' : B ∪ A = S' := by rw [Finset.union_comm]; exact hun
    have hno' : ∀ b' ∈ B, ∀ a' ∈ A, ¬ E b' a' := fun b' hb' a' ha' h => hno a' ha' b' hb' (hsym b' a' h)
    have hbB : b ∈ B := reach_mem_left_rev hsym hdisj' hun' hno' hbb0 hb0
    have hall : ∀ x ∈ S', E v x := by
      intro x hxS
      obtain ⟨c, hcS, hvc, hcx⟩ := hX_all x hxS
      rcases Finset.mem_union.mp (hun.symm ▸ hxS) with hxA | hxB
      · have hcA : c ∈ A := reach_mem_left_rev hsym hdisj hun hno hcx hxA
        exact propagate_adj hsym hpf hv hdisj hun hno hbB hvb hcA hvc hcx
      · have hcB : c ∈ B := reach_mem_left_rev hsym hdisj' hun' hno' hcx hxB
        exact propagate_adj hsym hpf hv hdisj' hun' hno' haA hva hcB hvc hcx
    have hS'ne : S'.Nonempty := ⟨a0, ha0S⟩
    refine ⟨{v}, S', Finset.singleton_nonempty v, hS'ne, ?_, ?_, Or.inr ?_⟩
    · rw [Finset.disjoint_singleton_left]; exact hv
    · ext x; simp
    · intro x hx y hy
      rw [Finset.mem_singleton.mp hx]
      exact hall y hy

theorem seinsche_decomp {n : Nat} {E : Fin n → Fin n → Prop}
    (hsym : ∀ x y, E x y → E y x) (_hirr : ∀ x, ¬ E x x) (hpf : P4Free E) :
    ∀ (k : Nat) (S : Finset (Fin n)), S.card = k → 2 ≤ k →
      ∃ S1 S2 : Finset (Fin n), S1.Nonempty ∧ S2.Nonempty ∧ Disjoint S1 S2 ∧
        S1 ∪ S2 = S ∧
        ((∀ x ∈ S1, ∀ y ∈ S2, ¬ E x y) ∨ (∀ x ∈ S1, ∀ y ∈ S2, E x y)) := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro S hcard hge
    by_cases hk2 : k = 1
    · subst hk2
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      refine ⟨{u}, {v}, Finset.singleton_nonempty u, Finset.singleton_nonempty v,
        Finset.disjoint_singleton.mpr huv, by ext x; simp, ?_⟩
      by_cases he : E u v
      · right; intro x hx y hy; rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact he
      · left; intro x hx y hy; rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact he
    · have hkge : 2 ≤ k := by omega
      obtain ⟨v, hvS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      let S' := S.erase v
      have hcard' : S'.card = k := by rw [Finset.card_erase_of_mem hvS, hcard]; omega
      obtain ⟨A, B, hA, hB, hdisj, hun, hsep⟩ := ih S' hcard' hkge
      have hv_not : v ∉ S' := Finset.notMem_erase v S
      have hins : insert v S' = S := Finset.insert_erase hvS
      rcases hsep with hno | hall
      · obtain ⟨S1, S2, h1, h2, hd, hu, hs⟩ := seinsche_step hsym hpf hv_not hA hB hdisj hun hno
        exact ⟨S1, S2, h1, h2, hd, hu.trans hins, hs⟩
      · let Ec : Fin n → Fin n → Prop := fun x y => x ≠ y ∧ ¬ E x y
        have hsym_c : ∀ x y, Ec x y → Ec y x := fun x y h => ⟨h.1.symm, fun he => h.2 (hsym y x he)⟩
        have hpf_c : P4Free Ec := p4Free_compl hsym hpf
        have hno_c : ∀ a ∈ A, ∀ b ∈ B, ¬ Ec a b := fun a ha b hb hc => hc.2 (hall a ha b hb)
        obtain ⟨S1, S2, h1, h2, hd, hu, hs⟩ := seinsche_step hsym_c hpf_c hv_not hA hB hdisj hun hno_c
        refine ⟨S1, S2, h1, h2, hd, hu.trans hins, ?_⟩
        rcases hs with hno' | hall'
        · right
          intro x hx y hy
          have hxy : x ≠ y := fun heq => Finset.disjoint_left.mp hd hx (heq ▸ hy)
          by_contra hne
          exact hno' x hx y hy ⟨hxy, hne⟩
        · left
          intro x hx y hy
          exact (hall' x hx y hy).2

def IsClique {n : Nat} (E : Fin n → Fin n → Prop) (C : Finset (Fin n)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → E x y

theorem cograph_colorable {n : Nat} {E : Fin n → Fin n → Prop}
    (hsym : ∀ x y, E x y → E y x) (hirr : ∀ x, ¬ E x x) (hpf : P4Free E) :
    ∀ (m : Nat) (S : Finset (Fin n)), S.card ≤ m → ∀ k : Nat,
      (∀ C : Finset (Fin n), C ⊆ S → IsClique E C → C.card ≤ k) →
      ∃ f : Fin n → Nat, (∀ x ∈ S, f x < k) ∧ (∀ x ∈ S, ∀ y ∈ S, E x y → f x ≠ f y) := by
  intro m
  induction m with
  | zero =>
    intro S hle k _
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hle)
    subst hS
    exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
  | succ m ih =>
    intro S hle k hcl
    by_cases hlt : S.card ≤ m
    · exact ih S hlt k hcl
    · have hcard : S.card = m + 1 := by omega
      by_cases hm0 : m = 0
      · subst hm0
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
        have hk1 : 1 ≤ k := by
          have := hcl {v} (Finset.Subset.refl _) (fun x hx y hy hxy =>
            absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy)
          simpa using this
        refine ⟨fun _ => 0, fun _ _ => by dsimp only; omega, fun x hx y hy hxy => ?_⟩
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
        exact absurd hxy (hirr v)
      · have hge : 2 ≤ m + 1 := by omega
        obtain ⟨S1, S2, h1, h2, hdisj, hun, hsep⟩ := seinsche_decomp hsym hirr hpf (m + 1) S hcard hge
        have hsub1 : S1 ⊆ S := hun ▸ Finset.subset_union_left
        have hsub2 : S2 ⊆ S := hun ▸ Finset.subset_union_right
        have hsum : S1.card + S2.card = m + 1 := by rw [← Finset.card_union_of_disjoint hdisj, hun, hcard]
        have hc1_pos : 0 < S1.card := Finset.card_pos.mpr h1
        have hc2_pos : 0 < S2.card := Finset.card_pos.mpr h2
        have hle1 : S1.card ≤ m := by omega
        have hle2 : S2.card ≤ m := by omega
        rcases hsep with hno | hall
        · obtain ⟨f1, hf1_lt, hf1_p⟩ := ih S1 hle1 k (fun C hC => hcl C (hC.trans hsub1))
          obtain ⟨f2, hf2_lt, hf2_p⟩ := ih S2 hle2 k (fun C hC => hcl C (hC.trans hsub2))
          refine ⟨fun x => if x ∈ S1 then f1 x else f2 x, ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_union.mp (hun.symm ▸ hx) with hx1 | hx2
            · simp [hx1, hf1_lt x hx1]
            · have hnx1 : x ∉ S1 := Finset.disjoint_right.mp hdisj hx2
              simp [hnx1, hf2_lt x hx2]
          · intro x hx y hy hxy
            rcases Finset.mem_union.mp (hun.symm ▸ hx) with hx1 | hx2 <;>
              rcases Finset.mem_union.mp (hun.symm ▸ hy) with hy1 | hy2
            · simp [hx1, hy1]; exact hf1_p x hx1 y hy1 hxy
            · exact absurd hxy (hno x hx1 y hy2)
            · exact absurd (hsym x y hxy) (hno y hy1 x hx2)
            · have hnx1 : x ∉ S1 := Finset.disjoint_right.mp hdisj hx2
              have hny1 : y ∉ S1 := Finset.disjoint_right.mp hdisj hy2
              simp [hnx1, hny1]; exact hf2_p x hx2 y hy2 hxy
        · open Classical in
          let cliques1 : Finset (Finset (Fin n)) := S1.powerset.filter (IsClique E)
          have hcl1_ne : cliques1.Nonempty :=
            ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S1, fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
          obtain ⟨C1, hC1_mem, hC1_max⟩ := Finset.exists_max_image cliques1 Finset.card hcl1_ne
          have ⟨hC1_ps, hC1_cl⟩ := Finset.mem_filter.mp hC1_mem
          have hC1_sub : C1 ⊆ S1 := Finset.mem_powerset.mp hC1_ps
          let w1 : Nat := C1.card
          have hw1_le : w1 ≤ k := hcl C1 (hC1_sub.trans hsub1) hC1_cl
          have hS1_cl : ∀ C : Finset (Fin n), C ⊆ S1 → IsClique E C → C.card ≤ w1 := by
            intro C hC hCcl
            exact hC1_max C (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC, hCcl⟩)
          have hS2_cl : ∀ C : Finset (Fin n), C ⊆ S2 → IsClique E C → C.card ≤ k - w1 := by
            intro C hC hCcl
            have hdisjC : Disjoint C1 C := Disjoint.mono hC1_sub hC hdisj
            have hU_cl : IsClique E (C1 ∪ C) := by
              intro x hx y hy hxy
              rcases Finset.mem_union.mp hx with hx1 | hx2 <;>
                rcases Finset.mem_union.mp hy with hy1 | hy2
              · exact hC1_cl x hx1 y hy1 hxy
              · exact hall x (hC1_sub hx1) y (hC hy2)
              · exact hsym y x (hall y (hC1_sub hy1) x (hC hx2))
              · exact hCcl x hx2 y hy2 hxy
            have hU_sub : C1 ∪ C ⊆ S := Finset.union_subset (hC1_sub.trans hsub1) (hC.trans hsub2)
            have hU_le := hcl (C1 ∪ C) hU_sub hU_cl
            rw [Finset.card_union_of_disjoint hdisjC] at hU_le
            omega
          obtain ⟨f1, hf1_lt, hf1_p⟩ := ih S1 hle1 w1 hS1_cl
          obtain ⟨f2, hf2_lt, hf2_p⟩ := ih S2 hle2 (k - w1) hS2_cl
          refine ⟨fun x => if x ∈ S1 then f1 x else w1 + f2 x, ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_union.mp (hun.symm ▸ hx) with hx1 | hx2
            · simp only [hx1, ↓reduceIte]; have := hf1_lt x hx1; omega
            · have hnx1 : x ∉ S1 := Finset.disjoint_right.mp hdisj hx2
              simp only [hnx1, ↓reduceIte]; have := hf2_lt x hx2; omega
          · intro x hx y hy hxy
            rcases Finset.mem_union.mp (hun.symm ▸ hx) with hx1 | hx2 <;>
              rcases Finset.mem_union.mp (hun.symm ▸ hy) with hy1 | hy2
            · simp only [hx1, hy1, ↓reduceIte]; exact hf1_p x hx1 y hy1 hxy
            · have hny1 : y ∉ S1 := Finset.disjoint_right.mp hdisj hy2
              simp only [hx1, hny1, ↓reduceIte]; have := hf1_lt x hx1; omega
            · have hnx1 : x ∉ S1 := Finset.disjoint_right.mp hdisj hx2
              simp only [hnx1, hy1, ↓reduceIte]; have := hf1_lt y hy1; omega
            · have hnx1 : x ∉ S1 := Finset.disjoint_right.mp hdisj hx2
              have hny1 : y ∉ S1 := Finset.disjoint_right.mp hdisj hy2
              simp only [hnx1, hny1, ↓reduceIte]
              intro heq; exact hf2_p x hx2 y hy2 hxy (by omega)

theorem card_ge_four_exists_four {α : Type} [DecidableEq α] {C : Finset α} (h : 4 ≤ C.card) :
    ∃ a b c d : α, a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  let C1 := C.erase a
  have h1 : 3 ≤ C1.card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < C1.card)
  let C2 := C1.erase b
  have h2 : 2 ≤ C2.card := by rw [Finset.card_erase_of_mem hb]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < C2.card)
  let C3 := C2.erase c
  have h3 : 1 ≤ C3.card := by rw [Finset.card_erase_of_mem hc]; omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < C3.card)
  have ⟨hdc, hd2⟩ := Finset.mem_erase.mp hd
  have ⟨hdb, hd1⟩ := Finset.mem_erase.mp hd2
  have ⟨hda, hdC⟩ := Finset.mem_erase.mp hd1
  have ⟨hcb, hc1⟩ := Finset.mem_erase.mp hc
  have ⟨hca, hcC⟩ := Finset.mem_erase.mp hc1
  have ⟨hba, hbC⟩ := Finset.mem_erase.mp hb
  exact ⟨a, b, c, d, ha, hbC, hcC, hdC, hba.symm, hca.symm, hda.symm, hcb.symm, hdb.symm, hdc.symm⟩

theorem main_eq (n m : Nat) (hn : 1 ≤ n)
    (hp4 : ∀ a b c d : ℕ, a < n → b < n → c < n → d < n → a ≠ c → b ≠ d → a ≠ d →
      adj m a b = true → adj m b c = true → adj m c d = true →
      (adj m a c = true ∨ adj m b d = true ∨ adj m a d = true)) :
    answer n 4 m myRules = threeCol n m := by
  apply Bool.eq_iff_iff.mpr
  rw [answer_myRules_iff hn, threeCol_iff n m]
  let E : Fin n → Fin n → Prop := fun u v => adj m u.val v.val = true
  have hsym : ∀ u v, E u v → E v u := fun u v h => by dsimp only [E]; rw [adj_symm]; exact h
  have hirr : ∀ u, ¬ E u u := fun u h => by dsimp only [E] at h; rw [adj_irrefl] at h; exact absurd h (by decide)
  have hpf : P4Free E := by
    intro a b c d hac hbd had hab hbc hcd
    exact hp4 a.val b.val c.val d.val a.isLt b.isLt c.isLt d.isLt
      (fun h => hac (Fin.ext h)) (fun h => hbd (Fin.ext h)) (fun h => had (Fin.ext h))
      hab hbc hcd
  constructor
  · intro hnoK4
    have hcl : ∀ C : Finset (Fin n), C ⊆ Finset.univ → IsClique E C → C.card ≤ 3 := by
      intro C _ hCcl
      by_contra hgt
      have h4 : 4 ≤ C.card := by omega
      obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩ := card_ge_four_exists_four h4
      exact hnoK4 ⟨a.val, b.val, c.val, d.val, a.isLt, b.isLt, c.isLt, d.isLt,
        hCcl a ha b hb hab, hCcl a ha c hc hac, hCcl a ha d hd had,
        hCcl b hb c hc hbc, hCcl b hb d hd hbd, hCcl c hc d hd hcd⟩
    obtain ⟨f, hflt, hfprop⟩ := cograph_colorable hsym hirr hpf n Finset.univ (by simp) 3 hcl
    exact ⟨f, fun i => hflt i (Finset.mem_univ i),
      fun u v huv => hfprop u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩
  · rintro ⟨f, hflt, hfprop⟩ ⟨a, b, c, d, ha, hb, hc, hd, h12, h13, h14, h23, h24, h34⟩
    have n12 := hfprop ⟨a, ha⟩ ⟨b, hb⟩ h12
    have n13 := hfprop ⟨a, ha⟩ ⟨c, hc⟩ h13
    have n14 := hfprop ⟨a, ha⟩ ⟨d, hd⟩ h14
    have n23 := hfprop ⟨b, hb⟩ ⟨c, hc⟩ h23
    have n24 := hfprop ⟨b, hb⟩ ⟨d, hd⟩ h24
    have n34 := hfprop ⟨c, hc⟩ ⟨d, hd⟩ h34
    have fa := hflt ⟨a, ha⟩
    have fb := hflt ⟨b, hb⟩
    have fc := hflt ⟨c, hc⟩
    have fd := hflt ⟨d, hd⟩
    omega

end PEqualNP.Outside.L_lib_24593

theorem PEqualNP.Outside.L_lib_24593 : (
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed 4 false rules = true ∧ rules.length ≤ 16 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (∀ a b c d : ℕ, a < n → b < n → c < n → d < n → a ≠ c → b ≠ d → a ≠ d →
        PEqualNP.UniformTemplate.adj m a b = true → PEqualNP.UniformTemplate.adj m b c = true → PEqualNP.UniformTemplate.adj m c d = true →
        (PEqualNP.UniformTemplate.adj m a c = true ∨ PEqualNP.UniformTemplate.adj m b d = true ∨ PEqualNP.UniformTemplate.adj m a d = true)) →
      PEqualNP.UniformTemplate.answer n 4 m rules = PEqualNP.UniformTemplate.threeCol n m
  ) := by
  exact ⟨PEqualNP.Outside.L_lib_24593.myRules,
    PEqualNP.Outside.L_lib_24593.myRules_wf,
    PEqualNP.Outside.L_lib_24593.myRules_len,
    PEqualNP.Outside.L_lib_24593.main_eq⟩
