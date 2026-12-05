import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24594

open PEqualNP.UniformTemplate

abbrev Pred := ℕ → ℕ → ℕ → Bool

def Rep (n w : ℕ) (f : Pred) : Prop :=
  ∀ t, w.testBit t = (decide (t < n ^ 3) && f (dig n t 1) (dig n t 2) (dig n t 3))

def get (l : List Pred) (i : ℕ) : Pred := l.getD (i - 1) (fun _ _ _ => false)

def sel (a x y z : ℕ) : ℕ := if a = 1 then x else if a = 2 then y else z

def evalP (n m : ℕ) (prv cur : List Pred) : Rule → Pred
  | .E a b => fun x y z => adj m (sel a x y z) (sel b x y z)
  | .eq a b => fun x y z => sel a x y z == sel b x y z
  | .lt a b => fun x y z => decide (sel a x y z < sel b x y z)
  | .and i k => fun x y z => get cur i x y z && get cur k x y z
  | .or i k => fun x y z => get cur i x y z || get cur k x y z
  | .not i => fun x y z => !(get cur i x y z)
  | .ex a i => fun x y z => (List.range n).any fun v =>
      if a = 1 then get cur i v y z else if a = 2 then get cur i x v z else get cur i x y v
  | .prev i => get prv i

def isVar (a : ℕ) : Prop := a = 1 ∨ a = 2 ∨ a = 3

def okR : Rule → Prop
  | .E a b => isVar a ∧ isVar b
  | .eq a b => isVar a ∧ isVar b
  | .lt a b => isVar a ∧ isVar b
  | .ex a _ => isVar a
  | _ => True

lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · rw [if_pos hp, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h : N = t
      · subst h; simp [hp]
      · have : (t < N + 1) ↔ (t < N) := by omega
        simp [h, this]
    · rw [if_neg hp, ih]
      by_cases h : N = t
      · subst h; simp [hp]
      · have : (t < N + 1) ↔ (t < N) := by omega
        simp [this]

lemma dig_enc (n x y z : ℕ) (hx : x < n) (hy : y < n) (hz : z < n) :
    dig n (x + n * (y + n * z)) 1 = x ∧ dig n (x + n * (y + n * z)) 2 = y ∧
    dig n (x + n * (y + n * z)) 3 = z ∧ x + n * (y + n * z) < n ^ 3 := by
  have hn : 0 < n := by omega
  have h1 : (x + n * (y + n * z)) / n = y + n * z := by
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, Nat.zero_add]
  have h2 : (y + n * z) / n = z := by
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hy, Nat.zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [dig, Nat.mod_eq_of_lt hx]
  · simp [dig, h1, Nat.mod_eq_of_lt hy]
  · have : n ^ (3 - 1) = n * n := by ring
    unfold dig
    rw [this, ← Nat.div_div_eq_div_mul, h1, h2, Nat.mod_eq_of_lt hz]
  · have a : y + n * z + 1 ≤ n * n := by
      have : n * (z + 1) ≤ n * n := Nat.mul_le_mul_left _ hz
      rw [Nat.mul_add] at this
      omega
    have b : n * (y + n * z + 1) ≤ n * (n * n) := Nat.mul_le_mul_left _ a
    have c : n ^ 3 = n * (n * n) := by ring
    rw [Nat.mul_add n (y + n * z) 1] at b
    omega

lemma dec_enc (n t : ℕ) (ht : t < n ^ 3) :
    ∃ x y z, x < n ∧ y < n ∧ z < n ∧ t = x + n * (y + n * z) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  refine ⟨t % n, t / n % n, t / n / n, Nat.mod_lt _ hn, Nat.mod_lt _ hn, ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hn hn)]
    have c : n ^ 3 = n * (n * n) := by ring
    omega
  · rw [Nat.mod_add_div (t / n) n, Nat.mod_add_div]

lemma rep_eval (n m : ℕ) (prv cur : List ℕ) (prvP curP : List Pred)
    (hp : ∀ i, Rep n (getRel prv i) (get prvP i))
    (hc : ∀ i, Rep n (getRel cur i) (get curP i)) (rl : Rule) (hok : okR rl) :
    Rep n (evalRule n 3 m prv cur rl) (evalP n m prvP curP rl) := by
  have hsel : ∀ a t, isVar a → dig n t a = sel a (dig n t 1) (dig n t 2) (dig n t 3) := by
    intro a t ha
    rcases ha with rfl | rfl | rfl <;> simp [sel]
  intro t
  cases rl with
  | E a b =>
    simp only [evalRule, evalP, testBit_maskOf]
    rw [← hsel a t hok.1, ← hsel b t hok.2]
  | eq a b =>
    simp only [evalRule, evalP, testBit_maskOf]
    rw [← hsel a t hok.1, ← hsel b t hok.2]
  | lt a b =>
    simp only [evalRule, evalP, testBit_maskOf]
    rw [← hsel a t hok.1, ← hsel b t hok.2]
  | and i k =>
    simp only [evalRule, evalP, Nat.testBit_and, hc i t, hc k t]
    cases decide (t < n ^ 3) <;> simp
  | or i k =>
    simp only [evalRule, evalP, Nat.testBit_or, hc i t, hc k t]
    cases decide (t < n ^ 3) <;> simp
  | not i =>
    simp only [evalRule, evalP, Nat.testBit_xor, hc i t, Nat.testBit_two_pow_sub_one]
    cases decide (t < n ^ 3) <;> simp
  | prev i =>
    exact hp i t
  | ex a i =>
    simp only [evalRule, evalP, testBit_maskOf]
    by_cases ht : t < n ^ 3
    swap
    · simp [ht]
    congr 1
    obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := dec_enc n t ht
    obtain ⟨d1, d2, d3, -⟩ := dig_enc n x y z hx hy hz
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range]
    apply exists_congr
    intro v
    apply and_congr_right
    intro hv
    have key : (getRel cur i).testBit (setDig n (x + n * (y + n * z)) a v) =
        (if a = 1 then get curP i v (dig n (x + n * (y + n * z)) 2) (dig n (x + n * (y + n * z)) 3)
        else if a = 2 then get curP i (dig n (x + n * (y + n * z)) 1) v (dig n (x + n * (y + n * z)) 3)
        else get curP i (dig n (x + n * (y + n * z)) 1) (dig n (x + n * (y + n * z)) 2) v) := by
      rcases hok with rfl | rfl | rfl
      · have e : setDig n (x + n * (y + n * z)) 1 v = v + n * (y + n * z) := by
          unfold setDig
          rw [d1]
          simp only [Nat.sub_self, pow_zero, Nat.mul_one]
          omega
        obtain ⟨e1, e2, e3, e4⟩ := dig_enc n v y z hv hy hz
        rw [e, hc i, e1, e2, e3, d2, d3]
        simp [e4]
      · have e : setDig n (x + n * (y + n * z)) 2 v = x + n * (v + n * z) := by
          unfold setDig
          rw [d2]
          have p1 : n ^ (2 - 1) = n := by simp
          rw [p1]
          have : x + n * (y + n * z) = (x + n * (n * z)) + y * n := by ring
          rw [this, Nat.add_sub_cancel]
          ring
        obtain ⟨e1, e2, e3, e4⟩ := dig_enc n x v z hx hv hz
        rw [e, hc i, e1, e2, e3, d1, d3]
        simp [e4]
      · have e : setDig n (x + n * (y + n * z)) 3 v = x + n * (y + n * v) := by
          unfold setDig
          rw [d3]
          have p1 : n ^ (3 - 1) = n * n := by ring
          rw [p1]
          have : x + n * (y + n * z) = (x + n * y) + z * (n * n) := by ring
          rw [this, Nat.add_sub_cancel]
          ring
        obtain ⟨e1, e2, e3, e4⟩ := dig_enc n x y v hx hy hv
        rw [e, hc i, e1, e2, e3, d1, d2]
        simp [e4]
    rw [key]

lemma forall2_get (n : ℕ) (l : List ℕ) (lP : List Pred) (h : List.Forall₂ (Rep n) l lP) :
    ∀ i, Rep n (getRel l i) (get lP i) := by
  have key : ∀ j, Rep n (l.getD j 0) (lP.getD j (fun _ _ _ => false)) := by
    induction h with
    | nil =>
      intro j t
      simp
    | cons hab _ ih =>
      intro j
      cases j with
      | zero => simpa using hab
      | succ j => simpa using ih j
  intro i
  exact key (i - 1)

def roundP (n m : ℕ) (rules : List Rule) (prv : List Pred) : List Pred :=
  rules.foldl (fun cur rl => cur ++ [evalP n m prv cur rl]) []

lemma rep_round (n m : ℕ) (prv : List ℕ) (prvP : List Pred)
    (hp : List.Forall₂ (Rep n) prv prvP) (rules : List Rule) (hok : ∀ rl ∈ rules, okR rl) :
    List.Forall₂ (Rep n) (round n 3 m rules prv) (roundP n m rules prvP) := by
  have key : ∀ (rs : List Rule), (∀ rl ∈ rs, okR rl) → ∀ (cur : List ℕ) (curP : List Pred),
      List.Forall₂ (Rep n) cur curP →
      List.Forall₂ (Rep n) (rs.foldl (fun cur rl => cur ++ [evalRule n 3 m prv cur rl]) cur)
        (rs.foldl (fun cur rl => cur ++ [evalP n m prvP cur rl]) curP) := by
    intro rs
    induction rs with
    | nil => intro _ cur curP h; simpa using h
    | cons a rs ih =>
      intro hk cur curP h
      simp only [List.foldl_cons]
      apply ih (fun rl hrl => hk rl (List.mem_cons_of_mem _ hrl))
      apply List.rel_append h
      exact List.Forall₂.cons (rep_eval n m prv cur prvP curP (forall2_get n _ _ hp)
        (forall2_get n _ _ h) a (hk a List.mem_cons_self)) List.Forall₂.nil
  exact key rules hok [] [] List.Forall₂.nil

def T : List Rule :=
  [.prev 24, .eq 1 2, .eq 1 3, .and 2 1, .ex 1 4, .and 3 1, .ex 1 6, .not 5, .E 1 2, .and 9 8,
   .not 7, .E 1 3, .and 12 11, .lt 2 3, .and 14 10, .ex 2 15, .and 13 16, .lt 3 2, .and 18 17,
   .ex 3 19, .and 10 20, .ex 2 21, .not 22, .or 1 23, .not 24, .and 2 25, .ex 1 26, .not 9,
   .and 27 28, .lt 2 1, .and 30 29, .ex 2 31, .not 32, .and 25 33, .and 2 34, .ex 1 35,
   .and 30 36, .ex 2 37, .and 34 38, .and 2 39, .ex 1 40, .and 30 41, .ex 2 42, .and 34 43,
   .and 2 44, .ex 1 45, .and 30 46, .ex 2 47, .and 34 48, .ex 1 49, .not 50]

def Out (m : ℕ) (f : ℕ → Bool) (x v : ℕ) : Prop := adj m x v = true ∧ f v = false

instance (m : ℕ) (f : ℕ → Bool) (x : ℕ) : DecidablePred (Out m f x) :=
  fun v => by unfold Out; infer_instance

def Three (n m : ℕ) (f : ℕ → Bool) (x : ℕ) : Prop :=
  ∃ u < n, Out m f x u ∧ ∃ w < n, w < u ∧ Out m f x w ∧ ∃ v < n, v < w ∧ Out m f x v

open Classical in
noncomputable def step (n m : ℕ) (f : ℕ → Bool) : ℕ → Bool :=
  fun x => f x || decide (¬ Three n m f x)

def Leader (n m : ℕ) (g : ℕ → Bool) (x : ℕ) : Prop :=
  g x = false ∧ ¬ ∃ v < n, v < x ∧ g v = false ∧ adj m x v = false

def Chain (n : ℕ) (L : ℕ → Prop) : ℕ → ℕ → Prop
  | 0, x => L x
  | j + 1, x => L x ∧ ∃ v < n, v < x ∧ Chain n L j v

lemma exv (n y : ℕ) (hy : y < n) (P : ℕ → Prop) : (∃ v < n, v = y ∧ P v) ↔ P y := by
  constructor
  · rintro ⟨v, _, rfl, h⟩; exact h
  · intro h; exact ⟨y, hy, rfl, h⟩

def refsB (i : ℕ) : Rule → Bool
  | .and a b => decide (1 ≤ a ∧ a ≤ i ∧ 1 ≤ b ∧ b ≤ i)
  | .or a b => decide (1 ≤ a ∧ a ≤ i ∧ 1 ≤ b ∧ b ≤ i)
  | .not a => decide (1 ≤ a ∧ a ≤ i)
  | .ex _ a => decide (1 ≤ a ∧ a ≤ i)
  | _ => true

lemma foldl_prefix (n m : ℕ) (prv : List Pred) (l : List Rule) (cur : List Pred) :
    ∃ s : List Pred, l.foldl (fun cur rl => cur ++ [evalP n m prv cur rl]) cur = cur ++ s ∧
      s.length = l.length := by
  induction l generalizing cur with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons a l ih =>
    obtain ⟨s, hs, hl⟩ := ih (cur ++ [evalP n m prv cur a])
    refine ⟨evalP n m prv cur a :: s, ?_, by simp [hl]⟩
    rw [List.foldl_cons, hs, List.append_assoc]
    rfl

lemma get_append (l s : List Pred) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ l.length) :
    get (l ++ s) i = get l i := by
  unfold get
  rw [List.getD_append _ _ _ _ (by omega)]

lemma get_round (n m : ℕ) (prv : List Pred) (rules : List Rule) (i : ℕ) (rl : Rule)
    (h : rules[i]? = some rl) (hr : refsB i rl = true) :
    get (roundP n m rules prv) (i+1) = evalP n m prv (roundP n m rules prv) rl := by
  obtain ⟨hi, hrl⟩ := List.getElem?_eq_some_iff.1 h
  have split : rules = rules.take i ++ rl :: rules.drop (i+1) := by
    rw [← hrl, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  obtain ⟨l1, l2, hsp, len1⟩ : ∃ l1 l2 : List Rule, rules = l1 ++ rl :: l2 ∧ l1.length = i :=
    ⟨_, _, split, by rw [List.length_take]; omega⟩
  obtain ⟨s1, hs1, hn1⟩ := foldl_prefix n m prv l1 []
  rw [List.nil_append] at hs1
  obtain ⟨s2, hs2, -⟩ := foldl_prefix n m prv l2 (s1 ++ [evalP n m prv s1 rl])
  have full : roundP n m rules prv = s1 ++ [evalP n m prv s1 rl] ++ s2 := by
    rw [← hs2, hsp]
    unfold roundP
    rw [List.foldl_append, List.foldl_cons, hs1]
  have ls : s1.length = i := by omega
  have g : get (roundP n m rules prv) (i+1) = evalP n m prv s1 rl := by
    rw [full]
    unfold get
    rw [Nat.add_sub_cancel, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), ls,
      Nat.sub_self]
    rfl
  have agree : ∀ j, 1 ≤ j → j ≤ i → get (roundP n m rules prv) j = get s1 j := by
    intro j h1 h2
    rw [full, List.append_assoc, get_append _ _ _ h1 (by omega)]
  rw [g]
  cases rl with
  | E a b => rfl
  | eq a b => rfl
  | lt a b => rfl
  | prev a => rfl
  | and a b =>
    simp only [refsB, decide_eq_true_eq] at hr
    simp only [evalP, agree a hr.1 hr.2.1, agree b hr.2.2.1 hr.2.2.2]
  | or a b =>
    simp only [refsB, decide_eq_true_eq] at hr
    simp only [evalP, agree a hr.1 hr.2.1, agree b hr.2.2.1 hr.2.2.2]
  | not a =>
    simp only [refsB, decide_eq_true_eq] at hr
    simp only [evalP, agree a hr.1 hr.2]
  | ex b a =>
    simp only [refsB, decide_eq_true_eq] at hr
    simp only [evalP, agree a hr.1 hr.2]

lemma round_spec (n m : ℕ) (sP : List Pred) (f : ℕ → Bool)
    (hf : ∀ x y z, x < n → y < n → z < n → get sP 24 x y z = f x) :
    (∀ x y z, x < n → y < n → z < n → get (roundP n m T sP) 24 x y z = step n m f x) ∧
    (∀ x y z, x < n → y < n → z < n →
      (get (roundP n m T sP) 51 x y z = true ↔
        ¬ ∃ u < n, Chain n (Leader n m (step n m f)) 3 u)) := by
  have gr : ∀ (i : ℕ) (rl : Rule), T[i]? = some rl → refsB i rl = true →
      get (roundP n m T sP) (i+1) = evalP n m sP (roundP n m T sP) rl :=
    fun i rl h hr => get_round n m sP T i rl h hr
  generalize roundP n m T sP = c at gr ⊢
  have ex1 : ∀ i x y z, (evalP n m sP c (.ex 1 i) x y z = true ↔ ∃ v < n, get c i v y z = true) := by
    intro i x y z; simp [evalP]
  have ex2 : ∀ i x y z, (evalP n m sP c (.ex 2 i) x y z = true ↔ ∃ v < n, get c i x v z = true) := by
    intro i x y z; simp [evalP]
  have ex3 : ∀ i x y z, (evalP n m sP c (.ex 3 i) x y z = true ↔ ∃ v < n, get c i x y v = true) := by
    intro i x y z; simp [evalP]
  have an : ∀ i k x y z, (evalP n m sP c (.and i k) x y z = true ↔
      get c i x y z = true ∧ get c k x y z = true) := by
    intro i k x y z; simp [evalP]
  have nt : ∀ i x y z, (evalP n m sP c (.not i) x y z = true ↔ ¬ get c i x y z = true) := by
    intro i x y z; simp [evalP]
  have h1 : ∀ x y z, x < n → y < n → z < n → (get c 1 x y z = true ↔ f x = true) := by
    intro x y z hx hy hz
    have e : get c 1 = get sP 24 := gr 0 (.prev 24) rfl rfl
    rw [e, hf x y z hx hy hz]
  have h2 : ∀ x y z, (get c 2 x y z = true ↔ x = y) := by
    intro x y z
    have e : get c 2 = evalP n m sP c (.eq 1 2) := gr 1 _ rfl rfl
    rw [e]; simp [evalP, sel]
  have h3 : ∀ x y z, (get c 3 x y z = true ↔ x = z) := by
    intro x y z
    have e : get c 3 = evalP n m sP c (.eq 1 3) := gr 2 _ rfl rfl
    rw [e]; simp [evalP, sel]
  have h5 : ∀ x y z, y < n → z < n → (get c 5 x y z = true ↔ f y = true) := by
    intro x y z hy hz
    have e : get c 5 = evalP n m sP c (.ex 1 4) := gr 4 _ rfl rfl
    have e' : get c 4 = evalP n m sP c (.and 2 1) := gr 3 _ rfl rfl
    rw [e, ex1, ← exv n y hy (fun v => f v = true)]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    rw [e', an, h2, h1 v y z hv hy hz]
  have h7 : ∀ x y z, y < n → z < n → (get c 7 x y z = true ↔ f z = true) := by
    intro x y z hy hz
    have e : get c 7 = evalP n m sP c (.ex 1 6) := gr 6 _ rfl rfl
    have e' : get c 6 = evalP n m sP c (.and 3 1) := gr 5 _ rfl rfl
    rw [e, ex1, ← exv n z hz (fun v => f v = true)]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    rw [e', an, h3, h1 v y z hv hy hz]
  have h9 : ∀ x y z, (get c 9 x y z = true ↔ adj m x y = true) := by
    intro x y z
    have e : get c 9 = evalP n m sP c (.E 1 2) := gr 8 _ rfl rfl
    rw [e]; simp [evalP, sel]
  have h10 : ∀ x y z, y < n → z < n → (get c 10 x y z = true ↔ Out m f x y) := by
    intro x y z hy hz
    have e : get c 10 = evalP n m sP c (.and 9 8) := gr 9 _ rfl rfl
    have e' : get c 8 = evalP n m sP c (.not 5) := gr 7 _ rfl rfl
    rw [e, an, h9, e', nt, h5 x y z hy hz, Bool.not_eq_true]
    rfl
  have h13 : ∀ x y z, y < n → z < n → (get c 13 x y z = true ↔ Out m f x z) := by
    intro x y z hy hz
    have e : get c 13 = evalP n m sP c (.and 12 11) := gr 12 _ rfl rfl
    have e' : get c 11 = evalP n m sP c (.not 7) := gr 10 _ rfl rfl
    have e'' : get c 12 = evalP n m sP c (.E 1 3) := gr 11 _ rfl rfl
    have h12 : get c 12 x y z = true ↔ adj m x z = true := by rw [e'']; simp [evalP, sel]
    rw [e, an, h12, e', nt, h7 x y z hy hz, Bool.not_eq_true]
    rfl
  have h16 : ∀ x y z, z < n → (get c 16 x y z = true ↔ ∃ v < n, v < z ∧ Out m f x v) := by
    intro x y z hz
    have e : get c 16 = evalP n m sP c (.ex 2 15) := gr 15 _ rfl rfl
    have e' : get c 15 = evalP n m sP c (.and 14 10) := gr 14 _ rfl rfl
    have e'' : get c 14 = evalP n m sP c (.lt 2 3) := gr 13 _ rfl rfl
    rw [e, ex2]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    have h14 : get c 14 x v z = true ↔ v < z := by rw [e'']; simp [evalP, sel]
    rw [e', an, h14, h10 x v z hv hz]
  have h17 : ∀ x y z, y < n → z < n → (get c 17 x y z = true ↔
      Out m f x z ∧ ∃ v < n, v < z ∧ Out m f x v) := by
    intro x y z hy hz
    have e : get c 17 = evalP n m sP c (.and 13 16) := gr 16 _ rfl rfl
    rw [e, an, h13 x y z hy hz, h16 x y z hz]
  have h20 : ∀ x y z, y < n → (get c 20 x y z = true ↔
      ∃ w < n, w < y ∧ Out m f x w ∧ ∃ v < n, v < w ∧ Out m f x v) := by
    intro x y z hy
    have e : get c 20 = evalP n m sP c (.ex 3 19) := gr 19 _ rfl rfl
    have e' : get c 19 = evalP n m sP c (.and 18 17) := gr 18 _ rfl rfl
    have e'' : get c 18 = evalP n m sP c (.lt 3 2) := gr 17 _ rfl rfl
    rw [e, ex3]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    have h18 : get c 18 x y v = true ↔ v < y := by rw [e'']; simp [evalP, sel]
    rw [e', an, h18, h17 x y v hy hv]
  have h22 : ∀ x y z, z < n → (get c 22 x y z = true ↔ Three n m f x) := by
    intro x y z hz
    have e : get c 22 = evalP n m sP c (.ex 2 21) := gr 21 _ rfl rfl
    have e' : get c 21 = evalP n m sP c (.and 10 20) := gr 20 _ rfl rfl
    rw [e, ex2]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    rw [e', an, h10 x v z hv hz, h20 x v z hv]
  have h24 : ∀ x y z, x < n → y < n → z < n → get c 24 x y z = step n m f x := by
    intro x y z hx hy hz
    have e : get c 24 = evalP n m sP c (.or 1 23) := gr 23 _ rfl rfl
    have e' : get c 23 = evalP n m sP c (.not 22) := gr 22 _ rfl rfl
    have o : evalP n m sP c (.or 1 23) x y z = (get c 1 x y z || get c 23 x y z) := rfl
    rw [Bool.eq_iff_iff, e, o, Bool.or_eq_true, h1 x y z hx hy hz, e', nt, h22 x y z hz]
    simp [step]
  refine ⟨h24, ?_⟩
  set g := step n m f with hg
  have h25 : ∀ x y z, x < n → y < n → z < n → (get c 25 x y z = true ↔ g x = false) := by
    intro x y z hx hy hz
    have e : get c 25 = evalP n m sP c (.not 24) := gr 24 _ rfl rfl
    rw [e, nt, h24 x y z hx hy hz, Bool.not_eq_true]
  have h27 : ∀ x y z, y < n → z < n → (get c 27 x y z = true ↔ g y = false) := by
    intro x y z hy hz
    have e : get c 27 = evalP n m sP c (.ex 1 26) := gr 26 _ rfl rfl
    have e' : get c 26 = evalP n m sP c (.and 2 25) := gr 25 _ rfl rfl
    rw [e, ex1, ← exv n y hy (fun v => g v = false)]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    rw [e', an, h2, h25 v y z hv hy hz]
  have h30 : ∀ x y z, (get c 30 x y z = true ↔ y < x) := by
    intro x y z
    have e : get c 30 = evalP n m sP c (.lt 2 1) := gr 29 _ rfl rfl
    rw [e]; simp [evalP, sel]
  have h32 : ∀ x y z, z < n → (get c 32 x y z = true ↔
      ∃ v < n, v < x ∧ g v = false ∧ adj m x v = false) := by
    intro x y z hz
    have e : get c 32 = evalP n m sP c (.ex 2 31) := gr 31 _ rfl rfl
    have e' : get c 31 = evalP n m sP c (.and 30 29) := gr 30 _ rfl rfl
    have e'' : get c 29 = evalP n m sP c (.and 27 28) := gr 28 _ rfl rfl
    have e3 : get c 28 = evalP n m sP c (.not 9) := gr 27 _ rfl rfl
    rw [e, ex2]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    rw [e', an, h30, e'', an, h27 x v z hv hz, e3, nt, h9, Bool.not_eq_true]
  have h34 : ∀ x y z, x < n → y < n → z < n → (get c 34 x y z = true ↔ Leader n m g x) := by
    intro x y z hx hy hz
    have e : get c 34 = evalP n m sP c (.and 25 33) := gr 33 _ rfl rfl
    have e' : get c 33 = evalP n m sP c (.not 32) := gr 32 _ rfl rfl
    rw [e, an, h25 x y z hx hy hz, e', nt, h32 x y z hz]
    rfl
  have conv : ∀ (i j : ℕ) (Q : ℕ → Prop), get c j = evalP n m sP c (.and 2 i) →
      (∀ x y z, x < n → y < n → z < n → (get c i x y z = true ↔ Q x)) →
      ∀ x y z, y < n → z < n → (evalP n m sP c (.ex 1 j) x y z = true ↔ Q y) := by
    intro i j Q ej hi x y z hy hz
    rw [ex1, ← exv n y hy Q]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    rw [ej, an, h2, hi v y z hv hy hz]
  have below : ∀ (j : ℕ) (Q : ℕ → Prop), get c j = evalP n m sP c (.and 30 (j - 1)) →
      (∀ x y z, y < n → z < n → (get c (j-1) x y z = true ↔ Q y)) →
      ∀ x y z, z < n → (evalP n m sP c (.ex 2 j) x y z = true ↔ ∃ v < n, v < x ∧ Q v) := by
    intro j Q ej hi x y z hz
    rw [ex2]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    rw [ej, an, h30, hi x v z hv hz]
  have h36 : ∀ x y z, y < n → z < n → (get c 36 x y z = true ↔ Leader n m g y) := by
    intro x y z hy hz
    have e : get c 36 = evalP n m sP c (.ex 1 35) := gr 35 _ rfl rfl
    rw [e]
    exact conv 34 35 _ (gr 34 _ rfl rfl) h34 x y z hy hz
  have h38 : ∀ x y z, z < n → (get c 38 x y z = true ↔ ∃ v < n, v < x ∧ Chain n (Leader n m g) 0 v) := by
    intro x y z hz
    have e : get c 38 = evalP n m sP c (.ex 2 37) := gr 37 _ rfl rfl
    rw [e]
    exact below 37 _ (gr 36 _ rfl rfl) h36 x y z hz
  have h39 : ∀ x y z, x < n → y < n → z < n →
      (get c 39 x y z = true ↔ Chain n (Leader n m g) 1 x) := by
    intro x y z hx hy hz
    have e : get c 39 = evalP n m sP c (.and 34 38) := gr 38 _ rfl rfl
    rw [e, an, h34 x y z hx hy hz, h38 x y z hz]
    rfl
  have h41 : ∀ x y z, y < n → z < n → (get c 41 x y z = true ↔ Chain n (Leader n m g) 1 y) := by
    intro x y z hy hz
    have e : get c 41 = evalP n m sP c (.ex 1 40) := gr 40 _ rfl rfl
    rw [e]
    exact conv 39 40 _ (gr 39 _ rfl rfl) h39 x y z hy hz
  have h43 : ∀ x y z, z < n → (get c 43 x y z = true ↔ ∃ v < n, v < x ∧ Chain n (Leader n m g) 1 v) := by
    intro x y z hz
    have e : get c 43 = evalP n m sP c (.ex 2 42) := gr 42 _ rfl rfl
    rw [e]
    exact below 42 _ (gr 41 _ rfl rfl) h41 x y z hz
  have h44 : ∀ x y z, x < n → y < n → z < n →
      (get c 44 x y z = true ↔ Chain n (Leader n m g) 2 x) := by
    intro x y z hx hy hz
    have e : get c 44 = evalP n m sP c (.and 34 43) := gr 43 _ rfl rfl
    rw [e, an, h34 x y z hx hy hz, h43 x y z hz]
    rfl
  have h46 : ∀ x y z, y < n → z < n → (get c 46 x y z = true ↔ Chain n (Leader n m g) 2 y) := by
    intro x y z hy hz
    have e : get c 46 = evalP n m sP c (.ex 1 45) := gr 45 _ rfl rfl
    rw [e]
    exact conv 44 45 _ (gr 44 _ rfl rfl) h44 x y z hy hz
  have h48 : ∀ x y z, z < n → (get c 48 x y z = true ↔ ∃ v < n, v < x ∧ Chain n (Leader n m g) 2 v) := by
    intro x y z hz
    have e : get c 48 = evalP n m sP c (.ex 2 47) := gr 47 _ rfl rfl
    rw [e]
    exact below 47 _ (gr 46 _ rfl rfl) h46 x y z hz
  have h49 : ∀ x y z, x < n → y < n → z < n →
      (get c 49 x y z = true ↔ Chain n (Leader n m g) 3 x) := by
    intro x y z hx hy hz
    have e : get c 49 = evalP n m sP c (.and 34 48) := gr 48 _ rfl rfl
    rw [e, an, h34 x y z hx hy hz, h48 x y z hz]
    rfl
  intro x y z hx hy hz
  have e : get c 51 = evalP n m sP c (.not 50) := gr 50 _ rfl rfl
  have e' : get c 50 = evalP n m sP c (.ex 1 49) := gr 49 _ rfl rfl
  rw [e, nt, e', ex1]
  apply not_congr
  exact exists_congr fun v => and_congr_right fun hv => h49 v y z hv hy hz

noncomputable def F (n m : ℕ) : ℕ → ℕ → Bool
  | 0 => fun _ => false
  | k + 1 => step n m (F n m k)

lemma iter_succ' (n r m : ℕ) (rules : List Rule) (k : ℕ) (s : List ℕ) :
    iter n r m rules (k + 1) s = round n r m rules (iter n r m rules k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [iter, ih]
    rfl

lemma T_ok : ∀ rl ∈ T, okR rl := by
  intro rl h
  simp only [T, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> simp [okR, isVar]

lemma iter_spec (n m : ℕ) (k : ℕ) :
    ∃ sP : List Pred, List.Forall₂ (Rep n) (iter n 3 m T k (T.map fun _ => 0)) sP ∧
      (∀ x y z, x < n → y < n → z < n → get sP 24 x y z = F n m k x) ∧
      (1 ≤ k → ∀ x y z, x < n → y < n → z < n →
        (get sP 51 x y z = true ↔ ¬ ∃ u < n, Chain n (Leader n m (F n m k)) 3 u)) := by
  induction k with
  | zero =>
    refine ⟨T.map fun _ => fun _ _ _ => false, ?_, ?_, ?_⟩
    · show List.Forall₂ (Rep n) (T.map fun _ => 0) (T.map fun _ => fun _ _ _ => false)
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro _ _ t
      simp
    · intro x y z _ _ _
      rfl
    · omega
  | succ k ih =>
    obtain ⟨sP, hr, h24, -⟩ := ih
    have hs := round_spec n m sP (F n m k) h24
    refine ⟨roundP n m T sP, ?_, hs.1, fun _ => hs.2⟩
    rw [iter_succ']
    exact rep_round n m _ _ hr T T_ok

lemma three_congr (n m : ℕ) (f g : ℕ → Bool) (h : ∀ v < n, f v = g v) (x : ℕ) :
    Three n m f x ↔ Three n m g x := by
  unfold Three Out
  refine exists_congr fun u => and_congr_right fun hu => ?_
  rw [h u hu]
  refine and_congr_right fun _ => exists_congr fun w => and_congr_right fun hw => ?_
  rw [h w hw]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun v =>
    and_congr_right fun hv => ?_
  rw [h v hv]

lemma stable (n m : ℕ) (K : ℕ) (hK : n ≤ K) : ∀ v < n, F n m (K+1) v = F n m K v := by
  have hex : ∃ k ≤ n, ∀ v < n, F n m (k+1) v = F n m k v := by
    by_contra hcon
    have grow : ∀ k ≤ n + 1, k ≤ ((Finset.range n).filter fun v => F n m k v = true).card := by
      intro k
      induction k with
      | zero => intro _; omega
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 : ((Finset.range n).filter fun v => F n m k v = true) ⊂
            ((Finset.range n).filter fun v => F n m (k+1) v = true) := by
          have mono : ∀ v, F n m k v = true → F n m (k+1) v = true := by
            intro v hv
            simp [F, step, hv]
          rw [Finset.ssubset_iff_of_subset]
          · by_contra hc
            apply hcon
            refine ⟨k, by omega, fun v hv => ?_⟩
            rw [Bool.eq_iff_iff]
            refine ⟨fun h => ?_, mono v⟩
            by_contra h'
            apply hc
            exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_range.2 hv, h⟩,
              fun hm => h' (Finset.mem_filter.1 hm).2⟩
          · intro v hv
            rw [Finset.mem_filter] at hv ⊢
            exact ⟨hv.1, mono v hv.2⟩
        have := Finset.card_lt_card h2
        omega
    have h1 := grow (n+1) le_rfl
    have h2 := Finset.card_filter_le (Finset.range n) (fun v => F n m (n+1) v = true)
    rw [Finset.card_range] at h2
    omega
  obtain ⟨k, hk, hs⟩ := hex
  have all : ∀ j, ∀ v < n, F n m (k + j + 1) v = F n m (k + j) v := by
    intro j
    induction j with
    | zero => exact hs
    | succ j ih =>
      intro v hv
      show step n m (F n m (k + j + 1)) v = step n m (F n m (k+j)) v
      unfold step
      rw [ih v hv]
      congr 1
      exact decide_eq_decide.2 (not_congr (three_congr n m _ _ ih v))
  have := all (K - k)
  have e : k + (K - k) = K := by omega
  rwa [e] at this

def Proper (m : ℕ) (S : ℕ → Prop) (col : ℕ → Fin 3) : Prop :=
  ∀ u v, S u → S v → adj m u v = true → col u ≠ col v

lemma adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm]
  congr 1
  rw [Bool.eq_iff_iff]
  simp [ne_comm]

lemma adj_self (m u : ℕ) : adj m u u = false := by
  simp [adj]

lemma threeCol_iff (n m : ℕ) : threeCol n m = true ↔ ∃ col, Proper m (fun v => v < n) col := by
  unfold threeCol
  simp only [List.any_eq_true, List.mem_range, List.all_eq_true]
  constructor
  · rintro ⟨c, _, h⟩
    refine ⟨fun u => ⟨dig 3 c (u+1), Nat.mod_lt _ (by norm_num)⟩, fun u v hu hv ha he => ?_⟩
    have := h u hu v hv
    exact absurd (congrArg Fin.val he) (by simpa [ha] using this)
  · rintro ⟨col, h⟩
    set c := finFunctionFinEquiv (fun i : Fin n => col i.val) with hc
    have hd : ∀ u < n, dig 3 c.val (u+1) = (col u).val := by
      intro u hu
      have : ((finFunctionFinEquiv.symm c) ⟨u, hu⟩).val = c.val / 3 ^ u % 3 := rfl
      rw [hc, Equiv.symm_apply_apply] at this
      simp only [dig, Nat.add_sub_cancel]
      exact this.symm
    refine ⟨c.val, c.isLt, fun u hu v hv => ?_⟩
    rw [hd u hu, hd v hv]
    by_cases ha : adj m u v = true
    · have := h u v hu hv ha
      simp [ha, Fin.val_inj, this]
    · simp [ha]

lemma few (n m : ℕ) (f : ℕ → Bool) (v : ℕ) (h : ¬ Three n m f v) :
    ((Finset.range n).filter fun u => Out m f v u).card ≤ 2 := by
  classical
  by_contra hc
  have h2 : 2 < ((Finset.range n).filter fun u => Out m f v u).card := by omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h2
  rw [Finset.mem_filter, Finset.mem_range] at ha hb hc
  apply h
  have mk : ∀ x y z, (x < n ∧ Out m f v x) → (y < n ∧ Out m f v y) → (z < n ∧ Out m f v z) →
      y < x → z < y → Three n m f v := by
    intro x y z hx hy hz h1 h2
    exact ⟨x, hx.1, hx.2, y, hy.1, h1, hy.2, z, hz.1, h2, hz.2⟩
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  all_goals first
    | omega
    | exact mk a b c ha hb hc (by omega) (by omega)
    | exact mk a c b ha hc hb (by omega) (by omega)
    | exact mk b a c hb ha hc (by omega) (by omega)
    | exact mk b c a hb hc ha (by omega) (by omega)
    | exact mk c a b hc ha hb (by omega) (by omega)
    | exact mk c b a hc hb ha (by omega) (by omega)

lemma extend (n m : ℕ) (f : ℕ → Bool)
    (h : ∃ col, Proper m (fun v => v < n ∧ step n m f v = false) col) :
    ∃ col, Proper m (fun v => v < n ∧ f v = false) col := by
  classical
  have key : ∀ D : Finset ℕ, (∀ v ∈ D, v < n ∧ f v = false ∧ ¬ Three n m f v) →
      ∃ col, Proper m (fun v => (v < n ∧ step n m f v = false) ∨ v ∈ D) col := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨col, hcol⟩ := h
      refine ⟨col, fun u v hu hv => hcol u v ?_ ?_⟩
      · simpa using hu
      · simpa using hv
    | insert a D ha ih =>
      intro hD
      obtain ⟨col, hcol⟩ := ih (fun v hv => hD v (Finset.mem_insert_of_mem hv))
      obtain ⟨han, haf, hat⟩ := hD a (Finset.mem_insert_self _ _)
      set N := (Finset.range n).filter fun u => Out m f a u with hN
      have hcard : (N.image col).card < (Finset.univ : Finset (Fin 3)).card := by
        have h1 := Finset.card_image_le (s := N) (f := col)
        have h2 := few n m f a hat
        rw [← hN] at h2
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have nb : ∀ u, ((u < n ∧ step n m f u = false) ∨ u ∈ D) → adj m a u = true → col u ≠ k := by
        intro u hu hau he
        apply hk
        rw [Finset.mem_image]
        refine ⟨u, ?_, he⟩
        rw [hN, Finset.mem_filter, Finset.mem_range]
        rcases hu with ⟨hun, hus⟩ | hu
        · refine ⟨hun, hau, ?_⟩
          simp only [step, Bool.or_eq_false_iff] at hus
          exact hus.1
        · have := hD u (Finset.mem_insert_of_mem hu)
          exact ⟨this.1, hau, this.2.1⟩
      refine ⟨Function.update col a k, fun u v hu hv huv => ?_⟩
      have cls : ∀ w, ((w < n ∧ step n m f w = false) ∨ w ∈ insert a D) → w ≠ a →
          ((w < n ∧ step n m f w = false) ∨ w ∈ D) := by
        intro w hw hne
        rcases hw with hw | hw
        · exact Or.inl hw
        · exact Or.inr ((Finset.mem_insert.1 hw).resolve_left hne)
      by_cases hua : u = a
      · by_cases hva : v = a
        · rw [hua, hva, adj_self] at huv
          exact absurd huv (by simp)
        · rw [hua, Function.update_self, Function.update_of_ne hva]
          rw [hua] at huv
          exact (nb v (cls v hv hva) huv).symm
      · by_cases hva : v = a
        · rw [hva, Function.update_self, Function.update_of_ne hua]
          rw [hva, adj_symm] at huv
          exact nb u (cls u hu hua) huv
        · rw [Function.update_of_ne hua, Function.update_of_ne hva]
          exact hcol u v (cls u hu hua) (cls v hv hva) huv
  obtain ⟨col, hcol⟩ := key ((Finset.range n).filter fun v => f v = false ∧ ¬ Three n m f v)
    (fun v hv => by
      rw [Finset.mem_filter, Finset.mem_range] at hv
      exact hv)
  have sub : ∀ w, (w < n ∧ f w = false) → ((w < n ∧ step n m f w = false) ∨
      w ∈ (Finset.range n).filter fun v => f v = false ∧ ¬ Three n m f v) := by
    intro w hw
    by_cases ht : Three n m f w
    · exact Or.inl ⟨hw.1, by simp [step, hw.2, ht]⟩
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_range.2 hw.1, hw.2, ht⟩)
  exact ⟨col, fun u v hu hv => hcol u v (sub u hu) (sub v hv)⟩

lemma unpeel (n m : ℕ) (k : ℕ) (h : ∃ col, Proper m (fun v => v < n ∧ F n m k v = false) col) :
    ∃ col, Proper m (fun v => v < n) col := by
  induction k with
  | zero =>
    obtain ⟨col, hc⟩ := h
    exact ⟨col, fun u v hu hv => hc u v ⟨hu, rfl⟩ ⟨hv, rfl⟩⟩
  | succ k ih => exact ih (extend n m _ h)

lemma chain_of_card (n : ℕ) (L : ℕ → Prop) [DecidablePred L] (j : ℕ) :
    ∀ x, L x → x < n → j ≤ ((Finset.range x).filter L).card → Chain n L j x := by
  induction j with
  | zero => intro x hx _ _; exact hx
  | succ j ih =>
    intro x hx hxn hc
    have hne : ((Finset.range x).filter L).Nonempty := Finset.card_pos.1 (by omega)
    set a := ((Finset.range x).filter L).max' hne with ha
    have ham := Finset.max'_mem _ hne
    rw [← ha, Finset.mem_filter, Finset.mem_range] at ham
    refine ⟨hx, a, by omega, ham.1, ih a ham.2 (by omega) ?_⟩
    have sub : ((Finset.range x).filter L).erase a ⊆ (Finset.range a).filter L := by
      intro b hb
      rw [Finset.mem_erase] at hb
      have h1 : b ≤ a := Finset.le_max' _ b hb.2
      rw [Finset.mem_filter, Finset.mem_range] at hb ⊢
      exact ⟨by omega, hb.2.2⟩
    have h1 := Finset.card_le_card sub
    have h2 := Finset.pred_card_le_card_erase (a := a) (s := (Finset.range x).filter L)
    omega

lemma fin3 : ∀ p q r s : Fin 3, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s → False := by
  intro p q r s h1 h2 h3 h4 h5 h6
  simp only [ne_eq, Fin.ext_iff] at h1 h2 h3 h4 h5 h6
  have := p.isLt
  have := q.isLt
  have := r.isLt
  have := s.isLt
  omega

lemma core_iff (n m : ℕ) (g : ℕ → Bool)
    (trans : ∀ u v w, (u < n ∧ g u = false) → (v < n ∧ g v = false) → (w < n ∧ g w = false) →
      adj m u v = false → adj m v w = false → adj m u w = false) :
    (∃ col, Proper m (fun v => v < n ∧ g v = false) col) ↔
      ¬ ∃ u < n, Chain n (Leader n m g) 3 u := by
  classical
  constructor
  · rintro ⟨col, hcol⟩ ⟨a, han, hLa, b, hbn, hba, hLb, c, hcn, hcb, hLc, d, hdn, hdc, hLd⟩
    change Leader n m g d at hLd
    have ed : ∀ x y, x < n → y < n → Leader n m g x → Leader n m g y → y < x → col x ≠ col y := by
      intro x y hx hy hLx hLy hyx
      refine hcol x y ⟨hx, hLx.1⟩ ⟨hy, hLy.1⟩ ?_
      by_contra h
      exact hLx.2 ⟨y, hy, hyx, hLy.1, by simpa using h⟩
    have h1 := ed a b han hbn hLa hLb hba
    have h2 := ed a c han hcn hLa hLc (by omega)
    have h3 := ed a d han hdn hLa hLd (by omega)
    have h4 := ed b c hbn hcn hLb hLc hcb
    have h5 := ed b d hbn hdn hLb hLd (by omega)
    have h6 := ed c d hcn hdn hLc hLd hdc
    exact fin3 _ _ _ _ h1 h2 h3 h4 h5 h6
  · intro hno
    set LS := (Finset.range n).filter (Leader n m g) with hLS
    have hcard : LS.card ≤ 3 := by
      by_contra hc
      apply hno
      have hne : LS.Nonempty := Finset.card_pos.1 (by omega)
      set a := LS.max' hne with ha
      have ham := Finset.max'_mem _ hne
      rw [← ha] at ham
      have ham' := ham
      rw [hLS, Finset.mem_filter, Finset.mem_range] at ham'
      refine ⟨a, ham'.1, chain_of_card n _ 3 a ham'.2 ham'.1 ?_⟩
      have sub : LS.erase a ⊆ (Finset.range a).filter (Leader n m g) := by
        intro b hb
        rw [Finset.mem_erase] at hb
        have h1 : b ≤ a := Finset.le_max' _ b hb.2
        have h2 := hb.2
        rw [hLS, Finset.mem_filter] at h2
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, h2.2⟩
      have h1 := Finset.card_le_card sub
      have h2 := Finset.pred_card_le_card_erase (a := a) (s := LS)
      omega
    have hrep : ∀ u, (u < n ∧ g u = false) →
        ∃ r, r ∈ LS ∧ (r < n ∧ g r = false) ∧ adj m u r = false := by
      intro u hu
      have hex : ∃ r, (r < n ∧ g r = false) ∧ adj m u r = false := ⟨u, hu, adj_self m u⟩
      have hs := Nat.find_spec hex
      refine ⟨Nat.find hex, ?_, hs.1, hs.2⟩
      rw [hLS, Finset.mem_filter, Finset.mem_range]
      refine ⟨hs.1.1, hs.1.2, ?_⟩
      rintro ⟨v, hvn, hvr, hvg, hva⟩
      exact Nat.find_min hex hvr ⟨⟨hvn, hvg⟩, trans u _ v hu hs.1 ⟨hvn, hvg⟩ hs.2 hva⟩
    choose! r hr1 hr2 hr3 using hrep
    let idx : ℕ → ℕ := fun a => (LS.filter fun b => b < a).card
    have mono : ∀ a b, a ∈ LS → a < b → idx a < idx b := by
      intro a b ha hab
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨a, Finset.mem_filter.2 ⟨ha, hab⟩, fun h => lt_irrefl a (Finset.mem_filter.1 h).2⟩
      · intro c hc
        rw [Finset.mem_filter] at hc ⊢
        exact ⟨hc.1, by omega⟩
    have bound : ∀ a ∈ LS, idx a < 3 := by
      intro a ha
      have : idx a < LS.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨a, ha, fun h => lt_irrefl a (Finset.mem_filter.1 h).2⟩
      omega
    refine ⟨fun u => ⟨idx (r u) % 3, Nat.mod_lt _ (by norm_num)⟩, fun u v hu hv huv he => ?_⟩
    simp only [Fin.mk.injEq] at he
    rw [Nat.mod_eq_of_lt (bound _ (hr1 u hu)), Nat.mod_eq_of_lt (bound _ (hr1 v hv))] at he
    have hrr : r u = r v := by
      rcases lt_trichotomy (r u) (r v) with h | h | h
      · have := mono _ _ (hr1 u hu) h; omega
      · exact h
      · have := mono _ _ (hr1 v hv) h; omega
    have h1 := hr3 u hu
    have h2 := hr3 v hv
    rw [← hrr, adj_symm] at h2
    have := trans u (r u) v hu (hr2 u hu) hv h1 h2
    rw [this] at huv
    exact Bool.false_ne_true huv

lemma rep_const (n w : ℕ) (f : Pred) (b : Bool) (hn : 1 ≤ n) (h : Rep n w f)
    (hf : ∀ x y z, x < n → y < n → z < n → f x y z = b) :
    (w == 2 ^ (n ^ 3) - 1) = b := by
  have hb : ∀ t, w.testBit t = (decide (t < n ^ 3) && b) := by
    intro t
    rw [h t]
    by_cases ht : t < n ^ 3
    · have hn' : 0 < n := hn
      rw [hf (dig n t 1) (dig n t 2) (dig n t 3) (Nat.mod_lt _ hn') (Nat.mod_lt _ hn')
        (Nat.mod_lt _ hn')]
    · simp [ht]
  have hN : 0 < n ^ 3 := pow_pos hn 3
  cases b
  · rw [beq_eq_false_iff_ne]
    intro e
    have := hb 0
    rw [e, Nat.testBit_two_pow_sub_one] at this
    simp [hN] at this
  · rw [beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro t
    rw [hb t, Nat.testBit_two_pow_sub_one, Bool.and_true]

end PEqualNP.Outside.L_lib_24594

open PEqualNP.Outside.L_lib_24594 PEqualNP.UniformTemplate in

theorem PEqualNP.Outside.L_lib_24594 : (∃ rules : List PEqualNP.UniformTemplate.Rule,
  PEqualNP.UniformTemplate.WellFormed 3 true rules = true ∧ rules.length ≤ 96 ∧
  ∀ n m : ℕ, 1 ≤ n →
    (∃ (c : ℕ → Bool) (p : ℕ → ℕ),
      (∀ v u1 u2 u3 : ℕ, v < n → u1 < n → u2 < n → u3 < n → c v = false →
        u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
        PEqualNP.UniformTemplate.adj m v u1 = true → PEqualNP.UniformTemplate.adj m v u2 = true →
        PEqualNP.UniformTemplate.adj m v u3 = true →
        (c u1 = true ∨ p v ≤ p u1) → (c u2 = true ∨ p v ≤ p u2) → (c u3 = true ∨ p v ≤ p u3) → False) ∧
      (∀ u v w : ℕ, u < n → v < n → w < n → c u = true → c v = true → c w = true →
        u ≠ v → v ≠ w → u ≠ w →
        PEqualNP.UniformTemplate.adj m u v = false → PEqualNP.UniformTemplate.adj m v w = false →
        PEqualNP.UniformTemplate.adj m u w = false)) →
    PEqualNP.UniformTemplate.answer n 3 m rules = PEqualNP.UniformTemplate.threeCol n m) := by
  refine ⟨T, by decide, by decide, ?_⟩
  rintro n m hn ⟨c, p, hp, hm⟩
  set K := T.length * n ^ 3 with hK
  have hlen : T.length = 51 := rfl
  have hnK : n ≤ K := by
    have h1 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
    rw [hK, hlen]
    omega
  set g := F n m K with hg
  have hcore : ∀ v < n, g v = false → Three n m g v := by
    intro v hv hgv
    have h := stable n m K hnK v hv
    rw [← hg, hgv] at h
    change step n m g v = false at h
    simp only [step, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not] at h
    exact h.2
  have hsub : ∀ v, v < n → g v = false → c v = true := by
    intro v hv hgv
    by_contra hcv
    have hex : ∃ k, ∃ w, w < n ∧ g w = false ∧ c w = false ∧ p w = k :=
      ⟨p v, v, hv, hgv, by simpa using hcv, rfl⟩
    obtain ⟨w, hw, hgw, hcw, hpw⟩ := Nat.find_spec hex
    obtain ⟨u1, h1, o1, u2, h2, l1, o2, u3, h3, l2, o3⟩ := hcore w hw hgw
    have good : ∀ u, u < n → g u = false → c u = true ∨ p w ≤ p u := by
      intro u hu hgu
      by_cases hcu : c u = true
      · exact Or.inl hcu
      · right
        rw [hpw]
        exact Nat.find_min' hex ⟨u, hu, hgu, by simpa using hcu, rfl⟩
    exact hp w u1 u2 u3 hw h1 h2 h3 hcw (by omega) (by omega) (by omega) o1.1 o2.1 o3.1
      (good u1 h1 o1.2) (good u2 h2 o2.2) (good u3 h3 o3.2)
  have htrans : ∀ u v w, (u < n ∧ g u = false) → (v < n ∧ g v = false) → (w < n ∧ g w = false) →
      adj m u v = false → adj m v w = false → adj m u w = false := by
    intro u v w hu hv hw h1 h2
    by_cases e1 : u = v
    · rw [e1]; exact h2
    by_cases e2 : v = w
    · rw [← e2]; exact h1
    by_cases e3 : u = w
    · rw [e3]; exact adj_self m w
    exact hm u v w hu.1 hv.1 hw.1 (hsub u hu.1 hu.2) (hsub v hv.1 hv.2) (hsub w hw.1 hw.2)
      e1 e2 e3 h1 h2
  have hcol : threeCol n m = true ↔ ¬ ∃ u < n, Chain n (Leader n m g) 3 u := by
    rw [threeCol_iff, ← core_iff n m g htrans]
    constructor
    · rintro ⟨col, h⟩
      exact ⟨col, fun u v hu hv => h u v hu.1 hv.1⟩
    · exact unpeel n m K
  obtain ⟨sP, hr, -, h51⟩ := iter_spec n m K
  have hK1 : 1 ≤ K := le_trans hn hnK
  have hrep := forall2_get n _ _ hr 51
  have hans : answer n 3 m T = threeCol n m := by
    unfold answer
    simp only []
    rw [← hK, hlen]
    apply rep_const n _ _ _ hn hrep
    intro x y z hx hy hz
    rw [Bool.eq_iff_iff, h51 hK1 x y z hx hy hz, hcol]
  exact hans
