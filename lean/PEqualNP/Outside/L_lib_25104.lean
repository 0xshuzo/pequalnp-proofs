import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25104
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

abbrev Env (n : Nat) := Nat → Fin n
def pack {n} (e : Env n) := enc n (e 1) (e 2) (e 3)
theorem pack_lt {n} (e : Env n) : pack e < n^3 := enc_lt (e 1).isLt (e 2).isLt (e 3).isLt
theorem digit {n i} (e : Env n) (hi : 1 ≤ i ∧ i ≤ 3) : dig n (pack e) i = (e i).val := by
  obtain ⟨h,h'⟩ := hi
  interval_cases i
  · exact dig_enc1 (e 1).isLt
  · exact dig_enc2 (e 1).isLt (e 2).isLt
  · exact dig_enc3 (e 1).isLt (e 2).isLt (e 3).isLt
theorem repack {n i} (e : Env n) (v : Fin n) (hi : 1 ≤ i ∧ i ≤ 3) :
    setDig n (pack e) i v = pack (Function.update e i v) := by
  obtain ⟨h,h'⟩ := hi
  interval_cases i
  · unfold setDig
    rw [digit e (by decide : 1 ≤ 1 ∧ 1 ≤ 3)]
    simp [pack, enc, Function.update, Nat.add_comm]
  · simpa [pack, Function.update] using setDig_enc2 (z := (e 3).val) v.val (e 1).isLt (e 2).isLt
  · simpa [pack, Function.update] using setDig_enc3 v.val (e 1).isLt (e 2).isLt (e 3).isLt


def deps : Rule → Nat
  | .and a b | .or a b => max a b
  | .not a | .ex _ a => a
  | _ => 0

theorem rl_len (n m : Nat) (ls : List Rule) (p : List Nat) : (round n 3 m ls p).length = ls.length := by
  induction ls using List.reverseRecOn with
  | nil => rfl
  | append_singleton ls r ih => simpa [PEqualNP.UniformTemplate.round,List.foldl_append] using ih

theorem keep {a : List Nat} (b : List Nat) {i : Nat} (hi : i-1 < a.length) :
    getRel (a++b) i = getRel a i := by
  simp [getRel, List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

def positiveReads : Rule → Prop
  | .and a b | .or a b => 0 < a ∧ 0 < b
  | .not a | .ex _ a => 0 < a
  | _ => True
theorem extendEval {n m} (p a b : List Nat) (r : Rule) (h : deps r ≤ a.length)
    (hp : positiveReads r) : evalRule n 3 m p (a++b) r = evalRule n 3 m p a r := by
  cases r <;> simp only [deps,positiveReads,max_le_iff] at h hp <;>
    simp only [evalRule] <;> try rfl
  all_goals simp (disch := omega) only [keep (a:=a) b]

theorem rule_read {n m : Nat} (ls : List Rule) (p : List Nat) {i : Nat} {r : Rule}
    (atI : ls[i]? = some r) (hd : deps r ≤ i) (hp : positiveReads r) :
    getRel (round n 3 m ls p) (i+1) = evalRule n 3 m p (round n 3 m ls p) r := by
  induction ls using List.reverseRecOn with
  | nil => simp at atI
  | append_singleton ls new ih =>
    let s := round n 3 m ls p
    change getRel (round n 3 m (ls++[new]) p) _ = _
    have eqs : round n 3 m (ls++[new]) p = s ++ [evalRule n 3 m p s new] := by simp [s,PEqualNP.UniformTemplate.round,List.foldl_append]
    rw [eqs]
    by_cases hi : i < ls.length
    · rw [List.getElem?_append_left hi] at atI
      have hs : i < s.length := by simpa [s,rl_len] using hi
      rw [keep _ (by omega),extendEval _ _ _ _ (by omega) hp]
      exact ih atI
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hi)] at atI
      have hl : i = ls.length := by
        by_contra hn
        have : [new][i-ls.length]? = none := List.getElem?_eq_none (by simp; omega)
        simp_all
      subst i
      simp at atI
      subst r
      have hs : s.length = ls.length := rl_len _ _ _ _
      rw [extendEval _ _ _ _ (by omega) hp]
      simp [getRel,List.getD_eq_getElem?_getD,List.getElem?_append_right (show s.length ≤ ls.length by omega),← hs]

def Holds {n : Nat} (s : List Nat) (i : Nat) (e : Env n) : Prop :=
  (getRel s i).testBit (pack e) = true
def Tag {n : Nat} (s : List Nat) (i : Nat) (P : Env n → Prop) : Prop :=
  ∀ e, Holds s i e ↔ P e

def Sem {n} (m : Nat) (p s : List Nat) (e : Env n) : Rule → Prop
  | .E x y => adj m (e x) (e y) = true
  | .eq x y => e x = e y
  | .lt x y => e x < e y
  | .and i j => Holds s i e ∧ Holds s j e
  | .or i j => Holds s i e ∨ Holds s j e
  | .not i => ¬ Holds s i e
  | .prev i => Holds p i e
  | .ex x i => ∃ v : Fin n, Holds s i (Function.update e x v)
def varsOK : Rule → Prop
  | .E x y | .eq x y | .lt x y => (1 ≤ x ∧ x ≤ 3) ∧ (1 ≤ y ∧ y ≤ 3)
  | .ex x _ => 1 ≤ x ∧ x ≤ 3
  | _ => True

theorem ruleSem {n m : Nat} {rules : List Rule} {p : List Nat} {i : Nat} {r : Rule}
    (atI : rules[i]? = some r) (hd : deps r ≤ i) (hp : positiveReads r) (hv : varsOK r) (e : Env n) :
    Holds (round n 3 m rules p) (i+1) e ↔ Sem m p (round n 3 m rules p) e r := by
  unfold Holds
  rw [rule_read _ _ atI hd hp]
  cases r with
  | E x y => simp [evalRule,Sem,tb_maskOf,pack_lt,digit e hv.1,digit e hv.2]
  | eq x y => simp [evalRule,Sem,tb_maskOf,pack_lt,digit e hv.1,digit e hv.2,Fin.ext_iff]
  | lt x y => simp [evalRule,Sem,tb_maskOf,pack_lt,digit e hv.1,digit e hv.2]
  | and i j => simp [evalRule,Sem,Holds,Nat.testBit_and]
  | or i j => simp [evalRule,Sem,Holds,Nat.testBit_or]
  | not i => simp [evalRule,Sem,Holds,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,pack_lt]
  | prev i => rfl
  | ex x i =>
    simp only [evalRule,Sem,tb_maskOf,pack_lt,decide_true,Bool.true_and,List.any_eq_true,List.mem_range,Holds]
    constructor
    · rintro ⟨v,hv',h⟩
      exact ⟨⟨v,hv'⟩,by simpa only [← repack e (⟨v,hv'⟩ : Fin n) hv] using h⟩
    · rintro ⟨v,h⟩
      exact ⟨v,v.isLt,by rwa [repack e v hv]⟩


theorem adjS (m u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm,max_comm,bne_comm]

def program : List Rule := [
  .E 1 2,
  .eq 3 1,
  .eq 3 2,
  .E 3 1,
  .E 3 2,
  .or 2 3,
  .or 4 6,
  .or 5 7,
  .not 8,
  .ex 3 9,
  .not 10,
  .and 1 11,
  .ex 2 12,
  .ex 1 13
]

def Q {n : Nat} (m : Nat) : Prop :=
  ∃ v14 : Fin n, ∃ v13 : Fin n, (adj m (v14) (v13) = true) ∧ (¬ (∃ v10 : Fin n, ¬ ((adj m (v10) (v13) = true) ∨ ((adj m (v10) (v14) = true) ∨ ((v10 = v14) ∨ (v10 = v13))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem spec {n : Nat} (m : Nat) (p : List Nat) : Tag (n:=n) (round n 3 m program p) 14 (fun _ => Q (n:=n) m) := by
  classical
  have h1 (e : Env n) : Holds (round n 3 m program p) 1 e ↔ adj m (e 1) (e 2) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=0) (r:=.E 1 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h2 (e : Env n) : Holds (round n 3 m program p) 2 e ↔ e 3 = e 1 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=1) (r:=.eq 3 1) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h3 (e : Env n) : Holds (round n 3 m program p) 3 e ↔ e 3 = e 2 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=2) (r:=.eq 3 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h4 (e : Env n) : Holds (round n 3 m program p) 4 e ↔ adj m (e 3) (e 1) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=3) (r:=.E 3 1) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h5 (e : Env n) : Holds (round n 3 m program p) 5 e ↔ adj m (e 3) (e 2) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=4) (r:=.E 3 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h6 (e : Env n) : Holds (round n 3 m program p) 6 e ↔ (e 3 = e 1) ∨ (e 3 = e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=5) (r:=.or 2 3) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h2,h3,Function.update]
  have h7 (e : Env n) : Holds (round n 3 m program p) 7 e ↔ (adj m (e 3) (e 1) = true) ∨ ((e 3 = e 1) ∨ (e 3 = e 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=6) (r:=.or 4 6) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h4,h6,Function.update]
  have h8 (e : Env n) : Holds (round n 3 m program p) 8 e ↔ (adj m (e 3) (e 2) = true) ∨ ((adj m (e 3) (e 1) = true) ∨ ((e 3 = e 1) ∨ (e 3 = e 2))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=7) (r:=.or 5 7) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h5,h7,Function.update]
  have h9 (e : Env n) : Holds (round n 3 m program p) 9 e ↔ ¬ ((adj m (e 3) (e 2) = true) ∨ ((adj m (e 3) (e 1) = true) ∨ ((e 3 = e 1) ∨ (e 3 = e 2)))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=8) (r:=.not 8) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h8,Function.update]
  have h10 (e : Env n) : Holds (round n 3 m program p) 10 e ↔ ∃ v10 : Fin n, ¬ ((adj m (v10) (e 2) = true) ∨ ((adj m (v10) (e 1) = true) ∨ ((v10 = e 1) ∨ (v10 = e 2)))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=9) (r:=.ex 3 9) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h9,Function.update]
  have h11 (e : Env n) : Holds (round n 3 m program p) 11 e ↔ ¬ (∃ v10 : Fin n, ¬ ((adj m (v10) (e 2) = true) ∨ ((adj m (v10) (e 1) = true) ∨ ((v10 = e 1) ∨ (v10 = e 2))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=10) (r:=.not 10) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h10,Function.update]
  have h12 (e : Env n) : Holds (round n 3 m program p) 12 e ↔ (adj m (e 1) (e 2) = true) ∧ (¬ (∃ v10 : Fin n, ¬ ((adj m (v10) (e 2) = true) ∨ ((adj m (v10) (e 1) = true) ∨ ((v10 = e 1) ∨ (v10 = e 2)))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=11) (r:=.and 1 11) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h1,h11,Function.update]
  have h13 (e : Env n) : Holds (round n 3 m program p) 13 e ↔ ∃ v13 : Fin n, (adj m (e 1) (v13) = true) ∧ (¬ (∃ v10 : Fin n, ¬ ((adj m (v10) (v13) = true) ∨ ((adj m (v10) (e 1) = true) ∨ ((v10 = e 1) ∨ (v10 = v13)))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=12) (r:=.ex 2 12) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h12,Function.update]
  have h14 (e : Env n) : Holds (round n 3 m program p) 14 e ↔ ∃ v14 : Fin n, ∃ v13 : Fin n, (adj m (v14) (v13) = true) ∧ (¬ (∃ v10 : Fin n, ¬ ((adj m (v10) (v13) = true) ∨ ((adj m (v10) (v14) = true) ∨ ((v10 = v14) ∨ (v10 = v13)))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=13) (r:=.ex 1 13) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h13,Function.update]
  intro e
  exact h14 e

theorem iterEnd (n m : Nat) : ∀ k (s : List Nat),
    iter n 3 m program (k+1) s = round n 3 m program (iter n 3 m program k s) := by
  intro k; induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (round n 3 m program s)

set_option maxRecDepth 20000 in
theorem allBits {n m} (a : Fin n) (p : List Nat) {P : Prop}
    (h : Tag (n:=n) (round n 3 m program p) 14 (fun _ => P)) :
    getRel (round n 3 m program p) 14 = 2 ^ (n^3) - 1 ↔ P := by
  constructor
  · intro eq
    apply (h (fun _ => a)).1
    unfold Holds
    rw [eq,Nat.testBit_two_pow_sub_one]
    simpa using pack_lt (fun _ => a)
  · intro hq
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < n^3
    · obtain ⟨x,y,z,hx,hy,hz,he⟩ := enc_of_lt ht
      let e : Env n := fun i => if i=1 then ⟨x,hx⟩ else if i=2 then ⟨y,hy⟩ else ⟨z,hz⟩
      have hp : pack e = t := by simpa [pack,e] using he.symm
      have ok := (h e).2 hq
      simpa only [Holds,hp,ht,decide_true] using ok
    · rw [rule_read (i:=13) (r:=.ex 1 13) program p (by rfl) (by decide) (by unfold positiveReads; decide)]
      simp [evalRule,tb_maskOf,ht]

theorem iterQ {n m : Nat} (hn : 1 ≤ n) (k : Nat) (hk : 1 ≤ k) :
    (getRel (iter n 3 m program k (program.map fun _ => 0)) program.length == 2 ^ (n ^ 3) - 1) = true ↔ Q (n:=n) m := by
  have len : program.length = 14 := by decide
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [iterEnd, len, beq_iff_eq]
  exact allBits ⟨0, hn⟩ _ (spec m _)

theorem ansQ {n m : Nat} (hn : 1 ≤ n) : answer n 3 m program = true ↔ Q (n:=n) m := by
  have hpos : 0 < n ^ 3 := by positivity
  have len : program.length = 14 := by decide
  exact iterQ hn (program.length * n ^ 3) (by rw [len]; omega)

theorem settled {n m : Nat} (hn : 1 ≤ n) (k : Nat) (hk : program.length * n ^ 3 ≤ k) :
    (getRel (iter n 3 m program k (program.map fun _ => 0)) program.length == 2 ^ (n ^ 3) - 1) = answer n 3 m program := by
  have hpos : 0 < n ^ 3 := by positivity
  have len : program.length = 14 := by decide
  apply Bool.eq_iff_iff.mpr
  rw [iterQ hn k (by rw [len] at hk; omega), ansQ hn]

theorem glue {n : Nat} (m : Nat) : Q (n:=n) m ↔ (∃ a b : ℕ, a < n ∧ b < n ∧ adj m a b = true ∧
      ∀ v : ℕ, v < n → v ≠ a → v ≠ b → (adj m a v = true ∨ adj m b v = true)) := by
  unfold Q
  constructor
  · rintro ⟨a, b, hab, h⟩
    refine ⟨a, b, a.isLt, b.isLt, hab, ?_⟩
    intro v hv hva hvb
    by_contra hc
    apply h
    refine ⟨⟨v, hv⟩, ?_⟩
    rintro (h1 | h1 | h1 | h1)
    · exact hc (Or.inr (by rw [adjS]; exact h1))
    · exact hc (Or.inl (by rw [adjS]; exact h1))
    · exact hva (by rw [← h1])
    · exact hvb (by rw [← h1])
  · rintro ⟨a, b, ha, hb, hab, h⟩
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, ?_⟩
    rintro ⟨v, hv⟩
    apply hv
    by_cases h1 : v = ⟨a, ha⟩
    · exact Or.inr (Or.inr (Or.inl h1))
    by_cases h2 : v = ⟨b, hb⟩
    · exact Or.inr (Or.inr (Or.inr h2))
    rcases h v.val v.isLt (fun e => h1 (Fin.ext e)) (fun e => h2 (Fin.ext e)) with h3 | h3
    · exact Or.inr (Or.inl (by rw [adjS]; exact h3))
    · exact Or.inl (by rw [adjS]; exact h3)


end PEqualNP.Outside.L_lib_25104

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_25104 in
theorem PEqualNP.Outside.L_lib_25104 : ∀ n m : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.eq 3 1, PEqualNP.UniformTemplate.Rule.eq 3 2, PEqualNP.UniformTemplate.Rule.E 3 1, PEqualNP.UniformTemplate.Rule.E 3 2, PEqualNP.UniformTemplate.Rule.or 2 3, PEqualNP.UniformTemplate.Rule.or 4 6, PEqualNP.UniformTemplate.Rule.or 5 7, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.ex 3 9, PEqualNP.UniformTemplate.Rule.not 10, PEqualNP.UniformTemplate.Rule.and 1 11, PEqualNP.UniformTemplate.Rule.ex 2 12, PEqualNP.UniformTemplate.Rule.ex 1 13]
  PEqualNP.UniformTemplate.WellFormed 3 false T = true ∧
  (PEqualNP.UniformTemplate.answer n 3 m T = true ↔
    (∃ a b : ℕ, a < n ∧ b < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧
      ∀ v : ℕ, v < n → v ≠ a → v ≠ b → (PEqualNP.UniformTemplate.adj m a v = true ∨ PEqualNP.UniformTemplate.adj m b v = true))) := by
  intro n m hn
  show WellFormed 3 false program = true ∧ (answer n 3 m program = true ↔ _)
  exact ⟨by decide, (ansQ hn).trans (glue m)⟩
