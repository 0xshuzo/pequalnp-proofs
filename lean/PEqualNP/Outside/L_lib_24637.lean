import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_24637

namespace PEqualNP.Outside.L_lib_24637

open PEqualNP.UniformTemplate

abbrev round (n r m : ℕ) (rules : List Rule) (prv : List ℕ) : List ℕ :=
  PEqualNP.UniformTemplate.round n r m rules prv

theorem if_pos {α : Sort _} {c : Prop} [Decidable c] {t e : α} (h : c) : ite c t e = t := by
  simp [h]

theorem if_neg {α : Sort _} {c : Prop} [Decidable c] {t e : α} (h : ¬ c) : ite c t e = e := by
  simp [h]

def code {n R : ℕ} (f : Fin R → Fin n) : ℕ := (finFunctionFinEquiv f : ℕ)

def Rep (n R w : ℕ) (P : (Fin R → Fin n) → Prop) : Prop :=
  w < 2 ^ (n ^ R) ∧ ∀ f : Fin R → Fin n, (w.testBit (code f) = true ↔ P f)

lemma code_lt {n R : ℕ} (f : Fin R → Fin n) : code f < n ^ R := (finFunctionFinEquiv f).isLt

lemma code_surj {n R t : ℕ} (h : t < n ^ R) : ∃ f : Fin R → Fin n, code f = t := by
  refine ⟨finFunctionFinEquiv.symm ⟨t, h⟩, ?_⟩
  unfold code
  rw [Equiv.apply_symm_apply]

lemma dig_code {n R : ℕ} (f : Fin R → Fin n) (x : Fin R) :
    dig n (code f) (x.val + 1) = (f x).val := by
  have h : finFunctionFinEquiv.symm (finFunctionFinEquiv f) = f := Equiv.symm_apply_apply _ _
  have h2 := congrArg (fun g => (g x).val) h
  simp only [finFunctionFinEquiv_symm_apply_val] at h2
  unfold dig code
  rw [Nat.add_sub_cancel]
  exact h2

lemma setDig_code {n R : ℕ} (f : Fin R → Fin n) (x : Fin R) (v : Fin n) :
    setDig n (code f) (x.val + 1) v.val = code (Function.update f x v) := by
  unfold setDig
  rw [dig_code, Nat.add_sub_cancel]
  unfold code
  rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
    ← Finset.sum_erase_add (f := fun i : Fin R => (Function.update f x v i : ℕ) * n ^ (i : ℕ)) _
      (Finset.mem_univ x)]
  have : ∑ i ∈ Finset.univ.erase x, (Function.update f x v i : ℕ) * n ^ (i : ℕ)
      = ∑ i ∈ Finset.univ.erase x, (f i : ℕ) * n ^ (i : ℕ) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this, Function.update_self, Nat.add_sub_cancel]

lemma maskOf_testBit (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    have hs : maskOf (N+1) p = if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
      unfold maskOf
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [hs]
    by_cases h : t = N
    · subst h
      cases hp : p t
      · simp [ih, hp]
      · simp [ih, hp, Nat.one_shiftLeft]
    · have h1 : decide (t < N+1) = decide (t < N) := by
        rw [decide_eq_decide]; omega
      rw [h1]
      cases hp : p N
      · rw [if_neg (by simp), ih]
      · rw [if_pos rfl, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow_of_ne (Ne.symm h),
          Bool.or_false]

lemma maskOf_rep {n R : ℕ} (p : ℕ → Bool) (P : (Fin R → Fin n) → Prop)
    (h : ∀ f : Fin R → Fin n, p (code f) = true ↔ P f) : Rep n R (maskOf (n ^ R) p) P := by
  constructor
  · apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [maskOf_testBit]
    have : ¬ i < n ^ R := by omega
    simp [this]
  · intro f
    rw [maskOf_testBit]
    simp [code_lt f, h f]

lemma Rep.congr {n R w : ℕ} {P Q : (Fin R → Fin n) → Prop} (h : Rep n R w P)
    (e : ∀ f, P f ↔ Q f) : Rep n R w Q :=
  ⟨h.1, fun f => (h.2 f).trans (e f)⟩

lemma Rep.and {n R a b : ℕ} {P Q : (Fin R → Fin n) → Prop} (h : Rep n R a P) (h' : Rep n R b Q) :
    Rep n R (a &&& b) (fun f => P f ∧ Q f) := by
  refine ⟨Nat.and_lt_two_pow _ h'.1, fun f => ?_⟩
  rw [Nat.testBit_and, Bool.and_eq_true, h.2 f, h'.2 f]

lemma Rep.or {n R a b : ℕ} {P Q : (Fin R → Fin n) → Prop} (h : Rep n R a P) (h' : Rep n R b Q) :
    Rep n R (a ||| b) (fun f => P f ∨ Q f) := by
  refine ⟨Nat.or_lt_two_pow h.1 h'.1, fun f => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true, h.2 f, h'.2 f]

lemma Rep.not {n R a : ℕ} {P : (Fin R → Fin n) → Prop} (h : Rep n R a P) :
    Rep n R ((2 ^ (n ^ R) - 1) ^^^ a) (fun f => ¬ P f) := by
  have hp : 0 < 2 ^ (n ^ R) := Nat.two_pow_pos _
  refine ⟨Nat.xor_lt_two_pow (by omega) h.1, fun f => ?_⟩
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  show _ ↔ ¬ P f
  rw [← h.2 f]
  simp [code_lt f]

lemma Rep.full {n R w : ℕ} {c : Prop} [Decidable c] (h : Rep n R w (fun _ => c)) :
    w = if c then 2 ^ (n ^ R) - 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < n ^ R
  · obtain ⟨f, rfl⟩ := code_surj ht
    have := h.2 f
    split_ifs with hc
    · rw [Nat.testBit_two_pow_sub_one, this.2 hc]; simp [ht]
    · rw [Nat.zero_testBit]
      exact Bool.eq_false_iff.2 (fun e => hc (this.1 e))
  · have hw : w.testBit t = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hw]
    split_ifs
    · rw [Nat.testBit_two_pow_sub_one]; simp [ht]
    · simp

lemma Rep.zero {n R : ℕ} {P : (Fin R → Fin n) → Prop} (h : ∀ f, ¬ P f) : Rep n R 0 P :=
  ⟨Nat.two_pow_pos _, fun f => by simp [h f]⟩

lemma round_snoc (n R m : ℕ) (l : List Rule) (a : Rule) (prv : List ℕ) :
    round n R m (l ++ [a]) prv = round n R m l prv ++ [evalRule n R m prv (round n R m l prv) a] := by
  unfold round PEqualNP.UniformTemplate.round
  rw [List.foldl_append]
  rfl

lemma round_length (n R m : ℕ) (l : List Rule) (prv : List ℕ) :
    (round n R m l prv).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih => rw [round_snoc]; simp [ih]

lemma round_get (n R m : ℕ) (l : List Rule) (prv : List ℕ) (p : ℕ) (rl : Rule)
    (h : l[p]? = some rl) :
    getRel (round n R m l prv) (p+1)
      = evalRule n R m prv ((round n R m l prv).take p) rl := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l a ih =>
    have hlen := round_length n R m l prv
    rw [round_snoc]
    unfold getRel
    rw [Nat.add_sub_cancel]
    by_cases hp : p < l.length
    · rw [List.getElem?_append_left hp] at h
      have := ih h
      unfold getRel at this
      rw [Nat.add_sub_cancel] at this
      rw [List.getD_append _ _ _ _ (by omega), List.take_append_of_le_length (by omega)]
      exact this
    · have hp2 : p < (l ++ [a]).length := (List.getElem?_eq_some_iff.1 h).1
      have hpe : p = l.length := by simp at hp2; omega
      subst hpe
      simp at h
      subst h
      rw [List.take_left' hlen, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega)]
      simp [hlen]

lemma getRel_take (l : List ℕ) (p a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ p) :
    getRel (l.take p) a = getRel l a := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]

section
variable {n R m : ℕ} {K : List Rule} {prv : List ℕ} {p a b : ℕ}

lemma s_prev (h : K[p]? = some (.prev a)) {P : (Fin R → Fin n) → Prop}
    (hP : Rep n R (getRel prv a) P) : Rep n R (getRel (round n R m K prv) (p+1)) P := by
  rw [round_get _ _ _ _ _ _ _ h]; exact hP

lemma s_and (h : K[p]? = some (.and a b)) (ha : 1 ≤ a ∧ a ≤ p) (hb : 1 ≤ b ∧ b ≤ p)
    {P Q : (Fin R → Fin n) → Prop}
    (hP : Rep n R (getRel (round n R m K prv) a) P)
    (hQ : Rep n R (getRel (round n R m K prv) b) Q) :
    Rep n R (getRel (round n R m K prv) (p+1)) (fun f => P f ∧ Q f) := by
  rw [round_get _ _ _ _ _ _ _ h]
  simp only [evalRule]
  rw [getRel_take _ _ _ ha.1 ha.2, getRel_take _ _ _ hb.1 hb.2]
  exact hP.and hQ

lemma s_or (h : K[p]? = some (.or a b)) (ha : 1 ≤ a ∧ a ≤ p) (hb : 1 ≤ b ∧ b ≤ p)
    {P Q : (Fin R → Fin n) → Prop}
    (hP : Rep n R (getRel (round n R m K prv) a) P)
    (hQ : Rep n R (getRel (round n R m K prv) b) Q) :
    Rep n R (getRel (round n R m K prv) (p+1)) (fun f => P f ∨ Q f) := by
  rw [round_get _ _ _ _ _ _ _ h]
  simp only [evalRule]
  rw [getRel_take _ _ _ ha.1 ha.2, getRel_take _ _ _ hb.1 hb.2]
  exact hP.or hQ

lemma s_not (h : K[p]? = some (.not a)) (ha : 1 ≤ a ∧ a ≤ p)
    {P : (Fin R → Fin n) → Prop}
    (hP : Rep n R (getRel (round n R m K prv) a) P) :
    Rep n R (getRel (round n R m K prv) (p+1)) (fun f => ¬ P f) := by
  rw [round_get _ _ _ _ _ _ _ h]
  simp only [evalRule]
  rw [getRel_take _ _ _ ha.1 ha.2]
  exact hP.not

lemma s_ex (x : Fin R) (h : K[p]? = some (.ex (x.val+1) a)) (ha : 1 ≤ a ∧ a ≤ p)
    {P : (Fin R → Fin n) → Prop}
    (hP : Rep n R (getRel (round n R m K prv) a) P) :
    Rep n R (getRel (round n R m K prv) (p+1)) (fun f => ∃ v, P (Function.update f x v)) := by
  rw [round_get _ _ _ _ _ _ _ h]
  simp only [evalRule]
  rw [getRel_take _ _ _ ha.1 ha.2]
  apply maskOf_rep
  intro f
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, ht⟩
    rw [List.mem_range] at hv
    refine ⟨⟨v, hv⟩, ?_⟩
    rw [← hP.2, ← setDig_code]
    exact ht
  · rintro ⟨v, hv⟩
    refine ⟨v.val, List.mem_range.2 v.isLt, ?_⟩
    rw [setDig_code, hP.2]
    exact hv

lemma s_eq (x y : Fin R) (h : K[p]? = some (.eq (x.val+1) (y.val+1))) :
    Rep n R (getRel (round n R m K prv) (p+1)) (fun f => f x = f y) := by
  rw [round_get _ _ _ _ _ _ _ h]
  simp only [evalRule]
  apply maskOf_rep
  intro f
  rw [dig_code, dig_code, beq_iff_eq, Fin.val_inj]

lemma s_lt (x y : Fin R) (h : K[p]? = some (.lt (x.val+1) (y.val+1))) :
    Rep n R (getRel (round n R m K prv) (p+1)) (fun f => f x < f y) := by
  rw [round_get _ _ _ _ _ _ _ h]
  simp only [evalRule]
  apply maskOf_rep
  intro f
  rw [dig_code, dig_code, decide_eq_true_eq, Fin.lt_def]

end

lemma iter_succ' (n R m : ℕ) (K : List Rule) (k : ℕ) (s : List ℕ) :
    iter n R m K (k+1) s = round n R m K (iter n R m K k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    show iter n R m K (k+1) (round n R m K s) = _
    rw [ih]
    rfl

lemma getRel_zero (K : List Rule) (a : ℕ) : getRel (K.map fun _ => 0) a = 0 := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases K[a-1]? <;> rfl

def okRule (R d j : ℕ) : Rule → Prop
  | .E a b => (1 ≤ a ∧ a ≤ R) ∧ (1 ≤ b ∧ b ≤ R)
  | .eq a b => (1 ≤ a ∧ a ≤ R) ∧ (1 ≤ b ∧ b ≤ R)
  | .lt a b => (1 ≤ a ∧ a ≤ R) ∧ (1 ≤ b ∧ b ≤ R)
  | .and i k => (1 ≤ i ∧ i ≤ j) ∧ (1 ≤ k ∧ k ≤ j)
  | .or i k => (1 ≤ i ∧ i ≤ j) ∧ (1 ≤ k ∧ k ≤ j)
  | .not i => 1 ≤ i ∧ i ≤ j
  | .ex a i => (1 ≤ a ∧ a ≤ R) ∧ (1 ≤ i ∧ i ≤ j)
  | .prev i => 1 ≤ i ∧ i ≤ d

lemma wfAux_of (R d : ℕ) (l : List Rule) (j : ℕ)
    (h : ∀ p rl, l[p]? = some rl → okRule R d (j+p) rl) : wfAux R d true j l = true := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih =>
    have h0 := h 0 a (by simp)
    have hr : wfAux R d true (j+1) l = true := by
      apply ih
      intro p rl hp
      have := h (p+1) rl (by simpa using hp)
      rwa [show j + 1 + p = j + (p+1) by omega]
    unfold wfAux
    rw [Bool.and_eq_true]
    refine ⟨?_, hr⟩
    cases a <;> simp only [okRule, Nat.add_zero] at h0 <;> simp [h0]

lemma wf_range (R len : ℕ) (g : ℕ → Rule) (hl : 0 < len)
    (h : ∀ p, p < len → okRule R len p (g p)) :
    WellFormed R true ((List.range len).map g) = true := by
  unfold WellFormed
  rw [Bool.and_eq_true]
  constructor
  · cases len with
    | zero => omega
    | succ k => simp [List.range_succ]
  · apply wfAux_of
    intro p rl hp
    rw [List.getElem?_map] at hp
    by_cases hpl : p < len
    · rw [List.getElem?_range hpl] at hp
      simp at hp
      subst hp
      simpa using h p hpl
    · rw [List.getElem?_eq_none (by simp; omega)] at hp
      simp at hp

lemma get_range (len : ℕ) (g : ℕ → Rule) (p : ℕ) (h : p < len) :
    ((List.range len).map g)[p]? = some (g p) := by
  rw [List.getElem?_map, List.getElem?_range h]; rfl

lemma zero_case (L : ℕ) (hL : 1 ≤ L) :
    ∃ K : List Rule, WellFormed 2 true K = true ∧ K.length ≤ 4 * L + 6 ∧
    ∀ n m k : ℕ, 1 ≤ n →
      getRel (iter n 2 m K k (K.map fun _ => 0)) K.length =
        (if k ≤ L then 0 else 2 ^ (n ^ 2) - 1) := by
  let g : ℕ → Rule := fun p => if p = 0 then .eq 1 1 else .prev p
  refine ⟨(List.range (L+1)).map g, ?_, ?_, ?_⟩
  · apply wf_range _ _ _ (by omega)
    intro p hp
    simp only [g]
    split_ifs
    · simp [okRule]
    · simp only [okRule]; omega
  · simp; omega
  · intro n m k _
    set K := (List.range (L+1)).map g with hK
    have inv : ∀ k p, p < L+1 →
        Rep n 2 (getRel (iter n 2 m K k (K.map fun _ => 0)) (p+1)) (fun _ => p+1 ≤ k) := by
      intro k
      induction k with
      | zero =>
        intro p _
        show Rep n 2 (getRel (K.map fun _ => 0) (p+1)) _
        rw [getRel_zero]
        exact Rep.zero (fun _ => by omega)
      | succ k ih =>
        intro p hp
        rw [iter_succ']
        have hg : K[p]? = some (g p) := get_range _ _ _ hp
        by_cases h0 : p = 0
        · subst h0
          have : K[0]? = some (.eq ((0 : Fin 2).val+1) ((0 : Fin 2).val+1)) := hg
          exact (s_eq _ _ this).congr (fun f => by simp)
        · have : K[p]? = some (.prev p) := by rw [hg]; simp [g, h0]
          obtain ⟨q, rfl⟩ : ∃ q, p = q+1 := ⟨p-1, by omega⟩
          exact s_prev this ((ih q (by omega)).congr (fun _ => by omega))
    have hlen : K.length = L+1 := by simp [hK]
    rw [hlen]
    rw [(inv k L (by omega)).full]
    by_cases h : k ≤ L
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]

def blockRule (r i : ℕ) : ℕ → Rule
  | 0 => .and (r+1-i) (2+r+10*i)
  | 1 => .ex (if i = 0 then 2 else 1) (2+r+10*i+1)
  | 2 => .eq (i+1) (if i = 0 then 2 else 1)
  | 3 => .and (2+r+10*i+3) (2+r+10*i+2)
  | 4 => .ex (i+1) (2+r+10*i+4)
  | 5 => .lt (if i = 0 then 2 else 1) (i+1)
  | 6 => .and (2+r+10*i+6) (2+r+10*i+5)
  | 7 => .ex (if i = 0 then 2 else 1) (2+r+10*i+7)
  | 8 => .not (2+r+10*i+8)
  | _ => .and (2+r+10*i+1) (2+r+10*i+9)

def flagRule (r R j : ℕ) : ℕ → Rule
  | 0 => if j = 0 then .eq 1 1 else .prev (2+11*r+R+5+4*j)
  | 1 => .and (2+11*r+R+3) (2+11*r+R+5+4*j+1)
  | 2 => .prev (2+11*r+R+5+4*j+4)
  | _ => .or (2+11*r+R+5+4*j+3) (2+11*r+R+5+4*j+2)

def ruleAt (r R L p : ℕ) : Rule :=
  if p = 0 then .prev (2+11*r+R+5)
  else if p = 1 then .not 1
  else if p < 2+r then .ex (r-(p-2)) (2+(p-2))
  else if p < 2+11*r then blockRule r ((p-(2+r))/10) ((p-(2+r))%10)
  else if p = 2+11*r then .or 1 (2+11*r)
  else if p = 2+11*r+1 then .not (2+11*r+1)
  else if p < 2+11*r+2+R then .ex (p-(2+11*r+2)+1) (2+11*r+2+(p-(2+11*r+2)))
  else if p = 2+11*r+R+2 then .not (2+11*r+R+2)
  else if p = 2+11*r+R+3 then .not (2+11*r+R+3)
  else if p = 2+11*r+R+4 then .and (2+11*r+1) (2+11*r+R+4)
  else if p < 2+11*r+R+5+4*L then flagRule r R ((p-(2+11*r+R+5))/4) ((p-(2+11*r+R+5))%4)
  else .prev (2+11*r+R+5+4*L)

lemma ruleAt_E (r R L k : ℕ) (hk : k < r) : ruleAt r R L (2+k) = .ex (r-k) (2+k) := by
  unfold ruleAt
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 2+k-2 = k by omega]

lemma ruleAt_block (r R L i t : ℕ) (hi : i < r) (ht : t < 10) :
    ruleAt r R L (2+r+10*i+t) = blockRule r i t := by
  unfold ruleAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (2+r+10*i+t - (2+r))/10 = i by omega, show (2+r+10*i+t - (2+r))%10 = t by omega]

lemma ruleAt_or (r R L : ℕ) (hr : 1 ≤ r) : ruleAt r R L (2+11*r) = .or 1 (2+11*r) := by
  unfold ruleAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

lemma ruleAt_not1 (r R L : ℕ) (hr : 1 ≤ r) : ruleAt r R L (2+11*r+1) = .not (2+11*r+1) := by
  unfold ruleAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos rfl]

lemma ruleAt_ex (r R L k : ℕ) (hr : 1 ≤ r) (hk : k < R) :
    ruleAt r R L (2+11*r+2+k) = .ex (k+1) (2+11*r+2+k) := by
  unfold ruleAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 2+11*r+2+k - (2+11*r+2) = k by omega]

lemma ruleAt_w (r R L : ℕ) (hr : 1 ≤ r) : ruleAt r R L (2+11*r+R+2) = .not (2+11*r+R+2) := by
  unfold ruleAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

lemma ruleAt_nw (r R L : ℕ) (hr : 1 ≤ r) : ruleAt r R L (2+11*r+R+3) = .not (2+11*r+R+3) := by
  unfold ruleAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

lemma ruleAt_s (r R L : ℕ) (hr : 1 ≤ r) :
    ruleAt r R L (2+11*r+R+4) = .and (2+11*r+1) (2+11*r+R+4) := by
  unfold ruleAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos rfl]

lemma ruleAt_flag (r R L j t : ℕ) (hr : 1 ≤ r) (hj : j < L) (ht : t < 4) :
    ruleAt r R L (2+11*r+R+5+4*j+t) = flagRule r R j t := by
  unfold ruleAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (2+11*r+R+5+4*j+t - (2+11*r+R+5))/4 = j by omega,
    show (2+11*r+R+5+4*j+t - (2+11*r+R+5))%4 = t by omega]

lemma ruleAt_last (r R L : ℕ) (hr : 1 ≤ r) :
    ruleAt r R L (2+11*r+R+5+4*L) = .prev (2+11*r+R+5+4*L) := by
  unfold ruleAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma ruleAt_ok (r R L p : ℕ) (hr : 1 ≤ r) (hrR : r ≤ R) (hR : 2 ≤ R) (hL : 1 ≤ L)
    (hp : p < 2+11*r+R+5+4*L+1) : okRule R (2+11*r+R+5+4*L+1) p (ruleAt r R L p) := by
  unfold ruleAt
  have oi : ∀ (c : Prop) [Decidable c] (a b : Rule),
      (c → okRule R (2+11*r+R+5+4*L+1) p a) → (¬ c → okRule R (2+11*r+R+5+4*L+1) p b) →
      okRule R (2+11*r+R+5+4*L+1) p (if c then a else b) := by
    intro c _ a b ha hb
    by_cases h : c
    · rw [if_pos h]; exact ha h
    · rw [if_neg h]; exact hb h
  refine oi _ _ _ (fun h1 => ?_) (fun h1 => oi _ _ _ (fun h2 => ?_) (fun h2 =>
    oi _ _ _ (fun h3 => ?_) (fun h3 => oi _ _ _ (fun h4 => ?_) (fun h4 =>
    oi _ _ _ (fun h5 => ?_) (fun h5 => oi _ _ _ (fun h6 => ?_) (fun h6 =>
    oi _ _ _ (fun h7 => ?_) (fun h7 => oi _ _ _ (fun h8 => ?_) (fun h8 =>
    oi _ _ _ (fun h9 => ?_) (fun h9 => oi _ _ _ (fun h10 => ?_) (fun h10 =>
    oi _ _ _ (fun h11 => ?_) (fun h11 => ?_)))))))))))
  · simp only [okRule]; omega
  · simp only [okRule]; omega
  · simp only [okRule]; omega
  · obtain ⟨i, t, ht, hi, rfl⟩ : ∃ i t, t < 10 ∧ i < r ∧ p = 2+r+10*i+t :=
      ⟨(p-(2+r))/10, (p-(2+r))%10, by omega, by omega, by omega⟩
    rw [show (2+r+10*i+t - (2+r))/10 = i by omega, show (2+r+10*i+t - (2+r))%10 = t by omega]
    have hj : 1 ≤ (if i = 0 then 2 else 1) ∧ (if i = 0 then 2 else 1) ≤ R := by
      split_ifs <;> omega
    interval_cases t <;> simp only [blockRule, okRule] <;> omega
  · simp only [okRule]; omega
  · simp only [okRule]; omega
  · simp only [okRule]; omega
  · simp only [okRule]; omega
  · simp only [okRule]; omega
  · simp only [okRule]; omega
  · obtain ⟨j, t, ht, hj, rfl⟩ : ∃ j t, t < 4 ∧ j < L ∧ p = 2+11*r+R+5+4*j+t :=
      ⟨(p-(2+11*r+R+5))/4, (p-(2+11*r+R+5))%4, by omega, by omega, by omega⟩
    rw [show (2+11*r+R+5+4*j+t - (2+11*r+R+5))/4 = j by omega,
      show (2+11*r+R+5+4*j+t - (2+11*r+R+5))%4 = t by omega]
    interval_cases t
    · simp only [flagRule]
      split_ifs
      · simp only [okRule]; omega
      · simp only [okRule]; omega
    all_goals simp only [flagRule, okRule]; omega
  · simp only [okRule]; omega

lemma flag_arith (j N k : ℕ) (hN : 0 < N) :
    ((j+1)*N ≤ k ∨ ((k+1) % N = 0 ∧ j*N ≤ k)) ↔ (j+1)*N ≤ k+1 := by
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · omega
    · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h1
      have : j*N < q*N := by rw [Nat.mul_comm q N]; omega
      have : j < q := Nat.lt_of_mul_lt_mul_right this
      have : (j+1)*N ≤ q*N := Nat.mul_le_mul_right N this
      rw [Nat.mul_comm q N] at this
      omega
  · intro h
    by_cases h' : (j+1)*N ≤ k
    · exact Or.inl h'
    · have e : k+1 = (j+1)*N := by omega
      refine Or.inr ⟨by rw [e]; exact Nat.mul_mod_left _ _, ?_⟩
      rw [Nat.add_mul] at e
      omega

lemma mod_arith (N k : ℕ) (hN : 0 < N) :
    (k % N + 1 = N → (k+1) % N = 0) ∧ (k % N + 1 ≠ N → (k+1) % N = k % N + 1) := by
  have h1 := Nat.mod_lt k hN
  have h2 : (k+1) % N = (k % N + 1) % N := (Nat.mod_add_mod k N 1).symm
  constructor
  · intro h; rw [h2, h, Nat.mod_self]
  · intro h; rw [h2, Nat.mod_eq_of_lt (by omega)]

lemma counter (r R L n m : ℕ) (hr : 1 ≤ r) (hrR : r ≤ R) (hR : 2 ≤ R)
    (K : List Rule) (hK : K = (List.range (2+11*r+R+5+4*L+1)).map (ruleAt r R L))
    (prv : List ℕ) (A : Finset (Fin r → Fin n)) (hA : ∃ g, g ∉ A)
    (hS : Rep n R (getRel prv (2+11*r+R+5)) (fun f => (fun a => f (Fin.castLE hrR a)) ∈ A)) :
    ∃ g, g ∉ A ∧
      Rep n R (getRel (round n R m K prv) (2+11*r+R+3))
        (fun _ => ∀ h, h ∈ insert g A) ∧
      Rep n R (getRel (round n R m K prv) (2+11*r+R+5))
        (fun f => (fun a => f (Fin.castLE hrR a)) ∈ insert g A ∧ ¬ ∀ h, h ∈ insert g A) := by
  have get : ∀ p, p < 2+11*r+R+5+4*L+1 → K[p]? = some (ruleAt r R L p) := by
    intro p hp; rw [hK]; exact get_range _ _ _ hp
  set s := round n R m K prv with hs
  have h1 : Rep n R (getRel s 1) (fun f => (fun a => f (Fin.castLE hrR a)) ∈ A) := by
    have : K[0]? = some (.prev (2+11*r+R+5)) := by
      rw [get 0 (by omega)]; rfl
    exact s_prev this hS
  have h2 : Rep n R (getRel s 2) (fun f => (fun a => f (Fin.castLE hrR a)) ∉ A) := by
    have : K[1]? = some (.not 1) := by
      rw [get 1 (by omega)]; rfl
    exact s_not this (by omega) h1

  have hE : ∀ k, k ≤ r → Rep n R (getRel s (2+k))
      (fun f => ∃ h, h ∉ A ∧ ∀ a : Fin r, a.val < r - k → f (Fin.castLE hrR a) = h a) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine h2.congr (fun f => ?_)
      constructor
      · intro h
        exact ⟨_, h, fun a _ => rfl⟩
      · rintro ⟨h, hh, e⟩
        have : (fun a => f (Fin.castLE hrR a)) = h := funext (fun a => e a (by omega))
        rw [this]; exact hh
    | succ k ih =>
      intro hk
      have hx : r - (k+1) < R := by omega
      have : K[2+k]? = some (.ex ((⟨r-(k+1), hx⟩ : Fin R).val+1) (2+k)) := by
        rw [get _ (by omega), ruleAt_E _ _ _ _ (by omega)]
        show _ = some (Rule.ex (r-(k+1)+1) (2+k))
        rw [show r-(k+1)+1 = r-k by omega]
      refine (s_ex _ this (by omega) (ih (by omega))).congr (fun f => ?_)
      constructor
      · rintro ⟨v, h, hh, e⟩
        refine ⟨h, hh, fun a ha => ?_⟩
        have := e a (by omega)
        rwa [Function.update_of_ne] at this
        intro c
        have := congrArg Fin.val c
        simp at this
        omega
      · rintro ⟨h, hh, e⟩
        refine ⟨h ⟨r-(k+1), by omega⟩, h, hh, fun a ha => ?_⟩
        by_cases c : a.val = r - (k+1)
        · have c1 : Fin.castLE hrR a = ⟨r-(k+1), hx⟩ := Fin.ext c
          have c2 : a = ⟨r-(k+1), by omega⟩ := Fin.ext c
          rw [c1, Function.update_self, c2]
        · rw [Function.update_of_ne]
          · exact e a (by omega)
          · intro d
            exact c (by simpa using congrArg Fin.val d)

  have hC : ∀ i, i ≤ r → ∃ g, g ∉ A ∧ Rep n R (getRel s (2+r+10*i))
      (fun f => ∀ a : Fin r, a.val < i → f (Fin.castLE hrR a) = g a) := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨g, hg⟩ := hA
      refine ⟨g, hg, (hE r le_rfl).congr (fun f => ?_)⟩
      constructor
      · intro _ a ha; omega
      · intro _; exact ⟨g, hg, fun a ha => by omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨g, hg, hCi⟩ := ih (by omega)
      have hir : i < r := by omega
      let x : Fin R := ⟨i, by omega⟩
      let y : Fin R := ⟨if i = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hy : (if i = 0 then 2 else 1) = y.val + 1 := by
        simp only [y]; split_ifs <;> rfl
      have hxy : x ≠ y := by
        intro c
        have := congrArg Fin.val c
        simp only [x, y] at this
        split_ifs at this <;> omega
      have gt : ∀ t, t < 10 → K[2+r+10*i+t]? = some (blockRule r i t) := by
        intro t ht
        rw [get _ (by omega), ruleAt_block _ _ _ _ _ hir ht]
      let P : Fin n → Prop := fun v => ∃ h, h ∉ A ∧
        (∀ a : Fin r, a.val < i → h a = g a) ∧ h ⟨i, hir⟩ = v
      have hEi := hE (r-(i+1)) (by omega)
      rw [show 2+(r-(i+1)) = r+1-i by omega] at hEi
      have g0 := s_and (m := m) (prv := prv) (gt 0 (by omega))
        (a := r+1-i) (b := 2+r+10*i) (by omega) (by omega) hEi hCi
      rw [← hs] at g0
      have hG : Rep n R (getRel s (2+r+10*i+1))
          (fun f => (∀ a : Fin r, a.val < i → f (Fin.castLE hrR a) = g a) ∧ P (f x)) := by
        refine g0.congr (fun f => ?_)
        constructor
        · rintro ⟨⟨h, hh, e⟩, c⟩
          refine ⟨c, h, hh, fun a ha => ?_, ?_⟩
          · rw [← e a (by omega), c a ha]
          · exact (e ⟨i, hir⟩ (by show i < r - (r - (i+1)); omega)).symm
        · rintro ⟨c, h, hh, e, ex⟩
          refine ⟨⟨h, hh, fun a ha => ?_⟩, c⟩
          by_cases d : a.val < i
          · rw [c a d, e a d]
          · have d1 : a = ⟨i, hir⟩ := Fin.ext (show a.val = i by omega)
            rw [d1, ex]; rfl
      have t1 : K[2+r+10*i+1]? = some (.ex (y.val+1) (2+r+10*i+1)) := by
        rw [gt 1 (by omega), ← hy]; rfl
      have g1 := s_ex (m := m) (prv := prv) y t1 (by omega) hG
      rw [← hs] at g1
      have hH : Rep n R (getRel s (2+r+10*i+2))
          (fun f => (∀ a : Fin r, a.val < i → Fin.castLE hrR a ≠ y →
            f (Fin.castLE hrR a) = g a) ∧ P (f x)) := by
        refine g1.congr (fun f => ?_)
        constructor
        · rintro ⟨v, c, hp⟩
          rw [Function.update_of_ne hxy] at hp
          refine ⟨fun a ha hay => ?_, hp⟩
          have := c a ha
          rwa [Function.update_of_ne hay] at this
        · rintro ⟨c, hp⟩
          by_cases hi0 : i = 0
          · refine ⟨f y, ?_⟩
            rw [Function.update_eq_self]
            exact ⟨fun a ha => by omega, hp⟩
          · have y0 : y.val = 0 := by simp only [y]; rw [if_neg hi0]
            refine ⟨g ⟨0, by omega⟩, fun a ha => ?_, by rwa [Function.update_of_ne hxy]⟩
            by_cases d : Fin.castLE hrR a = y
            · have d' : a.val = 0 := by
                have := congrArg Fin.val d
                simp at this
                omega
              have d1 : a = ⟨0, by omega⟩ := Fin.ext d'
              rw [d, Function.update_self, d1]
            · rw [Function.update_of_ne d]
              exact c a ha d
      have t2 : K[2+r+10*i+2]? = some (.eq (x.val+1) (y.val+1)) := by
        rw [gt 2 (by omega), ← hy]; rfl
      have g2 := s_eq (n := n) (m := m) (prv := prv) x y t2
      rw [← hs] at g2
      have g3 := s_and (m := m) (prv := prv) (gt 3 (by omega))
        (a := 2+r+10*i+3) (b := 2+r+10*i+2) (by omega) (by omega) g2 hH
      rw [← hs] at g3
      have t4 : K[2+r+10*i+4]? = some (.ex (x.val+1) (2+r+10*i+4)) := by
        rw [gt 4 (by omega)]; rfl
      have g4 := s_ex (m := m) (prv := prv) x t4 (by omega) g3
      rw [← hs] at g4
      have hCc : Rep n R (getRel s (2+r+10*i+5))
          (fun f => (∀ a : Fin r, a.val < i → Fin.castLE hrR a ≠ y →
            f (Fin.castLE hrR a) = g a) ∧ P (f y)) := by
        refine g4.congr (fun f => ?_)
        have key : ∀ v, (∀ a : Fin r, a.val < i → Fin.castLE hrR a ≠ y →
              Function.update f x v (Fin.castLE hrR a) = g a) ↔
            (∀ a : Fin r, a.val < i → Fin.castLE hrR a ≠ y → f (Fin.castLE hrR a) = g a) := by
          intro v
          refine forall_congr' (fun a => forall_congr' (fun ha => forall_congr' (fun _ => ?_)))
          rw [Function.update_of_ne]
          intro d
          have := congrArg Fin.val d
          simp [x] at this
          omega
        simp only [key, Function.update_self, Function.update_of_ne hxy.symm]
        constructor
        · rintro ⟨v, e, c, hp⟩
          exact ⟨c, e ▸ hp⟩
        · rintro ⟨c, hp⟩
          exact ⟨f y, rfl, c, hp⟩
      have t5 : K[2+r+10*i+5]? = some (.lt (y.val+1) (x.val+1)) := by
        rw [gt 5 (by omega), ← hy]; rfl
      have g5 := s_lt (n := n) (m := m) (prv := prv) y x t5
      rw [← hs] at g5
      have g6 := s_and (m := m) (prv := prv) (gt 6 (by omega))
        (a := 2+r+10*i+6) (b := 2+r+10*i+5) (by omega) (by omega) g5 hCc
      rw [← hs] at g6
      have t7 : K[2+r+10*i+7]? = some (.ex (y.val+1) (2+r+10*i+7)) := by
        rw [gt 7 (by omega), ← hy]; rfl
      have g7 := s_ex (m := m) (prv := prv) y t7 (by omega) g6
      rw [← hs] at g7
      have hLess : Rep n R (getRel s (2+r+10*i+8))
          (fun f => (∀ a : Fin r, a.val < i → Fin.castLE hrR a ≠ y →
            f (Fin.castLE hrR a) = g a) ∧ ∃ w, w < f x ∧ P w) := by
        refine g7.congr (fun f => ?_)
        have key : ∀ v, (∀ a : Fin r, a.val < i → Fin.castLE hrR a ≠ y →
              Function.update f y v (Fin.castLE hrR a) = g a) ↔
            (∀ a : Fin r, a.val < i → Fin.castLE hrR a ≠ y → f (Fin.castLE hrR a) = g a) := by
          intro v
          refine forall_congr' (fun a => forall_congr' (fun _ => forall_congr' (fun d => ?_)))
          rw [Function.update_of_ne d]
        simp only [key, Function.update_self, Function.update_of_ne hxy]
        constructor
        · rintro ⟨w, hw, c, hp⟩
          exact ⟨c, w, hw, hp⟩
        · rintro ⟨c, w, hw, hp⟩
          exact ⟨w, hw, c, hp⟩
      have g8 := s_not (m := m) (prv := prv) (gt 8 (by omega))
        (a := 2+r+10*i+8) (by omega) hLess
      rw [← hs] at g8
      have g9 := s_and (m := m) (prv := prv) (gt 9 (by omega))
        (a := 2+r+10*i+1) (b := 2+r+10*i+9) (by omega) (by omega) hG g8
      rw [← hs] at g9
      classical
      have hne : (Finset.univ.filter P).Nonempty :=
        ⟨g ⟨i, hir⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, g, hg, fun _ _ => rfl, rfl⟩⟩
      set v0 := (Finset.univ.filter P).min' hne with hv0
      have Pv0 : P v0 := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
      have vmin : ∀ w, P w → v0 ≤ w := fun w hw =>
        Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩)
      obtain ⟨g', hg', eg, ex⟩ := Pv0
      refine ⟨g', hg', ?_⟩
      rw [show 2+r+10*(i+1) = 2+r+10*i+9+1 by omega]
      refine g9.congr (fun f => ?_)
      constructor
      · rintro ⟨⟨c, hp⟩, hn⟩ a ha
        by_cases d : a.val < i
        · rw [c a d, eg a d]
        · have d1 : a = ⟨i, hir⟩ := Fin.ext (show a.val = i by omega)
          have : f x = v0 := by
            refine le_antisymm (not_lt.1 (fun lt => hn ⟨fun a ha _ => c a ha, v0, lt, ?_⟩))
              (vmin _ hp)
            exact ⟨g', hg', eg, ex⟩
          rw [d1, ex, ← this]; rfl
      · intro c
        have c' : ∀ a : Fin r, a.val < i → f (Fin.castLE hrR a) = g a := by
          intro a ha
          rw [c a (by omega), eg a ha]
        have fx : f x = v0 := by
          rw [← ex]
          exact c ⟨i, hir⟩ (by show i < i+1; omega)
        refine ⟨⟨c', fx ▸ ⟨g', hg', eg, ex⟩⟩, ?_⟩
        rintro ⟨_, w, hw, hp⟩
        rw [fx] at hw
        exact absurd (vmin w hp) (not_le.2 hw)
  obtain ⟨g, hg, hT⟩ := hC r le_rfl
  rw [show 2+r+10*r = 2+11*r by omega] at hT
  refine ⟨g, hg, ?_⟩
  have u0 : K[2+11*r]? = some (.or 1 (2+11*r)) := by
    rw [get _ (by omega), ruleAt_or _ _ _ hr]
  have hU : Rep n R (getRel s (2+11*r+1))
      (fun f => (fun a => f (Fin.castLE hrR a)) ∈ insert g A) := by
    refine (s_or u0 (by omega) (by omega) h1 hT).congr (fun f => ?_)
    rw [Finset.mem_insert, or_comm]
    refine or_congr_left ?_
    constructor
    · intro h; exact funext (fun a => h a a.isLt)
    · intro h a _; exact congrFun h a
  have u1 : K[2+11*r+1]? = some (.not (2+11*r+1)) := by
    rw [get _ (by omega), ruleAt_not1 _ _ _ hr]
  have hNU := s_not (m := m) (prv := prv) u1 (by omega) hU
  rw [← hs] at hNU
  have hQ : ∀ k, k ≤ R → Rep n R (getRel s (2+11*r+2+k))
      (fun f => ∃ f' : Fin R → Fin n, (∀ a : Fin R, k ≤ a.val → f' a = f a) ∧
        (fun a => f' (Fin.castLE hrR a)) ∉ insert g A) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine hNU.congr (fun f => ?_)
      constructor
      · intro h; exact ⟨f, fun _ _ => rfl, h⟩
      · rintro ⟨f', e, h⟩
        have : f' = f := funext (fun a => e a (by omega))
        rwa [this] at h
    | succ k ih =>
      intro hk
      have hkR : k < R := by omega
      have t : K[2+11*r+2+k]? = some (.ex ((⟨k, hkR⟩ : Fin R).val+1) (2+11*r+2+k)) := by
        rw [get _ (by omega), ruleAt_ex _ _ _ _ hr hkR]
      refine (s_ex _ t (by omega) (ih (by omega))).congr (fun f => ?_)
      constructor
      · rintro ⟨v, f', e, h⟩
        refine ⟨f', fun a ha => ?_, h⟩
        rw [e a (by omega), Function.update_of_ne]
        intro c
        have := congrArg Fin.val c
        simp at this
        omega
      · rintro ⟨f', e, h⟩
        refine ⟨f' ⟨k, hkR⟩, f', fun a ha => ?_, h⟩
        by_cases c : a = ⟨k, hkR⟩
        · rw [c, Function.update_self]
        · rw [Function.update_of_ne c]
          have : a.val ≠ k := fun d => c (Fin.ext d)
          exact e a (by omega)
  have w0 : K[2+11*r+R+2]? = some (.not (2+11*r+R+2)) := by
    rw [get _ (by omega), ruleAt_w _ _ _ hr]
  have hQR := hQ R le_rfl
  rw [show 2+11*r+2+R = 2+11*r+R+2 by omega] at hQR
  have hW0 := s_not (m := m) (prv := prv) w0 (by omega) hQR
  rw [← hs] at hW0
  have hW : Rep n R (getRel s (2+11*r+R+3)) (fun _ => ∀ h, h ∈ insert g A) := by
    refine hW0.congr (fun f => ?_)
    constructor
    · intro hn h
      by_contra c
      apply hn
      let f' : Fin R → Fin n := fun a => if ha : a.val < r then h ⟨a.val, ha⟩ else f a
      refine ⟨f', fun a ha => absurd a.isLt (by omega), ?_⟩
      have : (fun a => f' (Fin.castLE hrR a)) = h := by
        funext a
        simp [f']
      rw [this]; exact c
    · rintro hall ⟨f', _, h⟩
      exact h (hall _)
  have n0 : K[2+11*r+R+3]? = some (.not (2+11*r+R+3)) := by
    rw [get _ (by omega), ruleAt_nw _ _ _ hr]
  have hnW := s_not (m := m) (prv := prv) n0 (by omega) hW
  rw [← hs] at hnW
  have s0 : K[2+11*r+R+4]? = some (.and (2+11*r+1) (2+11*r+R+4)) := by
    rw [get _ (by omega), ruleAt_s _ _ _ hr]
  have hSn := s_and (m := m) (prv := prv) s0 (by omega) (by omega) hU hnW
  rw [← hs] at hSn
  exact ⟨hW, hSn⟩

lemma pos_case (r R L : ℕ) (hr : 1 ≤ r) (hrR : r ≤ R) (hR : 2 ≤ R) (hL : 1 ≤ L) (hR' : R ≤ r+2) :
    ∃ K : List Rule, WellFormed R true K = true ∧ K.length ≤ 4 * L + 18 * r + 6 ∧
    ∀ n m k : ℕ, 1 ≤ n →
      getRel (iter n R m K k (K.map fun _ => 0)) K.length =
        (if k ≤ L * n ^ r then 0 else 2 ^ (n ^ R) - 1) := by
  refine ⟨(List.range (2+11*r+R+5+4*L+1)).map (ruleAt r R L), ?_, ?_, ?_⟩
  · apply wf_range _ _ _ (by omega)
    intro p hp
    exact ruleAt_ok r R L p hr hrR hR hL hp
  · simp; omega
  · intro n m k hn
    set K := (List.range (2+11*r+R+5+4*L+1)).map (ruleAt r R L) with hK
    have get : ∀ p, p < 2+11*r+R+5+4*L+1 → K[p]? = some (ruleAt r R L p) := by
      intro p hp; rw [hK]; exact get_range _ _ _ hp
    have hN : 0 < n ^ r := Nat.pow_pos hn
    have inv : ∀ k,
        (∃ A : Finset (Fin r → Fin n), A.card = k % n ^ r ∧
          Rep n R (getRel (iter n R m K k (K.map fun _ => 0)) (2+11*r+R+5))
            (fun f => (fun a => f (Fin.castLE hrR a)) ∈ A)) ∧
        (∀ j, j < L →
          Rep n R (getRel (iter n R m K k (K.map fun _ => 0)) (2+11*r+R+5+4*j+4))
            (fun _ => (j+1) * n ^ r ≤ k)) ∧
        Rep n R (getRel (iter n R m K k (K.map fun _ => 0)) (2+11*r+R+5+4*L+1))
            (fun _ => L * n ^ r + 1 ≤ k) := by
      intro k
      induction k with
      | zero =>
        have z : ∀ a, getRel (iter n R m K 0 (K.map fun _ => 0)) a = 0 := fun a => getRel_zero K a
        refine ⟨⟨∅, by simp, ?_⟩, fun j _ => ?_, ?_⟩
        · rw [z]; exact Rep.zero (fun _ => by simp)
        · rw [z]
          refine Rep.zero (fun _ => ?_)
          have : 0 < (j+1) * n ^ r := Nat.mul_pos (by omega) hN
          omega
        · rw [z]; exact Rep.zero (fun _ => by omega)
      | succ k ih =>
        obtain ⟨⟨A, hAc, hAr⟩, hF, _⟩ := ih
        set prv := iter n R m K k (K.map fun _ => 0) with hprv
        rw [iter_succ', ← hprv]
        have hcardV : Fintype.card (Fin r → Fin n) = n ^ r := by simp
        have hlt : A.card < n ^ r := by rw [hAc]; exact Nat.mod_lt _ hN
        have hA : ∃ g, g ∉ A := by
          by_contra c
          have : A = Finset.univ := by
            rw [Finset.eq_univ_iff_forall]
            intro g
            by_contra d
            exact c ⟨g, d⟩
          rw [this, Finset.card_univ, hcardV] at hlt
          omega
        obtain ⟨g, hg, hW, hSn⟩ := counter r R L n m hr hrR hR K hK prv A hA hAr
        have hins : (insert g A).card = k % n ^ r + 1 := by
          rw [Finset.card_insert_of_notMem hg, hAc]
        have hfull : (∀ h, h ∈ insert g A) ↔ k % n ^ r + 1 = n ^ r := by
          rw [← Finset.eq_univ_iff_forall, ← Finset.card_eq_iff_eq_univ, hins, hcardV]
        have hmod := mod_arith (n ^ r) k hN
        have hWm : (∀ h, h ∈ insert g A) ↔ (k+1) % n ^ r = 0 := by
          rw [hfull]
          constructor
          · exact hmod.1
          · intro h
            by_contra c
            rw [hmod.2 c] at h
            omega
        set s := round n R m K prv with hs
        refine ⟨?_, ?_, ?_⟩
        · by_cases c : ∀ h, h ∈ insert g A
          · refine ⟨∅, ?_, hSn.congr (fun f => ?_)⟩
            · rw [hWm.1 c]; rfl
            · simp only [Finset.notMem_empty, iff_false]
              exact fun h => h.2 c
          · refine ⟨insert g A, ?_, hSn.congr (fun f => ?_)⟩
            · rw [hins, hmod.2 (fun e => c (hfull.2 e))]
            · exact ⟨fun h => h.1, fun h => ⟨h, c⟩⟩
        · intro j
          induction j using Nat.strong_induction_on with
          | _ j _ =>
            intro hj
            have gt : ∀ t, t < 4 → K[2+11*r+R+5+4*j+t]? = some (flagRule r R j t) := by
              intro t ht
              rw [get _ (by omega), ruleAt_flag _ _ _ _ _ hr hj ht]
            have f0 : Rep n R (getRel s (2+11*r+R+5+4*j+1)) (fun _ => j * n ^ r ≤ k) := by
              by_cases h0 : j = 0
              · have t : K[2+11*r+R+5+4*j+0]? = some
                    (.eq ((⟨0, by omega⟩ : Fin R).val+1) ((⟨0, by omega⟩ : Fin R).val+1)) := by
                  rw [gt 0 (by omega)]
                  simp [flagRule, h0]
                refine (s_eq _ _ t).congr (fun f => ?_)
                simp [h0]
              · have t : K[2+11*r+R+5+4*j+0]? = some (.prev (2+11*r+R+5+4*j)) := by
                  rw [gt 0 (by omega)]
                  simp [flagRule, h0]
                have := hF (j-1) (by omega)
                rw [show 2+11*r+R+5+4*(j-1)+4 = 2+11*r+R+5+4*j by omega,
                  show j-1+1 = j by omega] at this
                exact s_prev t this
            have f1 := s_and (m := m) (prv := prv) (gt 1 (by omega))
              (a := 2+11*r+R+3) (b := 2+11*r+R+5+4*j+1) (by omega) (by omega) hW f0
            rw [← hs] at f1
            have f2 : Rep n R (getRel s (2+11*r+R+5+4*j+2+1))
                (fun _ => (j+1) * n ^ r ≤ k) := s_prev (gt 2 (by omega)) (hF j hj)
            have f3 := s_or (m := m) (prv := prv) (gt 3 (by omega))
              (a := 2+11*r+R+5+4*j+3) (b := 2+11*r+R+5+4*j+2) (by omega) (by omega) f2 f1
            rw [← hs] at f3
            refine f3.congr (fun _ => ?_)
            rw [hWm]
            exact flag_arith j (n ^ r) k hN
        · have t : K[2+11*r+R+5+4*L]? = some (.prev (2+11*r+R+5+4*L)) := by
            rw [get _ (by omega), ruleAt_last _ _ _ hr]
          have := hF (L-1) (by omega)
          rw [show 2+11*r+R+5+4*(L-1)+4 = 2+11*r+R+5+4*L by omega,
            show L-1+1 = L by omega] at this
          exact (s_prev t this).congr (fun _ => by omega)
    have hlen : K.length = 2+11*r+R+5+4*L+1 := by simp [hK]
    rw [hlen, (inv k).2.2.full]
    by_cases h : k ≤ L * n ^ r
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]

end PEqualNP.Outside.L_lib_24637
end PEqualNP.Outside.L_lib_24637

open PEqualNP.Outside.L_lib_24637 in

open PEqualNP.Outside.L_lib_24637 in

theorem PEqualNP.Outside.L_lib_24637 : (∀ r L : ℕ, 1 ≤ L →
  ∃ K : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed (max r 2) true K = true ∧ K.length ≤ 4 * L + 18 * r + 6 ∧
    ∀ n m k : ℕ, 1 ≤ n →
      PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n (max r 2) m K k (K.map fun _ => 0)) K.length =
        (if k ≤ L * n ^ r then 0 else 2 ^ (n ^ (max r 2)) - 1)) := by
  intro r L hL
  by_cases hr : r = 0
  · subst hr
    obtain ⟨K, h1, h2, h3⟩ := zero_case L hL
    refine ⟨K, h1, by omega, fun n m k hn => ?_⟩
    have := h3 n m k hn
    simpa using this
  · exact pos_case r (max r 2) L (by omega) (le_max_left _ _) (le_max_right _ _) hL (by omega)
