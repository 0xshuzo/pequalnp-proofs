import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1894_aux

abbrev Word (m : Nat) := Fin m → Bool
abbrev Hidden (m : Nat) := Equiv.Perm (Fin m) × Word m
abbrev Probe (m : Nat) := (Fin m → Fin 4) × (Fin m → Fin 4)

abbrev fits (a : Fin 4) (v : Bool) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  a = 3 ∨ a = (if v then 1 else 2)

noncomputable def ans {m : Nat} (x : Hidden m) (p : Probe m) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter (fun s : Word m => ∀ i,
    fits (p.1 i) (s i) ∧ fits (p.2 (x.1 i)) (if x.2 i then !(s i) else s i))).card

noncomputable def changes {m q : Nat} (bank : Fin q → Probe m) (x y : Hidden m) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ : Finset (Fin q)).filter (fun j => ans x (bank j) ≠ ans y (bank j))

def separates {m q : Nat} (d : Nat) (bank : Fin q → Probe m) :=
  ∀ x y : Hidden m, x.2 ≠ y.2 → d ≤ (changes bank x y).card

abbrev signed (a : Fin 4) : Prop := a = 1 ∨ a = 2

def val (a : Fin 4) : Bool := a == 1

theorem valid_pin (a : Fin 4) (b : Bool) :
    fits a b ↔ a = 3 ∨ signed a ∧ b = val a := by
  fin_cases a <;> cases b <;> simp [fits,signed,val]

theorem pin_cases (a : Fin 4) : a = 0 ∨ a = 3 ∨ signed a := by
  fin_cases a <;> decide

def rev (r b : Bool) : Bool := bif r then !b else b

theorem rev_inj (r : Bool) : Function.Injective (rev r) := by
  cases r <;> intro a b h <;> cases a <;> cases b <;> simp_all [rev]

theorem rev_rev (r b : Bool) : rev r (rev r b) = b := by
  cases r <;> cases b <;> rfl

theorem rev_xor (r b c : Bool) : rev r b = c ↔ r = Bool.xor b c := by
  cases r <;> cases b <;> cases c <;> decide

def active {m : Nat} (π : Equiv.Perm (Fin m)) (p : Probe m) (i : Fin m) :=
  signed (p.1 i) ∧ signed (p.2 (π i))

def mask {m : Nat} (π : Equiv.Perm (Fin m)) (p : Probe m) (i : Fin m) :=
  Bool.xor (val (p.1 i)) (val (p.2 (π i)))

def Free {m : Nat} (π : Equiv.Perm (Fin m)) (p : Probe m) (i : Fin m) :=
  p.1 i = 3 ∧ p.2 (π i) = 3

def ok {m : Nat} (π : Equiv.Perm (Fin m)) (p : Probe m) (b : Word m) :=
  (∀ i, p.1 i ≠ 0 ∧ p.2 (π i) ≠ 0) ∧
    ∀ i, active π p i → b i = mask π p i

theorem local_ok (a c : Fin 4) (b : Bool) :
    (∃ s, fits a s ∧ fits c (rev b s)) ↔
      (a ≠ 0 ∧ c ≠ 0) ∧ (signed a ∧ signed c → b = Bool.xor (val a) (val c)) := by
  fin_cases a <;> fin_cases c <;> cases b <;> simp [fits,signed,rev,val,Bool.exists_bool]

theorem local_unique (a c : Fin 4) (b s t : Bool)
    (h₁ : fits a s ∧ fits c (rev b s)) (h₂ : fits a t ∧ fits c (rev b t))
    (hn : ¬(a = 3 ∧ c = 3)) : s = t := by
  have hh (r : Fin 4) (x y : Bool) (h : r ≠ 3) (hx : fits r x) (hy : fits r y) :
      x = y := by
    have hx' := ((valid_pin _ _).mp hx).resolve_left h
    have hy' := ((valid_pin _ _).mp hy).resolve_left h
    exact hx'.2.trans hy'.2.symm
  by_cases h : a=3
  · exact rev_inj b (hh _ _ _ (fun hc => hn ⟨h,hc⟩) h₁.2 h₂.2)
  · exact hh _ _ _ h h₁.1 h₂.1

theorem select_free (a c : Fin 4) (b s : Bool) (h : a=3 ∧ c=3) :
    fits a s ∧ fits c (rev b s) := by
  simp [fits,h.1,h.2]

theorem ans_value {m : Nat} (π : Equiv.Perm (Fin m)) (p : Probe m) (b : Word m) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ans (π,b) p = if ok π p b then 2^((Finset.univ.filter (Free π p)).card) else 0 := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let T := (Finset.univ : Finset (Word m)).filter (fun s => ∀ i,
    fits (p.1 i) (s i) ∧ fits (p.2 (π i)) (if b i then !(s i) else s i))
  have hT (s : Word m) : s ∈ T ↔ ∀ i,
      fits (p.1 i) (s i) ∧ fits (p.2 (π i)) (rev (b i) (s i)) := by
    have hr (r z : Bool) : (if r then !z else z) = rev r z := by cases r <;> simp [rev]
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and,hr]
  change T.card = _
  by_cases h : ok π p b
  · rw [ite_eq_left h]
    let I := (Finset.univ : Finset (Fin m)).filter (Free π p)
    have hi (i : Fin m) : i ∈ I ↔ Free π p i := by simp [I]
    have haveAt (i : Fin m) :
        ∃ s, fits (p.1 i) s ∧ fits (p.2 (π i)) (rev (b i) s) :=
      (local_ok _ _ _).mpr ⟨h.1 i,h.2 i⟩
    let sub (s : T) : I → Bool := fun i => s.val i.val
    have hsub : Function.Injective sub := by
      intro s t he
      apply Subtype.ext
      funext i
      by_cases hf : Free π p i
      · exact congrFun he ⟨i,(hi _).mpr hf⟩
      · exact local_unique _ _ _ _ _ ((hT _).mp s.property i) ((hT _).mp t.property i) hf
    have hsurj : Function.Surjective sub := by
      intro s
      let ss (i : Fin m) := if hh : i ∈ I then s ⟨i,hh⟩ else Classical.choose (haveAt i)
      have ht : ss ∈ T := (hT _).mpr (fun i => by
        by_cases hh : i ∈ I
        · simp only [ss,dite_eq_left hh]
          exact select_free _ _ _ _ ((hi _).mp hh)
        · simp only [ss,dite_eq_right hh]
          exact Classical.choose_spec (haveAt i))
      refine ⟨⟨ss,ht⟩,?_⟩
      funext i
      simp [sub,ss,i.property]
    have hc := Fintype.card_congr (Equiv.ofBijective sub ⟨hsub,hsurj⟩)
    rw [Fintype.card_coe] at hc
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at hc
    exact hc
  · rw [ite_eq_right h]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    have ha (i : Fin m) := (local_ok _ _ _).mp ⟨s i,(hT _).mp hs i⟩
    exact h ⟨fun i => (ha i).1, fun i => (ha i).2⟩

theorem ans_pos {m : Nat} {π : Equiv.Perm (Fin m)} {p : Probe m} {b : Word m} :
    0 < ans (π,b) p ↔ ok π p b := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  rw [ans_value]
  by_cases h : ok π p b <;> simp [h]

open Finset
open scoped Classical

noncomputable section

def first {m : Nat} (x : Hidden m) (i : Fin m) :=
  ans x ((fun k => if k=i then 1 else 3),fun _ => 1)

theorem first_exact {m : Nat} (x : Hidden m) (i : Fin m) : first x i = if x.2 i then 0 else 1 := by
  rcases x with ⟨p,b⟩
  let q : Probe m := (fun k => if k=i then 1 else 3,fun _ => 1)
  have hz : ∀ k, ¬ Free p q k := by simp [Free,q]
  have hs (k : Fin m) : active p q k ↔ k=i := by
    unfold active signed
    by_cases h : k=i <;> simp [q,h]
  have he (k : Fin m) (hk : k=i) : mask p q k=false := by simp [mask,val,q,hk]
  have hOK : ok p q b ↔ b i=false := by
    constructor
    · intro H
      exact (H.2 i ((hs i).mpr rfl)).trans (he i rfl)
    · intro H
      refine ⟨?_,?_⟩
      · intro k
        by_cases e : k=i <;> simp [q,e]
      · intro k hk
        have eq := (hs k).mp hk
        rw [eq,he i rfl]
        exact H
  change ans (p,b) q=_
  rw [ans_value]
  have EF : Finset.univ.filter (Free p q)=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk =>
    hz k (Finset.mem_filter.mp hk).2
  rw [EF]
  cases h : b i <;> simp [h,hOK]

def digit {m : Nat} (x : Hidden m) (j : Nat) (i : Fin m) := (x.1 i).val.testBit j
def totalDigits (m j : Nat) := ((Finset.univ : Finset (Fin m)).filter (fun i => i.val.testBit j=true)).card
def masked {m : Nat} (x : Hidden m) (j : Nat) (U : Finset (Fin m)) :=
  (U.filter (fun i => digit x j i=true)).card
def remaining {m : Nat} (x : Hidden m) (j : Nat) (U : Finset (Fin m)) :=
  (Finset.univ.filter (fun i => i∉U ∧ digit x j i=false)).card

theorem digit_total {m : Nat} (x : Hidden m) (j : Nat) : masked x j Finset.univ=totalDigits m j := by
  unfold masked totalDigits digit
  apply Finset.card_bijective x.1 x.1.bijective
  intro i
  simp

def second {m : Nat} (x : Hidden m) (j : Nat) (U : Finset (Fin m)) :=
  ans x ((fun i => if i∈U then if first x i=0 then 2 else 1 else 3),
    (fun i => if i.val.testBit j then 1 else 3))

theorem second_exact {m : Nat} (x : Hidden m) (j : Nat) (U : Finset (Fin m)) :
    second x j U=2^remaining x j U := by
  rcases x with ⟨p,b⟩
  let q : Probe m := (fun i => if i∈U then if b i then 2 else 1 else 3,
    fun i => if i.val.testBit j then 1 else 3)
  have hf (i : Fin m) : q.1 i=3 ↔ i∉U := by
    by_cases hi : i∈U <;> cases h : b i <;> simp [q,h,hi]
  have hg (i : Fin m) : q.2 (p i)=3 ↔ digit (p,b) j i=false := by
    unfold digit
    cases h : (p i).val.testBit j <;> simp [q,h]
  have h0 : ok p q b := by
    constructor
    · intro i
      by_cases hi : i∈U <;> cases hb : b i <;> cases hB : (p i).val.testBit j <;> simp [q,hi,hb,hB]
    · intro i hi
      obtain ⟨hL,hR⟩ := hi
      by_cases hU : i∈U
      · cases he : (p i).val.testBit j <;> cases hw : b i <;>
          simp [signed,q,hU,hw,he,mask,val] at *
      · simp [signed,q,hU] at hL
  have hQ : second (p,b) j U=ans (p,b) q := by
    unfold second
    congr 1
    apply Prod.ext
    · funext i
      change (if i∈U then if first (p,b) i=0 then 2 else 1 else 3)=q.1 i
      rw [first_exact]
      by_cases hi : i∈U <;> cases he : b i <;> simp [q,hi,he]
    · rfl
  rw [hQ,ans_value,ite_eq_left h0]
  congr 1
  unfold remaining
  congr 1
  ext i
  simp [Free,hf,hg]

theorem counts_recover {m : Nat} (x : Hidden m) (j : Nat) (U : Finset (Fin m)) :
    remaining x j U + (U.card+totalDigits m j) = m+masked x j U := by
  let B := (Finset.univ : Finset (Fin m)).filter (fun i => digit x j i=true)
  have hc : (U∪B)ᶜ=(Finset.univ : Finset (Fin m)).filter (fun i => i∉U ∧ digit x j i=false) := by
    ext i
    cases h : digit x j i <;> simp [B,h]
  have hb : B.card=totalDigits m j := digit_total x j
  have hi : (U∩B).card=masked x j U := by
    unfold masked
    congr 1
    ext i
    simp [B]
  have h := Finset.card_union_add_card_inter U B
  have h' := Finset.card_compl_add_card (U∪B)
  unfold remaining
  rw [←hc,←hb,←hi]
  rw [Fintype.card_fin] at h'
  omega

def rows (k : Nat) := 2^(k+1)
def cols (k : Nat) := k*2^k+1

theorem rows_pos (k : Nat) : 0 < rows k := by unfold rows; positivity
theorem cols_pos (k : Nat) : 0 < cols k := by unfold cols; omega

theorem rows_next (k : Nat) : rows (k+1)=rows k+rows k := by
  unfold rows
  rw [pow_succ]
  omega

theorem cols_next (k : Nat) : cols (k+1)=cols k+(cols k+(rows k-1)) := by
  unfold cols rows
  simp only [pow_succ]
  have e : 0 < 2^k := by positivity
  nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ 2^k*2)]

def splitR (k : Nat) : Fin (rows (k+1)) ≃ Fin (rows k) ⊕ Fin (rows k) :=
  (finCongr (rows_next k)).trans finSumFinEquiv.symm

def splitC (k : Nat) : Fin (cols (k+1)) ≃ Fin (cols k) ⊕ (Fin (cols k) ⊕ Fin (rows k-1)) :=
  (finCongr (cols_next k)).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))

def root (k : Nat) : Fin (rows k) := ⟨0,rows_pos k⟩
def rise (k : Nat) (i : Fin (rows k-1)) : Fin (rows k) :=
  ⟨i.val+1,by have := i.isLt; omega⟩

theorem split_root (k : Nat) : splitR k (root (k+1))=.inl (root k) := by
  unfold splitR
  rw [Equiv.trans_apply,Equiv.symm_apply_eq]
  apply Fin.ext
  rfl

def tagMask : (k : Nat) → Fin (rows k) → Fin (cols k) → Bool
  | 0,j,_ => decide (j.val=1)
  | k+1,j,a =>
    match splitR k j,splitC k a with
    | .inl u,.inl c | .inr u,.inl c => tagMask k u c
    | .inl u,.inr (.inl c) => tagMask k u c
    | .inr u,.inr (.inl c) => !(tagMask k u c)
    | .inl u,.inr (.inr c) => decide (rise k c=u)
    | .inr _,.inr (.inr _) => false

theorem root_empty (k : Nat) (a : Fin (cols k)) : tagMask k (root k) a=false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tagMask,split_root]
    rcases splitC k a with c | (c | c)
    · exact ih c
    · exact ih c
    · change decide (rise k c=root k)=false
      apply decide_eq_false
      intro e
      have h := congrArg Fin.val e
      change c.val+1=0 at h
      omega

def measure (k : Nat) (b : Fin (cols k) → Bool) (j : Fin (rows k)) : Nat :=
  ∑ c : Fin (cols k), if tagMask k j c then (b c).toNat else 0

def leftWord {k : Nat} (b : Fin (cols (k+1)) → Bool) (c : Fin (cols k)) := b ((splitC k).symm (.inl c))
def rightWord {k : Nat} (b : Fin (cols (k+1)) → Bool) (c : Fin (cols k)) := b ((splitC k).symm (.inr (.inl c)))
def extraWord {k : Nat} (b : Fin (cols (k+1)) → Bool) (c : Fin (rows k-1)) := b ((splitC k).symm (.inr (.inr c)))
def extraAt {k : Nat} (b : Fin (cols (k+1)) → Bool) (j : Fin (rows k)) :=
  ∑ i : Fin (rows k-1), if rise k i=j then (extraWord b i).toNat else 0
def upper (k : Nat) (j : Fin (rows k)) := (splitR k).symm (.inl j)
def lower (k : Nat) (j : Fin (rows k)) := (splitR k).symm (.inr j)
def total {k : Nat} (b : Fin (cols k) → Bool) := ∑ c,(b c).toNat

theorem extra_index {k : Nat} (b : Fin (cols (k+1)) → Bool) (i : Fin (rows k-1)) :
    extraAt b (rise k i)=(extraWord b i).toNat := by
  unfold extraAt
  have eq (j : Fin (rows k-1)) : rise k j=rise k i ↔ j=i := by
    constructor
    · intro h
      have h' := congrArg Fin.val h
      exact Fin.ext (Nat.add_right_cancel h')
    · rintro rfl; rfl
  simp [eq]

theorem extra_small {k : Nat} (b : Fin (cols (k+1)) → Bool) (j : Fin (rows k)) : extraAt b j ≤ 1 := by
  by_cases h : j.val=0
  · have h' (i : Fin (rows k-1)) : rise k i≠j := by
      intro he
      have hh := congrArg Fin.val he
      change i.val+1=j.val at hh
      omega
    simp [extraAt,h']
  · let i : Fin (rows k-1) := ⟨j.val-1,by have := j.isLt; omega⟩
    have e : rise k i=j := Fin.ext (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h))
    rw [←e,extra_index]
    exact Bool.toNat_le _

theorem measure_top {k : Nat} (b : Fin (cols (k+1)) → Bool) (j : Fin (rows k)) :
    measure (k+1) b (upper k j)=measure k (leftWord b) j+measure k (rightWord b) j+extraAt b j := by
  unfold measure
  rw [←(splitC k).symm.sum_comp]
  simp [Fintype.sum_sum_type,tagMask,upper,leftWord,rightWord,extraAt,extraWord,Nat.add_assoc]

theorem measure_bot {k : Nat} (b : Fin (cols (k+1)) → Bool) (j : Fin (rows k)) :
    measure (k+1) b (lower k j)+measure k (rightWord b) j =
      measure k (leftWord b) j+total (rightWord b) := by
  unfold measure
  rw [←(splitC k).symm.sum_comp]
  simp only [Fintype.sum_sum_type,tagMask,lower,Equiv.apply_symm_apply,
    Bool.false_eq_true,ite_false,Finset.sum_const_zero,add_zero]
  rw [Nat.add_assoc,←Finset.sum_add_distrib]
  congr 1
  unfold total
  apply Finset.sum_congr rfl
  intro i hi
  unfold rightWord
  by_cases h : tagMask k j i=true
  · simp [h]
  · have he : tagMask k j i=false := Bool.eq_false_of_not_eq_true h
    simp [he]

theorem zero_query {k : Nat} (b : Fin (cols (k+1)) → Bool) :
    measure (k+1) b (lower k (root k))=total (rightWord b) := by
  have h := measure_bot b (root k)
  simpa [measure,root_empty] using h

theorem recursive_counts {k : Nat} (b : Fin (cols (k+1)) → Bool) (j : Fin (rows k)) :
    let p := measure (k+1) b (upper k j)
    let q := measure (k+1) b (lower k j)
    let t := measure (k+1) b (lower k (root k))
    p+q=t+2*measure k (leftWord b) j+extraAt b j ∧
    p+t=q+2*measure k (rightWord b) j+extraAt b j := by
  intro p q t
  have h := measure_top b j
  have e := measure_bot b j
  have ht := zero_query b
  change p=_ at h
  change q+_=_ at e
  change t=_ at ht
  omega

theorem total_parts {k : Nat} (b : Fin (cols (k+1)) → Bool) :
    total b = total (leftWord b)+total (rightWord b)+ ∑ j : Fin (rows k-1),(extraWord b j).toNat := by
  unfold total leftWord rightWord extraWord
  rw [←(splitC k).symm.sum_comp]
  simp [Fintype.sum_sum_type,Nat.add_assoc]

theorem measure_le {k : Nat} (b : Fin (cols k) → Bool) (j : Fin (rows k)) :
    measure k b j ≤ total b := by
  exact Finset.sum_le_sum (fun c _ => by split <;> omega)

theorem base_measure (b : Fin (cols 0) → Bool) :
    (measure 0 b (⟨1,by decide⟩ : Fin (rows 0))).testBit 0 = b ⟨0,by decide⟩ := by
  change (∑ c : Fin 1, (b c).toNat).testBit 0 = b (0 : Fin 1)
  rw [Fin.sum_univ_one]
  cases b (0 : Fin 1) <;> rfl

theorem cols_large (k : Nat) (hk : 5 ≤ k) : cols k ≤ 2^(2*k-2) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have step : cols (k+1) ≤ 4*cols k := by
      unfold cols
      rw [pow_succ]
      have hs : (k+1)*2 ≤ 4*k := by omega
      have a := Nat.mul_le_mul_right (2^k) hs
      nlinarith
    have e : 2*(k+1)-2=2*k-2+2 := by omega
    rw [e,pow_add]
    calc
      _  ≤  4*cols k := step
      _  ≤  4*2^(2*k-2) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem small_budget (k m : Nat) (hK : 0 < k) (hU : k ≤ 4)
    (hm : m ≤ cols k) (hL : cols (k-1) < m) : rows k*Nat.clog 2 m ≤ 8*m := by
  interval_cases k
  · norm_num [cols,rows] at *
    have h : Nat.clog 2 m ≤ 2 := Nat.clog_le_of_le_pow (by omega : m ≤ 2^2)
    omega
  · norm_num [cols,rows] at *
    have h : Nat.clog 2 m ≤ 4 := Nat.clog_le_of_le_pow (by omega : m ≤ 2^4)
    omega
  · norm_num [cols,rows] at *
    have h : Nat.clog 2 m ≤ 5 := Nat.clog_le_of_le_pow (by omega : m ≤ 2^5)
    omega
  · norm_num [cols,rows] at *
    by_cases he : m ≤ 64
    · have h : Nat.clog 2 m ≤ 6 := Nat.clog_le_of_le_pow (by omega : m ≤ 2^6)
      omega
    · have h : Nat.clog 2 m ≤ 7 := Nat.clog_le_of_le_pow (by omega : m ≤ 2^7)
      omega

theorem budget (m : Nat) :
    ∃ k, k ≤ Nat.clog 2 m ∧ m ≤ cols k ∧ rows k*Nat.clog 2 m ≤ 8*m := by
  let L := Nat.clog 2 m
  have up : m ≤ 2^L := Nat.le_pow_clog (by decide) m
  by_cases hm : m ≤ 1
  · have eq : L=0 := Nat.eq_zero_of_le_zero ((Nat.clog_le_iff_le_pow (by decide)).mpr (by simpa using hm))
    exact ⟨0,by omega,by simpa [cols] using hm,by change rows 0*L ≤ _; simp [eq]⟩
  have hL : 1 ≤ L := by
    by_contra hn
    have hl : L=0 := by omega
    rw [hl,pow_zero] at up
    exact hm up
  have ex : ∃ k, m ≤ cols k := ⟨L,up.trans (by
    unfold cols
    have := Nat.mul_le_mul_right (2^L) hL
    omega)⟩
  let k := Nat.find ex
  have hK : k ≤ L := Nat.find_min' ex (by
    exact up.trans (by unfold cols; have := Nat.mul_le_mul_right (2^L) hL; omega))
  have hc : m ≤ cols k := Nat.find_spec ex
  have hpos : 0 < k := by
    by_contra hn
    have e : k=0 := by omega
    rw [e] at hc
    exact hm (by simpa [cols] using hc)
  have hlower : cols (k-1) < m := Nat.lt_of_not_ge (Nat.find_min ex (by have : 0 < k := hpos; omega))
  refine ⟨k,hK,hc,?_⟩
  change rows k*L ≤ 8*m
  by_cases hlarge : 5 ≤ k
  · have Lbig : L ≤ 2*k-2 := Nat.clog_le_of_le_pow (hc.trans (cols_large k hlarge))
    have e : 2*k-2=2*(k-1) := by omega
    have p : rows k*(2*(k-1))=8*((k-1)*2^(k-1)) := by
      unfold rows
      have h : k+1=k-1+2 := by omega
      rw [h,pow_add]
      ring
    rw [e] at Lbig
    apply (Nat.mul_le_mul_left _ Lbig).trans
    rw [p]
    apply Nat.mul_le_mul_left
    unfold cols at hlower
    omega
  · exact small_budget k m hpos (by omega) hc hlower

def slots {m k : Nat} (h : m ≤ cols k) : Fin m ↪ Fin (cols k) :=
  ⟨fun i => ⟨i.val,i.isLt.trans_le h⟩,fun _ _ he => Fin.ext (congrArg (Fin.val : Fin (cols k) → Nat) he)⟩

def pad {m k : Nat} (b : Word m) (i : Fin (cols k)) :=
  if h : i.val < m then b ⟨i.val,h⟩ else false

def tests {m k : Nat} (h : m ≤ cols k) (j : Fin (rows k)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => tagMask k j (slots h i)=true)

theorem pad_read {m k : Nat} (h : m ≤ cols k) (b : Word m) (i : Fin m) :
    pad b (slots h i)=b i := by
  unfold pad
  change (if h' : i.val < m then b ⟨i.val,h'⟩ else false)=b i
  rw [dite_eq_left i.isLt]

theorem pad_total {m k : Nat} (h : m ≤ cols k) (b : Word m) :
    total (k:=k) (pad b) ≤ m := by
  unfold total
  let S := (Finset.univ : Finset (Fin m)).map (slots h)
  rw [←Finset.sum_subset (Finset.subset_univ S) (f:=(fun i => (pad b i).toNat)) (by
    intro i _ hi
    have e : ¬i.val < m := fun e => hi (Finset.mem_map.mpr ⟨⟨i.val,e⟩,Finset.mem_univ _,Fin.ext rfl⟩)
    simp [pad,e])]
  rw [Finset.sum_map]
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin m => 1)
    (fun i _ => Bool.toNat_le (pad b ((slots h) i))))

theorem pad_measure {m k : Nat} (h : m ≤ cols k) (x : Hidden m) (j : Fin (rows k)) (l : Nat) :
    measure k (pad (digit x l)) j=masked x l (tests h j) := by
  unfold measure masked tests
  let S := (Finset.univ : Finset (Fin m)).map (slots h)
  rw [←Finset.sum_subset (Finset.subset_univ S) (f:=(fun i => if tagMask k j i then (pad (digit x l) i).toNat else 0)) (by
    intro i _ hi
    have e : ¬i.val < m := fun e => hi (Finset.mem_map.mpr ⟨⟨i.val,e⟩,Finset.mem_univ _,Fin.ext rfl⟩)
    simp [pad,e])]
  rw [Finset.sum_map]
  simp_rw [pad_read h]
  rw [Finset.filter_filter,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases t : tagMask k j (slots h i) <;> cases d : digit x l i <;> simp [t,d]

end

end PEqualNP.Outside.L_lib_1894_aux

namespace PEqualNP.Outside.L_lib_1894_aux
noncomputable section
namespace Tape
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

structure Source (X : Type) where
  width : Nat
  input : X → List Bool
  length_eq : ∀ x, (input x).length=width

def feed (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

def exec (G : List Gate) (w : List Bool) : List Bool := (Circuit.mk G 0).wires w

theorem exec_cons (g : Gate) (G : List Gate) (w : List Bool) :
    exec (g::G) w = exec G (feed w g) := rfl

theorem exec_app (G H : List Gate) (w : List Bool) : exec (G++H) w=exec H (exec G w) := by
  simp [exec,Circuit.wires,List.foldl_append]

theorem exec_len (G : List Gate) (w : List Bool) : (exec G w).length=w.length+G.length := by
  induction G generalizing w with
  | nil => simp [exec,Circuit.wires]
  | cons a G ih => rw [exec_cons,ih]; simp [feed]; omega

theorem exec_keep (G : List Gate) (w : List Bool) (i : Nat) (hi : i<w.length) :
    (exec G w).getD i false=w.getD i false := by
  induction G generalizing w with
  | nil => rfl
  | cons a G ih =>
    rw [exec_cons,ih _ (by simp [feed]; omega)]
    exact List.getD_append _ _ _ _ hi

theorem exec_new (G : List Gate) (w : List Bool) (g : Gate) :
    (exec (G++[g]) w).getD (w.length+G.length) false =
      g.op.eval (g.inputs.map (fun i => (exec G w).getD i false)) := by
  rw [exec_app,← exec_len]
  simp [exec,Circuit.wires]

def Good (n : Nat) (G : List Gate) : Prop :=
  FanInTwo ⟨G,0⟩ ∧ ReadsBack n ⟨G,0⟩

theorem good_nil (n : Nat) : Good n [] := by simp [Good,FanInTwo,ReadsBack]

theorem good_push {n : Nat} {G : List Gate} (hG : Good n G) (g : Gate)
    (ho : g.op=.and ∨ g.op=.or ∨ g.op=.not) (hh : g.inputs.length≤2)
    (hR : ∀ i∈g.inputs, i<n+G.length) : Good n (G++[g]) := by
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with he|he
    · exact hG.1 a he
    · obtain rfl := List.mem_singleton.mp he
      exact ⟨by simpa using ho,hh⟩
  · intro j hj i hi
    change i∈((G++[g]).getD j ⟨.or,[]⟩).inputs at hi
    by_cases hz : j<G.length
    · rw [List.getD_append _ _ _ _ hz] at hi
      exact hG.2 j hz i hi
    · change j<(G++[g]).length at hj
      have he : j=G.length := by simp only [List.length_append,List.length_singleton] at hj; omega
      subst j
      simp at hi
      exact hR i hi

def Has {X : Type} (S : Source X) (G : List Gate) (f : X → Bool) : Prop :=
  ∃ u < S.width+G.length, ∀ x, (exec G (S.input x)).getD u false=f x

theorem has_congr {X : Type} {S : Source X} {G : List Gate} {f g : X → Bool}
    (h : Has S G f) (e : ∀ i, f i=g i) : Has S G g := (funext e) ▸ h

theorem has_keep {X : Type} {S : Source X} {G H : List Gate} {f : X → Bool}
    (hp : G <+: H) (hf : Has S G f) : Has S H f := by
  obtain ⟨R,rfl⟩ := hp
  obtain ⟨i,hi,he⟩ := hf
  refine ⟨i,by simp only [List.length_append]; omega,fun x => ?_⟩
  rw [exec_app,exec_keep R _ _ (by simpa only [exec_len,S.length_eq] using hi),he]

structure Grow (n : Nat) (G H : List Gate) (a : Nat) : Prop where
  chain : G <+: H
  good : Good n H
  size : H.length≤G.length+a

theorem grow_id {n : Nat} {G : List Gate} (h : Good n G) : Grow n G G 0 :=
  ⟨List.prefix_rfl,h,by simp⟩

theorem grow_le {n : Nat} {G H : List Gate} {a b : Nat} (h : Grow n G H a) (hle : a≤b) : Grow n G H b :=
  ⟨h.chain,h.good,h.size.trans (Nat.add_le_add_left hle _)⟩

theorem grow_chain {n : Nat} {G H J : List Gate} {a b : Nat}
    (h : Grow n G H a) (h' : Grow n H J b) : Grow n G J (a+b) :=
  ⟨h.chain.trans h'.chain,h'.good,by have := h.size; have := h'.size; omega⟩

theorem map_has {X : Type} (S : Source X) (G : List Gate) (Q : List (X→Bool))
    (h : ∀ f∈Q, Has S G f) :
    ∃ T : List Nat, T.length=Q.length ∧ (∀ i∈T, i<S.width+G.length) ∧
      ∀ x, T.map (fun i => (exec G (S.input x)).getD i false) = Q.map (fun f => f x) := by
  induction Q with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons f Q ih =>
    obtain ⟨i,hi,he⟩ := h f List.mem_cons_self
    obtain ⟨T,hT,hR,hX⟩ := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    refine ⟨i::T,by simp [hT],?_,fun x => by simp only [List.map_cons,he x,hX x]⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hh
    · exact hi
    · exact hR j hh

theorem add_op {X : Type} {S : Source X} {G : List Gate} (hG : Good S.width G)
    (p : GateOp) (hp : p=.and ∨ p=.or ∨ p=.not) (L : List (X→Bool)) (hl : L.length≤2)
    (hf : ∀ f∈L, Has S G f) :
    ∃ H, Grow S.width G H 1 ∧ Has S H (fun x => p.eval (L.map (fun f => f x))) := by
  obtain ⟨T,hlen,hT,he⟩ := map_has S G L hf
  let g : Gate := ⟨p,T⟩
  refine ⟨G++[g],⟨⟨[g],rfl⟩,good_push hG g hp (by simpa [g,hlen] using hl) hT,by simp⟩,
    S.width+G.length,by simp,fun x => ?_⟩
  have h := exec_new G (S.input x) g
  rw [S.length_eq] at h
  rw [h]
  change p.eval _ = _
  rw [he]

def both (p a b : Bool) : Bool := if p then a && b else a || b

theorem add_bin {X : Type} {S : Source X} {G : List Gate} {f g : X→Bool}
    (hG : Good S.width G) (p : Bool) (hf : Has S G f) (hg : Has S G g) :
    ∃ H, Grow S.width G H 1 ∧ Has S H (fun x => both p (f x) (g x)) := by
  have hh := add_op hG (if p then .and else .or) (by cases p <;> simp) [f,g] (by simp)
    (by intro u hu; simp at hu; rcases hu with rfl|rfl <;> assumption)
  cases p <;> simpa [both,GateOp.eval] using hh

theorem add_not {X : Type} {S : Source X} {G : List Gate} {f : X→Bool}
    (hG : Good S.width G) (hf : Has S G f) :
    ∃ H, Grow S.width G H 1 ∧ Has S H (fun x => !(f x)) := by
  simpa [GateOp.eval] using add_op hG .not (Or.inr (Or.inr rfl)) [f] (by simp)
    (by intro u hu; obtain rfl := List.mem_singleton.mp hu; exact hf)

theorem add_const {X : Type} {S : Source X} {G : List Gate} (hG : Good S.width G) (b : Bool) :
    ∃ H, Grow S.width G H 1 ∧ Has S H (fun _ => b) := by
  have hh := add_op hG (if b then .and else .or) (by cases b <;> simp) [] (by simp) (by simp)
  cases b <;> simpa [GateOp.eval] using hh

def HasVec {X : Type} (S : Source X) (G : List Gate) (V : List (X→Bool)) : Prop :=
  ∀ f∈V, Has S G f

def carrySig {Ω : Type} (w i : Nat) (f g : Ω → Nat) (x : Ω) : Bool :=
  BitVec.carry i (BitVec.ofNat w (f x)) (BitVec.ofNat w (g x)) false

theorem lsbit (w i n : Nat) (hi : i<w) : (BitVec.ofNat w n).getLsbD i=n.testBit i := by
  rw [BitVec.getLsbD_ofNat]
  simp only [hi,decide_true,Bool.true_and]
theorem carry_bit {Ω : Type} (f g : Ω → Nat) (w i : Nat) (hi : i<w) (x : Ω) :
    carrySig w (i+1) f g x =
      Bool.atLeastTwo ((f x).testBit i) ((g x).testBit i) (carrySig w i f g x) := by
  simp only [carrySig, BitVec.carry_succ _ _ _ _,lsbit _ _ _ hi]
theorem sum_bit {Ω : Type} (f g : Ω → Nat) (w i : Nat) (hi : i<w) (x : Ω) :
    (f x+g x).testBit i =
       Bool.xor ((f x).testBit i) (Bool.xor ((g x).testBit i) (carrySig w i f g x)) := by
  have h := BitVec.getLsbD_add hi (BitVec.ofNat w (f x)) (BitVec.ofNat w (g x))
  rw [BitVec.ofNat_add_ofNat,lsbit _ _ _ hi,lsbit _ _ _ hi,lsbit _ _ _ hi] at h
  exact h

private def fold_out {A : Type} (f : List A → Gate → A) (gs : List Gate) (s : List A) :=
  gs.foldl (fun L g => L ++ [f L g]) s

private theorem fold_length {A : Type} (f : List A → Gate → A) (gs : List Gate) (s : List A) :
    (fold_out f gs s).length = s.length+gs.length := by
  induction gs generalizing s with
  | nil => simp [fold_out]
  | cons g gs ih =>
    change (fold_out f gs (s++[f s g])).length = _
    rw [ih]
    simp
    omega

private theorem fold_prefix {A : Type} (f : List A → Gate → A) (gs : List Gate) (s : List A) :
    ∃ l, fold_out f gs s = s++l := by
  induction gs generalizing s with
  | nil => exact ⟨[],by simp [fold_out]⟩
  | cons g gs ih =>
    obtain ⟨l,hl⟩ := ih (s++[f s g])
    change ∃ l, fold_out f gs (s++[f s g]) = _
    exact ⟨_,by simpa [List.append_assoc] using hl⟩

private theorem fold_app {A : Type} (f : List A → Gate → A) (gs hs : List Gate) (s : List A) :
    fold_out f (gs++hs) s = fold_out f hs (fold_out f gs s) := List.foldl_append

private theorem fold_old {A : Type} (f : List A → Gate → A) (gs hs : List Gate) (s : List A) (d : A)
    (i : Nat) (hi : i < s.length+gs.length) :
    (fold_out f (gs++hs) s).getD i d = (fold_out f gs s).getD i d := by
  rw [fold_app]
  obtain ⟨l,hl⟩ := fold_prefix f hs (fold_out f gs s)
  rw [hl]
  exact List.getD_append _ _ _ _ (by simpa only [fold_length] using hi)

private def value (x : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun j => x.getD j false)
private def latency (x : List Nat) (g : Gate) := (g.inputs.map fun j => x.getD j 0).foldr max 0 + 1
private def vals (gs : List Gate) (x : List Bool) := fold_out value gs x
private def deps (w : Nat) (gs : List Gate) := fold_out latency gs (List.replicate w 0)
private def get (gs : List Gate) (x : List Bool) (i : Nat) := (vals gs x).getD i false
private def dep (w : Nat) (gs : List Gate) (i : Nat) := (deps w gs).getD i 0

end Tape
open Tape Finset
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open scoped Classical

def addressDepth (G : List Gate) (n a : Nat) :=
  ((⟨G,0⟩ : Circuit).depths n).getD a 0

theorem depthKeep {G H : List Gate} (e : G<+:H) {n a : Nat} (h : a < n+G.length) :
    addressDepth H n a=addressDepth G n a := by
  obtain ⟨T,rfl⟩ := e
  exact Tape.fold_old Tape.latency G T (List.replicate n 0) 0 a (by simpa using h)

theorem depthLast (G : List Gate) (n : Nat) (g : Gate) :
    addressDepth (G++[g]) n (n+G.length) =
      (g.inputs.map (addressDepth G n)).foldr max 0+1 := by
  unfold addressDepth
  change (Tape.fold_out Tape.latency (G++[g]) (List.replicate n 0)).getD (n+G.length) 0=_
  rw [Tape.fold_app]
  have e : (Tape.fold_out Tape.latency G (List.replicate n 0)).length=n+G.length := by
    rw [Tape.fold_length,List.length_replicate]
  change ((Tape.fold_out Tape.latency G (List.replicate n 0)) ++ [_]).getD (n+G.length) 0=_
  rw [List.getD_append_right _ _ _ _ e.le,e,Nat.sub_self,List.getD_cons_zero]
  rfl

def DH {X : Type} (S : Source X) (G : List Gate) (d : Nat) (f : X → Bool) : Prop :=
  ∃ i < S.width+G.length,addressDepth G S.width i ≤ d ∧ ∀ x,(Tape.exec G (S.input x)).getD i false=f x

theorem dhEq {X : Type} {S : Source X} {G : List Gate} {d : Nat} {f g : X → Bool} (h : DH S G d f)
    (e : ∀ x,f x=g x) : DH S G d g := (funext e) ▸ h

theorem dhLe {X : Type} {S : Source X} {G : List Gate} {d e : Nat} {f : X → Bool} (h : DH S G d f)
    (he : d ≤ e) : DH S G e f := by
  obtain ⟨i,hi,hD,hV⟩ := h
  exact ⟨i,hi,hD.trans he,hV⟩

theorem dhKeep {X : Type} {S : Source X} {G H : List Gate} {d : Nat} {f : X → Bool}
    (h : DH S G d f) (pre : G<+:H) : DH S H d f := by
  obtain ⟨i,hi,hD,hV⟩ := h
  have e := depthKeep pre hi
  refine ⟨i,hi.trans_le (Nat.add_le_add_left pre.length_le _),e.symm ▸ hD,?_⟩
  obtain ⟨T,rfl⟩ := pre
  intro x
  rw [Tape.exec_app,Tape.exec_keep _ _ _ (by rw [Tape.exec_len,S.length_eq]; exact hi),hV]

theorem dhRaw {X : Type} (S : Source X) {i : Nat} (hi : i < S.width) :
    DH S [] 0 (fun x => (S.input x).getD i false) := by
  refine ⟨i,by simpa using hi,?_,fun _ => rfl⟩
  unfold addressDepth Circuit.depths
  simp

theorem depth_list {n d : Nat} (G : List Gate) (L : List Nat) (h : ∀ a∈L,addressDepth G n a ≤ d) :
    (L.map (addressDepth G n)).foldr max 0 ≤ d := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.foldr_cons,max_le_iff]
    exact ⟨h a (by simp),ih (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩

theorem select_dh {X : Type} {S : Source X} {G : List Gate} {d : Nat} (L : List (X → Bool))
    (h : ∀ f∈L,DH S G d f) :
    ∃ T : List Nat,T.length=L.length ∧
      (∀ a∈T,a < S.width+G.length ∧ addressDepth G S.width a ≤ d) ∧
      ∀ x,T.map (fun a => (Tape.exec G (S.input x)).getD a false)=L.map (fun f => f x) := by
  induction L with
  | nil => exact ⟨[],rfl,by simp,fun _ => rfl⟩
  | cons a L ih =>
    obtain ⟨i,hi,hD,hV⟩ := h a (by simp)
    obtain ⟨T,hT,hB,hX⟩ := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    refine ⟨i::T,by simp [hT],?_,fun x => by simp only [List.map_cons,hX x,hV x]⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨hi,hD⟩
    · exact hB _ ha

theorem dhOp {X : Type} {S : Source X} {G : List Gate} {d : Nat} (hG : Tape.Good S.width G)
    (p : GateOp) (hp : p=.and ∨ p=.or ∨ p=.not) (L : List (X → Bool)) (hl : L.length ≤ 2)
    (h : ∀ f∈L,DH S G d f) :
    ∃ H,Tape.Grow S.width G H 1 ∧ DH S H (d+1) (fun x => p.eval (L.map (fun f => f x))) := by
  obtain ⟨T,hLen,hB,hX⟩ := select_dh L h
  let g : Gate := ⟨p,T⟩
  have hH := Tape.good_push hG g hp (hLen.symm ▸ hl) (fun a ha => (hB a ha).1)
  refine ⟨G++[g],⟨List.prefix_append _ _,hH,by simp⟩,
    S.width+G.length,by simp,?_,?_⟩
  · rw [depthLast]
    exact Nat.add_le_add_right (depth_list G T (fun a ha => (hB a ha).2)) 1
  · intro x
    have hg := Tape.exec_new G (S.input x) g
    rw [S.length_eq] at hg
    rw [hg]
    exact congrArg p.eval (hX x)

theorem dhBin {X : Type} {S : Source X} {G : List Gate} {d : Nat} (hG : Tape.Good S.width G)
    (p : Bool) {f g : X → Bool} (hf : DH S G d f) (hg : DH S G d g) :
    ∃ H,Tape.Grow S.width G H 1 ∧ DH S H (d+1) (fun x => Tape.both p (f x) (g x)) := by
  have h := dhOp hG (if p then .and else .or) (by cases p <;> simp) [f,g] (by simp)
    (by simpa using And.intro hf hg)
  cases p <;> simpa [Tape.both,GateOp.eval] using h

theorem dhNot {X : Type} {S : Source X} {G : List Gate} {d : Nat} (hG : Tape.Good S.width G)
    {f : X → Bool} (hf : DH S G d f) :
    ∃ H,Tape.Grow S.width G H 1 ∧ DH S H (d+1) (fun x => !(f x)) := by
  simpa [GateOp.eval] using dhOp hG .not (Or.inr (Or.inr rfl)) [f] (by simp) (by simpa using hf)

theorem dhList {X α : Type} {S : Source X} {G : List Gate} {d c : Nat} (hG : Tape.Good S.width G)
    (L : List α) (f : α → X → Bool)
    (h : ∀ a∈L, ∀ H,G<+:H  →  Tape.Good S.width H  → 
      ∃ J,Tape.Grow S.width H J c ∧ DH S J d (f a)) :
    ∃ H, Tape.Grow S.width G H (L.length*c) ∧ ∀ a∈L,DH S H d (f a) := by
  induction L with
  | nil => exact ⟨G,by simpa using Tape.grow_id hG,by simp⟩
  | cons a L ih =>
    obtain ⟨H,hH,ha⟩ := ih (fun a ha => h a (by simp [ha]))
    obtain ⟨J,hJ,hj⟩ := h a (by simp) H hH.chain hH.good
    refine ⟨J,by simpa [Nat.succ_mul] using Tape.grow_chain hH hJ,?_⟩
    intro a ha'
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact hj
    · exact dhKeep (ha a ha') hJ.chain

inductive Expr (n : Nat) where
  | var (i : Fin n)
  | bin (p : Bool) (l r : Expr n)
  | neg (u : Expr n)

def exeval {n : Nat} (f : Fin n → Bool) : Expr n → Bool
  | .var i => f i
  | .bin p l r => Tape.both p (exeval f l) (exeval f r)
  | .neg u => !(exeval f u)

def exsize {n : Nat} : Expr n → Nat
  | .var _ => 0
  | .bin _ l r => exsize l+exsize r+1
  | .neg u => exsize u+1

def exdepth {n : Nat} : Expr n → Nat
  | .var _ => 0
  | .bin _ l r => max (exdepth l) (exdepth r)+1
  | .neg u => exdepth u+1

theorem dhExpr {X : Type} {S : Source X} {n : Nat} (a : Expr n) (f : Fin n → X → Bool) (d : Nat)
    (G : List Gate) (hG : Tape.Good S.width G) (hf : ∀ i,DH S G d (f i)) :
    ∃ H, Tape.Grow S.width G H (exsize a) ∧ DH S H (d+exdepth a) (fun x => exeval (fun i => f i x) a) := by
  induction a generalizing G with
  | var i => exact ⟨G,Tape.grow_id hG,hf i⟩
  | bin p l r ihl ihr =>
    obtain ⟨H,hH,hl⟩ := ihl G hG hf
    obtain ⟨J,hJ,hr⟩ := ihr H hH.good (fun i => dhKeep (hf i) hH.chain)
    let D := d+max (exdepth l) (exdepth r)
    have hL := dhLe (dhKeep hl hJ.chain) (show d+exdepth l ≤ D by unfold D; omega)
    have hR := dhLe hr (show d+exdepth r ≤ D by unfold D; omega)
    obtain ⟨K,hK,hk⟩ := dhBin hJ.good p hL hR
    exact ⟨K,Tape.grow_chain (Tape.grow_chain hH hJ) hK,by simpa [D,exeval,exdepth,Nat.add_assoc] using hk⟩
  | neg u ih =>
    obtain ⟨H,hH,hu⟩ := ih G hG hf
    obtain ⟨J,hJ,hj⟩ := dhNot hH.good hu
    exact ⟨J,Tape.grow_chain hH hJ,by simpa [exeval,exdepth,Nat.add_assoc] using hj⟩

def xorForm {n : Nat} (a b : Expr n) : Expr n :=
  .bin true (.bin false a b) (.neg (.bin true a b))

def sumForm : Expr 3 := xorForm (.var 0) (xorForm (.var 1) (.var 2))
def carryForm : Expr 3 :=
  .bin false (.bin true (.var 0) (.var 1)) (.bin true (.var 2) (.bin false (.var 0) (.var 1)))

def ternary {X : Type} (f g k : X → Bool) (i : Fin 3) : X → Bool :=
  if i=0 then f else if i=1 then g else k

theorem evalSum : ∀ a b c : Bool, exeval (ternary (fun _ : Unit => a) (fun _ => b) (fun _ => c) · ()) sumForm
    = Bool.xor a (Bool.xor b c) := by decide +kernel
theorem evalCarry : ∀ a b c : Bool, exeval (ternary (fun _ : Unit => a) (fun _ => b) (fun _ => c) · ()) carryForm
    = Bool.atLeastTwo a b c := by decide +kernel

def DW {X : Type} (S : Source X) (G : List Gate) (d w : Nat) (f : X → Nat) : Prop :=
  ∀ i : Fin w,DH S G d (fun x => (f x).testBit i.val)

theorem wordKeep {X : Type} {S : Source X} {G H : List Gate} {d w : Nat} {f : X → Nat}
    (h : DW S G d w f) (pre : G<+:H) : DW S H d w f := fun i => dhKeep (h i) pre
theorem wordLe {X : Type} {S : Source X} {G : List Gate} {d e w : Nat} {f : X → Nat}
    (h : DW S G d w f) (he : d ≤ e) : DW S G e w f := fun i => dhLe (h i) he

theorem dhAdd {X : Type} {S : Source X} {G : List Gate} {d w : Nat} {f g : X → Nat}
    (hG : Tape.Good S.width G) (hz : DH S G d (fun _ => false))
    (hf : DW S G d w f) (hg : DW S G d w g) :
    ∃ H,Tape.Grow S.width G H (20*w) ∧ DW S H (d+6*w) w (fun x => f x+g x) := by
  have build (u : Nat) (hu : u ≤ w) :
      ∃ H,Tape.Grow S.width G H (20*u) ∧ DH S H (d+6*u) (Tape.carrySig w u f g) ∧
        ∀ i : Fin w,i.val < u  →  DH S H (d+6*u) (fun x => (f x+g x).testBit i.val) := by
    induction u with
    | zero =>
      refine ⟨G,by simpa using Tape.grow_id hG,?_,by simp⟩
      exact dhEq hz (fun x => by simp [Tape.carrySig])
    | succ u ih =>
      obtain ⟨H,hH,hc,hs⟩ := ih (by omega)
      let j : Fin w := ⟨u,by omega⟩
      let v := ternary (fun x => (f x).testBit u) (fun x => (g x).testBit u) (Tape.carrySig w u f g)
      have hd (i : Fin 3) : DH S H (d+6*u) (v i) := by
        fin_cases i <;> simp only [v,ternary]
        · exact dhLe (dhKeep (hf j) hH.chain) (by omega)
        · exact dhLe (dhKeep (hg j) hH.chain) (by omega)
        · exact hc
      obtain ⟨J,hJ,hCarry⟩ := dhExpr carryForm v _ H hH.good hd
      obtain ⟨K,hK,hSum⟩ := dhExpr sumForm v _ J hJ.good (fun i => dhKeep (hd i) hJ.chain)
      have ex : Tape.Grow S.width H K 20 := Tape.grow_le (Tape.grow_chain hJ hK) (by decide)
      refine ⟨K,by simpa [Nat.mul_succ] using Tape.grow_chain hH ex,?_,?_⟩
      · apply dhLe (dhEq (dhKeep hCarry hK.chain) (fun x => ?_)) (by change d+6*u+3 ≤ d+6*(u+1); omega)
        rw [Tape.carry_bit f g w u j.isLt x]
        exact evalCarry _ _ _
      · intro i hi
        by_cases h : i.val=u
        · have e : i=j := Fin.ext h
          subst i
          apply dhLe (dhEq hSum (fun x => ?_)) (by change d+6*u+6 ≤ d+6*(u+1); omega)
          rw [Tape.sum_bit f g w u j.isLt x]
          exact evalSum _ _ _
        · exact dhLe (dhKeep (hs i (by omega)) ex.chain) (by omega)
  obtain ⟨H,hH,hc,hw⟩ := build w le_rfl
  exact ⟨H,hH,fun i => hw i i.isLt⟩

def flipWord (w a : Nat) : Nat := (~~~ (BitVec.ofNat w a)).toNat

theorem flip_nat {w a : Nat} (h : a < 2^w) : flipWord w a=2^w-1-a := by
  unfold flipWord
  simp [BitVec.toNat_not,Nat.mod_eq_of_lt h]

theorem flip_bit (w a i : Nat) (hi : i < w) : (flipWord w a).testBit i = !a.testBit i := by
  unfold flipWord
  have e : BitVec.ofNat w (~~~ (BitVec.ofNat w a)).toNat = ~~~ (BitVec.ofNat w a) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (BitVec.isLt _)]
  rw [←Tape.lsbit _ _ _ hi,e,BitVec.getLsbD_not]
  simp only [hi,decide_true,Bool.true_and,Tape.lsbit _ _ _ hi]

theorem dhFlip {X : Type} {S : Source X} {G : List Gate} {d w : Nat} {f : X → Nat}
    (hG : Tape.Good S.width G) (hf : DW S G d w f) :
    ∃ H,Tape.Grow S.width G H w ∧ DW S H (d+1) w (fun x => flipWord w (f x)) := by
  obtain ⟨H,hH,hh⟩ := dhList (d:=d+1) (c:=1) hG
    (Finset.univ : Finset (Fin w)).toList (fun i x => (flipWord w (f x)).testBit i.val) (by
      intro i _ J pre hJ
      obtain ⟨K,hK,hk⟩ := dhNot hJ (dhKeep (hf i) pre)
      exact ⟨K,hK,dhEq hk (fun x => (flip_bit w (f x) i.val i.isLt).symm)⟩)
  exact ⟨H,by simpa using hH,fun i => hh i (by simp)⟩

theorem constWord {X : Type} {S : Source X} {G : List Gate} {d : Nat} (w c : Nat)
    (hz : DH S G d (fun _ => false)) (ht : DH S G d (fun _ => true)) :
    DW S G d w (fun _ => c) := by
  intro i
  cases h : c.testBit i.val <;> simpa [h] using (show DH S G d (fun _ => c.testBit i.val) by
    rw [h]
    first | exact hz | exact ht)

theorem dhSubAdd {X : Type} {S : Source X} {G : List Gate} {d w : Nat} {a b c : X → Nat}
    (hG : Tape.Good S.width G) (hz : DH S G d (fun _ => false)) (ht : DH S G d (fun _ => true))
    (ha : DW S G d w a) (hb : DW S G d w b) (hc : DW S G d w c) :
    ∃ H,Tape.Grow S.width G H (61*w) ∧ DW S H (d+18*w+1) w
      (fun x => a x+b x+(flipWord w (c x)+1)) := by
  obtain ⟨J,hJ,hAB⟩ := dhAdd hG hz ha hb
  obtain ⟨K,hK,hC⟩ := dhFlip hJ.good (wordKeep hc hJ.chain)
  let e := d+6*w+1
  have ht' : DH S K e (fun _ => true) := dhLe (dhKeep ht (hJ.chain.trans hK.chain)) (by unfold e; omega)
  have hz' : DH S K e (fun _ => false) := dhLe (dhKeep hz (hJ.chain.trans hK.chain)) (by unfold e; omega)
  obtain ⟨R,hR,hN⟩ := dhAdd hK.good hz'
    (wordLe hC (by unfold e; omega)) (constWord w 1 hz' ht')
  obtain ⟨Q,hQ,hFull⟩ := dhAdd hR.good (dhLe (dhKeep hz' hR.chain) (by omega))
    (wordLe (wordKeep hAB (hK.chain.trans hR.chain)) (by unfold e; omega)) hN
  have hOut := Tape.grow_chain hJ (Tape.grow_chain hK (Tape.grow_chain hR hQ))
  refine ⟨Q,Tape.grow_le hOut (by omega),wordLe hFull ?_⟩
  unfold e
  omega

theorem test_period (w n i : Nat) (hi : i < w) : (2^w+n).testBit i=n.testBit i := by
  rw [←Tape.lsbit _ _ _ hi,←Tape.lsbit w i n hi]
  have h : BitVec.ofNat w (2^w+n)=BitVec.ofNat w n := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat,Nat.add_mod]
  rw [h]

theorem test_twice (n b i : Nat) (hb : b ≤ 1) : (2*n+b).testBit (i+1)=n.testBit i := by
  rw [Nat.testBit_succ]
  rw [show (2*n+b)/2=n by omega]

theorem test_end (n b : Nat) (hb : b ≤ 1) : (2*n+b).testBit 0 = decide (b=1) := by
  have e : b=0 ∨ b=1 := by omega
  rcases e with rfl | rfl <;> simp [Nat.testBit_zero,Nat.add_mod,Nat.mul_mod]

theorem many {X α : Type} {S : Source X} {G : List Gate} {c : Nat} (hG : Tape.Good S.width G)
    (A : List α) (f : α → List Gate → Prop)
    (keep : ∀ a H J,H<+:J  →  f a H  →  f a J)
    (h : ∀ a∈A, ∀ H,G<+:H  →  Tape.Good S.width H  →  ∃ J,Tape.Grow S.width H J c ∧ f a J) :
    ∃ H,Tape.Grow S.width G H (A.length*c) ∧ ∀ a∈A,f a H := by
  induction A with
  | nil => exact ⟨G,by simpa using Tape.grow_id hG,by simp⟩
  | cons a A ih =>
    obtain ⟨H,hH,hh⟩ := ih (fun i hi => h i (by simp [hi]))
    obtain ⟨J,hJ,hj⟩ := h a (by simp) H hH.chain hH.good
    refine ⟨J,by simpa [Nat.succ_mul] using Tape.grow_chain hH hJ,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hj
    · exact keep _ _ _ hJ.chain (hh i hi)

theorem wordShift {X : Type} {S : Source X} {G : List Gate} {d w : Nat}
    {f a b : X → Nat} (hf : DW S G d w f) (hz : DH S G d (fun _ => false))
    (he : ∀ x,f x=2^w+(2*a x+b x)) (hb : ∀ x,b x ≤ 1)
    (ha : ∀ x,a x < 2^(w-1)) : DW S G d w a := by
  intro i
  by_cases h : i.val+1 < w
  · have hv := hf ⟨i.val+1,h⟩
    apply dhEq hv
    intro x
    rw [he,test_period _ _ _ h,test_twice _ _ _ (hb x)]
  · have e : i.val=w-1 := by have := i.isLt; omega
    apply dhEq hz
    intro x
    rw [e]
    exact (Nat.testBit_eq_false_of_lt (ha x)).symm

def deltaWidth (w : Nat) := 18*w+1
def scaleCost (k w : Nat) := 61*k*rows k*w

theorem decode {X : Type} (S : Source X) (k w d M : Nat) (G : List Gate) (hG : Tape.Good S.width G)
    (hW : 0 < w) (hM : M < 2^(w-1))
    (z : DH S G d (fun _ => false)) (t : DH S G d (fun _ => true))
    (p : X → Fin (cols k) → Bool) (hb : ∀ x,total (k:=k) (p x) ≤ M)
    (hP : ∀ j,DW S G d w (fun x => measure k (p x) j)) :
    ∃ H,Tape.Grow S.width G H (scaleCost k w) ∧ ∀ i : Fin (cols k),
      DH S H (d+k*deltaWidth w) (fun x => p x i) := by
  induction k generalizing G d with
  | zero =>
    refine ⟨G,by simpa [scaleCost] using Tape.grow_id hG,?_⟩
    intro i
    have e : i=⟨0,by decide⟩ := by
      apply Fin.ext
      change i.val=0
      have h := i.isLt
      change i.val < 1 at h
      omega
    subst i
    have h := dhEq (hP ⟨1,by decide⟩ ⟨0,hW⟩) (fun x => base_measure (p x))
    simpa using h
  | succ k ih =>
    let U (j : Fin (rows k)) (x : X) := measure (k+1) (p x) (upper k j)
    let V (j : Fin (rows k)) (x : X) := measure (k+1) (p x) (lower k j)
    let T := V (root k)
    let Q (b : Bool) (j : Fin (rows k)) (x : X) :=
      if b then U j x+T x+(flipWord w (V j x)+1) else U j x+V j x+(flipWord w (T x)+1)
    let D := d+deltaWidth w
    have he (r : Bool) (j : Fin (rows k)) (x : X) :
        Q r j x=2^w+(2*measure k (if r then rightWord (p x) else leftWord (p x)) j+extraAt (p x) j) := by
      have e := recursive_counts (p x) j
      change U j x+V j x=T x+2*measure k (leftWord (p x)) j+extraAt (p x) j ∧
        U j x+T x=V j x+2*measure k (rightWord (p x)) j+extraAt (p x) j at e
      have hPow : M < 2^w := hM.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      have hT : T x < 2^w := ((measure_le (p x) _).trans (hb x)).trans_lt hPow
      have hV : V j x < 2^w := ((measure_le (p x) _).trans (hb x)).trans_lt hPow
      cases r
      · simp only [Q,ite_false,Bool.false_eq_true,flip_nat hT]
        omega
      · simp only [Q,ite_true,flip_nat hV]
        omega
    obtain ⟨J,hJ,hj⟩ := many (c:=61*w) hG (Finset.univ : Finset (Bool×Fin (rows k))).toList
      (fun (b,j) E => DW S E D w (Q b j)) (fun _ _ _ pre h => wordKeep h pre) (by
        rintro ⟨b,j⟩ _ E pre hE
        have ha := wordKeep (hP (upper k j)) pre
        have hb' := wordKeep (hP (lower k j)) pre
        have hT := wordKeep (hP (lower k (root k))) pre
        cases b
        · exact dhSubAdd hE (dhKeep z pre) (dhKeep t pre) ha hb' hT
        · exact dhSubAdd hE (dhKeep z pre) (dhKeep t pre) ha hT hb')
    have hJ' : Tape.Grow S.width G J (61*rows (k+1)*w) := by
      simpa [Fintype.card_prod,rows_next,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,←two_mul] using hJ
    have hz := dhLe (dhKeep z hJ.chain) (show d ≤ D by unfold D deltaWidth; omega)
    have ht := dhLe (dhKeep t hJ.chain) (show d ≤ D by unfold D deltaWidth; omega)
    have tot (r : Bool) (x : X) : total (k:=k) (if r then rightWord (p x) else leftWord (p x)) ≤ M := by
      have h := hb x
      rw [total_parts] at h
      cases r <;> simp <;> omega
    have hParts (b : Bool) (j : Fin (rows k)) :
        DW S J D w (fun x => measure k (if b then rightWord (p x) else leftWord (p x)) j) :=
      wordShift (hj (b,j) (by simp)) hz (he b j) (fun x => extra_small (p x) j)
        (fun x => ((measure_le _ _).trans (tot b x)).trans_lt hM)
    obtain ⟨A,hA,hLeft⟩ := ih D J hJ.good hz ht (fun x => leftWord (p x)) (tot false)
      (hParts false)
    obtain ⟨B,hB,hRight⟩ := ih D A hA.good (dhKeep hz hA.chain) (dhKeep ht hA.chain)
      (fun x => rightWord (p x)) (tot true) (fun j => wordKeep (hParts true j) hA.chain)
    have hGrows := Tape.grow_chain hJ' (Tape.grow_chain hA hB)
    refine ⟨B,Tape.grow_le hGrows ?_,?_⟩
    · unfold scaleCost
      rw [rows_next]
      ring_nf
      exact le_rfl
    · intro i
      let e := splitC k i
      have iEq : (splitC k).symm e=i := (splitC k).symm_apply_apply i
      rw [←iEq]
      have dd : D+k*deltaWidth w=d+(k+1)*deltaWidth w := by unfold D; rw [Nat.add_mul]; ring
      rcases e with i | (i | i)
      · rw [←dd]
        exact dhKeep (hLeft i) hB.chain
      · rw [←dd]
        exact hRight i
      · have hExtra := hj (false,rise k i) (by simp) ⟨0,hW⟩
        have ex : DH S J D (fun x => extraWord (p x) i) := by
          apply dhEq hExtra
          intro x
          rw [he,extra_index,test_period _ _ _ hW,test_end]
          · cases extraWord (p x) i <;> rfl
          · exact Bool.toNat_le _
        apply dhLe (dhKeep ex (hA.chain.trans hB.chain))
        unfold D
        rw [Nat.add_mul]
        omega

theorem orDepth {X α : Type} {S : Source X} {G : List Gate} {d : Nat} (hG : Tape.Good S.width G)
    (hz : DH S G d (fun _ => false)) (A : List α) (p : α → X → Bool)
    (hp : ∀ a∈A,DH S G d (p a)) (k : Nat) (hk : A.length ≤ 2^k) :
    ∃ H,Tape.Grow S.width G H (2^k-1) ∧ DH S H (d+k) (fun x => A.any (fun a => p a x)) := by
  induction k generalizing G A with
  | zero =>
    cases A with
    | nil => exact ⟨G,by simpa using Tape.grow_id hG,hz⟩
    | cons a A =>
      have hL : A=[] := List.length_eq_zero_iff.mp (by
        have he : A.length+1 ≤ 1 := hk
        omega)
      subst A
      exact ⟨G,by simpa using Tape.grow_id hG,by simpa using hp a (by simp)⟩
  | succ k ih =>
    let L := A.take (2^k)
    let R := A.drop (2^k)
    have e : L++R=A := List.take_append_drop _ _
    have hL : L.length ≤ 2^k := by simp [L]
    have hR : R.length ≤ 2^k := by rw [pow_succ] at hk; simp [R]; omega
    obtain ⟨J,hJ,hL⟩ := ih hG hz L (fun a ha => hp a (e ▸ List.mem_append_left _ ha)) hL
    obtain ⟨K,hK,hR⟩ := ih hJ.good (dhKeep hz hJ.chain) R
      (fun a ha => dhKeep (hp a (e ▸ List.mem_append_right _ ha)) hJ.chain) hR
    obtain ⟨H,hH,hh⟩ := dhBin hK.good false (dhKeep hL hK.chain) hR
    have hTotal := Tape.grow_chain hJ (Tape.grow_chain hK hH)
    have hCost : (2^k-1)+((2^k-1)+1) ≤ 2^(k+1)-1 := by
      rw [pow_succ]
      have h : 0 < 2^k := by positivity
      omega
    refine ⟨H,Tape.grow_le hTotal hCost,?_⟩
    rw [←Nat.add_assoc]
    apply dhEq hh
    intro x
    change (L.any (fun a => p a x) || R.any (fun a => p a x))=A.any (fun a => p a x)
    rw [←List.any_append,e]

def logW (m : Nat) := Nat.clog 2 m+2
def rawLength (m r L : Nat) := (m+r*L)*(m+1)
def bits (w a : Nat) := List.ofFn (fun i : Fin w => a.testBit i.val)

def readings {m r L : Nat} (U : Fin r → Finset (Fin m)) (x : Hidden m) :=
  (List.ofFn (fun i : Fin m => bits (m+1) (first x i))).flatten ++
  (List.ofFn (fun j : Fin r => (List.ofFn (fun l : Fin L => bits (m+1) (second x l.val (U j)))).flatten)).flatten ++
  [false,true]

def flatCode {α : Type} [Inhabited α] (w : Nat) (f : Fin q → Fin w → α) (i : Fin (q*w)) :=
  if h : w=0 then default else f ⟨i.val/w, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero h)).mpr i.isLt⟩
    ⟨i.val % w,Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩

theorem flat_index {α : Type} [Inhabited α] {q w : Nat} (f : Fin q → Fin w → α) (a : Fin q) (b : Fin w)
    (h : a.val*w+b.val < q*w) : flatCode w f ⟨a.val*w+b.val,h⟩=f a b := by
  have wpos := Nat.zero_lt_of_lt b.isLt
  have e : (a.val*w+b.val)/w=a.val := by
    rw [Nat.mul_comm a.val w,Nat.mul_add_div wpos,Nat.div_eq_of_lt b.isLt]
    omega
  have h' : (a.val*w+b.val) % w=b.val := by simp [Nat.add_mod,Nat.mod_eq_of_lt b.isLt]
  unfold flatCode
  rw [dite_eq_right (Nat.ne_of_gt wpos)]
  congr 1 <;> exact Fin.ext (by first | exact e | exact h')

theorem flat_form {α : Type} [Inhabited α] {q w : Nat} (f : Fin q → Fin w → α) :
    (List.ofFn (fun a => List.ofFn (f a))).flatten = List.ofFn (flatCode w f) := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext a
  apply congrArg List.ofFn
  funext b
  exact (flat_index f a b _).symm

theorem flat_len {α : Type} [Inhabited α] {q w : Nat} (f : Fin q → Fin w → α) :
    ((List.ofFn (fun a => List.ofFn (f a))).flatten).length=q*w := by rw [flat_form,List.length_ofFn]

theorem flat_get {α : Type} [Inhabited α] {q w : Nat} (f : Fin q → Fin w → α) (a : Fin q) (b : Fin w) :
    ((List.ofFn (fun a => List.ofFn (f a))).flatten).getD (a.val*w+b.val) default=f a b := by
  have ha : a.val*w+b.val < q*w := by
    have hb := Nat.mul_le_mul_right w (Nat.succ_le_of_lt a.isLt)
    change (a.val+1)*w ≤ q*w at hb
    rw [Nat.add_mul,one_mul] at hb
    have := b.isLt
    omega
  rw [flat_form,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
  exact flat_index f a b ha

def firstRead {m : Nat} (x : Hidden m) :=
    (List.ofFn (fun i : Fin m => bits (m+1) (first x i))).flatten

def secondRead {m r L : Nat} (U : Fin r → Finset (Fin m)) (x : Hidden m) :=
    (List.ofFn (fun j : Fin r => (List.ofFn (fun l : Fin L => bits (m+1) (second x l.val (U j)))).flatten)).flatten

theorem first_len {m : Nat} (x : Hidden m) : (firstRead x).length = m*(m+1) :=
  flat_len (fun (i : Fin m) (a : Fin (m+1)) => (first x i).testBit a.val)

theorem second_len {m r L : Nat} (U : Fin r → Finset (Fin m)) (x : Hidden m) :
    (secondRead (L:=L) U x).length = r*(L*(m+1)) := by
  unfold secondRead bits
  simp_rw [flat_form]
  exact List.length_ofFn

theorem reading_len {m r L : Nat} (U : Fin r → Finset (Fin m)) (x : Hidden m) :
    (readings (L:=L) U x).length=rawLength m r L+2 := by
  change ((firstRead x++secondRead (L:=L) U x)++[false,true]).length=_
  simp only [List.length_append,first_len,second_len,List.length_cons,List.length_nil,rawLength]
  ring

def source {m r : Nat} (L : Nat) (U : Fin r → Finset (Fin m)) : Source (Hidden m) :=
  ⟨rawLength m r L+2,readings (L:=L) U,reading_len U⟩

theorem hasConst {m r : Nat} (L : Nat) (U : Fin r → Finset (Fin m)) (b : Bool) :
    DH (source L U) [] 0 (fun _ => b) := by
  have hi : rawLength m r L+b.toNat < (source L U).width := by
    change _ < rawLength m r L+2
    have := Bool.toNat_le b
    omega
  apply dhEq (dhRaw (source L U) hi)
  intro x
  change ((firstRead x++secondRead (L:=L) U x)++[false,true]).getD (rawLength m r L+b.toNat) false=b
  have ll : (firstRead x++secondRead (L:=L) U x).length=rawLength m r L := by
    rw [List.length_append,first_len,second_len]
    unfold rawLength
    ring
  rw [List.getD_append_right _ _ _ _ (by rw [ll]; omega),ll,Nat.add_sub_cancel_left]
  cases b <;> rfl

theorem hasFirst {m r : Nat} (L : Nat) (U : Fin r → Finset (Fin m)) (i : Fin m) :
    DH (source L U) [] 0 (fun x => (first x i).testBit 0) := by
  have h : i.val*(m+1) < m*(m+1) := Nat.mul_lt_mul_of_pos_right i.isLt (by omega)
  have h' : m*(m+1) ≤ rawLength m r L := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hi : i.val*(m+1) < (source L U).width := h.trans_le (h'.trans (Nat.le_add_right _ _))
  apply dhEq (dhRaw (source L U) hi)
  intro x
  change ((firstRead x++secondRead (L:=L) U x)++[false,true]).getD (i.val*(m+1)) false=_
  rw [List.getD_append _ _ _ _ (by rw [List.length_append,first_len]; omega),
    List.getD_append _ _ _ _ (by rw [first_len]; exact h)]
  exact flat_get (fun i (j : Fin (m+1)) => (first x i).testBit j.val) i ⟨0,by omega⟩

theorem hasSecond {m r L : Nat} (U : Fin r → Finset (Fin m)) (j : Fin r) (l : Fin L) (a : Fin (m+1)) :
    DH (source L U) [] 0 (fun x => (second x l.val (U j)).testBit a.val) := by
  let w := m+1
  let c := l.val*w+a.val
  have hc : c < L*w := by
    have e := Nat.mul_le_mul_right w (Nat.succ_le_of_lt l.isLt)
    change (l.val+1)*w ≤ L*w at e
    rw [Nat.add_mul,one_mul] at e
    have e' : a.val < w := a.isLt
    unfold c
    omega
  let d := j.val*(L*w)+c
  have hd : d < r*(L*w) := by
    have e := Nat.mul_le_mul_right (L*w) (Nat.succ_le_of_lt j.isLt)
    change (j.val+1)*(L*w) ≤ r*(L*w) at e
    rw [Nat.add_mul,one_mul] at e
    unfold d
    omega
  let p := m*w+d
  have hBound : rawLength m r L=m*w+r*(L*w) := by unfold rawLength w; ring
  have hi : p < (source L U).width := by change p < rawLength m r L+2; rw [hBound]; unfold p; omega
  apply dhEq (dhRaw (source L U) hi)
  intro x
  change ((firstRead x++secondRead (L:=L) U x)++[false,true]).getD p false=_
  rw [List.getD_append _ _ _ _ (by rw [List.length_append,first_len,second_len]; unfold p w at *; omega),
    List.getD_append_right _ _ _ _ (by rw [first_len]; unfold p w; omega),first_len]
  have e : p-m*(m+1)=d := by unfold p w; omega
  rw [e]
  unfold secondRead bits
  simp_rw [flat_form]
  let f (a : Fin r) := flatCode w (fun (b : Fin L) (k : Fin w) => (second x b.val (U a)).testBit k.val)
  change (List.ofFn (flatCode (L*w) f)).getD d false=_
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hd),List.getElem_ofFn]
  let a' : Fin (L*w) := ⟨c,hc⟩
  have e := flat_index f j a' hd
  change flatCode (L*w) f ⟨d,hd⟩=f j a' at e
  rw [e]
  exact flat_index (fun (b : Fin L) (k : Fin w) => (second x b.val (U j)).testBit k.val) l a _

def expList (m i : Nat) : List (Fin (m+1)) := (Finset.univ : Finset (Fin (m+1))).toList.filter
  (fun a => a.val.testBit i)

theorem exponent_wire {m r L : Nat} (U : Fin r → Finset (Fin m)) (j : Fin r) (l : Fin L)
    (G : List Gate) (hG : Tape.Good (source L U).width G) :
    ∃ H,Tape.Grow (source L U).width G H (2^Nat.clog 2 (m+1)*logW m) ∧
      DW (source L U) H (Nat.clog 2 (m+1)) (logW m) (fun x => remaining x l.val (U j)) := by
  let S := source L U
  let k := Nat.clog 2 (m+1)
  let w := logW m
  obtain ⟨H,hH,hBits⟩ := dhList (d:=k) (c:=2^k) hG (Finset.univ : Finset (Fin w)).toList
    (fun i x => (remaining x l.val (U j)).testBit i.val) (by
      intro i _ J pre hg
      have hpre : ([] : List Gate)<+:J := List.nil_prefix
      have hlen : (expList m i.val).length ≤ 2^k :=
        (List.length_filter_le _ _).trans (by unfold k; simp; exact Nat.le_pow_clog (by decide) (m+1))
      obtain ⟨R,hR,hV⟩ := orDepth hg (dhKeep (hasConst L U false) hpre) (expList m i.val)
        (fun a x => (second x l.val (U j)).testBit a.val)
        (fun a _ => dhKeep (hasSecond U j l a) hpre) k hlen
      have hv : DH S R k (fun x => (expList m i.val).any (fun a => (second x l.val (U j)).testBit a.val)) :=
        by simpa only [Nat.zero_add] using hV
      refine ⟨R,Tape.grow_le hR (Nat.sub_le _ _),dhEq hv (fun x => ?_)⟩
      change (expList m i.val).any (fun a => (second x l.val (U j)).testBit a.val)=_
      rw [second_exact]
      have hm : remaining x l.val (U j) ≤ m := by
        unfold remaining
        exact (Finset.card_filter_le _ _).trans_eq (by simp)
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true]
      constructor
      · rintro ⟨a,ha,hA⟩
        have hp : a.val=remaining x l.val (U j) := by
          by_contra hn
          simp [Nat.testBit_two_pow_of_ne hn,Ne.symm hn] at hA
        have e := (List.mem_filter.mp ha).2
        rwa [hp] at e
      · intro hs
        let a : Fin (m+1) := ⟨remaining x l.val (U j),by omega⟩
        exact ⟨a,List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _),hs⟩,
          by change (2^a.val).testBit a.val = true; simp⟩)
  exact ⟨H,by simpa [Nat.mul_comm,w,k] using hH,fun i => hBits i (by simp)⟩

def expCost (m : Nat) := 2^Nat.clog 2 (m+1)*logW m+20*logW m
def measureDepth (m : Nat) := Nat.clog 2 (m+1)+6*logW m

theorem recover_mod (r c m z P : Nat) (h : r+c=m+z) (hp : m ≤ P) :
    r+(if m ≤ c then c-m else P-(m-c))=if m ≤ c then z else P+z := by
  by_cases hm : m ≤ c <;> simp only [hm,ite_true,ite_false] <;> omega

theorem inputMeasure {m r L : Nat} (U : Fin r → Finset (Fin m)) (j : Fin r) (l : Fin L)
    (G : List Gate) (hG : Tape.Good (source L U).width G) :
    ∃ H,Tape.Grow (source L U).width G H (expCost m) ∧
      DW (source L U) H (measureDepth m) (logW m) (fun x => masked x l.val (U j)) := by
  let w := logW m
  let d := Nat.clog 2 (m+1)
  let C := (U j).card+totalDigits m l.val
  let K := if m ≤ C then C-m else 2^w-(m-C)
  have hm : m ≤ 2^Nat.clog 2 m := Nat.le_pow_clog (by decide) m
  have hp : 2^Nat.clog 2 m < 2^w := by
    unfold w logW
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨J,hJ,hE⟩ := exponent_wire U j l G hG
  have hz : DH (source L U) J d (fun _ => false) :=
    dhLe (dhKeep (hasConst L U false) List.nil_prefix) (Nat.zero_le _)
  have ht : DH (source L U) J d (fun _ => true) :=
    dhLe (dhKeep (hasConst L U true) List.nil_prefix) (Nat.zero_le _)
  obtain ⟨H,hH,hWires⟩ := dhAdd hJ.good hz hE (constWord w K hz ht)
  refine ⟨H,Tape.grow_chain hJ hH,?_⟩
  intro i
  apply dhEq (hWires i)
  intro x
  have h : remaining x l.val (U j)+C=m+masked x l.val (U j) := counts_recover x l.val (U j)
  change (remaining x l.val (U j)+K).testBit i.val=(masked x l.val (U j)).testBit i.val
  have eq : remaining x l.val (U j)+K =
      (if m ≤ C then masked x l.val (U j) else 2^w+masked x l.val (U j)) :=
    recover_mod _ _ _ _ _ h (hm.trans hp.le)
  rw [eq]
  split
  · rfl
  · exact test_period _ _ _ i.isLt

def bitDepth (m k : Nat) := measureDepth m+k*deltaWidth (logW m)

theorem all_match_bits {m k : Nat} (hm : m ≤ cols k) :
    let L := Nat.clog 2 m
    let U := tests hm
    ∃ G : List Gate,Tape.Grow (source L U).width [] G
      (Nat.clog 2 m*(rows k*expCost m+scaleCost k (logW m))+m) ∧
      (∀ i : Fin m,DH (source L U) G (bitDepth m k) (fun x => x.2 i)) ∧
      ∀ (i : Fin m) (j : Fin L),DH (source L U) G (bitDepth m k) (fun x => digit x j.val i) := by
  intro L U
  let S := source L U
  let d := measureDepth m
  let w := logW m
  have wpos : 0 < w := by unfold w logW; omega
  have hM : m < 2^(w-1) := by
    apply (Nat.le_pow_clog (b:=2) (by decide) m).trans_lt
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    unfold w logW
    omega
  obtain ⟨H,hH,hL⟩ := many (c:=rows k*expCost m+scaleCost k w) (Tape.good_nil S.width)
    (Finset.univ : Finset (Fin L)).toList
    (fun j G => ∀ i : Fin m,DH S G (bitDepth m k) (fun x => digit x j.val i))
    (fun j A B pre h i => dhKeep (h i) pre) (by
      intro l _ A pre hA
      obtain ⟨B,hB,hW⟩ := many (c:=expCost m) hA (Finset.univ : Finset (Fin (rows k))).toList
        (fun j G => DW S G d w (fun x => measure k (pad (digit x l.val)) j))
        (fun _ _ _ pre h => wordKeep h pre) (by
          intro j _ G pre hG
          obtain ⟨J,hJ,h⟩ := inputMeasure U j l G hG
          refine ⟨J,hJ,fun i => dhEq (h i) (fun x => ?_)⟩
          change (masked x l.val (tests hm j)).testBit i.val=(measure k (pad (digit x l.val)) j).testBit i.val
          rw [pad_measure hm x j l.val])
      have hz : DH S B d (fun _ => false) := dhLe (dhKeep (hasConst L U false) List.nil_prefix) (Nat.zero_le _)
      have ht : DH S B d (fun _ => true) := dhLe (dhKeep (hasConst L U true) List.nil_prefix) (Nat.zero_le _)
      obtain ⟨C,hC,hs⟩ := decode S k w d m B hB.good wpos hM hz ht (fun x => pad (digit x l.val))
        (fun x => pad_total hm (digit x l.val)) (fun j => hW j (by simp))
      have hB' : Tape.Grow S.width A B (rows k*expCost m) := by simpa using hB
      exact ⟨C,Tape.grow_chain hB' hC,fun i => dhEq (hs (slots hm i)) (fun x => pad_read hm _ i)⟩)
  obtain ⟨G,hG,hR⟩ := dhList (d:=bitDepth m k) (c:=1) hH.good (Finset.univ : Finset (Fin m)).toList
    (fun i x => x.2 i) (by
      intro i _ J pre hJ
      obtain ⟨C,hC,hs⟩ := dhNot hJ (dhKeep (hasFirst L U i) List.nil_prefix)
      refine ⟨C,hC,dhLe (dhEq hs (fun x => ?_)) ?_⟩
      · rw [first_exact]
        cases x.2 i <;> rfl
      · unfold bitDepth measureDepth logW
        omega)
  refine ⟨G,?_,fun i => hR i (by simp),fun i j => dhKeep (hL j (by simp) i) hG.chain⟩
  simpa using Tape.grow_chain hH hG

theorem powClog_bound (m : Nat) : 2^Nat.clog 2 m ≤ 2*m+1 := by
  by_cases h : Nat.clog 2 m=0
  · simp [h]
  have h' : Nat.clog 2 m-1 < Nat.clog 2 m := by omega
  have M := Nat.pow_lt_of_lt_clog h'
  have hh : Nat.clog 2 m=Nat.clog 2 m-1+1 := by omega
  calc
    _ = 2^(Nat.clog 2 m-1)*2 := by conv_lhs => rw [hh,pow_succ]
    _  ≤  _ := by omega

theorem log_bound (m : Nat) : Nat.clog 2 m ≤ m := by
  apply Nat.clog_le_of_le_pow
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have h : 0 < 2^m := by positivity
    omega

theorem depth_budget {m k : Nat} (hk : k ≤ Nat.clog 2 m) :
    bitDepth m k ≤ 1024*(Nat.clog 2 m+1)^2 := by
  let L := Nat.clog 2 m
  have hm : m ≤ 2^L := Nat.le_pow_clog (by decide) m
  have hL : Nat.clog 2 (m+1) ≤ L+1 := Nat.clog_le_of_le_pow (by
    rw [pow_succ]
    have h : 0 < 2^L := by positivity
    omega)
  have h' : k*deltaWidth (logW m) ≤ L*(18*(L+2)+1) := Nat.mul_le_mul_right _ hk
  have e : (L+1)+6*(L+2)+L*(18*(L+2)+1) ≤ 1024*(L+1)^2 := by
    nlinarith [Nat.zero_le L]
  change Nat.clog 2 (m+1)+6*(L+2)+k*(18*(L+2)+1) ≤ _
  change k*(18*(L+2)+1) ≤ _ at h'
  exact (Nat.add_le_add (Nat.add_le_add_right hL _) h').trans e

theorem size_budget {m k : Nat} (hk : k ≤ Nat.clog 2 m) :
    Nat.clog 2 m*(rows k*expCost m+scaleCost k (logW m))+m ≤ (m+2)^1024 := by
  let A := m+2
  have hp : 2 ≤ A := by unfold A; omega
  have hk' : k ≤ A := hk.trans ((log_bound m).trans (by unfold A; omega))
  have hL : Nat.clog 2 m ≤ A := (log_bound m).trans (by unfold A; omega)
  have hW : logW m ≤ A := Nat.add_le_add_right (log_bound m) _
  have h2 : 2^Nat.clog 2 (m+1) ≤ 2*A := by have h := powClog_bound (m+1); unfold A; omega
  have hr : rows k ≤ 4*A := by
    unfold rows
    rw [pow_succ]
    have h := (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans (powClog_bound m)
    unfold A
    omega
  have hC : expCost m ≤ (2*A+20)*A := by
    unfold expCost
    rw [←Nat.add_mul]
    exact Nat.mul_le_mul (Nat.add_le_add_right h2 _) hW
  have hScale : scaleCost k (logW m) ≤ 61*A*(4*A)*A :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 61 hk') hr) hW
  calc
    _  ≤  A*((4*A)*((2*A+20)*A)+61*A*(4*A)*A)+A :=
      Nat.add_le_add (Nat.mul_le_mul hL (Nat.add_le_add (Nat.mul_le_mul hr hC) hScale)) (by unfold A; omega)
    _ = 252*A^4+80*A^3+A := by ring
    _  ≤  400*A^4 := by
      have h3 : A^3 ≤ A^4 := Nat.pow_le_pow_right (by omega) (by decide)
      have h1 : A ≤ A^4 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < A) (by decide : 1 ≤ 4)
      omega
    _  ≤  A^13 := by
      have h : 400 ≤ A^9 := (by decide : 400 ≤ 2^9).trans (Nat.pow_le_pow_left hp _)
      rw [show 13=9+4 by decide,pow_add]
      exact Nat.mul_le_mul_right _ h
    _  ≤  _ := Nat.pow_le_pow_right (by omega : 0 < A) (by decide)

theorem result (m : Nat) :
    let L := Nat.clog 2 m
    ∃ (r : Nat) (U : Fin r → Finset (Fin m)),r*L ≤ 8*m ∧
      ∃ (C : Circuit) (tap : Fin m → Fin (L+1) → Nat),
        FanInTwo C ∧ ReadsBack (rawLength m r L+2) C ∧ C.output < rawLength m r L+2+C.size ∧
        C.size ≤ (m+2)^1024 ∧ ∀ i b,tap i b < rawLength m r L+2+C.size ∧
          (C.depths (rawLength m r L+2)).getD (tap i b) 0 ≤ 1024*(L+1)^2 ∧
          ∀ x : Hidden m,(C.wires (readings (L:=L) U x)).getD (tap i b) false=
            (if b.val=0 then x.2 i else digit x (b.val-1) i) := by
  intro L
  obtain ⟨k,hk,hm,hr⟩ := budget m
  let r := rows k
  let U := tests hm
  obtain ⟨G,hG,hReversal,hPartner⟩ := all_match_bits hm
  have hOut (i : Fin m) (b : Fin (L+1)) :
      DH (source L U) G (bitDepth m k) (fun x =>
        if b.val=0 then x.2 i else digit x (b.val-1) i) := by
    by_cases hb : b.val=0
    · simpa [hb] using hReversal i
    · have hB := b.isLt
      let j : Fin L := ⟨b.val-1,by omega⟩
      simpa only [ite_eq_right hb] using hPartner i j
  choose tap hT hD he using hOut
  refine ⟨r,U,hr,⟨G,0⟩,tap,hG.good.1,hG.good.2,by change 0 < rawLength m r L+2+G.length; omega,?_,fun i b => ⟨hT i b,?_,he i b⟩⟩
  · exact (by simpa using hG.size : G.length ≤ _).trans (size_budget hk)
  · exact (hD i b).trans (depth_budget hk)

end

end PEqualNP.Outside.L_lib_1894_aux

theorem PEqualNP.Outside.L_lib_1894 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ D : Nat, ∀ (m : Nat),
  let I := Fin m
  let Hidden := (Equiv.Perm I) × (I → Bool)
  let Probe := (I → Fin 4) × (I → Fin 4)
  let fits := fun (a : Fin 4) (v : Bool) => a = 3 ∨ a = (if v then 1 else 2)
  let ans := fun (x : Hidden) (p : Probe) =>
    (Finset.univ.filter (fun s : I → Bool => ∀ i,
      fits (p.1 i) (s i) ∧ fits (p.2 (x.1 i)) (if x.2 i then !(s i) else s i))).card
  let L := Nat.clog 2 m
  let first := fun (x : Hidden) (i : I) =>
    ans x ((fun k => if k = i then 1 else 3), (fun _ => 1))
  ∃ (r : Nat) (U : Fin r → Finset I), r*L ≤ 8*m ∧
    let Q := Fin r × Fin L
    let second := fun (x : Hidden) (j : Q) =>
      ans x ((fun i => if i ∈ U j.1 then (if first x i = 0 then 2 else 1) else 3),
             (fun k => if k.val.testBit j.2.val then 1 else 3))
    let inputs := (m+r*L)*(m+1)+2
    let pack := fun (x : Hidden) =>
      (List.ofFn (fun i : I => List.ofFn (fun h : Fin (m+1) =>
        (first x i).testBit h.val))).flatten ++
      (List.ofFn (fun j : Fin r => (List.ofFn (fun b : Fin L =>
        List.ofFn (fun h : Fin (m+1) => (second x (j,b)).testBit h.val))).flatten)).flatten ++
      [false,true]
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : I → Fin (L+1) → Nat),
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
      C.output < inputs+C.size ∧ C.size ≤ (m+2)^D ∧
      ∀ i b, tap i b < inputs+C.size ∧
        (C.depths inputs).getD (tap i b) 0 ≤ D*(L+1)^2 ∧
        ∀ x : Hidden, (C.wires (pack x)).getD (tap i b) false =
          (if b.val = 0 then x.2 i else (x.1 i).val.testBit (b.val-1)) := by
  refine ⟨1024,?_⟩
  intro m I Hidden Probe fits ans L first
  exact open PEqualNP.Outside.L_lib_1894_aux in by
    have ae (x : Hidden) (p : Probe) : ans x p = L_lib_1894_aux.ans x p := rfl
    have fe (x : Hidden) (i : I) : first x i=L_lib_1894_aux.first x i := by
      unfold first L_lib_1894_aux.first
      rw [ae]
      apply congrArg (L_lib_1894_aux.ans x)
      apply Prod.ext
      · funext i'
        by_cases e : i'=i <;> simp [e]
      · rfl
    obtain ⟨r,U,hr,C,tap,hC,hB,hO,hS,hT⟩ := L_lib_1894_aux.result m
    refine ⟨r,U,hr,?_⟩
    intro Q second inputs pack
    have snd (x : Hidden) (a : Fin r) (b : Fin L) :
        second x (a,b)=L_lib_1894_aux.second x b.val (U a) := by
      unfold second L_lib_1894_aux.second
      rw [ae]
      apply congrArg (L_lib_1894_aux.ans x)
      apply Prod.ext
      · funext i
        dsimp only
        rw [fe]
        by_cases eu : i∈U a <;> by_cases ef : L_lib_1894_aux.first x i=0 <;> simp [eu,ef]
      · funext i
        dsimp only
        cases e : i.val.testBit b.val <;> simp [e]
    have eh (x : Hidden) : pack x=L_lib_1894_aux.readings (L:=L) U x := by
      unfold pack L_lib_1894_aux.readings L_lib_1894_aux.bits
      simp_rw [fe,snd]
      rfl
    refine ⟨C,tap,hC,hB,hO,hS,?_⟩
    intro i b
    obtain ⟨hI,hD,h⟩ := hT i b
    refine ⟨hI,hD,fun x => ?_⟩
    rw [eh,h x]
    by_cases e : b.val=0 <;> simp [e,L_lib_1894_aux.digit]
