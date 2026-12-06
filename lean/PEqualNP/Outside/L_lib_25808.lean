import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25808_aux

open scoped BigOperators

def flag (b : Bool) : ℕ := if b then 1 else 0
def sign (l : ℕ) : Bool := l % 2 == 1
def value (A : ℕ→Bool) (l : ℕ) : Bool := A (l/2) != sign l
def sameBool (p q : Bool) : ℕ := flag (p == q)

lemma sign_eq {l r : ℕ} : sign l = sign r ↔ l % 2 = r % 2 := by
  unfold sign
  constructor
  · intro h
    have hl : l % 2 < 2 := Nat.mod_lt _ (by decide)
    have hr : r % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases a : l % 2 = 1 <;> by_cases b : r % 2 = 1 <;> simp [a,b] at h ⊢ <;> omega
  · intro h
    rw [h]

lemma sign_term (l r : ℕ) :
    (if l % 2 = r % 2 then (1 : ℕ) else 0)=sameBool (sign l) (sign r) := by
  unfold sameBool flag
  by_cases h : l % 2 = r % 2
  · simp [h,sign_eq.mpr h]
  · have hn : sign l ≠ sign r := fun he=>h (sign_eq.mp he)
    simp [h,hn]

lemma local_code : ∀ a b u v : Bool,
    (sameBool u v + sameBool (a != u) (b != v)) % 2 = (flag a + flag b) % 2 := by
  decide +kernel

lemma mod_sum {α : Type} (s : Finset α) (f g : α→ℕ)
    (h : ∀ i∈s, f i % 2 = g i % 2) :
    (∑ i∈s,f i) % 2 = (∑ i∈s,g i) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Nat.add_mod (f i),Nat.add_mod (g i)]
    rw [h _ (Finset.mem_insert_self _ _),ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))]

lemma rotate_mod (n i : ℕ) (hi : i < n) :
    (i+1)%n = if i+1=n then 0 else i+1 := by
  split
  · rename_i h
    rw [h,Nat.mod_self]
  · apply Nat.mod_eq_of_lt
    omega

lemma side_rot (n : ℕ) (f : ℕ→ℕ) :
    (∑ i∈Finset.range n, f ((i+1)%n))=(∑ i∈Finset.range n,f i) := by
  apply Finset.sum_bij (fun i _=>(i+1)%n)
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro i hi j hj h
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rw [rotate_mod n i hi',rotate_mod n j hj'] at h
    split_ifs at h <;> omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    refine ⟨if j=0 then n-1 else j-1,?_,?_⟩
    · apply Finset.mem_range.mpr
      split <;> omega
    · split
      · rename_i h
        rw [show n-1+1=n by omega,Nat.mod_self,h]
      · rw [show j-1+1=j by omega,Nat.mod_eq_of_lt hj']
  · intros
    rfl

lemma faceEven (n : ℕ) (A : ℕ→Bool) (x y : ℕ→ℕ)
    (h : ∀ t < n, y t/2 = x ((t+1)%n)/2) :
    ((∑ t∈Finset.range n,sameBool (sign (x t)) (sign (y t))) +
      (∑ t∈Finset.range n,sameBool (value A (x t)) (value A (y t)))) % 2=0 := by
  rw [←Finset.sum_add_distrib]
  have hmod := mod_sum (Finset.range n)
    (fun t=>sameBool (sign (x t)) (sign (y t)) + sameBool (value A (x t)) (value A (y t)))
    (fun t=>flag (A (x t/2))+flag (A (x ((t+1)%n)/2)))
    (fun t ht=>by
      change (sameBool (sign (x t)) (sign (y t)) + sameBool (value A (x t)) (value A (y t)))%2 =
        (flag (A (x t/2))+flag (A (x ((t+1)%n)/2)))%2
      have e := local_code (A (x t/2)) (A (y t/2)) (sign (x t)) (sign (y t))
      rw [←h t (Finset.mem_range.mp ht)]
      exact e)
  rw [hmod,Finset.sum_add_distrib,side_rot n (fun t=>flag (A (x t/2)))]
  omega

lemma oddBound (s a b : ℕ) (h : (s+b)%2=0) (hle : a ≤ b) :
    (if (s+a)%2=1 then (1:ℕ) else 0) ≤ b-a := by
  split <;> omega

lemma pairCycle : ∀ p q : Bool, p≠q → sameBool p q+sameBool q p=0 := by decide +kernel
lemma tripleCycle : ∀ p q r : Bool,
    (∃ i : Fin 3, ∃ j : Fin 3, (if i=0 then p else if i=1 then q else r) ≠
      (if j=0 then p else if j=1 then q else r)) →
    sameBool p q+sameBool q r+sameBool r p=1 := by
  decide +kernel

lemma cycleSum (l : ℕ) (v : ℕ→Bool) (hl : l=2 ∨ l=3)
    (h : ∃ p < l, ∃ q < l, v p ≠ v q) :
    (∑ p∈Finset.range l,sameBool (v p) (v ((p+1)%l))) = (if l=3 then 1 else 0) := by
  obtain ⟨p,hp,q,hq,hn⟩ := h
  rcases hl with rfl|rfl
  · have hd : v 0≠v 1 := by
      interval_cases p <;> interval_cases q <;> first | contradiction | exact hn | exact hn.symm
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,Nat.reduceMod,ite_false,Nat.reduceEqDiff] using pairCycle _ _ hd
  · let w (i : Fin 3) := if i=0 then v 0 else if i=1 then v 1 else v 2
    have e (k : ℕ) (hk : k<3) : w ⟨k,hk⟩=v k := by interval_cases k <;> rfl
    have he := tripleCycle (v 0) (v 1) (v 2) ⟨⟨p,hp⟩,⟨q,hq⟩,by change w _ ≠ w _; rw [e,e]; exact hn⟩
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,Nat.reduceMod,ite_true] using he

lemma entriesSum (l : ℕ) (v : ℕ→Bool) (hl : l=2 ∨ l=3)
    (h : ¬∃ p < l, ∃ q < l, v p ≠ v q) :
    (∑ p∈Finset.range l,sameBool (v p) (v ((p+1)%l))) = l := by
  calc
    _ = ∑ p∈Finset.range l, (1:ℕ) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hp' := Finset.mem_range.mp hp
      have e : v p = v ((p+1)%l) := by
        by_contra he
        exact h ⟨p,hp',_,Nat.mod_lt _ (by omega),he⟩
      simp [sameBool,flag,e]
    _ = l := by simp

end PEqualNP.Outside.L_lib_25808_aux

open PEqualNP.Outside.L_lib_25808_aux in
theorem PEqualNP.Outside.L_lib_25808 :
    ∀ (Cl : List (List ℕ)) (Fa : List (List (List ℕ))) (A : ℕ → Bool) (c0 : ℕ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let fl : ℕ → ℕ := fun a => (Fa.getD a []).length
  let fk : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 0 0
  let fi : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 1 0
  let fj : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 2 0
  let nx : ℕ → ℕ → ℕ := fun a t => (t + 1) % fl a
  let same : ℕ → ℕ := fun a =>
    ∑ t ∈ Finset.range (fl a), (if lit (fk a t) (fi a t) % 2 = lit (fk a t) (fj a t) % 2 then (1 : ℕ) else 0)
  let at0 : ℕ → ℕ := fun a => ∑ t ∈ Finset.range (fl a), (if fk a t = c0 then (1 : ℕ) else 0)
  (∀ c : ℕ, c < m → (len c = 2 ∨ len c = 3)) →
  (∀ a : ℕ, a < Fa.length → ∀ t : ℕ, t < fl a →
     (fk a t < m ∧ fi a t < len (fk a t) ∧ fj a t = (fi a t + 1) % len (fk a t) ∧
      lit (fk a t) (fj a t) / 2 = lit (fk a (nx a t)) (fi a (nx a t)) / 2)) →
  (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → ∃ a : ℕ, a < Fa.length ∧ ∃ t : ℕ, t < fl a ∧ fk a t = c ∧ fi a t = p) →
  (∀ a : ℕ, a < Fa.length → ∀ t : ℕ, t < fl a → ∀ b : ℕ, b < Fa.length → ∀ s : ℕ, s < fl b →
     fk a t = fk b s → fi a t = fi b s → (a = b ∧ t = s)) →
  c0 < m →
  (∀ d : ℕ, d < m → d ≠ c0 → nae A d) →
  (¬ nae A c0) →
  (∑ a ∈ Finset.range Fa.length, (if (same a + at0 a) % 2 = 1 then (1 : ℕ) else 0)) + (if len c0 = 3 then (1 : ℕ) else 0) ≤
    (∑ c ∈ Finset.range m, (if len c = 3 then (1 : ℕ) else 0)) := by
  intro Cl Fa A c0 m len lit nae fl fk fi fj nx same at0 hlen hf hcover hinj hc0 hsat hfail
  let E (a : ℕ) := ∑ t∈Finset.range (fl a), sameBool (value A (lit (fk a t) (fi a t)))
    (value A (lit (fk a t) (fj a t)))
  let f (c p : ℕ) := sameBool (value A (lit c p)) (value A (lit c ((p+1)%len c)))
  have bad (c p : ℕ) (hc : c=c0) (hp : p < len c) : f c p=1 := by
    subst c
    have e : value A (lit c0 p)=value A (lit c0 ((p+1)%len c0)) := by
      by_contra hn
      exact hfail ⟨p,hp,_,Nat.mod_lt _ (by omega),hn⟩
    simp [f,sameBool,flag,e]
  have term (a : ℕ) (ha : a < Fa.length) (t : ℕ) (ht : t < fl a) :
      sameBool (value A (lit (fk a t) (fi a t))) (value A (lit (fk a t) (fj a t)))=f (fk a t) (fi a t) := by
    rw [(hf a ha t ht).2.2.1]
  have even (a : ℕ) (ha : a < Fa.length) : (same a+E a)%2=0 := by
    change ((∑ t∈Finset.range (fl a), (if lit (fk a t) (fi a t)%2=lit (fk a t) (fj a t)%2 then (1:ℕ) else 0)) +
      (∑ t∈Finset.range (fl a), sameBool (value A (lit (fk a t) (fi a t))) (value A (lit (fk a t) (fj a t))))) % 2=0
    simp_rw [sign_term]
    exact faceEven (fl a) A (fun t=>lit (fk a t) (fi a t)) (fun t=>lit (fk a t) (fj a t))
      (fun t ht=>(hf a ha t ht).2.2.2)
  let D (c p : ℕ) := f c p - if c=c0 then 1 else 0
  have diff (a : ℕ) (ha : a < Fa.length) :
      (∑ t∈Finset.range (fl a), D (fk a t) (fi a t)) + at0 a=E a := by
    unfold at0 E
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    rw [term a ha t ht']
    unfold D
    by_cases h : fk a t=c0
    · have hb := bad (fk a t) (fi a t) h (hf a ha t ht').2.1
      simp only [if_pos h,hb]
    · simp [h]
  have transfer :
      (∑ a∈Finset.range Fa.length, ∑ t∈Finset.range (fl a), D (fk a t) (fi a t)) =
      (∑ c∈Finset.range m, ∑ p∈Finset.range (len c), D c p) := by
    rw [Finset.sum_sigma',Finset.sum_sigma']
    apply Finset.sum_bij (fun v _=>⟨fk v.1 v.2,fi v.1 v.2⟩)
    · rintro ⟨a,t⟩ hm
      simp only [Finset.mem_sigma,Finset.mem_range] at hm ⊢
      exact ⟨(hf a hm.1 t hm.2).1,(hf a hm.1 t hm.2).2.1⟩
    · rintro ⟨a,t⟩ ha ⟨b,s⟩ hb e
      simp only [Finset.mem_sigma,Finset.mem_range] at ha hb
      have x := congrArg (fun z : Sigma (fun _ : ℕ=>ℕ)=>z.1) e
      have y := congrArg (fun z : Sigma (fun _ : ℕ=>ℕ)=>z.2) e
      obtain ⟨rfl,rfl⟩ := hinj a ha.1 t ha.2 b hb.1 s hb.2 x y
      rfl
    · rintro ⟨c,p⟩ hm
      simp only [Finset.mem_sigma,Finset.mem_range] at hm
      obtain ⟨a,ha,t,ht,hc,hp⟩ := hcover c hm.1 p hm.2
      exact ⟨⟨a,t⟩,Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ha,Finset.mem_range.mpr ht⟩,
        by simp [hc,hp]⟩
    · intros
      rfl
  have total :
      (∑ c∈Finset.range m, ∑ p∈Finset.range (len c), D c p) +
        (if len c0=3 then 1 else 0) =
      (∑ c∈Finset.range m, if len c=3 then 1 else 0) := by
    have z : (∑ p∈Finset.range (len c0), D c0 p)=0 := by
      apply Finset.sum_eq_zero
      intro p hp
      simp [D,bad c0 p rfl (Finset.mem_range.mp hp)]
    have hEq :
        (∑ c∈(Finset.range m).erase c0, ∑ p∈Finset.range (len c), D c p) =
        ∑ c∈(Finset.range m).erase c0, if len c=3 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro c hc
      obtain ⟨hn,hr⟩ := Finset.mem_erase.mp hc
      have hm := Finset.mem_range.mp hr
      simpa only [D,hn,if_false,Nat.sub_zero,f] using
        cycleSum (len c) (fun p=>value A (lit c p)) (hlen c hm) (hsat c hm hn)
    rw [←(Finset.range m).sum_erase_add (fun c=>∑ p∈Finset.range (len c),D c p) (Finset.mem_range.mpr hc0)]
    rw [←(Finset.range m).sum_erase_add (fun c=>if len c=3 then (1:ℕ) else 0) (Finset.mem_range.mpr hc0)]
    rw [z,add_zero,hEq]
  have le :
      (∑ a∈Finset.range Fa.length, if (same a+at0 a)%2=1 then (1:ℕ) else 0) ≤
        ∑ a∈Finset.range Fa.length, ∑ t∈Finset.range (fl a), D (fk a t) (fi a t) := by
    apply Finset.sum_le_sum
    intro a ha
    have d := diff a (Finset.mem_range.mp ha)
    have b := oddBound (same a) (at0 a) (E a) (even a (Finset.mem_range.mp ha)) (by omega)
    exact b.trans (by omega)
  rw [transfer] at le
  omega
