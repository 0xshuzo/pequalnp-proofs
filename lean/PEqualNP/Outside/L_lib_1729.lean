import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1729_aux

open scoped BigOperators

abbrev Digit := ZMod 3
abbrev Point (m : ℕ) := Fin m → Digit

theorem step_or_reverse : ∀ a b : Digit, a≠b → b=a+1 ∨ a=b+1 := by decide

theorem line_difference :
    ∀ f : Digit → Digit, (∀ a, f a ≠ f (a+1)) →
      ∀ a b, f (a+1)-f a=f (b+1)-f b := by decide +kernel

set_option maxRecDepth 4000 in
theorem parallel_difference :
    ∀ f g : Digit → Digit, (∀ a, f a ≠ f (a+1)) → (∀ a, g a ≠ g (a+1)) →
      (∀ a, f a ≠ g a) → ∀ a, f (a+1)-f a=g (a+1)-g a := by decide +kernel

def Proper {m : ℕ} (c : Point m → Digit) :=
  ∀ p j, c p ≠ c (Function.update p j (p j+1))

theorem jump {m : ℕ} {c : Point m → Digit} (hc : Proper c) (p : Point m) (j : Fin m)
    (a : Digit) (ha : a≠p j) :
    c p ≠ c (Function.update p j a) := by
  rcases step_or_reverse (p j) a ha.symm with he | he
  · rw [he]
    exact hc p j
  · have h := hc (Function.update p j a) j
    have hU : Function.update (Function.update p j a) j ((Function.update p j a) j+1)=p := by
      rw [Function.update_self,Function.update_idem,← he,Function.update_eq_self]
    rw [hU] at h
    exact h.symm

def derivative {m : ℕ} (c : Point m → Digit) (p : Point m) (j : Fin m) :=
  c (Function.update p j (p j+1))-c p

theorem derivative_const {m : ℕ} {c : Point m → Digit} (hc : Proper c)
    (p : Point m) (j k : Fin m) (a : Digit) :
    derivative c (Function.update p k a) j=derivative c p j := by
  let f (x : Digit) := c (Function.update p j x)
  have hf (x : Digit) : f x≠f (x+1) := by
    simpa only [Function.update_self,Function.update_idem] using hc (Function.update p j x) j
  have hp : derivative c p j=f (p j+1)-f (p j) := by simp [derivative,f,Function.update_eq_self]
  by_cases hk : k=j
  · subst k
    rw [hp,show derivative c (Function.update p j a) j=f (a+1)-f a by
      simp [derivative,f,Function.update_idem]]
    exact line_difference f hf a (p j)
  · let q := Function.update p k a
    let g (x : Digit) := c (Function.update q j x)
    have hg (x : Digit) : g x≠g (x+1) := by
      simpa only [Function.update_self,Function.update_idem] using hc (Function.update q j x) j
    by_cases ha : a=p k
    · simp [ha,Function.update_eq_self]
    · have hs (x : Digit) : f x≠g x := by
        have he : (Function.update p j x) k=p k := Function.update_of_ne hk _ _
        have H := jump hc (Function.update p j x) k a (he.symm ▸ ha)
        simpa only [f,g,q,Function.update_comm hk a x p] using H
      have hq : q j=p j := Function.update_of_ne (Ne.symm hk) _ _
      have hD : derivative c q j=g (p j+1)-g (p j) := by
        unfold derivative
        rw [← show g (q j)=c q by simp [g,Function.update_eq_self],hq]
      rw [show Function.update p k a=q from rfl,hD,hp]
      exact (parallel_difference f g hf hg hs (p j)).symm

theorem update_independent {α β γ : Type} [Fintype α] [DecidableEq α]
    (f : (α → β) → γ) (h : ∀ p j a, f (Function.update p j a)=f p) (p q : α → β) :
    f q=f p := by
  let w (S : Finset α) (i : α) := if i∈S then q i else p i
  have H (S : Finset α) : f (w S)=f p := by
    induction S using Finset.induction_on with
    | empty => rw [show w ∅=p by funext i; simp [w]]
    | insert i S hi ih =>
      have he : w (insert i S)=Function.update (w S) i (q i) := by
        funext j
        by_cases hj : j=i
        · subst j
          simp [w]
        · simp [w,hj,Function.update_of_ne]
      rw [he,h,ih]
  rw [← show w Finset.univ=q by funext i; simp [w]]
  exact H _

noncomputable def sg (b : Bool) : Fin 3 :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if b then 1 else 2

noncomputable def sgD (b : Bool) : Digit := sg b

theorem sg_eq (b : Bool) : sgD b=(if b then (1 : Digit) else 2) := by
  cases b <;> simp [sgD,sg] <;> rfl

theorem sg_inj : Function.Injective sg := by
  intro a b h
  have hn : (1 : Fin 3) ≠ 2 := by decide
  cases a <;> cases b <;> simp_all [sg,hn,Ne.symm hn]

theorem sg_nonzero (b : Bool) : sgD b≠0 := by
  intro h
  have hval : (sg b).val=0 := congrArg (fun x : Fin 3 => x.val) h
  cases b <;> simp [sg] at hval

theorem sg_repr (a : Digit) (ha : a≠0) : ∃ b : Bool, sgD b=a := by
  have H : ∀ d : Digit, d≠0 → ∃ b : Bool, (if b then (1 : Digit) else 2)=d := by decide
  obtain ⟨b,hb⟩ := H a ha
  exact ⟨b,(sg_eq b).trans hb⟩

def affine {m : ℕ} (s : Fin m → Digit) (p : Point m) : Digit :=
  ∑ j : Fin m, p j*s j

theorem affine_zero {m : ℕ} (s : Fin m → Digit) : affine s (fun _ => 0)=0 := by simp [affine]

theorem derivative_affine {m : ℕ} (s : Fin m → Digit) (p : Point m) (j : Fin m) :
    derivative (affine s) p j=s j := by
  unfold derivative affine
  let S := (Finset.univ : Finset (Fin m)).erase j
  have h₁ := Finset.sum_erase_add (s:=Finset.univ)
    (f:=fun k => Function.update p j (p j+1) k*s k) (Finset.mem_univ j)
  have h₂ := Finset.sum_erase_add (s:=Finset.univ) (f:=fun k => p k*s k) (Finset.mem_univ j)
  have hS : (∑ k ∈ S, Function.update p j (p j+1) k*s k)=∑ k ∈ S, p k*s k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [← h₁,← h₂]
  change (∑ k ∈ S, _) + Function.update p j (p j+1) j*s j - _ = _
  rw [hS,Function.update_self]
  ring

theorem affine_classify {m : ℕ} (c : Point m → Digit) (hc : Proper c)
    (h0 : c (fun _ => 0)=0) : ∃ b : Fin m → Bool, c=affine (fun j => sgD (b j)) := by
  classical
  let o : Point m := fun _ => 0
  let d (j : Fin m) := derivative c o j
  have hd (j : Fin m) : d j≠0 := sub_ne_zero.mpr (hc o j).symm
  choose b hb using fun j => sg_repr (d j) (hd j)
  let f := affine (fun j => sgD (b j))
  let δ (p : Point m) := c p-f p
  have hDiff (p : Point m) (j : Fin m) : derivative c p j=derivative f p j := by
    have H := update_independent (fun p : Point m => derivative c p j)
      (fun p k a => derivative_const hc p j k a) o p
    have hF : derivative f p j=sgD (b j) := derivative_affine (fun j => sgD (b j)) p j
    exact H.trans ((hb j).symm.trans hF.symm)
  have hNext (p : Point m) (j : Fin m) :
      δ (Function.update p j (p j+1))=δ p := by
    have h := hDiff p j
    dsimp only [derivative] at h
    unfold δ
    linear_combination h
  have hAll (p : Point m) (j : Fin m) (a : Digit) : δ (Function.update p j a)=δ p := by
    by_cases h : a=p j
    · rw [h,Function.update_eq_self]
    · rcases step_or_reverse (p j) a (Ne.symm h) with h | h
      · exact h ▸ hNext p j
      · have H := hNext (Function.update p j a) j
        rw [Function.update_self,Function.update_idem,← h,Function.update_eq_self] at H
        exact H.symm
  have hZ : δ o=0 := by
    change c (fun _ => 0) - affine (fun j => sgD (b j)) (fun _ => 0)=0
    rw [h0,affine_zero,sub_self]
  refine ⟨b,funext fun p => ?_⟩
  exact sub_eq_zero.mp ((update_independent δ hAll o p).trans hZ)

theorem affine_proper {m : ℕ} (b : Fin m → Bool) : Proper (affine (fun e => sgD (b e))) := by
  intro p j h
  have H := derivative_affine (fun e => sgD (b e)) p j
  unfold derivative at H
  rw [← h,sub_self] at H
  exact sg_nonzero _ H.symm

theorem next_digit : ∀ x : Fin 3,
    @HAdd.hAdd Digit Digit Digit inferInstance x (1 : Digit) =
      @HAdd.hAdd (Fin 3) (Fin 3) (Fin 3) inferInstance x (1 : Fin 3) := by
  intro x
  fin_cases x <;> rfl

theorem proper_as_fin {m : ℕ} (c : Point m → Digit) (d : DecidableEq (Fin m)) :
    Proper c ↔
      ∀ (p : Fin m → Fin 3) j, c p≠c (@Function.update (Fin m) (fun _ => Fin 3) d p j (p j+1)) := by
  have he : d=instDecidableEqFin m := Subsingleton.elim _ _
  subst d
  have h (p : Fin m → Fin 3) (j : Fin m) :
      @Function.update (Fin m) (fun _ => Digit) (instDecidableEqFin m) p j
        (@HAdd.hAdd Digit Digit Digit inferInstance (p j) (1 : Digit)) =
      @Function.update (Fin m) (fun _ => Fin 3) (instDecidableEqFin m) p j (p j+1) :=
    congrArg (fun a : Digit => @Function.update (Fin m) (fun _ => Digit)
      (instDecidableEqFin m) p j a) (next_digit (p j))
  constructor
  · intro hc p j
    exact (h p j) ▸ hc p j
  · intro hc p j
    exact (h p j).symm ▸ hc p j

theorem add_digit : ∀ x y : Fin 3, (x+y : Fin 3)=((x : Digit)+(y : Digit)) := by decide
theorem mul_digit : ∀ x y : Fin 3, (x*y : Fin 3)=((x : Digit)*(y : Digit)) := by decide

theorem sum_digit {α : Type*} (S : Finset α) (f : α → Fin 3) :
    (∑ i ∈ S, f i : Fin 3)=∑ i ∈ S, (f i : Digit) := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert i S h ih =>
    simp only [Finset.sum_insert h]

def Inc {n m : ℕ} (l r : Fin m → Fin n) (v : Fin n) (e : Fin m) :=
  l e=v ∨ r e=v

noncomputable def incset {n m : ℕ} (l r : Fin m → Fin n) (v : Fin n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (Inc l r v)

theorem inc_iff {n m : ℕ} (l r : Fin m → Fin n) (v : Fin n) (e : Fin m) :
    e∈incset l r v ↔ Inc l r v e := by simp [incset]

noncomputable def Bad {n m : ℕ} (l r : Fin m → Fin n) (L : Fin n → Fin 3 → Bool) (v : Fin n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (incset l r v).card=3 ∧ ∀ a, L v a=decide (a=0)

def Inner {n m : ℕ} (l r : Fin m → Fin n) (L : Fin n → Fin 3 → Bool) (e : Fin m) :=
  Bad l r L (l e) ∧ Bad l r L (r e)

def Adj {n m : ℕ} (l r : Fin m → Fin n) (L : Fin n → Fin 3 → Bool) (v w : Fin n) :=
  Bad l r L v ∧ Bad l r L w ∧ ∃ e, (l e=v ∧ r e=w) ∨ (l e=w ∧ r e=v)

abbrev Conn {n m : ℕ} (l r : Fin m → Fin n) (L : Fin n → Fin 3 → Bool) :=
  Relation.ReflTransGen (Adj l r L)

noncomputable def Comp {n m : ℕ} (l r : Fin m → Fin n) (L : Fin n → Fin 3 → Bool) (v : Fin n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun w => Bad l r L w ∧ Conn l r L v w)

noncomputable def Closed {n m : ℕ} (l r : Fin m → Fin n) (L : Fin n → Fin 3 → Bool) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Finset.univ.filter (Bad l r L)).image (Comp l r L)).filter
    (fun S => ∀ e, l e∈S ↔ r e∈S)

noncomputable def site {n m : ℕ} (l r : Fin m → Fin n) (v : Fin n) (e : Fin m) : Fin 3 :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if l e=v then 1 else if r e=v then 2 else 0

noncomputable def unit {m : ℕ} (e f : Fin m) : Fin 3 :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if f=e then 1 else 0

noncomputable def localBit {n m : ℕ} (l : Fin m → Fin n) (x : Fin m → Bool) (v : Fin n) (e : Fin m) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if l e=v then x e else !x e

noncomputable def pinSum {n m : ℕ} (l r : Fin m → Fin n) (x : Fin m → Bool) (v : Fin n) : Fin 3 :=
  ∑ e : Fin m, site l r v e*sg (x e)

theorem unit_affine {m : ℕ} (x : Fin m → Digit) (e : Fin m) :
    affine x (unit e)=x e := by
  classical
  unfold affine
  rw [Finset.sum_eq_single e]
  · rw [show unit e e=1 by simp [unit]]
    exact one_mul _
  · intro j _ h
    rw [show unit e j=0 by simp [unit,h]]
    exact zero_mul _
  · simp

theorem site_affine {n m : ℕ} (l r : Fin m → Fin n) (x : Fin m → Bool) (v : Fin n) :
    affine (fun j => sgD (x j)) (site l r v)=pinSum l r x v := by
  unfold affine pinSum
  rw [sum_digit]
  exact Finset.sum_congr rfl (fun e _ => (mul_digit _ _).symm)

theorem times_sg (b : Bool) : (2 : Digit)*sgD b=sgD (!b) := by
  cases b <;> simp [sgD,sg] <;> rfl

theorem site_filter {n m : ℕ} (l r : Fin m → Fin n) (x : Fin m → Bool) (v : Fin n) :
    (pinSum l r x v : Digit)=∑ e ∈ incset l r v, sgD (localBit l x v e) := by
  classical
  rw [← site_affine]
  unfold affine incset
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : l e=v
  · simp only [site,localBit,Inc,h,ite_true,true_or]
    exact one_mul (sgD (x e))
  · by_cases hr : r e=v
    · simp only [site,localBit,Inc,h,hr,ite_false,ite_true,false_or]
      exact times_sg (x e)
    · simp only [site,Inc,h,hr,ite_false,false_or]
      exact zero_mul (sgD (x e))

theorem triple : ∀ a b c : Bool, sgD a+sgD b+sgD c=0 ↔ a=b ∧ a=c := by
  intro a b c
  simp only [sg_eq]
  cases a <;> cases b <;> cases c <;> decide

theorem cubic {α : Type*} (S : Finset α) (hs : S.card=3) (b : α → Bool) :
    (∑ j ∈ S, sgD (b j))=0 ↔ ∃ g : Bool, ∀ j∈S, b j=g := by
  classical
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp hs
  have hi : i∉({j,k} : Finset α) := by simp [hij,hik]
  have hj : j∉({k} : Finset α) := by simp [hjk]
  rw [Finset.sum_insert hi,Finset.sum_insert hj,Finset.sum_singleton,← add_assoc,triple]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨b i,?_⟩
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · rfl
    · exact h₁.symm
    · exact h₂.symm
  · rintro ⟨g,hg⟩
    have hi := hg i (by simp)
    exact ⟨hi.trans (hg j (by simp)).symm,hi.trans (hg k (by simp)).symm⟩

section phases

variable {n m : ℕ} {l r : Fin m → Fin n} {L : Fin n → Fin 3 → Bool}

theorem adj_swap {v w : Fin n} (h : Adj l r L v w) : Adj l r L w v :=
  ⟨h.2.1,h.1,by obtain ⟨e,h⟩ := h.2.2; exact ⟨e,h.symm⟩⟩

theorem conn_swap {v w : Fin n} (h : Conn l r L v w) : Conn l r L w v := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact Relation.ReflTransGen.head (adj_swap e) ih

theorem inner_conn {e : Fin m} (h : Inner l r L e) : Conn l r L (l e) (r e) :=
  Relation.ReflTransGen.single ⟨h.1,h.2,e,Or.inl ⟨rfl,rfl⟩⟩

theorem mem_comp {v w : Fin n} : w∈Comp l r L v ↔ Bad l r L w ∧ Conn l r L v w := by
  simp [Comp]

theorem comp_eq {v w : Fin n} (h : Conn l r L v w) : Comp l r L v=Comp l r L w := by
  ext a
  rw [mem_comp,mem_comp]
  constructor
  · exact fun H => ⟨H.1,(conn_swap h).trans H.2⟩
  · exact fun H => ⟨H.1,h.trans H.2⟩

def Boundary (l r : Fin m → Fin n) (L : Fin n → Fin 3 → Bool) (v : Fin n) :=
  ∃ w e, Bad l r L w ∧ Conn l r L v w ∧ Inc l r w e ∧ ¬Inner l r L e

theorem mem_closed {S : Finset (Fin n)} :
    S∈Closed l r L ↔ (∃ v, Bad l r L v ∧ Comp l r L v=S) ∧
      ∀ e, l e∈S ↔ r e∈S := by
  simp [Closed]

theorem closed_iff {v : Fin n} (hv : Bad l r L v) :
    Comp l r L v∈Closed l r L ↔ ¬Boundary l r L v := by
  constructor
  · intro h
    obtain ⟨_,hh⟩ := mem_closed.mp h
    rintro ⟨w,e,hw,hConn,hInc,hOut⟩
    have hW : w∈Comp l r L v := mem_comp.mpr ⟨hw,hConn⟩
    rcases hInc with he | he
    · have hl : l e∈Comp l r L v := by simpa only [he] using hW
      exact hOut ⟨(mem_comp.mp hl).1,(mem_comp.mp ((hh e).mp hl)).1⟩
    · have hr : r e∈Comp l r L v := by simpa only [he] using hW
      exact hOut ⟨(mem_comp.mp ((hh e).mpr hr)).1,(mem_comp.mp hr).1⟩
  · intro hn
    apply mem_closed.mpr
    refine ⟨⟨v,hv,rfl⟩,?_⟩
    intro e
    constructor
    · intro hl
      obtain ⟨hL,hC⟩ := mem_comp.mp hl
      have hR : Bad l r L (r e) := by
        by_contra hR
        exact hn ⟨l e,e,hL,hC,Or.inl rfl,fun h => hR h.2⟩
      exact mem_comp.mpr ⟨hR,hC.trans (inner_conn ⟨hL,hR⟩)⟩
    · intro hr
      obtain ⟨hR,hC⟩ := mem_comp.mp hr
      have hL : Bad l r L (l e) := by
        by_contra hL
        exact hn ⟨r e,e,hR,hC,Or.inr rfl,fun h => hL h.1⟩
      exact mem_comp.mpr ⟨hL,hC.trans (conn_swap (inner_conn ⟨hL,hR⟩))⟩

def Opposite (l r : Fin m → Fin n) (L : Fin n → Fin 3 → Bool) (p : Fin n → Bool) :=
  ∀ e, Inner l r L e → p (l e)≠p (r e)

def Agrees (l r : Fin m → Fin n) (L : Fin n → Fin 3 → Bool)
    (x : Fin m → Bool) (p : Fin n → Bool) :=
  ∀ v w e f, Bad l r L v → Bad l r L w → Conn l r L v w → Inc l r v e → Inc l r w f →
    ¬Inner l r L e → ¬Inner l r L f →
    Bool.xor (localBit l x v e) (p v)=Bool.xor (localBit l x w f) (p w)

def Solves (l r : Fin m → Fin n) (L : Fin n → Fin 3 → Bool) (x : Fin m → Bool) (p : Fin n → Bool) :=
  (∀ v, ¬Bad l r L v → p v=false) ∧ Opposite l r L p ∧
  ∀ v e, Bad l r L v → Inc l r v e → ¬Inner l r L e → p v=localBit l x v e

abbrev Sol (l r : Fin m → Fin n) (L : Fin n → Fin 3 → Bool) (x : Fin m → Bool) :=
  {p : Fin n → Bool // Solves l r L x p}

theorem xor_add_ne : ∀ a b u : Bool, a≠b → Bool.xor a u≠Bool.xor b u := by decide
theorem xor_right_inj : ∀ a b u : Bool, Bool.xor u a=Bool.xor u b → a=b := by decide
theorem xor_twisted : ∀ a b : Bool, Bool.xor a (Bool.xor b a)=b := by decide
theorem xor_fold : ∀ a b : Bool, Bool.xor a (Bool.xor a b)=b := by decide
theorem xor_diffs : ∀ a b c d : Bool, a≠b → c≠d → Bool.xor a c=Bool.xor b d := by decide

noncomputable def shift (l r : Fin m → Fin n) (L : Fin n → Fin 3 → Bool) (x : Fin m → Bool)
    (p : Fin n → Bool) (v : Fin n) : Bool := by
  classical
  exact if h : Boundary l r L v then
    Bool.xor (localBit l x h.choose h.choose_spec.choose) (p h.choose)
    else false

theorem shift_value {x : Fin m → Bool} {p : Fin n → Bool} (hA : Agrees l r L x p)
    {v w : Fin n} {e : Fin m} (hw : Bad l r L w) (hC : Conn l r L v w)
    (hi : Inc l r w e) (he : ¬Inner l r L e) :
    shift l r L x p v=Bool.xor (localBit l x w e) (p w) := by
  classical
  have H : Boundary l r L v := ⟨w,e,hw,hC,hi,he⟩
  unfold shift
  rw [dite_eq_left H]
  obtain ⟨hu,huC,huI,huE⟩ := H.choose_spec.choose_spec
  exact hA _ _ _ _ hu hw ((conn_swap huC).trans hC) huI hi huE he

theorem shift_equal {x : Fin m → Bool} {p : Fin n → Bool} (hA : Agrees l r L x p)
    {v w : Fin n} (h : Conn l r L v w) : shift l r L x p v=shift l r L x p w := by
  classical
  by_cases H : Boundary l r L v
  · obtain ⟨j,e,hj,hC,hi,he⟩ := H
    rw [shift_value hA hj hC hi he,shift_value hA hj ((conn_swap h).trans hC) hi he]
  · have H' : ¬Boundary l r L w := by
      rintro ⟨j,e,hj,hC,hi,he⟩
      exact H ⟨j,e,hj,h.trans hC,hi,he⟩
    simp [shift,H,H']

theorem solvable (x : Fin m → Bool) :
    Nonempty (Sol l r L x) ↔ ∃ p, Opposite l r L p ∧ Agrees l r L x p := by
  constructor
  · rintro ⟨⟨p,hp⟩⟩
    refine ⟨p,hp.2.1,?_⟩
    intro v w e f hv hw _ hi hj he hf
    rw [← hp.2.2 v e hv hi he,← hp.2.2 w f hw hj hf]
    simp
  · rintro ⟨p,hp,hA⟩
    classical
    let q (v : Fin n) :=
      if Bad l r L v then Bool.xor (p v) (shift l r L x p v) else false
    refine ⟨⟨q,fun v h => if_neg h,?_,?_⟩⟩
    · intro e he
      have hS := shift_equal hA (inner_conn he)
      simp only [q,ite_eq_left he.1,ite_eq_left he.2,hS]
      exact xor_add_ne _ _ _ (hp e he)
    · intro v e hv hi he
      simp only [q,ite_eq_left hv,shift_value hA hv Relation.ReflTransGen.refl hi he]
      exact xor_twisted _ _

noncomputable def chosen (S : ↥(Closed l r L)) : Fin n := (mem_closed.mp S.prop).1.choose

theorem chosen_bad (S : ↥(Closed l r L)) : Bad l r L (chosen S) :=
  (mem_closed.mp S.prop).1.choose_spec.1

theorem chosen_comp (S : ↥(Closed l r L)) : Comp l r L (chosen S)=S.val :=
  (mem_closed.mp S.prop).1.choose_spec.2

noncomputable def twist (q : ↥(Closed l r L) → Bool) (v : Fin n) : Bool := by
  classical
  exact if h : Comp l r L v∈Closed l r L then q ⟨Comp l r L v,h⟩ else false

theorem twist_same (q : ↥(Closed l r L) → Bool) {v w : Fin n} (h : Conn l r L v w) :
    twist q v=twist q w := by simp [twist,comp_eq h]

theorem twist_open (q : ↥(Closed l r L) → Bool) {v : Fin n} (hv : Bad l r L v)
    (H : Boundary l r L v) : twist q v=false := by
  have h : Comp l r L v∉Closed l r L := fun hv' => (closed_iff hv).mp hv' H
  simp [twist,h]

theorem diff_constant {x : Fin m → Bool} (p q : Sol l r L x) {v w : Fin n}
    (h : Conn l r L v w) : Bool.xor (p.val v) (q.val v)=Bool.xor (p.val w) (q.val w) := by
  have e {a b : Fin n} (h : Adj l r L a b) :
      Bool.xor (p.val a) (q.val a)=Bool.xor (p.val b) (q.val b) := by
    obtain ⟨ha,hb,k,hk | hk⟩ := h
    · have hi : Inner l r L k := ⟨hk.1.symm ▸ ha,hk.2.symm ▸ hb⟩
      have H := xor_diffs _ _ _ _ (p.prop.2.1 k hi) (q.prop.2.1 k hi)
      simpa only [hk.1,hk.2] using H
    · have hi : Inner l r L k := ⟨hk.1.symm ▸ hb,hk.2.symm ▸ ha⟩
      have H := xor_diffs _ _ _ _ (p.prop.2.1 k hi) (q.prop.2.1 k hi)
      simpa only [hk.1,hk.2] using H.symm
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (e h)

noncomputable def vary {x : Fin m → Bool} (p : Sol l r L x) (q : ↥(Closed l r L) → Bool) :
    Sol l r L x := by
  classical
  let f (v : Fin n) := if Bad l r L v then Bool.xor (p.val v) (twist q v) else false
  refine ⟨f,fun _ h => if_neg h,?_,?_⟩
  · intro e he
    simp only [f,ite_eq_left he.1,ite_eq_left he.2,twist_same q (inner_conn he)]
    exact xor_add_ne _ _ _ (p.prop.2.1 e he)
  · intro v e hv hi he
    have hT := twist_open q hv ⟨v,e,hv,Relation.ReflTransGen.refl,hi,he⟩
    simp [f,hv,hT,p.prop.2.2 v e hv hi he]

theorem vary_inj {x : Fin m → Bool} (p : Sol l r L x) : Function.Injective (vary p) := by
  classical
  intro q q' he
  funext S
  let v := chosen S
  have hv := chosen_bad S
  have hS := chosen_comp S
  have ht (q : ↥(Closed l r L) → Bool) : twist q v=q S := by
    have he : Comp l r L v=S.val := hS
    simp [twist,he,S.prop]
  have H := congrFun (congrArg Subtype.val he) v
  change (if Bad l r L v then Bool.xor (p.val v) (twist q v) else false) =
    (if Bad l r L v then Bool.xor (p.val v) (twist q' v) else false) at H
  rw [ite_eq_left hv,ite_eq_left hv,ht q,ht q'] at H
  exact xor_right_inj _ _ _ H

theorem vary_surj {x : Fin m → Bool} (p : Sol l r L x) : Function.Surjective (vary p) := by
  classical
  intro s
  let q (S : ↥(Closed l r L)) := Bool.xor (p.val (chosen S)) (s.val (chosen S))
  refine ⟨q,Subtype.ext (funext fun v => ?_)⟩
  change (if Bad l r L v then Bool.xor (p.val v) (twist q v) else false)=s.val v
  by_cases hv : Bad l r L v
  · rw [ite_eq_left hv]
    have H : twist q v=Bool.xor (p.val v) (s.val v) := by
      by_cases he : Comp l r L v∈Closed l r L
      · let S : ↥(Closed l r L) := ⟨Comp l r L v,he⟩
        have hc : Conn l r L v (chosen S) := by
          have hm : chosen S∈Comp l r L (chosen S) := mem_comp.mpr ⟨chosen_bad S,.refl⟩
          rw [chosen_comp S] at hm
          exact (mem_comp.mp hm).2
        rw [twist,dite_eq_left he]
        exact (diff_constant p s hc).symm
      · obtain ⟨w,e,hw,hc,hi,hOut⟩ := Classical.not_not.mp (fun h => he ((closed_iff hv).mpr h))
        have hT := twist_open q hv ⟨w,e,hw,hc,hi,hOut⟩
        rw [hT,diff_constant p s hc,p.prop.2.2 w e hw hi hOut,s.prop.2.2 w e hw hi hOut]
        simp
    rw [H,xor_fold]
  · rw [ite_eq_right hv,s.prop.1 v hv]

theorem phase_card {x : Fin m → Bool} (p : Sol l r L x) :
    Nat.card (Sol l r L x)=2^(Closed l r L).card := by
  classical
  let E := Equiv.ofBijective (vary p) ⟨vary_inj p,vary_surj p⟩
  rw [← Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]

end phases

section colorings

variable {n m : ℕ} {l r : Fin m → Fin n} {L : Fin n → Fin 3 → Bool} {x : Fin m → Bool}

def Clear (l r : Fin m → Fin n) (L : Fin n → Fin 3 → Bool) (x : Fin m → Bool) :=
  ∀ v, ¬Bad l r L v → L v (pinSum l r x v)=true

noncomputable def Good (l r : Fin m → Fin n) (L : Fin n → Fin 3 → Bool) (x : Fin m → Bool)
    (c : (Fin m → Fin 3) → Fin 3) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  c 0=0 ∧ (∀ p j, c p≠c (Function.update p j (p j+1))) ∧
    (∀ v, L v (c (site l r v))=true) ∧ ∀ e, ¬Inner l r L e → c (unit e)=sg (x e)

theorem pin_outside (y : Fin m → Bool) {v : Fin n} (hv : ¬Bad l r L v)
    (hy : ∀ e, ¬Inner l r L e → y e=x e) :
    pinSum l r y v=pinSum l r x v := by
  change (pinSum l r y v : Digit)=pinSum l r x v
  rw [site_filter,site_filter]
  apply Finset.sum_congr rfl
  intro e he
  have H : ¬Inner l r L e := by
    intro h
    rcases (inc_iff _ _ _ _).mp he with h' | h'
    · exact hv (h' ▸ h.1)
    · exact hv (h' ▸ h.2)
  have heq : localBit l y v e=localBit l x v e := by
    unfold localBit
    rw [hy e H]
  exact congrArg sgD heq

noncomputable def realize (p : Sol l r L x) (e : Fin m) := by
  classical
  exact if Inner l r L e then p.val (l e) else x e

theorem realize_out (p : Sol l r L x) {e : Fin m} (he : ¬Inner l r L e) :
    realize p e=x e := by simp [realize,he]

theorem opposite_neg : ∀ a b : Bool, a≠b → (!a)=b := by decide

theorem realize_local (hne : ∀ e, l e≠r e) (p : Sol l r L x)
    {v : Fin n} (hv : Bad l r L v) {e : Fin m} (hi : Inc l r v e) :
    localBit l (realize p) v e=p.val v := by
  classical
  by_cases he : Inner l r L e
  · rcases hi with h | h
    · subst v
      simp [localBit,realize,he]
    · subst v
      simpa [localBit,realize,he,hne e] using opposite_neg _ _ (p.prop.2.1 e he)
  · have h : localBit l (realize p) v e=localBit l x v e := by
      simp [localBit,realize_out p he]
    exact h.trans (p.prop.2.2 v e hv hi he).symm

theorem recover_phase (hne : ∀ e, l e≠r e) (y : Fin m → Bool)
    (hy : ∀ e, ¬Inner l r L e → y e=x e)
    (hV : ∀ v, Bad l r L v → ∃ b : Bool, ∀ e, Inc l r v e → localBit l y v e=b) :
    ∃ p : Sol l r L x, realize p=y := by
  classical
  choose u hu using hV
  let p (v : Fin n) := if hv : Bad l r L v then u v hv else false
  have hP (v : Fin n) (hv : Bad l r L v) (e : Fin m) (hi : Inc l r v e) :
      localBit l y v e=p v := by
    dsimp only [p]
    rw [dite_eq_left hv]
    exact hu v hv e hi
  have edgeL (e : Fin m) (hv : Bad l r L (l e)) : p (l e)=y e := by
    simpa [localBit] using (hP (l e) hv e (Or.inl rfl)).symm
  have edgeR (e : Fin m) (hv : Bad l r L (r e)) : p (r e)= !(y e) := by
    simpa [localBit,hne e] using (hP (r e) hv e (Or.inr rfl)).symm
  let U : Sol l r L x := ⟨p,fun v hv => dite_eq_right hv,by
    intro e h
    rw [edgeL e h.1,edgeR e h.2]
    cases y e <;> decide,by
    intro v e hv hi he
    rw [← hP v hv e hi]
    simp [localBit,hy e he]⟩
  refine ⟨U,funext fun e => ?_⟩
  by_cases he : Inner l r L e
  · simp only [realize,ite_eq_left he]
    exact edgeL e he.1
  · exact (realize_out U he).trans (hy e he).symm

noncomputable def coloring (hne : ∀ e, l e≠r e) (hx : Clear l r L x) (p : Sol l r L x) :
    {c // Good l r L x c} := by
  let b := realize p
  let c := affine (fun e => sgD (b e))
  refine ⟨c,affine_zero _,(proper_as_fin c _).mp (affine_proper b),?_,?_⟩
  · intro v
    show L v (c (site l r v))=true
    rw [show c (site l r v)=pinSum l r b v from site_affine _ _ _ _]
    by_cases hv : Bad l r L v
    · have h0 : pinSum l r b v=0 := by
        change (pinSum l r b v : Digit)=0
        rw [site_filter]
        exact (cubic _ hv.1 (localBit l b v)).mpr
          ⟨p.val v,fun e he => realize_local hne p hv ((inc_iff _ _ _ _).mp he)⟩
      rw [h0,hv.2]
      exact @decide_eq_true (0=(0 : Fin 3)) (Classical.propDecidable _) rfl
    · rw [pin_outside b hv (fun _ => realize_out p)]
      exact hx v hv
  · intro e he
    change affine (fun j => sgD (b j)) (unit e)=sgD (x e)
    rw [unit_affine]
    exact congrArg sgD (realize_out p he)

theorem coloring_inj (hne : ∀ e, l e≠r e) (hx : Clear l r L x) :
    Function.Injective (coloring hne hx) := by
  intro p q he
  have hY : realize p=realize q := by
    funext e
    have H := congrFun (congrArg Subtype.val he) (unit e)
    change affine (fun j => sgD (realize p j)) (unit e)=
      affine (fun j => sgD (realize q j)) (unit e) at H
    rw [unit_affine,unit_affine] at H
    exact sg_inj H
  apply Subtype.ext
  funext v
  by_cases hv : Bad l r L v
  · obtain ⟨e,he⟩ := Finset.card_pos.mp (by rw [hv.1]; decide : 0<(incset l r v).card)
    have hi := (inc_iff _ _ _ _).mp he
    rw [← realize_local hne p hv hi,← realize_local hne q hv hi,hY]
  · rw [p.prop.1 v hv,q.prop.1 v hv]

theorem from_color (hne : ∀ e, l e≠r e) (c : {c // Good l r L x c}) :
    Clear l r L x ∧ ∃ p : Sol l r L x, c.val=affine (fun e => sgD (realize p e)) := by
  have hP := (proper_as_fin c.val _).mpr c.prop.2.1
  obtain ⟨y,hC⟩ := affine_classify c.val hP c.prop.1
  have hy (e : Fin m) (he : ¬Inner l r L e) : y e=x e := by
    have H := c.prop.2.2.2 e he
    rw [hC,unit_affine] at H
    exact sg_inj H
  have hpins (v : Fin n) : L v (pinSum l r y v)=true := by
    have H := c.prop.2.2.1 v
    rwa [hC,site_affine] at H
  have hV (v : Fin n) (hv : Bad l r L v) : ∃ z : Bool,
      ∀ e, Inc l r v e → localBit l y v e=z := by
    have H := hpins v
    rw [hv.2] at H
    have H' : (pinSum l r y v : Digit)=0 := @of_decide_eq_true
      (pinSum l r y v=0) (Classical.propDecidable _) H
    rw [site_filter] at H'
    obtain ⟨z,hz⟩ := (cubic _ hv.1 (localBit l y v)).mp H'
    exact ⟨z,fun e h => hz e ((inc_iff _ _ _ _).mpr h)⟩
  obtain ⟨p,he⟩ := recover_phase hne y hy hV
  refine ⟨?_,p,?_⟩
  · intro v hv
    rw [← pin_outside y hv hy]
    exact hpins v
  · rwa [he]

theorem all_count (hne : ∀ e, l e≠r e) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Nat.card {c // Good l r L x c} =
      if Clear l r L x ∧ (∃ p, Opposite l r L p ∧ Agrees l r L x p) then
        2^(Closed l r L).card else 0 := by
  classical
  by_cases H : Clear l r L x ∧ ∃ p, Opposite l r L p ∧ Agrees l r L x p
  · rw [ite_eq_left H]
    obtain ⟨p⟩ := (solvable (l:=l) (r:=r) (L:=L) x).mpr H.2
    have surj : Function.Surjective (coloring hne H.1) := by
      intro c
      obtain ⟨_,p,hp⟩ := from_color hne c
      exact ⟨p,Subtype.ext hp.symm⟩
    have eqv := Equiv.ofBijective (coloring hne H.1) ⟨coloring_inj hne H.1,surj⟩
    rw [← Nat.card_congr eqv,phase_card p]
  · rw [ite_eq_right H]
    letI : IsEmpty {c // Good l r L x c} := ⟨fun c => by
      obtain ⟨hx,p,_⟩ := from_color hne c
      exact H ⟨hx,(solvable (l:=l) (r:=r) (L:=L) x).mp ⟨p⟩⟩⟩
    simp

end colorings

end PEqualNP.Outside.L_lib_1729_aux

theorem PEqualNP.Outside.L_lib_1729 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m : Nat) (l r : Fin m → Fin n), (∀ e, l e ≠ r e) →
  let inc := fun v e => l e = v ∨ r e = v
  let deg := fun v => (Finset.univ.filter (inc v)).card
  ∀ (L : Fin n → Fin 3 → Bool), (∀ v, deg v ≤ 3) →
    let bad := fun v => deg v = 3 ∧ ∀ a, L v a = decide (a = 0)
    let inner := fun e => bad (l e) ∧ bad (r e)
    let adj := fun v w => bad v ∧ bad w ∧
      ∃ e, (l e = v ∧ r e = w) ∨ (l e = w ∧ r e = v)
    let conn := Relation.ReflTransGen adj
    let comp := fun v => Finset.univ.filter (fun w => bad w ∧ conn v w)
    let closed := ((Finset.univ.filter bad).image comp).filter
      (fun S => ∀ e, l e ∈ S ↔ r e ∈ S)
    let site := fun v e => if l e = v then (1 : Fin 3) else if r e = v then 2 else 0
    let unit := fun (e f : Fin m) => if f = e then (1 : Fin 3) else 0
    ∀ x : Fin m → Bool,
      let sign := fun e => if x e then (1 : Fin 3) else 2
      let localBit := fun v e => if l e = v then x e else !x e
      let ok := (∀ v, ¬bad v → L v (∑ e : Fin m, site v e * sign e) = true) ∧
        ∃ phase : Fin n → Bool, (∀ e, inner e → phase (l e) ≠ phase (r e)) ∧
          ∀ v w e f, bad v → bad w → conn v w → inc v e → inc w f →
            ¬inner e → ¬inner f →
            Bool.xor (localBit v e) (phase v) = Bool.xor (localBit w f) (phase w)
      let good := fun (c : (Fin m → Fin 3) → Fin 3) =>
        c 0 = 0 ∧ (∀ p j, c p ≠ c (Function.update p j (p j + 1))) ∧
        (∀ v, L v (c (site v)) = true) ∧ ∀ e, ¬inner e → c (unit e) = sign e
      Nat.card {c // good c} = if ok then 2^closed.card else 0 := by
  open PEqualNP.Outside.L_lib_1729_aux in
  dsimp only
  intro n m l r hne L _ x
  exact all_count (L:=L) (x:=x) hne
