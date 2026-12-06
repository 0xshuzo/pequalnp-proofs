import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2380_aux

open Relation Equiv.Perm
open Finset
open scoped BigOperators

abbrev Reach {α : Type*} (R : α → α → Prop) := ReflTransGen R
def Connected {α : Type*} (R : α → α → Prop) := ∀ a b, Reach R a b

theorem map_reach {α β : Type*} {R : α → α → Prop} {T : β → β → Prop}
    (f : α → β) (h : ∀ a b, R a b → Reach T (f a) (f b))
    {a b : α} (p : Reach R a b) : Reach T (f a) (f b) := by
  induction p with
  | refl => exact .refl
  | tail _ he ih => exact ih.trans (h _ _ he)

theorem swap_reach {α : Type*} {R : α → α → Prop} (s : ∀ a b, R a b → R b a)
    {a b : α} (h : Reach R a b) : Reach R b a := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ReflTransGen.head (s _ _ e) ih

theorem path_constant {α β : Type*} {R : α → α → Prop} (f : α → β)
    (h : ∀ a b, R a b → f a=f b) {a b : α} (p : Reach R a b) : f a=f b := by
  induction p with
  | refl => rfl
  | tail _ e ih => exact ih.trans (h _ _ e)

def toBit (i : Fin 2) : Bool := decide (i=1)
def fromBit (f : Bool) : Fin 2 := if f then 1 else 0
def turn (f : Bool) (i : Fin 2) : Fin 2 := fromBit (Bool.xor (toBit i) f)

theorem to_of : ∀ f : Bool, toBit (fromBit f)=f := by decide
theorem of_to : ∀ i : Fin 2, fromBit (toBit i)=i := by decide
theorem turn_twice : ∀ f i, turn f (turn f i)=i := by decide
theorem turn_comm : ∀ f g i, turn f (turn g i)=turn g (turn f i) := by decide
theorem turn_one : ∀ i j : Fin 2, i≠j → turn true i=j := by decide
theorem turn_zero : ∀ f, turn f 0=fromBit f := by decide
theorem turn_read : ∀ f i j, turn f i=j → f=Bool.xor (toBit i) (toBit j) := by decide
theorem xor_rect : ∀ a b c d : Bool,
    Bool.xor a b=Bool.xor c d → Bool.xor a c=Bool.xor b d := by decide
theorem xor_self_eq : ∀ a b : Bool, Bool.xor a b=false → a=b := by decide
theorem cob_consistent : ∀ a b : Bool, ∀ i j : Fin 2,
    j=turn (Bool.xor a b) i → Bool.xor (toBit i) a=Bool.xor (toBit j) b := by decide

abbrev S (q : ℕ) := Fin q × Fin 2
abbrev Move (q : ℕ) := Equiv.Perm (S q)
def Stable {q : ℕ} (p : Move q) := ∀ i, (p i).1=i.1
def label {q : ℕ} (p : Move q) (c : Fin q) := toBit ((p (c,0)).2)

def perm {q : ℕ} (f : Fin q → Bool) : Move q where
  toFun t := (t.1,turn (f t.1) t.2)
  invFun t := (t.1,turn (f t.1) t.2)
  left_inv := fun t => Prod.ext rfl (turn_twice _ _)
  right_inv := fun t => Prod.ext rfl (turn_twice _ _)

theorem stable_label {q : ℕ} (p : Move q) (hp : Stable p) :
    p=perm (label p) := by
  apply Equiv.ext
  rintro ⟨c,i⟩
  change p (c,i)=(c,turn (label p c) i)
  refine @Prod.ext (Fin q) (Fin 2) (p (c,i)) (c,turn (label p c) i) (hp (c,i)) ?_
  change (p (c,i)).2=turn (toBit ((p (c,0)).2)) i
  fin_cases i
  · change (p (c,0)).2=turn (toBit ((p (c,0)).2)) 0
    rw [turn_zero,of_to]
  · change (p (c,1)).2=turn (toBit ((p (c,0)).2)) 1
    have h : (p (c,0)).2≠(p (c,1)).2 := by
      intro he
      have he' : p (c,0)=p (c,1) := Prod.ext ((hp (c,0)).trans (hp (c,1)).symm) he
      have hi := p.injective he'
      exact (by decide : (0 : Fin 2)≠1) (congrArg Prod.snd hi)
    have he : ∀ a : Fin 2, turn true a=turn (toBit a) 1 := by decide
    rw [← he]
    exact (turn_one _ _ h).symm

def stableEquiv (q : ℕ) : (Fin q → Bool) ≃ {p : Move q // Stable p} where
  toFun f := ⟨perm f,fun _ => rfl⟩
  invFun p := label p.val
  left_inv f := by
    funext i
    change toBit (turn (f i) 0)=f i
    rw [turn_zero,to_of]
  right_inv p := Subtype.ext (stable_label p.val p.prop).symm

theorem stable_card (q : ℕ) : Nat.card {p : Move q // Stable p}=2^q := by
  rw [← Nat.card_congr (stableEquiv q),Nat.card_eq_fintype_card,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin]

def baseEdge {n m : ℕ} (u v : Fin m → Fin n) (a b : Fin n) :=
  ∃ e, (u e=a ∧ v e=b) ∨ (u e=b ∧ v e=a)

def sideEdge {n m : ℕ} (u v : Fin m → Fin n) (f : Fin m → Bool) (a b : Fin n × Fin 2) :=
  ∃ e, ((u e=a.1 ∧ v e=b.1) ∨ (u e=b.1 ∧ v e=a.1)) ∧ b.2=turn (f e) a.2

def joinedSheets {n m : ℕ} (u v : Fin m → Fin n) (root : Fin n) (f : Fin m → Bool) :=
  Reach (sideEdge u v f) (root,0) (root,1)

theorem side_swap {n m : ℕ} {u v : Fin m → Fin n} {f : Fin m → Bool} {a b : Fin n × Fin 2}
    (h : sideEdge u v f a b) : sideEdge u v f b a := by
  obtain ⟨e,h,h'⟩ := h
  exact ⟨e,h.symm,by rw [h',turn_twice]⟩

theorem side_flip {n m : ℕ} {u v : Fin m → Fin n} {f : Fin m → Bool} {a b : Fin n × Fin 2}
    (h : sideEdge u v f a b) :
    sideEdge u v f (a.1,turn true a.2) (b.1,turn true b.2) := by
  obtain ⟨e,h,h'⟩ := h
  exact ⟨e,h,by rw [h']; exact turn_comm _ _ _⟩

theorem base_lift {n m : ℕ} (u v : Fin m → Fin n) (f : Fin m → Bool)
    {a b : Fin n} (p : Reach (baseEdge u v) a b) (s : Fin 2) :
    ∃ t, Reach (sideEdge u v f) (a,s) (b,t) := by
  induction p with
  | refl => exact ⟨s,.refl⟩
  | tail _ e ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨j,h⟩ := e
    exact ⟨turn (f j) t,ReflTransGen.tail ht ⟨j,h,rfl⟩⟩

theorem sheets_iff {n m : ℕ} (u v : Fin m → Fin n) (root : Fin n) (f : Fin m → Bool)
    (i j : Fin 2) :
    Reach (sideEdge u v f) (root,i) (root,j) ↔ i=j ∨ joinedSheets u v root f := by
  constructor
  · intro h
    fin_cases i <;> fin_cases j
    · exact Or.inl rfl
    · exact Or.inr h
    · exact Or.inr (swap_reach (fun _ _ => side_swap) h)
    · exact Or.inl rfl
  · rintro (rfl | h)
    · exact .refl
    · fin_cases i <;> fin_cases j
      · exact .refl
      · exact h
      · exact swap_reach (fun _ _ => side_swap) h
      · exact .refl

def cob {n m : ℕ} (u v : Fin m → Fin n) (p : Fin n → Bool) (e : Fin m) :=
  Bool.xor (p (u e)) (p (v e))

theorem not_joined {n m : ℕ} (u v : Fin m → Fin n) (root : Fin n)
    (hG : Connected (baseEdge u v)) (f : Fin m → Bool) :
    ¬joinedSheets u v root f ↔ ∃ p : Fin n → Bool, p root=false ∧ f=cob u v p := by
  classical
  constructor
  · intro hn
    choose s hs using fun a => base_lift u v f (hG root a) 0
    have unique (a : Fin n) (i j : Fin 2)
        (hi : Reach (sideEdge u v f) (root,0) (a,i))
        (hj : Reach (sideEdge u v f) (root,0) (a,j)) : i=j := by
      by_contra he
      have h' := map_reach (fun p : Fin n × Fin 2 => (p.1,turn true p.2))
        (fun _ _ h => ReflTransGen.single (side_flip h)) hi
      change Reach (sideEdge u v f) (root,turn true 0) (a,turn true i) at h'
      rw [turn_one _ _ (by decide : (0 : Fin 2)≠1),turn_one i j he] at h'
      exact hn (hj.trans (swap_reach (fun _ _ => side_swap) h'))
    refine ⟨fun a => toBit (s a),?_,?_⟩
    · change toBit (s root)=false
      rw [unique root (s root) 0 (hs _) .refl]
      rfl
    · funext e
      have h := ReflTransGen.tail (hs (u e))
        (show sideEdge u v f (u e,s (u e)) (v e,turn (f e) (s (u e))) from
          ⟨e,Or.inl ⟨rfl,rfl⟩,rfl⟩)
      exact turn_read _ _ _ (unique (v e) _ _ h (hs _))
  · rintro ⟨p,hp,rfl⟩ h
    let c (a : Fin n × Fin 2) := Bool.xor (toBit a.2) (p a.1)
    have hc (a b : Fin n × Fin 2) (he : sideEdge u v (cob u v p) a b) : c a=c b := by
      obtain ⟨e,h|h,ht⟩ := he
      · obtain ⟨ha,hb⟩ := h
        have he : b.2=turn (Bool.xor (p a.1) (p b.1)) a.2 := by simpa [cob,ha,hb] using ht
        exact cob_consistent _ _ _ _ he
      · obtain ⟨hb,ha⟩ := h
        have he : b.2=turn (Bool.xor (p a.1) (p b.1)) a.2 := by
          simpa [cob,ha,hb,Bool.xor_comm] using ht
        exact cob_consistent _ _ _ _ he
    have he := path_constant c hc h
    simp [c,hp,toBit] at he

theorem cob_inj {n m : ℕ} (u v : Fin m → Fin n) (root : Fin n)
    (hG : Connected (baseEdge u v)) :
    Function.Injective (fun p : {p : Fin n → Bool // p root=false} => cob u v p.val) := by
  intro p q he
  apply Subtype.ext
  funext a
  let d (j : Fin n) := Bool.xor (p.val j) (q.val j)
  have hc (a b : Fin n) (h : baseEdge u v a b) : d a=d b := by
    obtain ⟨e,h|h⟩ := h
    · obtain ⟨ha,hb⟩ := h
      have hE : Bool.xor (p.val a) (p.val b)=Bool.xor (q.val a) (q.val b) := by
        simpa only [cob,ha,hb] using congrFun he e
      exact xor_rect _ _ _ _ hE
    · obtain ⟨hb,ha⟩ := h
      have hE : Bool.xor (p.val b) (p.val a)=Bool.xor (q.val b) (q.val a) := by
        simpa only [cob,ha,hb] using congrFun he e
      exact (xor_rect _ _ _ _ hE).symm
  have hD : d a=d root := path_constant d hc (hG a root)
  exact xor_self_eq _ _ (by simpa [d,p.prop,q.prop] using hD)

noncomputable def phase_equiv {n : ℕ} (root : Fin n) :
    {p : Fin n → Bool // p root=false} ≃ (↥((univ : Finset (Fin n)).erase root) → Bool) := by
  classical
  refine ⟨fun p j => p.val j.val,fun f => ⟨fun i =>
    if h : i≠root then f ⟨i,mem_erase.mpr ⟨h,mem_univ _⟩⟩ else false,by simp⟩,?_,?_⟩
  · intro p
    apply Subtype.ext
    funext i
    by_cases h : i=root
    · subst i
      simp [p.prop]
    · simp [h]
  · intro f
    funext i
    simp [(mem_erase.mp i.prop).1]

theorem phase_count {n : ℕ} (root : Fin n) :
    Nat.card {p : Fin n → Bool // p root=false}=2^(n-1) := by
  classical
  rw [Nat.card_congr (phase_equiv root),Nat.card_eq_fintype_card,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem count_bad {n m : ℕ} (u v : Fin m → Fin n) (root : Fin n)
    (hG : Connected (baseEdge u v)) :
    Nat.card {f : Fin m → Bool // ¬joinedSheets u v root f}=2^(n-1) := by
  let g := fun p : {p : Fin n → Bool // p root=false} => 
    (⟨cob u v p.val,(not_joined u v root hG _).mpr ⟨p.val,p.prop,rfl⟩⟩ :
      {f : Fin m → Bool // ¬joinedSheets u v root f})
  have inj : Function.Injective g := fun p q h => cob_inj u v root hG (congrArg Subtype.val h)
  have surj : Function.Surjective g := by
    intro f
    obtain ⟨p,hp,he⟩ := (not_joined u v root hG _).mp f.prop
    exact ⟨⟨p,hp⟩,Subtype.ext he.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective g ⟨inj,surj⟩).symm).trans (phase_count root)

theorem count_good {n m : ℕ} (u v : Fin m → Fin n) (root : Fin n)
    (hG : Connected (baseEdge u v)) :
    Nat.card {f : Fin m → Bool // joinedSheets u v root f}=2^m-2^(n-1) := by
  classical
  have h := Fintype.card_subtype_compl (joinedSheets u v root)
  simp only [← Nat.card_eq_fintype_card (α:={f : Fin m → Bool // joinedSheets u v root f}),
    ← Nat.card_eq_fintype_card (α:={f : Fin m → Bool // ¬joinedSheets u v root f}),
    count_bad u v root hG,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
  have hu : Nat.card {f : Fin m → Bool // joinedSheets u v root f}≤2^m := by
    have H := Fintype.card_le_of_injective
      (fun a : {f : Fin m → Bool // joinedSheets u v root f} => a.val) Subtype.val_injective
    simpa only [← Nat.card_eq_fintype_card (α:={f : Fin m → Bool // joinedSheets u v root f}),
      Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using H
  omega

def join {α β κ : Type*} (L : α → α → Prop) (R : β → β → Prop)
    (u : κ → α) (v : κ → β) : α ⊕ β → α ⊕ β → Prop
  | .inl a,.inl b => L a b
  | .inr a,.inr b => R a b
  | .inl a,.inr b => ∃ k, u k=a ∧ v k=b
  | .inr b,.inl a => ∃ k, u k=a ∧ v k=b

def rootLink {α β κ : Type*} (L : α → α → Prop) (R : β → β → Prop)
    (u : κ → α) (v : κ → β) (a b : κ) := Reach L (u a) (u b) ∨ Reach R (v a) (v b)

theorem contract {α β κ : Type*} (L : α → α → Prop) (R : β → β → Prop)
    (u : κ → α) (v : κ → β) (hL : Symmetric L) (hR : Symmetric R)
    (pL : ∀ a, ∃ k, Reach L a (u k)) (pR : ∀ b, ∃ k, Reach R b (v k)) :
    Connected (join L R u v) ↔ Connected (rootLink L R u v) := by
  have swapJ : Symmetric (join L R u v) := by
    intro a b h
    cases a <;> cases b
    · exact hL h
    · exact h
    · exact h
    · exact hR h
  have leftP {a b : α} (h : Reach L a b) : Reach (join L R u v) (.inl a) (.inl b) :=
    map_reach Sum.inl (fun _ _ ht => ReflTransGen.single ht) h
  have rightP {a b : β} (h : Reach R a b) : Reach (join L R u v) (.inr a) (.inr b) :=
    map_reach Sum.inr (fun _ _ ht => ReflTransGen.single ht) h
  have bridge (k : κ) : Reach (join L R u v) (.inl (u k)) (.inr (v k)) :=
    ReflTransGen.single ⟨k,rfl,rfl⟩
  have reverseBridge (k : κ) : Reach (join L R u v) (.inr (v k)) (.inl (u k)) :=
    swap_reach (fun _ _ he => swapJ he) (bridge k)
  constructor
  · intro h
    classical
    choose p hp using pL
    choose q hq using pR
    let sel : α ⊕ β → κ := Sum.elim p q
    have mapE (a b : α ⊕ β) (he : join L R u v a b) :
        Reach (rootLink L R u v) (sel a) (sel b) := by
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          change L a b at he
          exact ReflTransGen.single (Or.inl
            ((swap_reach (fun _ _ hs => hL hs) (hp a)).trans ((ReflTransGen.single he).trans (hp b))))
        | inr b =>
          obtain ⟨k,rfl,rfl⟩ := he
          have h₁ : rootLink L R u v (p (u k)) k := Or.inl (swap_reach (fun _ _ hs => hL hs) (hp _))
          exact (ReflTransGen.single h₁).tail (Or.inr (hq _))
      | inr a =>
        cases b with
        | inl b =>
          obtain ⟨k,rfl,rfl⟩ := he
          have h₁ : rootLink L R u v (q (v k)) k := Or.inr (swap_reach (fun _ _ hs => hR hs) (hq _))
          exact (ReflTransGen.single h₁).tail (Or.inl (hp _))
        | inr b =>
          change R a b at he
          exact ReflTransGen.single (Or.inr
            ((swap_reach (fun _ _ hs => hR hs) (hq a)).trans ((ReflTransGen.single he).trans (hq b))))
    intro a b
    have hM := map_reach sel mapE (h (.inl (u a)) (.inl (u b)))
    have h₁ : rootLink L R u v a (p (u a)) := Or.inl (hp (u a))
    have h₂ : rootLink L R u v (p (u b)) b := Or.inl (swap_reach (fun _ _ he => hL he) (hp (u b)))
    exact (ReflTransGen.single h₁).trans (hM.tail h₂)
  · intro h
    have hR' (a b : κ) (h' : rootLink L R u v a b) :
        Reach (join L R u v) (.inl (u a)) (.inl (u b)) := by
      rcases h' with h' | h'
      · exact leftP h'
      · exact (bridge a).trans ((rightP h').trans (reverseBridge b))
    have hit (z : α ⊕ β) : ∃ k : κ, Reach (join L R u v) z (.inl (u k)) := by
      cases z with
      | inl a =>
        obtain ⟨k,h⟩ := pL a
        exact ⟨k,leftP h⟩
      | inr b =>
        obtain ⟨k,h⟩ := pR b
        exact ⟨k,(rightP h).trans (reverseBridge k)⟩
    intro a b
    obtain ⟨i,hi⟩ := hit a
    obtain ⟨j,hj⟩ := hit b
    exact hi.trans ((map_reach (fun k => Sum.inl (u k)) hR' (h i j)).trans
      (swap_reach (fun _ _ he => swapJ he) hj))

def relationLift {q n m : ℕ} (u v : Fin m → Fin n) (f : Fin q → Fin m → Bool) (a b : Fin n × S q) :=
  a.2.1=b.2.1 ∧ sideEdge u v (f a.2.1) (a.1,a.2.2) (b.1,b.2.2)

theorem relationLift_sym {q n m : ℕ} (u v : Fin m → Fin n) (f : Fin q → Fin m → Bool) :
    Symmetric (relationLift u v f) := by
  intro a b h
  exact ⟨h.1.symm,h.1 ▸ side_swap h.2⟩

theorem reach_lift_iff {q n m : ℕ} (u v : Fin m → Fin n) (f : Fin q → Fin m → Bool)
    (a b : Fin n × S q) : Reach (relationLift u v f) a b ↔
      a.2.1=b.2.1 ∧ Reach (sideEdge u v (f a.2.1)) (a.1,a.2.2) (b.1,b.2.2) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨rfl,.refl⟩
    | tail _ e ih =>
      obtain ⟨hC,hP⟩ := ih
      exact ⟨hC.trans e.1,hP.tail (hC.symm ▸ e.2)⟩
  · rintro ⟨hc,h⟩
    have hp := map_reach (fun w : Fin n × Fin 2 => (w.1,(a.2.1,w.2)))
      (fun _ _ he => ReflTransGen.single (show relationLift u v f _ _ from ⟨rfl,he⟩)) h
    have he : (b.1,(a.2.1,b.2.2))=b := Prod.ext rfl (Prod.ext hc rfl)
    exact he ▸ hp

theorem lift_attaches {q n m : ℕ} (u v : Fin m → Fin n) (root : Fin n)
    (hG : Connected (baseEdge u v)) (f : Fin q → Fin m → Bool) (a : Fin n × S q) :
    ∃ t : S q, Reach (relationLift u v f) a (root,t) := by
  obtain ⟨b,hb⟩ := base_lift u v (f a.2.1) (hG a.1 root) a.2.2
  exact ⟨(a.2.1,b),(reach_lift_iff u v f _ _).mpr ⟨rfl,hb⟩⟩

theorem reach_roots {q n m : ℕ} (u v : Fin m → Fin n) (root : Fin n)
    (f : Fin q → Fin m → Bool) (a b : S q) :
    Reach (relationLift u v f) (root,a) (root,b) ↔
      a=b ∨ (a.1=b.1 ∧ joinedSheets u v root (f a.1)) := by
  rw [reach_lift_iff,sheets_iff]
  constructor
  · rintro ⟨hc,hs|hs⟩
    · exact Or.inl (Prod.ext hc hs)
    · exact Or.inr ⟨hc,hs⟩
  · rintro (rfl | ⟨hc,h⟩)
    · exact ⟨rfl,Or.inl rfl⟩
    · exact ⟨hc,Or.inr h⟩

def coordinateArc {q n m : ℕ} (u v : Fin m → Fin n) (p : Fin m → Move q)
    (a b : Fin n × S q) :=
  ∃ e, a.1=u e ∧ b.1=v e ∧ p e a.2=b.2

theorem coordinates {q n m : ℕ} (u v : Fin m → Fin n) (p : Fin m → Move q) (hp : ∀ e, Stable (p e))
    (a b : Fin n × S q) : (coordinateArc u v p a b ∨ coordinateArc u v p b a) ↔
      relationLift u v (fun c e => label (p e) c) a b := by
  constructor
  · rintro (⟨e,ha,hb,h⟩ | ⟨e,ha,hb,h⟩)
    · have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      rw [stable_label _ (hp e)] at h₁ h₂
      exact ⟨h₁,⟨e,Or.inl ⟨ha.symm,hb.symm⟩,h₂.symm⟩⟩
    · have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      rw [stable_label _ (hp e)] at h₁ h₂
      change b.2.1=a.2.1 at h₁
      change turn (label (p e) b.2.1) b.2.2=a.2.2 at h₂
      refine ⟨h₁.symm,⟨e,Or.inr ⟨ha.symm,hb.symm⟩,?_⟩⟩
      rw [← h₁,← h₂,turn_twice]
  · rintro ⟨hc,e,h|h,ht⟩
    · refine Or.inl ⟨e,h.1.symm,h.2.symm,?_⟩
      rw [stable_label _ (hp e)]
      exact Prod.ext hc ht.symm
    · refine Or.inr ⟨e,h.1.symm,h.2.symm,?_⟩
      rw [stable_label _ (hp e)]
      change (b.2.1,turn (label (p e) b.2.1) b.2.2)=a.2
      refine @Prod.ext (Fin q) (Fin 2) (b.2.1,turn (label (p e) b.2.1) b.2.2) a.2 hc.symm ?_
      change turn (label (p e) b.2.1) b.2.2=a.2.2
      rw [← hc,ht,turn_twice]

def Arc {q nl nr m n : ℕ} (lroot : Fin nl) (rroot : Fin nr)
    (ls ld : Fin m → Fin nl) (rs rd : Fin n → Fin nr)
    (p : Fin m → Move q) (r : Fin n → Move q) (π : Move q)
    (x y : (Fin nl ⊕ Fin nr) × S q) :=
  (∃ e, x.1=Sum.inl (ls e) ∧ y.1=Sum.inl (ld e) ∧ p e x.2=y.2) ∨
  (∃ e, x.1=Sum.inr (rs e) ∧ y.1=Sum.inr (rd e) ∧ r e x.2=y.2) ∨
  (x.1=Sum.inl lroot ∧ y.1=Sum.inr rroot ∧ π x.2=y.2)

def Link {q : ℕ} (π : Move q) (L R : Fin q → Prop) (x y : S q) :=
  x=y ∨ (x.1=y.1 ∧ L x.1) ∨ ((π x).1=(π y).1 ∧ R (π x).1)

theorem lift_connected {q nl nr m n : ℕ} (lroot : Fin nl) (rroot : Fin nr)
    (ls ld : Fin m → Fin nl) (rs rd : Fin n → Fin nr)
    (hl : Connected (baseEdge ls ld)) (hr : Connected (baseEdge rs rd))
    (p : Fin m → Move q) (r : Fin n → Move q) (π : Move q)
    (hP : ∀ e, Stable (p e)) (hR : ∀ e, Stable (r e)) :
    Connected (fun x y => Arc lroot rroot ls ld rs rd p r π x y ∨ Arc lroot rroot ls ld rs rd p r π y x) ↔
      Connected (Link π (fun i => joinedSheets ls ld lroot (fun e => label (p e) i))
        (fun i => joinedSheets rs rd rroot (fun e => label (r e) i))) := by
  let Q := fun x y => Arc lroot rroot ls ld rs rd p r π x y ∨ Arc lroot rroot ls ld rs rd p r π y x
  let L := relationLift ls ld (fun i e => label (p e) i)
  let R := relationLift rs rd (fun i e => label (r e) i)
  let u := fun t : S q => (lroot,t)
  let v := fun t : S q => (rroot,π t)
  let S₀ := Equiv.sumProdDistrib (Fin nl) (Fin nr) (S q)
  let J := join L R u v
  have E (x y : (Fin nl ⊕ Fin nr) × S q) : Q x y ↔ J (S₀ x) (S₀ y) := by
    rcases x with ⟨a,x⟩
    rcases y with ⟨b,y⟩
    cases a <;> cases b
    · simpa [L,Q,J,Arc,S₀,join,coordinateArc] using coordinates ls ld p hP (_,x) (_,y)
    · simp only [Q,J,Arc,S₀,Equiv.sumProdDistrib_apply_left,Equiv.sumProdDistrib_apply_right,
        join,u,v,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,false_and,and_false,exists_false,
        or_false,false_or]
      constructor
      · rintro ⟨rfl,rfl,h⟩
        exact ⟨x,⟨rfl,rfl⟩,⟨rfl,h⟩⟩
      · rintro ⟨i,⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
        exact ⟨h₁.symm,h₃.symm,by rwa [h₂] at h₄⟩
    · simp only [Q,J,Arc,S₀,Equiv.sumProdDistrib_apply_left,Equiv.sumProdDistrib_apply_right,
        join,u,v,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,false_and,and_false,exists_false,
        or_false,false_or]
      constructor
      · rintro ⟨rfl,rfl,h⟩
        exact ⟨y,⟨rfl,rfl⟩,⟨rfl,h⟩⟩
      · rintro ⟨i,⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
        exact ⟨h₁.symm,h₃.symm,by rwa [h₂] at h₄⟩
    · simpa [R,Q,J,Arc,S₀,join,coordinateArc] using coordinates rs rd r hR (_,x) (_,y)
  have hQ : Connected Q ↔ Connected J := by
    constructor
    · intro h a b
      have H := map_reach S₀ (fun x y hx => ReflTransGen.single ((E x y).mp hx)) (h (S₀.symm a) (S₀.symm b))
      simpa only [Equiv.apply_symm_apply] using H
    · intro h a b
      have F (x y) (hx : J x y) : Reach Q (S₀.symm x) (S₀.symm y) :=
        ReflTransGen.single ((E _ _).mpr (by simpa only [Equiv.apply_symm_apply] using hx))
      have H := map_reach S₀.symm F (h (S₀ a) (S₀ b))
      simpa only [Equiv.symm_apply_apply] using H
  have hJ := contract L R u v (relationLift_sym _ _ _) (relationLift_sym _ _ _)
    (lift_attaches ls ld lroot hl _) (fun b => by
      obtain ⟨t,ht⟩ := lift_attaches rs rd rroot hr _ b
      exact ⟨π.symm t,by simpa [v] using ht⟩)
  rw [hQ,hJ]
  have H (a b : S q) : rootLink L R u v a b ↔
      Link π (fun i => joinedSheets ls ld lroot (fun e => label (p e) i))
        (fun i => joinedSheets rs rd rroot (fun e => label (r e) i)) a b := by
    simp only [rootLink,L,R,u,v,reach_roots,π.apply_eq_iff_eq,Link]
    tauto
  exact ⟨fun h a b => map_reach id (fun _ _ e => ReflTransGen.single ((H _ _).mp e)) (h a b),
    fun h a b => map_reach id (fun _ _ e => ReflTransGen.single ((H _ _).mpr e)) (h a b)⟩

def A {q : ℕ} (t : S q) := t.1
def B {q : ℕ} (π : Move q) (t : S q) := (π t).1
def edgePair {q : ℕ} (π : Move q) (t : S q) : Fin q × Fin q := (A t,B π t)
def freeLink {q : ℕ} (π : Move q) (x y : S q) := A x=A y ∨ B π x=B π y

def leftSwap (q : ℕ) : Move q := perm (fun _ => true)
def rightSwap {q : ℕ} (π : Move q) : Move q := (π.trans (leftSwap q)).trans π.symm

theorem left_swap_twice {q : ℕ} (t : S q) : leftSwap q (leftSwap q t)=t :=
  Prod.ext rfl (turn_twice true t.2)

theorem left_swap_diff {q : ℕ} (t : S q) : leftSwap q t≠t := by
  have h : ∀ u : Fin 2, turn true u≠u := by decide
  exact fun hu => h t.2 (congrArg Prod.snd hu)

theorem A_pair {q : ℕ} (x y : S q) :
    A x=A y ↔ y=x ∨ y=leftSwap q x := by
  constructor
  · intro h
    by_cases he : x.2=y.2
    · exact Or.inl ((Prod.ext h he).symm)
    · have h₁ : leftSwap q x=y := Prod.ext (show x.1=y.1 from h) (turn_one _ _ he)
      exact Or.inr h₁.symm
  · rintro (rfl | rfl) <;> rfl

theorem right_apply {q : ℕ} (π : Move q) (t : S q) :
    π (rightSwap π t)=leftSwap q (π t) := by simp [rightSwap]

theorem right_swap_twice {q : ℕ} (π : Move q) (t : S q) : rightSwap π (rightSwap π t)=t := by
  apply π.injective
  rw [right_apply,right_apply,left_swap_twice]

theorem right_swap_diff {q : ℕ} (π : Move q) (t : S q) : rightSwap π t≠t := by
  intro h
  exact left_swap_diff (π t) ((right_apply π t).symm.trans (congrArg (fun u => π u) h))

theorem B_pair {q : ℕ} (π : Move q) (x y : S q) :
    B π x=B π y ↔ y=x ∨ y=rightSwap π x := by
  change A (π x)=A (π y) ↔ _
  rw [A_pair,← right_apply π x]
  simp only [π.apply_eq_iff_eq]

theorem rot_val {q : ℕ} (t : Fin q) : (finRotate q t).val=(t.val+1)%q := by
  cases q with
  | zero => exact Fin.elim0 t
  | succ q =>
    rw [coe_finRotate]
    split
    next h => subst t; simp
    next h => exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ (Fin.val_lt_last h))).symm

theorem rot_dist {q : ℕ} (hq : 2≤q) (j : Fin q) : finRotate q j ≠ j := by
  intro h
  have he : (finRotate q j).val=j.val := congrArg Fin.val h
  rw [rot_val] at he
  have hj := j.isLt
  by_cases h : j.val+1<q
  · rw [Nat.mod_eq_of_lt h] at he
    omega
  · rw [show j.val+1=q by omega,Nat.mod_self] at he
    omega

def shape {q : ℕ} (l r : Equiv.Perm (Fin q)) (j : S q) : Fin q × Fin q :=
  (if j.2=0 then l j.1 else l (finRotate q j.1),r j.1)

theorem shape_inj {q : ℕ} (hq : 2≤q) (l r : Equiv.Perm (Fin q)) :
    Function.Injective (shape l r) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have e : i=j := r.injective (congrArg Prod.snd h)
  subst j
  have h' := congrArg Prod.fst h
  fin_cases b <;> fin_cases c
  · rfl
  · have he : l i=l (finRotate q i) := h'
    exact (rot_dist hq i (l.injective he).symm).elim
  · have he : l (finRotate q i)=l i := h'
    exact (rot_dist hq i (l.injective he)).elim
  · rfl

theorem resolve_cycle {q : ℕ} (hq : 2≤q) (π : Move q)
    (hC : Connected (freeLink π)) :
    ∃ (lft rgt : Equiv.Perm (Fin q)) (rep : Move q),
      ∀ t, edgePair π (rep t)=shape lft rgt t := by
  classical
  let z : S q := (⟨0,by omega⟩,0)
  let l := leftSwap q
  let r := rightSwap π
  let p := l*r
  have ll (x : S q) : l (l x)=x := left_swap_twice x
  have rr (x : S q) : r (r x)=x := right_swap_twice π x
  have ll' : l*l=1 := Equiv.ext ll
  have rr' : r*r=1 := Equiv.ext rr
  have li : l⁻¹=l := by
    apply Equiv.ext
    intro i
    exact l.injective ((l.apply_symm_apply i).trans (ll i).symm)
  have ri : r⁻¹=r := by
    apply Equiv.ext
    intro i
    exact r.injective ((r.apply_symm_apply i).trans (rr i).symm)
  have rl (x : S q) : r x=l (p x) := (ll (r x)).symm
  have hc : l*p*l⁻¹=p⁻¹ := by
    rw [show p=l*r from rfl,mul_inv_rev,← mul_assoc,ll',one_mul,ri]
  have orbit_l {x y : S q} (h : SameCycle p x y) : SameCycle p (l x) (l y) := by
    have hh := SameCycle.conj (g:=l) h
    rw [hc,sameCycle_inv] at hh
    exact hh
  have reflect (k : ℤ) (x : S q) : l ((p^k) x)=(p^(-k)) (l x) := by
    have e := conj_zpow (i:=k) (a:=l) (b:=p)
    rw [hc,inv_zpow,← zpow_neg] at e
    have h := congrArg (fun f : Move q => f (l x)) e.symm
    simpa [mul_apply] using h
  have apart : ¬SameCycle p z (l z) := by
    rintro ⟨j,hj⟩
    let k : ℤ := j/2
    let x : S q := (p^k) z
    by_cases he : j%2=0
    · have eq : -k+j=k := by dsimp [k]; omega
      have hx : l x=x := by
        dsimp [x]
        rw [reflect,← hj,← mul_apply,← zpow_add,eq]
      exact left_swap_diff x hx
    · have eq : -(1+k)+j=k := by dsimp [k]; omega
      have hx : r x=x := by
        rw [rl]
        dsimp only [x]
        have hpp : p ((p^k) z)=(p^(1+k)) z := by rw [zpow_add,zpow_one]; rfl
        rw [hpp,reflect,← hj,← Equiv.Perm.mul_apply,← zpow_add,eq]
      exact right_swap_diff π x hx
  have separated {x : S q} (h : SameCycle p z x) : ¬SameCycle p z (l x) :=
    fun h' => apart (h'.trans (orbit_l h.symm))
  have covers (x : S q) : SameCycle p z x ∨ SameCycle p z (l x) := by
    have h := hC z x
    induction h with
    | refl => exact Or.inl (SameCycle.refl _ _)
    | tail _ he ih =>
      rcases he with he | he
      · rcases (A_pair _ _).mp he with rfl | h
        · exact ih
        · rw [h,ll]
          exact ih.symm
      · rcases (B_pair π _ _).mp he with rfl | h
        · exact ih
        · rw [h,rl,ll]
          rcases ih with h | h
          · exact Or.inr h.apply_right
          · have back := orbit_l h
            rw [ll] at back
            have there := orbit_l back.apply_right
            rw [ll] at there
            exact Or.inl there
  let O := {x : S q // SameCycle p z x}
  have aInj : Function.Injective (fun x : O => A x.val) := by
    intro x y h
    apply Subtype.ext
    rcases (A_pair _ _).mp h with h | h
    · exact h.symm
    · exact (separated x.prop (h ▸ y.prop)).elim
  have aSurj : Function.Surjective (fun x : O => A x.val) := by
    intro i
    let x : S q := (i,0)
    rcases covers x with h | h
    · exact ⟨⟨x,h⟩,rfl⟩
    · exact ⟨⟨l x,h⟩,rfl⟩
  let left := Equiv.ofBijective (fun x : O => A x.val) ⟨aInj,aSurj⟩
  have bInj : Function.Injective (fun x : O => B π x.val) := by
    intro x y eq
    apply Subtype.ext
    rcases (B_pair π _ _).mp eq with h | h
    · exact h.symm
    · exact (separated x.prop.apply_right (by rw [← rl,← h]; exact y.prop)).elim
  have bSurj : Function.Surjective (fun x : O => B π x.val) := by
    have hh := (Finite.injective_iff_bijective.mp (show Function.Injective
      (fun a : Fin q => B π (left.symm a).val) from bInj.comp left.symm.injective)).2
    intro b
    obtain ⟨u,hu⟩ := hh b
    exact ⟨left.symm u,hu⟩
  let right : O ≃ Fin q := Equiv.ofBijective (fun x : O => B π x.val) ⟨bInj,bSurj⟩
  let move : Equiv.Perm O := p.subtypePerm (fun _ => sameCycle_apply_right)
  let rot : Equiv.Perm (Fin q) := left.permCongrHom move
  have rot_all (a b : Fin q) : SameCycle rot a b := by
    let x := left.symm a
    let y := left.symm b
    have h : SameCycle p x.val y.val := x.prop.symm.trans y.prop
    obtain ⟨j,hj⟩ := (sameCycle_subtypePerm (h:=fun _ => sameCycle_apply_right)).mpr h
    refine ⟨j,?_⟩
    change ((left.permCongrHom move)^j) a=b
    rw [← map_zpow left.permCongrHom]
    simp only [Equiv.permCongrHom_coe,Equiv.permCongr_apply]
    exact (congrArg left hj).trans (left.apply_symm_apply b)
  have rot_ne (a : Fin q) : rot a≠a := by
    intro he
    let b : Fin q := if a.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have hNe : a≠b := by
      intro h
      have e := congrArg Fin.val h
      by_cases h0 : a.val=0 <;> simp [b,h0] at e
    exact hNe ((rot_all a b).eq_of_left he)
  have cyc : IsCycle rot := ⟨⟨0,by omega⟩,rot_ne _,fun _ _ => rot_all _ _⟩
  have sup : rot.support=univ := by ext i; simp [rot_ne]
  obtain ⟨lft,hlft⟩ := isConj_iff.mp ((isCycle_finRotate_of_le hq).isConj cyc
    (by rw [sup,support_finRotate_of_le hq]))
  let rgt := (lft.trans left.symm).trans right
  let x (i : Fin q) : O := left.symm (lft i)
  have rotor (i : Fin q) : rot (lft i)=lft (finRotate q i) := by
    rw [← hlft]
    simp [Equiv.Perm.mul_apply]
  have x_inj : Function.Injective (fun i => (x i).val) := by
    intro i j h
    exact lft.injective (left.symm.injective (Subtype.ext h))
  let rep (a : S q) := if a.2=0 then (x a.1).val else r (x a.1).val
  have hRep : Function.Injective rep := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    fin_cases a <;> fin_cases b
    · exact Prod.ext (x_inj h) rfl
    · exact (separated (x j).prop.apply_right (by
        have he : (x i).val=r (x j).val := h
        rw [← rl,← he]
        exact (x i).prop)).elim
    · exact (separated (x i).prop.apply_right (by
        have he : r (x i).val=(x j).val := h
        rw [← rl,he]
        exact (x j).prop)).elim
    · exact Prod.ext (x_inj (r.injective h)) rfl
  refine ⟨lft,rgt,Equiv.ofBijective rep (Finite.injective_iff_bijective.mp hRep),?_⟩
  rintro ⟨i,b⟩
  have hA : A (x i).val=lft i := left.apply_symm_apply _
  have hB : B π (x i).val=rgt i := rfl
  have he : A (p (x i).val)=lft (finRotate q i) := by rw [← rotor]; rfl
  have ha : A (p (x i).val)=A (r (x i).val) := ((A_pair _ _).mpr (Or.inr rfl)).symm
  have hb : B π (x i).val=B π (r (x i).val) := (B_pair π _ _).mpr (Or.inr rfl)
  fin_cases b
  · exact Prod.ext hA hB
  · exact Prod.ext (ha.symm.trans he) (hb.symm.trans hB)

noncomputable def collect {α : Type*} [Fintype α] (P : α → Prop) : Finset α :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  univ.filter P

theorem mem_collect {α : Type*} [Fintype α] {P : α → Prop} {x : α} :
    x∈collect P ↔ P x := by simp [collect]

theorem card_collect {α : Type*} [Fintype α] (P : α → Prop) :
    (collect P).card=Nat.card {x // P x} := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun x =>
    (mem_collect (P:=P) (x:=x)).symm),Nat.card_eq_fintype_card,Fintype.card_coe]

def circle {n : ℕ} (cut : Fin n → Prop) (x y : Fin n) :=
  x=y ∨ (y=finRotate n x ∧ ¬cut x) ∨ (x=finRotate n y ∧ ¬cut y)

theorem circle_sym {n : ℕ} (cut : Fin n → Prop) : Symmetric (circle cut) := by
  intro a b h
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem no_crossing {n : ℕ} (a b i : Fin n) (hAB : a.val < b.val)
    (hA : i≠a) (hB : i≠b) :
    (a.val < i.val ∧ i.val ≤ b.val) ↔
      (a.val < (finRotate n i).val ∧ (finRotate n i).val ≤ b.val) := by
  have h₁ : i.val≠a.val := fun h => hA (Fin.ext h)
  have h₂ : i.val≠b.val := fun h => hB (Fin.ext h)
  have hi := i.isLt
  have hb := b.isLt
  rw [rot_val]
  by_cases h : i.val+1<n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [show i.val+1=n by omega,Nat.mod_self]
    omega

theorem replace_ends {n : ℕ} (cut : Fin n → Prop) (h : Connected (circle cut))
    (a b : Fin n) (ha : cut a) (hb : cut b) (hAB : a.val < b.val) : False := by
  let color (i : Fin n) := decide (a.val < i.val ∧ i.val ≤ b.val)
  have hp (i j : Fin n) (he : circle cut i j) : color i=color j := by
    have forward (k : Fin n) (hk : ¬cut k) : color k=color (finRotate n k) := by
      have h₁ : k≠a := fun h => hk (h.symm ▸ ha)
      have h₂ : k≠b := fun h => hk (h.symm ▸ hb)
      exact Bool.eq_iff_iff.mpr (by
        simpa only [color,decide_eq_true_eq] using no_crossing a b k hAB h₁ h₂)
    rcases he with rfl | ⟨rfl,he⟩ | ⟨rfl,he⟩
    · rfl
    · exact forward _ he
    · exact (forward _ he).symm
  have he := path_constant color hp (h a b)
  have hN : color a=false := by simp [color]
  have hY : color b=true := decide_eq_true ⟨hAB,le_rfl⟩
  rw [hN,hY] at he
  contradiction

theorem rotate_power {n : ℕ} (k : ℕ) (x : Fin n) :
    (((finRotate n)^k) x).val=(x.val+k)%n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,rot_val,ih,Nat.mod_add_mod,Nat.add_assoc]

theorem circle_connected {n : ℕ} (hn : 0<n) (cut : Fin n → Prop) :
    Connected (circle cut) ↔ Nat.card {k // cut k}≤1 := by
  classical
  rw [← card_collect cut,card_le_one_iff]
  constructor
  · intro h a b ha hb
    have ha' := mem_collect.mp ha
    have hb' := mem_collect.mp hb
    by_contra hn'
    have hh : a.val≠b.val := fun he => hn' (Fin.ext he)
    rcases lt_or_gt_of_ne hh with hAB | hBA
    · exact replace_ends cut h a b ha' hb' hAB
    · exact replace_ends cut h b a hb' ha' hBA
  · intro h
    let zero : Fin n := ⟨0,hn⟩
    let endp : Fin n := ⟨n-1,by omega⟩
    have pick : ∃ k : Fin n, ∀ j, cut j → j=k := by
      by_cases hC : ∃ k, cut k
      · obtain ⟨k,hk⟩ := hC
        exact ⟨k,fun j hj => h (mem_collect.mpr hj) (mem_collect.mpr hk)⟩
      · exact ⟨zero,fun j hj => (hC ⟨j,hj⟩).elim⟩
    obtain ⟨k,hk⟩ := pick
    let T := (finRotate n)^(k.val+1)
    have last : T endp=k := by
      apply Fin.ext
      change (((finRotate n)^(k.val+1)) endp).val=k.val
      rw [rotate_power]
      change (n-1+(k.val+1))%n=k.val
      rw [show n-1+(k.val+1)=n+k.val by omega,Nat.add_mod]
      simp [Nat.mod_eq_of_lt k.isLt]
    have commute (a : Fin n) : T (finRotate n a)=finRotate n (T a) := by
      change ((finRotate n)^(k.val+1)*finRotate n) a=(finRotate n*(finRotate n)^(k.val+1)) a
      rw [← pow_succ,← pow_succ']
    have walk (i : ℕ) (hi : i<n) : Reach (circle cut) (T zero) (T ⟨i,hi⟩) := by
      induction i with
      | zero => exact .refl
      | succ i ih =>
        have ho : i<n := by omega
        apply ReflTransGen.tail (ih ho)
        refine Or.inr (Or.inl ⟨?_,?_⟩)
        · rw [← commute]
          apply congrArg T
          apply Fin.ext
          change i+1=(finRotate n (⟨i,ho⟩ : Fin n)).val
          rw [rot_val,Nat.mod_eq_of_lt hi]
        · intro h
          have eq := T.injective ((hk _ h).trans last.symm)
          have e : i=n-1 := congrArg Fin.val eq
          omega
    intro a b
    obtain ⟨x,rfl⟩ := T.surjective a
    obtain ⟨y,rfl⟩ := T.surjective b
    exact (swap_reach (fun _ _ he => circle_sym cut he) (walk x.val x.isLt)).trans
      (walk y.val y.isLt)

theorem even_succ {q : ℕ} (i : Fin q) :
    finRotate (q*2) (finProdFinEquiv (i,(0 : Fin 2)))=finProdFinEquiv (i,(1 : Fin 2)) := by
  apply Fin.ext
  rw [rot_val]
  change (0+2*i.val+1)%(q*2)=1+2*i.val
  rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  omega

theorem odd_succ {q : ℕ} (i : Fin q) :
    finRotate (q*2) (finProdFinEquiv (i,(1 : Fin 2)))=finProdFinEquiv (finRotate q i,(0 : Fin 2)) := by
  apply Fin.ext
  rw [rot_val]
  change (1+2*i.val+1)%(q*2)=0+2*(finRotate q i).val
  rw [rot_val]
  have hi := i.isLt
  by_cases h : i.val+1<q
  · rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by omega)]
    omega
  · have he : i.val+1=q := by omega
    rw [show 1+2*i.val+1=q*2 by omega,he,Nat.mod_self,Nat.mod_self]

noncomputable def inactive {q : ℕ} (l r : Equiv.Perm (Fin q)) (L R : Fin q → Prop) (t : S q) : Prop :=
  if t.2=0 then ¬R (r t.1) else ¬L (l (finRotate q t.1))

noncomputable def inactiveFin {q : ℕ} (l r : Equiv.Perm (Fin q)) (L R : Fin q → Prop)
    (t : Fin (q*2)) := inactive l r L R (finProdFinEquiv.symm t)

theorem inactive_even {q : ℕ} (l r : Equiv.Perm (Fin q)) (L R : Fin q → Prop) (i : Fin q) :
    inactiveFin l r L R (finProdFinEquiv (i,(0 : Fin 2))) ↔ ¬R (r i) := by
  simp [inactiveFin,inactive]

theorem inactive_odd {q : ℕ} (l r : Equiv.Perm (Fin q)) (L R : Fin q → Prop) (i : Fin q) :
    inactiveFin l r L R (finProdFinEquiv (i,(1 : Fin 2))) ↔ ¬L (l (finRotate q i)) := by
  simp [inactiveFin,inactive]

noncomputable def inactive_equiv {q : ℕ} (l r : Equiv.Perm (Fin q)) (L R : Fin q → Prop) :
    {t : Fin (q*2) // inactiveFin l r L R t} ≃ ({i // ¬L i} ⊕ {j // ¬R j}) := by
  classical
  let e : {t : Fin (q*2) // inactiveFin l r L R t} ≃ {t : S q // inactive l r L R t} :=
    Equiv.subtypeEquiv finProdFinEquiv.symm (fun t => Iff.rfl)
  refine e.trans ?_
  refine
    { toFun := fun t => if h : t.val.2=0 then .inr ⟨r t.val.1,by simpa [inactive,h] using t.prop⟩
               else .inl ⟨l (finRotate q t.val.1),by simpa [inactive,h] using t.prop⟩
      invFun := fun z => z.elim
        (fun a => ⟨((finRotate q).symm (l.symm a.val),1),by
          change ¬L (l (finRotate q ((finRotate q).symm (l.symm a.val))))
          rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
          exact a.prop⟩)
        (fun b => ⟨(r.symm b.val,0),by simp [inactive,b.prop]⟩)
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨i,b⟩,h⟩
    fin_cases b
    · apply Subtype.ext
      change (r.symm (r i), (0 : Fin 2))=(i,0)
      rw [Equiv.symm_apply_apply]
    · apply Subtype.ext
      change ((finRotate q).symm (l.symm (l (finRotate q i))), (1 : Fin 2))=(i,1)
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  · intro a
    cases a with
    | inl a =>
      apply congrArg Sum.inl
      apply Subtype.ext
      change l (finRotate q ((finRotate q).symm (l.symm a.val)))=a.val
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    | inr b =>
      apply congrArg Sum.inr
      apply Subtype.ext
      change r (r.symm b.val)=b.val
      rw [Equiv.apply_symm_apply]

theorem inactive_card {q : ℕ} (l r : Equiv.Perm (Fin q)) (L R : Fin q → Prop) :
    Nat.card {t : Fin (q*2) // inactiveFin l r L R t} =
      Nat.card {i // ¬L i}+Nat.card {j // ¬R j} := by
  classical
  rw [Nat.card_congr (inactive_equiv l r L R),Nat.card_sum]

theorem model_cycle {q : ℕ} (π : Move q) (l r : Equiv.Perm (Fin q)) (e : Move q)
    (h : ∀ t, edgePair π (e t)=shape l r t) (L R : Fin q → Prop) :
    ∀ x y : S q, Link π L R (e x) (e y) ↔
      circle (inactiveFin l r L R) (finProdFinEquiv x) (finProdFinEquiv y) := by
  classical
  rintro ⟨i,b⟩ ⟨j,c⟩
  have hA (t : S q) : A (e t)=(shape l r t).1 := congrArg Prod.fst (h t)
  have hB (t : S q) : B π (e t)=(shape l r t).2 := congrArg Prod.snd (h t)
  change (e (i,b)=e (j,c) ∨ (A (e (i,b))=A (e (j,c)) ∧ L (A (e (i,b)))) ∨
      (B π (e (i,b))=B π (e (j,c)) ∧ R (B π (e (i,b))))) ↔ _
  rw [hA,hA,hB,hB]
  have sh0 (a : Fin q) : shape l r (a,0)=(l a,r a) := rfl
  have sh1 (a : Fin q) : shape l r (a,1)=(l (finRotate q a),r a) := rfl
  have diff0 : (0 : Fin 2)≠1 := by decide
  have diff1 : (1 : Fin 2)≠0 := by decide
  have both : ∀ b c : Fin 2, (b=0 ∨ b=1) ∧ (c=0 ∨ c=1) := by decide
  obtain ⟨h₁,h₂⟩ := both b c
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · simp only [sh0,Prod.fst,Prod.snd,circle,even_succ,inactive_even,not_not,
      Equiv.apply_eq_iff_eq,Prod.mk.injEq,eq_self_iff_true,diff0,and_false,and_true,false_and,or_false]
    tauto
  · simp only [sh0,sh1,Prod.fst,Prod.snd,circle,even_succ,odd_succ,inactive_even,inactive_odd,
      not_not,Equiv.apply_eq_iff_eq,Prod.mk.injEq,eq_self_iff_true,diff0,and_false,and_true,false_and,false_or]
    constructor
    · rintro (⟨hI,hL⟩ | ⟨hI,hR⟩)
      · exact Or.inr ⟨hI,hI ▸ hL⟩
      · exact Or.inl ⟨hI.symm,hR⟩
    · rintro (⟨hI,hR⟩ | ⟨hI,hL⟩)
      · exact Or.inr ⟨hI.symm,hR⟩
      · exact Or.inl ⟨hI,hI.symm ▸ hL⟩
  · simp only [sh0,sh1,Prod.fst,Prod.snd,circle,even_succ,odd_succ,inactive_even,inactive_odd,
      not_not,Equiv.apply_eq_iff_eq,Prod.mk.injEq,eq_self_iff_true,diff1,and_false,and_true,false_and,false_or]
    constructor
    · rintro (⟨hI,hL⟩ | ⟨hI,hR⟩)
      · exact Or.inl ⟨hI.symm,hL⟩
      · exact Or.inr ⟨hI,hI ▸ hR⟩
    · rintro (⟨hI,hL⟩ | ⟨hI,hR⟩)
      · exact Or.inl ⟨hI.symm,hL⟩
      · exact Or.inr ⟨hI,hI.symm ▸ hR⟩
  · simp only [sh1,Prod.fst,Prod.snd,circle,odd_succ,inactive_odd,not_not,
      Equiv.apply_eq_iff_eq,Prod.mk.injEq,eq_self_iff_true,diff1,and_false,and_true,false_and,or_false]
    tauto

theorem transfer_conn {α β : Type*} (E : α ≃ β) (P : α → α → Prop) (Q : β → β → Prop)
    (h : ∀ x y, P x y ↔ Q (E x) (E y)) : Connected P ↔ Connected Q := by
  constructor
  · intro hP a b
    have hC := map_reach E (fun x y he => ReflTransGen.single ((h x y).mp he)) (hP (E.symm a) (E.symm b))
    simpa only [Equiv.apply_symm_apply] using hC
  · intro hQ a b
    have hh (x y : β) (hE : Q x y) : Reach P (E.symm x) (E.symm y) :=
      ReflTransGen.single ((h _ _).mpr (by simpa only [Equiv.apply_symm_apply] using hE))
    have he := map_reach E.symm hh (hQ (E a) (E b))
    simpa only [Equiv.symm_apply_apply] using he

theorem based_link {q : ℕ} (hq : 2≤q) (π : Move q) (l r : Equiv.Perm (Fin q)) (e : Move q)
    (h : ∀ t, edgePair π (e t)=shape l r t) (L R : Fin q → Prop) :
    Connected (Link π L R) ↔ Nat.card {i // ¬L i}+Nat.card {j // ¬R j}≤1 := by
  have he := transfer_conn (e.symm.trans finProdFinEquiv) (Link π L R)
    (circle (inactiveFin l r L R)) (by
      intro a b
      simpa using model_cycle π l r e h L R (e.symm a) (e.symm b))
  rw [he,circle_connected (by omega),inactive_card]

theorem linked_iff {q : ℕ} (hq : 2≤q) (π : Move q) (L R : Fin q → Prop) :
    Connected (Link π L R) ↔ Connected (freeLink π) ∧
      Nat.card {i // ¬L i}+Nat.card {j // ¬R j}≤1 := by
  have weak : Connected (Link π L R) → Connected (freeLink π) := by
    intro H a b
    apply map_reach id _ (H a b)
    intro x y h
    apply ReflTransGen.single
    rcases h with rfl | h | h
    · exact Or.inl rfl
    · exact Or.inl h.1
    · exact Or.inr h.1
  constructor
  · intro h
    obtain ⟨l,r,e,hE⟩ := resolve_cycle hq π (weak h)
    exact ⟨weak h,(based_link hq π l r e hE L R).mp h⟩
  · rintro ⟨hf,hN⟩
    obtain ⟨l,r,e,hE⟩ := resolve_cycle hq π hf
    exact (based_link hq π l r e hE L R).mpr hN

def probe {q : ℕ} (l r : Equiv.Perm (Fin q)) (i j : Fin q) :=
  ∃ t : Fin q, r t=j ∧ (l t=i ∨ ∃ u : Fin q, u.val=(t.val+1)%q ∧ l u=i)

abbrev Pairs (q : ℕ) := Fin q × Fin q
def Pattern {q : ℕ} (C : Finset (Pairs q)) :=
  ∃ l r : Equiv.Perm (Fin q), ∀ i j, (i,j)∈C ↔ probe l r i j

theorem pattern_image {q : ℕ} (l r : Equiv.Perm (Fin q)) (i j : Fin q) :
    (i,j)∈univ.image (shape l r) ↔ probe l r i j := by
  constructor
  · intro h
    obtain ⟨⟨t,b⟩,_,h⟩ := mem_image.mp h
    have hR : r t=j := congrArg Prod.snd h
    refine ⟨t,hR,?_⟩
    fin_cases b
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr ⟨finRotate q t,rot_val t,congrArg Prod.fst h⟩
  · rintro ⟨t,hR,hL | ⟨u,hu,hl⟩⟩
    · exact mem_image.mpr ⟨(t,0),mem_univ _,Prod.ext hL hR⟩
    · have he : u=finRotate q t := Fin.ext (hu.trans (rot_val t).symm)
      subst u
      exact mem_image.mpr ⟨(t,1),mem_univ _,Prod.ext hl hR⟩

theorem pattern_iff {q : ℕ} (C : Finset (Pairs q)) :
    Pattern C ↔ ∃ l r : Equiv.Perm (Fin q), univ.image (shape l r)=C := by
  constructor
  · rintro ⟨l,r,he⟩
    refine ⟨l,r,?_⟩
    ext ⟨i,j⟩
    exact (pattern_image l r i j).trans (he i j).symm
  · rintro ⟨l,r,rfl⟩
    exact ⟨l,r,pattern_image l r⟩

def bridgeSet {q : ℕ} (π : Move q) : Finset (Pairs q) := univ.image (edgePair π)

theorem pairing_image {q : ℕ} (π : Move q) (l r : Equiv.Perm (Fin q)) (e : Move q)
    (h : ∀ t, edgePair π (e t)=shape l r t) : bridgeSet π=univ.image (shape l r) := by
  ext a
  simp only [bridgeSet,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨e.symm b,by simpa only [Equiv.apply_symm_apply] using (h (e.symm b)).symm⟩
  · rintro ⟨b,rfl⟩
    exact ⟨e b,h b⟩

theorem target_injective {q : ℕ} (f g : S q → Pairs q) (hg : Function.Injective g)
    (he : univ.image f=univ.image g) : Function.Injective f := by
  intro a b h
  have hC : (univ.image f).card=(univ : Finset (S q)).card := by
    rw [he,card_image_of_injective _ hg]
  exact (card_image_iff.mp hC) (mem_univ _) (mem_univ _) h

noncomputable def tagging {q : ℕ} (f : S q → Pairs q) (C : Finset (Pairs q))
    (hF : univ.image f=C) (hinj : Function.Injective f) : S q ≃ ↥C := by
  apply Equiv.ofBijective (fun t => ⟨f t,hF ▸ mem_image.mpr ⟨t,mem_univ _,rfl⟩⟩)
  constructor
  · intro x y h
    exact hinj (congrArg Subtype.val h)
  · intro a
    have ha : a.val∈univ.image f := hF.symm ▸ a.prop
    obtain ⟨b,_,hb⟩ := mem_image.mp ha
    exact ⟨b,Subtype.ext hb⟩

theorem bridge_pattern {q : ℕ} (hq : 2≤q) (π : Move q) :
    Connected (freeLink π) ↔ Pattern (bridgeSet π) := by
  constructor
  · intro h
    obtain ⟨l,r,e,he⟩ := resolve_cycle hq π h
    exact (pattern_iff _).mpr ⟨l,r,(pairing_image π l r e he).symm⟩
  · intro h
    obtain ⟨l,r,he⟩ := (pattern_iff _).mp h
    have hI : Function.Injective (edgePair π) :=
      target_injective _ _ (shape_inj hq l r) he.symm
    let tagπ := tagging (edgePair π) (bridgeSet π) rfl hI
    let tagS := tagging (shape l r) (bridgeSet π) he (shape_inj hq l r)
    let rep := tagS.trans tagπ.symm
    have hRep (t : S q) : edgePair π (rep t)=shape l r t :=
      congrArg Subtype.val (tagπ.apply_symm_apply (tagS t))
    have H := (based_link hq π l r rep hRep (fun _ => True) (fun _ => True)).mpr (by simp)
    intro a b
    apply map_reach id _ (H a b)
    intro x y E
    apply ReflTransGen.single
    rcases E with rfl | E | E
    · exact Or.inl rfl
    · exact Or.inl E.1
    · exact Or.inr E.1

def leftTrack {q : ℕ} (l : Equiv.Perm (Fin q)) : Move q where
  toFun t := (if t.2=0 then l t.1 else l (finRotate q t.1),t.2)
  invFun t := (if t.2=0 then l.symm t.1 else (finRotate q).symm (l.symm t.1),t.2)
  left_inv := by
    intro t
    by_cases h : t.2=0 <;> apply Prod.ext <;>
      simp only [h,ite_true,ite_false,Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  right_inv := by
    intro t
    by_cases h : t.2=0 <;> apply Prod.ext <;>
      simp only [h,ite_true,ite_false,Equiv.apply_symm_apply,Equiv.symm_apply_apply]

def canonical {q : ℕ} (l r : Equiv.Perm (Fin q)) : Move q :=
  (leftTrack l).symm.trans (r.prodCongr (Equiv.refl (Fin 2)))

theorem canonical_coords {q : ℕ} (l r : Equiv.Perm (Fin q)) (t : S q) :
    edgePair (canonical l r) (leftTrack l t)=shape l r t := by
  have h : canonical l r (leftTrack l t)=(r t.1,t.2) := by
    simp only [canonical,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  exact Prod.ext rfl (congrArg Prod.fst h)

theorem stable_action {q : ℕ} (σ : Move q) (τ η : {p : Move q // Stable p}) (t : S q) :
    edgePair ((τ.val.trans σ).trans η.val) t=edgePair σ (τ.val t) :=
  Prod.ext (τ.prop t).symm (η.prop (σ (τ.val t)))

theorem bridge_fiber {q : ℕ} (hq : 2≤q) (C : Finset (Pairs q)) (h : Pattern C) :
    Nat.card {π : Move q // bridgeSet π=C}=2^(2*q) := by
  classical
  obtain ⟨l,r,hS⟩ := (pattern_iff C).mp h
  let σ := canonical l r
  have hσ : bridgeSet σ=C := (pairing_image σ l r (leftTrack l) (canonical_coords l r)).trans hS
  have inj (π : Move q) (hπ : bridgeSet π=C) : Function.Injective (edgePair π) :=
    target_injective _ _ (shape_inj hq l r) (hπ.trans hS.symm)
  let tagσ := tagging (edgePair σ) C hσ (inj σ hσ)
  let G := {p : Move q // Stable p}
  let F := {π : Move q // bridgeSet π=C}
  let action (u : G×G) : F :=
    ⟨(u.1.val.trans σ).trans u.2.val,by
      rw [← hσ]
      ext a
      simp only [bridgeSet,mem_image,mem_univ,true_and,stable_action]
      constructor
      · rintro ⟨t,h⟩
        exact ⟨u.1.val t,h⟩
      · rintro ⟨t,h⟩
        exact ⟨u.1.val.symm t,by simpa only [Equiv.apply_symm_apply] using h⟩⟩
  have inj_action : Function.Injective action := by
    rintro ⟨τ,η⟩ ⟨τ',η'⟩ he
    have he' := congrArg Subtype.val he
    have τeq : τ=τ' := by
      apply Subtype.ext
      apply Equiv.ext
      intro t
      apply inj σ hσ
      rw [← stable_action σ τ η,← stable_action σ τ' η']
      exact congrArg (fun pi : Move q => edgePair pi t) he'
    apply Prod.ext τeq
    apply Subtype.ext
    apply Equiv.ext
    intro s
    obtain ⟨t,rfl⟩ := (τ.val.trans σ).surjective s
    have h := congrArg (fun e : Move q => e t) he'
    change η.val (σ (τ.val t))=η'.val (σ (τ'.val t)) at h
    rwa [← τeq] at h
  have surj_action : Function.Surjective action := by
    intro z
    let π := z.val
    let tagπ := tagging (edgePair π) C z.prop (inj π z.prop)
    let τ := tagπ.trans tagσ.symm
    have he (t : S q) : edgePair σ (τ t)=edgePair π t :=
      congrArg Subtype.val (tagσ.apply_symm_apply (tagπ t))
    have ha : Stable τ := fun t => congrArg (fun p : Pairs q => p.1) (he t)
    let η := (τ.trans σ).symm.trans π
    have hb : Stable η := by
      intro s
      obtain ⟨t,rfl⟩ := (τ.trans σ).surjective s
      have h' : η ((τ.trans σ) t)=π t := by simp [η]
      rw [h']
      exact (congrArg Prod.snd (he t)).symm
    refine ⟨(⟨τ,ha⟩,⟨η,hb⟩),Subtype.ext ?_⟩
    apply Equiv.ext
    intro t
    change η ((τ.trans σ) t)=π t
    simp [η]
  rw [← Nat.card_congr (Equiv.ofBijective action ⟨inj_action,surj_action⟩)]
  change Nat.card ({p : Move q // Stable p} × {p : Move q // Stable p})=_
  rw [Nat.card_prod,stable_card,← pow_add]
  congr 1
  omega

def Permitted {q : ℕ} (R : Fin q → Fin q → Prop) (π : Move q) := ∀ t, R t.1 (π t).1

noncomputable def cycles {q : ℕ} (R : Fin q → Fin q → Prop) :=
  collect (fun C : Finset (Pairs q) => (∀ p ∈ C, R p.1 p.2) ∧ Pattern C)

theorem pair_permitted {q : ℕ} (R : Fin q → Fin q → Prop) (π : Move q) :
    Permitted R π ↔ ∀ p∈bridgeSet π, R p.1 p.2 := by
  constructor
  · intro h p hp
    obtain ⟨t,_,rfl⟩ := mem_image.mp hp
    exact h t
  · intro h t
    exact h _ (mem_image.mpr ⟨t,mem_univ _,rfl⟩)

abbrev Nice {q : ℕ} (R : Fin q → Fin q → Prop) :=
  {π : Move q // Permitted R π ∧ Connected (freeLink π)}

theorem bridge_count {q : ℕ} (hq : 2≤q) (R : Fin q → Fin q → Prop) :
    Nat.card (Nice R)=(cycles R).card*2^(2*q) := by
  classical
  let F : Nice R → ↥(cycles R) := fun a =>
    ⟨bridgeSet a.val,mem_collect.mpr ⟨(pair_permitted R _).mp a.prop.1,
      (bridge_pattern hq _).mp a.prop.2⟩⟩
  have hFiber (b : ↥(cycles R)) : Nat.card {a // F a=b}=2^(2*q) := by
    obtain ⟨hbR,hb⟩ := mem_collect.mp b.prop
    let e : {a // F a=b} ≃ {π : Move q // bridgeSet π=b.val} :=
      { toFun := fun a => ⟨a.val.val,congrArg Subtype.val a.prop⟩
        invFun := fun a => ⟨⟨a.val,(pair_permitted R _).mpr (a.prop.symm ▸ hbR),
          (bridge_pattern hq _).mpr (a.prop.symm ▸ hb)⟩,Subtype.ext a.prop⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    exact (Nat.card_congr e).trans (bridge_fiber hq b.val hb)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv F),Nat.card_sigma]
  simp only [hFiber,Finset.sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  rfl

theorem card_le_one_cases {α : Type*} [Fintype α] (P : α → Prop) :
    Nat.card {a // P a}≤1 ↔ (∀ a, ¬P a) ∨ ∃ i, P i ∧ ∀ a, P a → a=i := by
  classical
  rw [← card_collect P,card_le_one_iff]
  constructor
  · intro h
    by_cases he : ∃ i, P i
    · obtain ⟨i,hi⟩ := he
      exact Or.inr ⟨i,hi,fun a ha => h (mem_collect.mpr ha) (mem_collect.mpr hi)⟩
    · exact Or.inl (fun i hi => he ⟨i,hi⟩)
  · rintro (h | ⟨i,_,hi⟩) a b ha hb
    · exact (h a (mem_collect.mp ha)).elim
    · exact (hi a (mem_collect.mp ha)).trans (hi b (mem_collect.mp hb)).symm

noncomputable def profile {α : Type*} (J : α → Prop) (f : α) : Bool :=
  @decide (¬J f) (Classical.propDecidable _)

theorem profile_iff {α : Type*} (J : α → Prop) (f : α) (b : Bool) :
    profile J f=b ↔ (if b then ¬J f else J f) := by
  classical
  cases b <;> by_cases h : J f <;> simp [profile,h]

abbrev Profile (q : ℕ) := Fin q ⊕ Fin q → Bool
abbrev Sparse (q : ℕ) := {b : Profile q // Nat.card {i // b i=true}≤1}

noncomputable def sparse_equiv (q : ℕ) : Option (Fin q ⊕ Fin q) ≃ Sparse q := by
  classical
  let f (a : Option (Fin q ⊕ Fin q)) (i : Fin q ⊕ Fin q) := decide (a=some i)
  let g (a : Option (Fin q ⊕ Fin q)) : Sparse q := ⟨f a,by
    apply (card_le_one_cases _).mpr
    cases a with
    | none => exact Or.inl (by intro i; simp [f])
    | some j => exact Or.inr ⟨j,by simp [f],by intro i h; simpa [f,eq_comm] using h⟩⟩
  apply Equiv.ofBijective g
  constructor
  · intro a b he
    have he' : f a=f b := congrArg Subtype.val he
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j => have H := congrFun he' j; simp [f] at H
    | some i =>
      have H := congrFun he' i
      have h : b=some i := by
        have h' : true=decide (b=some i) := by simpa [f] using H
        exact of_decide_eq_true h'.symm
      exact h.symm
  · intro a
    rcases (card_le_one_cases _).mp a.prop with ha | ⟨i,hi,hh⟩
    · refine ⟨none,Subtype.ext (funext fun j => ?_)⟩
      change f none j=a.val j
      have h : a.val j=false := Bool.eq_false_iff.mpr (ha j)
      simp [f,h]
    · refine ⟨some i,Subtype.ext (funext fun j => ?_)⟩
      change f (some i) j=a.val j
      by_cases e : i=j
      · subst j
        simp [f,hi]
      · have h : a.val j=false := Bool.eq_false_iff.mpr (fun h => e (hh j h).symm)
        simp [f,e,h]

noncomputable def arr {q : ℕ} {α β : Type*} (J : α → Prop) (K : β → Prop)
    (u : (Fin q → α) × (Fin q → β)) : Profile q :=
  Sum.elim (fun i => profile J (u.1 i)) (fun i => profile K (u.2 i))

theorem arr_bad {q : ℕ} {α β : Type*} (J : α → Prop) (K : β → Prop)
    (u : (Fin q → α) × (Fin q → β)) :
    Nat.card {i // arr J K u i=true} =
      Nat.card {i // ¬J (u.1 i)}+Nat.card {j // ¬K (u.2 j)} := by
  have E : {i // (arr J K u) i=true} ≃ ({i // ¬J (u.1 i)} ⊕ {j // ¬K (u.2 j)}) :=
    Equiv.subtypeSum.trans (Equiv.sumCongr
      (Equiv.subtypeEquivRight fun i => profile_iff J (u.1 i) true)
      (Equiv.subtypeEquivRight fun j => profile_iff K (u.2 j) true))
  rw [Nat.card_congr E,Nat.card_sum]

theorem sep_card {q : ℕ} {α : Type*} [Fintype α] (J : α → Prop) (u : Fin q → Bool) :
    Nat.card {f : Fin q → α // ∀ i, profile J (f i)=u i} =
      ∏ i : Fin q, (if u i then Nat.card {a // ¬J a} else Nat.card {a // J a}) := by
  let e : {f : Fin q → α // ∀ i, profile J (f i)=u i} ≃
      ((i : Fin q) → {a : α // profile J a=u i}) :=
    { toFun := fun f i => ⟨f.val i,f.prop i⟩
      invFun := fun f => ⟨fun i => (f i).val,fun i => (f i).prop⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  cases h : u i
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun a => profile_iff J a false)
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun a => profile_iff J a true)

def coeff (q gL bL gR bR : ℕ) (b : Profile q) : ℕ :=
  (∏ i : Fin q, if b (.inl i) then bL else gL) * (∏ i : Fin q, if b (.inr i) then bR else gR)

theorem fiber_coeff {q : ℕ} {α β : Type*} [Fintype α] [Fintype β] (J : α → Prop) (K : β → Prop)
    (b : Profile q) :
    Nat.card {f : (Fin q → α) × (Fin q → β) // arr J K f=b} =
      coeff q (Nat.card {a // J a}) (Nat.card {a // ¬J a}) (Nat.card {d // K d}) (Nat.card {d // ¬K d}) b := by
  let e : {f : (Fin q → α) × (Fin q → β) // arr J K f=b} ≃
      ({f : Fin q → α // ∀ i, profile J (f i)=b (.inl i)} ×
        {f : Fin q → β // ∀ i, profile K (f i)=b (.inr i)}) :=
    { toFun := fun f => ⟨⟨f.val.1,fun i => congrFun f.prop (.inl i)⟩,⟨f.val.2,fun i => congrFun f.prop (.inr i)⟩⟩
      invFun := fun f => ⟨(f.1.val,f.2.val),funext fun i => i.casesOn f.1.prop f.2.prop⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_prod,sep_card,sep_card]
  rfl

theorem one_weight (q g b : ℕ) (a : Fin q) :
    (∏ i : Fin q, if a=i then b else g)=b*g^(q-1) := by
  classical
  have hCard : ((univ : Finset (Fin q)).erase a).card=q-1 := by simp
  calc
    _ = (∏ i ∈ (univ : Finset (Fin q)).erase a, if a=i then b else g) * b := by
      simpa only [ite_true,eq_self_iff_true] using
        (Finset.prod_erase_mul (s:=(univ : Finset (Fin q)))
          (f:=fun i => if a=i then b else g) (mem_univ a)).symm
    _ = _ := by
      rw [Finset.prod_congr rfl (g:=fun _ => g) (fun i hi =>
        ite_eq_right (Ne.symm (mem_erase.mp hi).1)),Finset.prod_const,hCard,mul_comm]

theorem expr_sum (q gL bL gR bR : ℕ) :
    (∑ b : Sparse q, coeff q gL bL gR bR b.val) =
      gL^q*gR^q+q*bL*gL^(q-1)*gR^q+q*bR*gL^q*gR^(q-1) := by
  classical
  let E := sparse_equiv q
  let c (a : Option (Fin q ⊕ Fin q)) := coeff q gL bL gR bR (E a).val
  have z : c none=gL^q*gR^q := by
    change coeff q gL bL gR bR (fun i => decide ((none : Option (Fin q ⊕ Fin q))=some i))=_
    simp [coeff]
  have l (a : Fin q) : c (some (.inl a))=bL*gL^(q-1)*gR^q := by
    change coeff q gL bL gR bR (fun i => decide (some (Sum.inl a : Fin q ⊕ Fin q)=some i))=_
    simp only [coeff,decide_eq_true_eq,Option.some.injEq,Sum.inl.injEq,reduceCtorEq,ite_false,
      Finset.prod_const,card_univ,Fintype.card_fin]
    rw [one_weight]
  have r (a : Fin q) : c (some (.inr a))=bR*gL^q*gR^(q-1) := by
    change coeff q gL bL gR bR (fun i => decide (some (Sum.inr a : Fin q ⊕ Fin q)=some i))=_
    simp only [coeff,decide_eq_true_eq,Option.some.injEq,Sum.inr.injEq,reduceCtorEq,ite_false,
      Finset.prod_const,card_univ,Fintype.card_fin]
    rw [one_weight]
    exact (Nat.mul_left_comm _ _ _).trans (Nat.mul_assoc _ _ _).symm
  rw [← Fintype.sum_equiv E c (fun b : Sparse q => coeff q gL bL gR bR b.val) (fun _ => rfl)]
  rw [Fintype.sum_option,z,Fintype.sum_sum_type]
  simp only [l,r,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change gL^q*gR^q+(q*(bL*gL^(q-1)*gR^q)+q*(bR*gL^q*gR^(q-1)))=_
  ring

theorem configs_count {α β : Type*} [Fintype α] [Fintype β] (q : ℕ) (J : α → Prop) (K : β → Prop) :
    let bL := Nat.card {a // ¬J a}
    let bR := Nat.card {a // ¬K a}
    let gL := Nat.card {a // J a}
    let gR := Nat.card {a // K a}
    Nat.card {w : (Fin q → α) × (Fin q → β) //
      Nat.card {a // ¬J (w.1 a)}+Nat.card {b // ¬K (w.2 b)}≤1} =
      gL^q*gR^q+q*bL*gL^(q-1)*gR^q+q*bR*gL^q*gR^(q-1) := by
  classical
  intro bL bR gL gR
  let M := {w : (Fin q → α) × (Fin q → β) //
    Nat.card {a // ¬J (w.1 a)}+Nat.card {b // ¬K (w.2 b)}≤1}
  let f (u : M) : Sparse q := ⟨arr J K u.val,(arr_bad J K u.val).trans_le u.prop⟩
  have H (p : Sparse q) : Nat.card {w // f w=p}=coeff q gL bL gR bR p.val := by
    let E : {w // f w=p} ≃ {w : (Fin q → α) × (Fin q → β) // arr J K w=p.val} :=
      { toFun := fun w => ⟨w.val.val,congrArg Subtype.val w.prop⟩
        invFun := fun w => ⟨⟨w.val,by rw [← arr_bad J K w.val,w.prop]; exact p.prop⟩,Subtype.ext w.prop⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    exact (Nat.card_congr E).trans (fiber_coeff J K p.val)
  change Nat.card M=_
  letI : Fintype (Sparse q) := by unfold Sparse; infer_instance
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  simp only [H]
  exact expr_sum q gL bL gR bR

abbrev W (q m n : ℕ) := (Fin m → Move q) × (Fin n → Move q) × Move q

def Accepted {q nl nr m n : ℕ} (lroot : Fin nl) (rroot : Fin nr)
    (ls ld : Fin m → Fin nl) (rs rd : Fin n → Fin nr) (R : Fin q → Fin q → Prop)
    (w : W q m n) :=
  (∀ e, Stable (w.1 e)) ∧ (∀ e, Stable (w.2.1 e)) ∧ Permitted R w.2.2 ∧
    Connected (fun x y => Arc lroot rroot ls ld rs rd w.1 w.2.1 w.2.2 x y ∨
      Arc lroot rroot ls ld rs rd w.1 w.2.1 w.2.2 y x)

theorem label_perm {q : ℕ} (f : Fin q → Bool) (i : Fin q) : label (perm f) i=f i := by
  change toBit (turn (f i) 0)=f i
  rw [turn_zero,to_of]

theorem lift_count {q nl nr m n : ℕ} (hq : 2≤q) (lroot : Fin nl) (rroot : Fin nr)
    (ls ld : Fin m → Fin nl) (rs rd : Fin n → Fin nr)
    (hl : Connected (baseEdge ls ld)) (hr : Connected (baseEdge rs rd))
    (R : Fin q → Fin q → Prop) :
    let bl := 2^(nl-1)
    let br := 2^(nr-1)
    let gl := 2^m-bl
    let gr := 2^n-br
    (collect (Accepted lroot rroot ls ld rs rd R)).card =
      (cycles R).card*2^(2*q)*(gl^q*gr^q+q*bl*gl^(q-1)*gr^q+q*br*gl^q*gr^(q-1)) := by
  classical
  intro bl br gl gr
  let J := joinedSheets ls ld lroot
  let K := joinedSheets rs rd rroot
  let M := {w : (Fin q → Fin m → Bool) × (Fin q → Fin n → Bool) //
    Nat.card {a // ¬J (w.1 a)}+Nat.card {b // ¬K (w.2 b)}≤1}
  let N := {w : W q m n // Accepted lroot rroot ls ld rs rd R w}
  let vals (w : W q m n) : (Fin q → Fin m → Bool) × (Fin q → Fin n → Bool) :=
    (fun i e => label (w.1 e) i,fun i e => label (w.2.1 e) i)
  have join_eq (w : W q m n) (hp : ∀ e, Stable (w.1 e)) (hr' : ∀ e, Stable (w.2.1 e)) :
      Connected (fun x y => Arc lroot rroot ls ld rs rd w.1 w.2.1 w.2.2 x y ∨
        Arc lroot rroot ls ld rs rd w.1 w.2.1 w.2.2 y x) ↔
        Connected (freeLink w.2.2) ∧
          Nat.card {a // ¬J ((vals w).1 a)}+Nat.card {b // ¬K ((vals w).2 b)}≤1 := by
    rw [lift_connected lroot rroot ls ld rs rd hl hr _ _ _ hp hr',linked_iff hq]
  let out (w : N) : Nice R × M := by
    obtain ⟨hp,hr',hR,hC⟩ := w.prop
    obtain ⟨hF,hM⟩ := (join_eq w.val hp hr').mp hC
    exact (⟨w.val.2.2,hR,hF⟩,⟨vals w.val,hM⟩)
  let back (v : Nice R × M) : N := by
    let w : W q m n := (fun e => perm (fun i => v.2.val.1 i e),
      fun e => perm (fun i => v.2.val.2 i e),v.1.val)
    have hP (e) : Stable (w.1 e) := fun _ => rfl
    have hR (e) : Stable (w.2.1 e) := fun _ => rfl
    have hE : vals w=v.2.val := by
      apply Prod.ext <;> funext i e <;> apply label_perm
    refine ⟨w,hP,hR,v.1.prop.1,(join_eq w hP hR).mpr ⟨v.1.prop.2,?_⟩⟩
    rw [hE]
    exact v.2.prop
  let Eqv : N ≃ (Nice R × M) :=
    { toFun := out
      invFun := back
      left_inv := fun w => by
        apply Subtype.ext
        apply Prod.ext
        · funext e
          exact (stable_label _ (w.prop.1 e)).symm
        · apply Prod.ext
          · funext e
            exact (stable_label _ (w.prop.2.1 e)).symm
          · rfl
      right_inv := fun v => by
        apply Prod.ext
        · apply Subtype.ext
          rfl
        · apply Subtype.ext
          apply Prod.ext <;> funext i e <;> apply label_perm }
  rw [card_collect]
  change Nat.card N=_
  rw [Nat.card_congr Eqv,Nat.card_prod,bridge_count hq R]
  have H := configs_count q J K
  dsimp only at H
  rw [count_bad ls ld lroot hl,count_bad rs rd rroot hr,
    count_good ls ld lroot hl,count_good rs rd rroot hr] at H
  have he : Nat.card M=gl^q*gr^q+q*bl*gl^(q-1)*gr^q+q*br*gl^q*gr^(q-1) := H
  rw [he]

end PEqualNP.Outside.L_lib_2380_aux

set_option maxHeartbeats 350000 in
theorem PEqualNP.Outside.L_lib_2380 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q leftN rightN m n : Nat), 2 ≤ q →
  ∀ (leftRoot : Fin leftN) (rightRoot : Fin rightN) (ls ld : Fin m → Fin leftN) (rs rd : Fin n → Fin rightN),
  (∀ x y, Relation.ReflTransGen (fun i j => ∃ e, (ls e = i ∧ ld e = j) ∨ (ls e = j ∧ ld e = i)) x y) →
  (∀ x y, Relation.ReflTransGen (fun i j => ∃ e, (rs e = i ∧ rd e = j) ∨ (rs e = j ∧ rd e = i)) x y) →
  ∀ R : Fin q → Fin q → Prop,
  let probe := fun (lft rgt : Equiv.Perm (Fin q)) (i j : Fin q) =>
    ∃ t : Fin q, rgt t = j ∧ (lft t = i ∨
      ∃ u : Fin q, u.val = (t.val+1) % q ∧ lft u = i)
  let cycles := (Finset.univ.filter (fun C : Finset (Fin q × Fin q) =>
    (∀ p ∈ C, R p.1 p.2) ∧ ∃ lft rgt : Equiv.Perm (Fin q),
      ∀ i j, (i,j) ∈ C ↔ probe lft rgt i j)).card
  let S := Fin q × Fin 2
  let Move := Equiv.Perm S
  let lifts := (Finset.univ.filter (fun w : (Fin m → Move) × (Fin n → Move) × Move =>
    let arc := fun (x y : (Fin leftN ⊕ Fin rightN) × S) =>
      (∃ e, x.1 = Sum.inl (ls e) ∧ y.1 = Sum.inl (ld e) ∧ w.1 e x.2 = y.2) ∨
      (∃ e, x.1 = Sum.inr (rs e) ∧ y.1 = Sum.inr (rd e) ∧ w.2.1 e x.2 = y.2) ∨
      (x.1 = Sum.inl leftRoot ∧ y.1 = Sum.inr rightRoot ∧ w.2.2 x.2 = y.2)
    (∀ e t, (w.1 e t).1 = t.1) ∧ (∀ e t, (w.2.1 e t).1 = t.1) ∧
    (∀ t, R t.1 (w.2.2 t).1) ∧
    ∀ x y, Relation.ReflTransGen (fun i j => arc i j ∨ arc j i) x y)).card
  let bl := 2^(leftN-1)
  let br := 2^(rightN-1)
  let gl := 2^m - bl
  let gr := 2^n - br
  lifts = cycles * 2^(2*q) * (gl^q * gr^q +
    q*bl*gl^(q-1)*gr^q + q*br*gl^q*gr^(q-1)) := by
  open PEqualNP.Outside.L_lib_2380_aux in
  dsimp only
  intro q nl nr m n hq lroot rroot ls ld rs rd hL hR R
  have h := @lift_count q nl nr m n hq lroot rroot ls ld rs rd hL hR R
  dsimp only at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply congrArg Finset.card
    ext w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_collect]
    exact Iff.rfl
  · apply congrArg (fun j : ℕ => j * 2^(2*q) * ((2^m-2^(nl-1))^q * (2^n-2^(nr-1))^q +
      q*2^(nl-1)*(2^m-2^(nl-1))^(q-1)*(2^n-2^(nr-1))^q +
      q*2^(nr-1)*(2^m-2^(nl-1))^q*(2^n-2^(nr-1))^(q-1)))
    apply congrArg Finset.card
    ext C
    simp only [cycles,mem_collect,Finset.mem_filter,Finset.mem_univ,true_and]
    exact Iff.rfl
