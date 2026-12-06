import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2060_aux

open Finset
open scoped BigOperators

abbrev P := Equiv.Perm (Fin 3)

def parity (p : P) : Bool := decide (¬ (
  (p 0 < p 1 ∧ p 1 < p 2) ∨ (p 1 < p 2 ∧ p 2 < p 0) ∨ (p 2 < p 0 ∧ p 0 < p 1)))

def rot (x : Fin 3) : P :=
  ⟨fun j => j+x,fun j => j-x,fun j => by simp,fun j => by simp⟩

def twist (b : Bool) : P := if b then Equiv.swap 0 1 else Equiv.refl _

def other (j : Fin 3) : P := Equiv.swap (j+1) (j+2)

def full (p q : P) : Prop := ∀ j, p j ≠ q j

def twisted (b : Bool) (p q : P) : Prop := full p ((twist b).trans q)

lemma parity_trans : ∀ p q : P, parity (p.trans q) = (parity p ^^ parity q) := by decide +kernel
lemma parity_rot : ∀ j : Fin 3, parity (rot j) = false := by decide +kernel
lemma parity_id : parity (Equiv.refl (Fin 3)) = false := by decide +kernel
lemma parity_other : ∀ j : Fin 3, parity (other j) = true := by decide +kernel
lemma parity_twist : ∀ b, parity (twist b) = b := by decide +kernel
lemma twist_twice : ∀ b j, twist b (twist b j) = j := by decide +kernel
lemma rot_ne : ∀ j : Fin 3, j ≠ rot 1 j ∧ j ≠ rot 2 j ∧ rot 1 j ≠ rot 2 j := by decide +kernel
lemma other_ne : ∀ j x : Fin 3, x ≠ j → x ≠ other j x := by decide +kernel
lemma full_parity : ∀ p q : P, full p q → parity p = parity q := by unfold full; decide +kernel
lemma parity_full : ∀ p q : P, parity p = parity q → p ≠ q → full p q := by unfold full; decide +kernel
lemma tri_positions : ∀ i j : Fin 3, i≠j → j=i+1 ∨ i=j+1 := by decide +kernel
lemma tri_pred : ∀ i : Fin 3, i-1≠i ∧ (i-1)+1=i ∧ i+1≠i ∧ (i+1)+1≠i := by decide +kernel
lemma cancel_bool : ∀ u v s : Bool, (u ^^ s) = (v ^^ s) → u=v := by decide +kernel
lemma adjust_bool : ∀ a b u v : Bool, (a ^^ b) = (u ^^ v) → (v ^^ (b ^^ (u ^^ false)))=(a ^^ false) := by
  decide +kernel

lemma twisted_parity (b : Bool) (p q : P) (h : twisted b p q) :
    parity p = (b ^^ parity q) := by
  have he := full_parity p _ h
  rwa [parity_trans,parity_twist] at he

def first {l : Nat} (hl : 0<l) : Fin l := ⟨0,hl⟩
def last {l : Nat} (hl : 0<l) : Fin l := ⟨l-1,by omega⟩
def next {l : Nat} (b : Fin l) (h : b.val+1<l) : Fin l := ⟨b.val+1,h⟩

def Track {l : Nat} (hl : 0<l) (u v : Bool) (cut : Fin l → Bool → Finset (Fin 3))
    (p : Fin l → Bool → Bool → P) : Prop :=
  twisted u (p (first hl) false false) (p (first hl) false true) ∧
  twisted v (p (last hl) true false) (p (last hl) true true) ∧
  (∀ b (h : b.val+1<l) s, full (p b true s) (p (next b h) false s)) ∧
  ∀ b s j, j∉cut b s → p b false s j ≠ p b true s j

lemma track_necessary {l : Nat} (hl : 0<l) (u v : Bool)
    (cut : Fin l → Bool → Finset (Fin 3)) (p : Fin l → Bool → Bool → P)
    (hp : Track hl u v cut p) (h : u≠v) :
    ∃ b s j, j∈cut b s := by
  by_contra hn
  have hclean (b s j) : j∉cut b s := fun hj => hn ⟨b,s,j,hj⟩
  have link (b s) : parity (p b true s) = parity (p b false s) :=
    (full_parity _ _ (fun j => hp.2.2.2 b s j (hclean b s j))).symm
  have H (s : Bool) : ∀ j (hj : j<l), parity (p ⟨j,hj⟩ false s)=parity (p (first hl) false s) := by
    intro j
    induction j with
    | zero => intro hj; rfl
    | succ j ih =>
      intro hj
      let b : Fin l := ⟨j,by omega⟩
      have he := full_parity _ _ (hp.2.2.1 b hj s)
      exact he.symm.trans ((link b s).trans (ih b.isLt))
  have e₀ : parity (p (last hl) true false) = parity (p (first hl) false false) :=
    (link _ _).trans (H false _ _)
  have e₁ : parity (p (last hl) true true) = parity (p (first hl) false true) :=
    (link _ _).trans (H true _ _)
  have hu := twisted_parity u _ _ hp.1
  have hv := twisted_parity v _ _ hp.2.1
  rw [e₀,e₁,hu] at hv
  exact h (cancel_bool _ _ _ hv)

def mark (pick : Option (Nat × Bool × Fin 3)) (s : Bool) (b : Nat) : Bool :=
  match pick with
  | none => false
  | some (j,t,_) => decide (s=t ∧ j<b)

def delta (pick : Option (Nat × Bool × Fin 3)) (s : Bool) (b : Nat) : P :=
  match pick with
  | none => rot 1
  | some (j,t,x) => if s=t ∧ b=j then other x else rot 1

def wire (pick : Option (Nat × Bool × Fin 3)) (s : Bool) : Nat → P
  | 0 => Equiv.refl _
  | b+1 => (rot 1).trans ((delta pick s b).trans (wire pick s b))

def out (pick : Option (Nat × Bool × Fin 3)) (s : Bool) (b : Nat) : P :=
  (delta pick s b).trans (wire pick s b)

lemma mark_zero (pick : Option (Nat × Bool × Fin 3)) (s : Bool) : mark pick s 0 = false := by
  cases pick with
  | none => rfl
  | some v => rcases v with ⟨j,t,x⟩; simp [mark]

lemma mark_step (pick : Option (Nat × Bool × Fin 3)) (s : Bool) (b : Nat) :
    (parity (delta pick s b) ^^ mark pick s b) = mark pick s (b+1) := by
  cases pick with
  | none => simp [delta,mark,parity_rot]
  | some v =>
    rcases v with ⟨j,t,x⟩
    by_cases h : s=t
    · subst t
      by_cases he : b=j
      · subst j; simp [delta,mark,parity_other]
      · have hh : j<b+1 ↔ j<b := by omega
        simp [delta,mark,he,hh,parity_rot]
    · simp [delta,mark,h,parity_rot]

lemma wire_parity (pick : Option (Nat × Bool × Fin 3)) (s : Bool) (b : Nat) :
    parity (wire pick s b) = mark pick s b := by
  induction b with
  | zero => rw [wire,parity_id,mark_zero]
  | succ b ih =>
    simp only [wire,parity_trans,parity_rot, Bool.false_xor,ih]
    exact mark_step pick s b

lemma out_parity (pick : Option (Nat × Bool × Fin 3)) (s : Bool) (b : Nat) :
    parity (out pick s b) = mark pick s (b+1) := by
  simp only [out,parity_trans,wire_parity]
  exact mark_step pick s b

def start_yes (u : Bool) (i : Fin 3) : P := (twist u).trans (rot i)
def init (u : Bool) (i : Fin 3) (s : Bool) : P := if s then start_yes u i else Equiv.refl _

def paint {l : Nat} (pick : Option (Nat × Bool × Fin 3)) (u : Bool) (i : Fin 3)
    (b : Fin l) (d s : Bool) : P :=
  (if d then out pick s b.val else wire pick s b.val).trans (init u i s)

lemma track_sufficient {l : Nat} (hl : 0<l) (u v : Bool) (cut : Fin l → Bool → Finset (Fin 3))
    (h : u≠v → ∃ b s j, j∈cut b s) :
    ∃ p, Track hl u v cut p := by
  classical
  let shape (pick : Option (Nat × Bool × Fin 3)) :=
    (∀ b s j, pick=some (b.val,s,j) → j∈cut b s) ∧
    (mark pick false l ^^ mark pick true l) = (u ^^ v)
  have hs : ∃ pick, shape pick := by
    by_cases hu : u=v
    · subst v
      exact ⟨none,by simp [shape,mark]⟩
    · obtain ⟨b,s,j,hj⟩ := h hu
      refine ⟨some (b.val,s,j),?_,?_⟩
      · intro c t x he
        have hh : (b.val,s,j) = (c.val,t,x) := Option.some.inj he
        have h₁ : b=c := Fin.ext (congrArg Prod.fst hh)
        have h₂ : s=t := congrArg (fun z : Nat × Bool × Fin 3 => z.2.1) hh
        have h₃ : j=x := congrArg (fun z : Nat × Bool × Fin 3 => z.2.2) hh
        exact h₁ ▸ h₂ ▸ h₃ ▸ hj
      · have hb := b.isLt
        cases s <;> cases u <;> cases v <;> simp_all [mark]
  obtain ⟨pick,hlink,hmark⟩ := hs
  have hstart (i : Fin 3) (hi : i=1 ∨ i=2) :
      twisted u (paint pick u i (first hl) false false) (paint pick u i (first hl) false true) := by
    intro j
    change j ≠ rot i (twist u (twist u j))
    rw [twist_twice]
    rcases hi with rfl | rfl
    · exact (rot_ne j).1
    · exact (rot_ne j).2.1
  have internal (i : Fin 3) (b : Fin l) (hb : b.val+1<l) (s : Bool) :
      full (paint pick u i b true s) (paint pick u i (next b hb) false s) := by
    intro j h₀
    change (init u i s) (out pick s b.val j) = (init u i s) (out pick s b.val (rot 1 j)) at h₀
    exact (rot_ne j).1 ((out pick s b.val).injective ((init u i s).injective h₀))
  have link (i : Fin 3) (b : Fin l) (s : Bool) (j : Fin 3) (hj : j∉cut b s) :
      paint pick u i b false s j ≠ paint pick u i b true s j := by
    intro he
    change (init u i s) (wire pick s b.val j) =
      (init u i s) (wire pick s b.val (delta pick s b.val j)) at he
    have hv := (wire pick s b.val).injective ((init u i s).injective he)
    cases hp : pick with
    | none => exact (rot_ne j).1 (by simpa only [hp,delta] using hv)
    | some z =>
      rcases z with ⟨p,t,x⟩
      by_cases hh : s=t ∧ b.val=p
      · have hh' : pick = some (b.val,s,x) := by rw [hp,hh.1,hh.2]
        have hx : x∈cut b s := hlink b s x hh'
        simp only [hp,delta,ite_eq_left hh] at hv
        exact other_ne x j (fun he' => hj (he'.symm ▸ hx)) hv
      · simp only [hp,delta,ite_eq_right hh] at hv
        exact (rot_ne j).1 hv
  let f := paint pick u 1 (last hl) true false
  let g (i : Fin 3) := (twist v).trans (paint pick u i (last hl) true true)
  have hF (i : Fin 3) : paint pick u i (last hl) true false = f := rfl
  have he (i : Fin 3) : parity (g i)=parity f := by
    change parity ((twist v).trans ((out pick true (l-1)).trans ((twist u).trans (rot i)))) =
      parity ((out pick false (l-1)).trans (Equiv.refl _))
    simp only [parity_trans,parity_twist,parity_rot,parity_id,out_parity]
    have hl' : l-1+1=l := by omega
    rw [hl']
    exact adjust_bool _ _ _ _ hmark
  have hne : g 1≠g 2 := by
    intro heq
    have hh := Equiv.congr_fun heq 0
    let x := twist u (out pick true (l-1) (twist v 0))
    change rot 1 x = rot 2 x at hh
    exact (rot_ne x).2.2 hh
  by_cases h₁ : f=g 1
  · have h₂ : f≠g 2 := fun h₂ => hne (h₁.symm.trans h₂)
    refine ⟨paint pick u 2,hstart 2 (Or.inr rfl),?_,internal 2,link 2⟩
    rw [hF 2]
    exact parity_full f (g 2) (he 2).symm h₂
  · exact ⟨paint pick u 1,hstart 1 (Or.inl rfl),parity_full f (g 1) (he 1).symm h₁,
      internal 1,link 1⟩

structure Node (m l t : Nat) where
  layer : Fin l
  side : Bool
  name : Fin m
  bit : Fin t
  bank : Bool
  slot : Fin 3
  deriving DecidableEq, Fintype

def pack {t : Nat} (k : Fin t) (s : Bool) (j : Fin 3) : Fin (6*t) :=
  ⟨6*k.val+(if s then 3 else 0)+j.val,by have hk := k.isLt; have hj := j.isLt; cases s <;> simp <;> omega⟩

def unpack {t : Nat} (a : Fin (6*t)) : Fin t × Bool × Fin 3 :=
  (⟨a.val/6,by have := a.isLt; omega⟩,decide (3≤a.val % 6),⟨a.val % 3,by omega⟩)

lemma unpack_pack {t : Nat} (k : Fin t) (s : Bool) (j : Fin 3) :
    unpack (pack k s j) = (k,s,j) := by
  have hj := j.isLt
  apply Prod.ext
  · apply Fin.ext
    cases s <;> simp [pack,unpack] <;> omega
  · apply Prod.ext
    · cases s <;> simp [pack,unpack] <;> omega
    · apply Fin.ext
      cases s <;> simp [pack,unpack] <;> omega

lemma pack_unpack {t : Nat} (a : Fin (6*t)) :
    pack (unpack a).1 (unpack a).2.1 (unpack a).2.2 = a := by
  apply Fin.ext
  simp only [pack,unpack,decide_eq_true_eq]
  split_ifs <;> omega

abbrev V (m l t : Nat) := Fin l × Bool × Fin m × Fin (6*t)

def index (m l t : Nat) : Node m l t ≃ V m l t :=
  ⟨fun x => (x.layer,x.side,x.name,pack x.bit x.bank x.slot),
    fun ⟨b,s,i,a⟩ => ⟨b,s,i,(unpack a).1,(unpack a).2.1,(unpack a).2.2⟩,
    by rintro ⟨b,s,i,k,d,j⟩; simp [unpack_pack],
    by rintro ⟨b,s,i,a⟩; simp [pack_unpack]⟩

lemma index_mk {m l t : Nat} (b : Fin l) (s : Bool) (i : Fin m) (k : Fin t) (a : Bool) (j : Fin 3) :
    index m l t ⟨b,s,i,k,a,j⟩ = (b,s,i,pack k a j) := rfl

lemma pack_bit {t : Nat} (k : Fin t) (s : Bool) (j : Fin 3) :
    (pack k s j).val/6=k.val := by
  exact congrArg (fun p : Fin t × Bool × Fin 3 => p.1.val) (unpack_pack k s j)

def around {m l t : Nat} (x : Node m l t) : Node m l t := {x with slot := x.slot+1}
def back {m l t : Nat} (x : Node m l t) : Node m l t := {x with slot := x.slot-1}

def changeBank {m l t : Nat} (w : Fin m → Fin t → Bool) (x : Node m l t) : Node m l t :=
  {x with bank := !x.bank, slot := twist (w x.name x.bit) x.slot}

def mate {m l t : Nat} (w : Fin m → Fin t → Bool) (x : Node m l t) : Node m l t :=
  if x.side then
    if h : x.layer.val+1<l then {x with layer := next x.layer h, side := false}
    else changeBank w x
  else
    if x.layer.val=0 then changeBank w x
    else {x with layer := ⟨x.layer.val-1,by have := x.layer.isLt; omega⟩, side := true}

def source {m l t : Nat} (x : Node m l t) : Bool :=
  if x.side then decide (x.layer.val+1<l) || !x.bank else (decide (x.layer.val=0) && !x.bank)

lemma mate_invol {m l t : Nat} (w : Fin m → Fin t → Bool) (x : Node m l t) :
    mate w (mate w x)=x := by
  rcases x with ⟨b,s,i,k,d,j⟩
  cases s
  · by_cases hb : b.val=0
    · simp only [mate, Bool.false_eq_true, ite_false, hb, ite_true, changeBank, Bool.not_not]
      rw [twist_twice]
    · have h₁ : b.val-1+1<l := by have := b.isLt; omega
      simp only [mate, Bool.false_eq_true, ite_false, hb, dite_eq_left,
        h₁, next, ite_true]
      have he : (⟨b.val-1+1,h₁⟩ : Fin l)=b := Fin.ext (by change b.val-1+1=b.val; omega)
      exact congrArg (fun c => (⟨c,false,i,k,d,j⟩ : Node m l t)) he
  · by_cases hb : b.val+1<l
    · have hz : b.val+1≠0 := by omega
      simp only [mate, ite_true, dite_eq_left hb, next, Bool.false_eq_true, ite_false, hz,
        show b.val+1-1=b.val by omega]
    · simp only [mate, ite_true, dite_eq_right hb, changeBank, Bool.not_not]
      rw [twist_twice]

lemma mate_flip_source {m l t : Nat} (w : Fin m → Fin t → Bool) (x : Node m l t) :
    source (mate w x)= !source x := by
  rcases x with ⟨b,s,i,k,d,j⟩
  cases s
  · by_cases hb : b.val=0
    · simp [source,mate,hb,changeBank]
    · have h₁ : b.val-1+1<l := by have := b.isLt; omega
      simp [source,mate,hb,h₁]
  · by_cases hb : b.val+1<l
    · simp [source,mate,hb,next]
    · simp [source,mate,hb,changeBank]

def frame {m l t : Nat} (x : Node m l t) := (x.side,x.bank)

lemma mate_frame {m l t : Nat} (w : Fin m → Fin t → Bool) (x : Node m l t) :
    frame (mate w x)≠frame x := by
  rcases x with ⟨b,s,i,k,d,j⟩
  cases s <;> cases d <;> simp [mate,frame,changeBank] <;> split_ifs <;> simp

lemma final_count {m l t : Nat} (w : Fin m → Fin t → Bool) :
    let C := (univ : Finset (Node m l t)).image (fun x => (x,around x))
    let M := ((univ : Finset (Node m l t)).filter (fun x => source x=true)).image (fun x => (x,mate w x))
    (C∪M).card=18*m*l*t ∧
    (∀ p ∈ C∪M, p.1≠p.2 ∧ (p.2,p.1)∉C∪M) ∧
    ∀ x, (((C∪M).filter (fun p => p.1=x ∨ p.2=x))).card=3 := by
  classical
  intro C M
  let S := (univ : Finset (Node m l t)).filter (fun x => source x=true)
  let N := (univ : Finset (Node m l t)).filter (fun x => source x=false)
  have memC (a b : Node m l t) : (a,b)∈C ↔ around a=b := by
    simp only [C,mem_image,mem_univ,true_and,Prod.mk.injEq]
    exact ⟨fun ⟨x,hx,he⟩ => hx ▸ he,fun h => ⟨a,rfl,h⟩⟩
  have memM (a b : Node m l t) : (a,b)∈M ↔ source a=true ∧ mate w a=b := by
    simp only [M,mem_image,mem_filter,mem_univ,true_and,Prod.mk.injEq]
    constructor
    · rintro ⟨x,hs,rfl,h⟩; exact ⟨hs,h⟩
    · rintro ⟨hs,h⟩; exact ⟨a,hs,rfl,h⟩
  have ally (x : Node m l t) : frame (around x)=frame x := rfl
  have sep : Disjoint C M := by
    apply disjoint_left.2
    rintro ⟨a,b⟩ ha hb
    exact (mate_frame w a) (by rw [(memM _ _).1 hb |>.2,← (memC _ _).1 ha]; exact rfl)
  have muniq (a b : Node m l t) (h : mate w a=b) : a≠b := by
    intro he
    exact (mate_frame w a) (by rw [h,he])
  have circ (a : Node m l t) :
      around a≠a ∧ around (around a)≠a ∧ back a≠a ∧ around (back a)=a := by
    have h := tri_pred a.slot
    refine ⟨fun e => h.2.2.1 (congrArg Node.slot e),fun e => h.2.2.2 (congrArg Node.slot e),
      fun e => h.1 (congrArg Node.slot e),?_⟩
    cases a
    simp only [around,back]
    congr 1
    exact h.2.1
  refine ⟨?_,?_,?_⟩
  · have hc : C.card=Fintype.card (Node m l t) := by
      change ((univ : Finset (Node m l t)).image (fun x => (x,around x))).card=_
      rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ]
    have hm : M.card=S.card := by
      exact card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
    have hS : S.card=N.card := by
      apply le_antisymm
      · apply card_le_card_of_injOn (mate w) _ (fun _ _ _ _ h => by
          simpa only [mate_invol] using congrArg (mate w) h)
        intro x hx
        exact mem_filter.2 ⟨mem_univ _,by rw [mate_flip_source w x,(mem_filter.1 hx).2]; decide⟩
      · apply card_le_card_of_injOn (mate w) _ (fun _ _ _ _ h => by
          simpa only [mate_invol] using congrArg (mate w) h)
        intro x hx
        exact mem_filter.2 ⟨mem_univ _,by rw [mate_flip_source w x,(mem_filter.1 hx).2]; decide⟩
    have hD : Disjoint S N := disjoint_left.2 (fun x hx hy => by
      have ha := (mem_filter.1 hx).2
      have hb := (mem_filter.1 hy).2
      simp_all)
    have hU : S∪N=univ := by
      ext x
      cases h : source x <;> simp [S,N,h]
    have hsum : S.card+N.card=Fintype.card (Node m l t) := by
      rw [← card_union_of_disjoint hD,hU,card_univ]
    have he : Fintype.card (Node m l t)=12*(m*l*t) := by
      rw [Fintype.card_congr (index m l t)]
      simp only [V,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
      ring
    rw [card_union_of_disjoint sep,hc,hm,he]
    rw [he] at hsum
    have hcost : 18*m*l*t=18*(m*l*t) := by ring
    omega
  · rintro ⟨a,b⟩ hr
    rcases mem_union.1 hr with hr | hr
    · have h := (memC a b).1 hr
      subst b
      refine ⟨Ne.symm (circ a).1,fun hh => ?_⟩
      rcases mem_union.1 hh with hh | hh
      · exact (circ a).2.1 ((memC _ _).1 hh)
      · exact (mate_frame w (around a)) (by rw [(memM _ _).1 hh |>.2,ally])
    · obtain ⟨hs,hb⟩ := (memM a b).1 hr
      subst b
      refine ⟨muniq a _ rfl,fun hh => ?_⟩
      rcases mem_union.1 hh with hh | hh
      · exact (mate_frame w a) (((memC _ _).1 hh ▸ ally (mate w a)).symm)
      · have := (memM _ _).1 hh |>.1
        rw [mate_flip_source w a,hs] at this
        contradiction
  · intro x
    let f (p : Node m l t × Node m l t) := p.1=x ∨ p.2=x
    have hC : (C.filter f).card=2 := by
      have he : C.filter f = {(x,around x),(back x,x)} := by
        ext p
        rcases p with ⟨a,b⟩
        simp only [mem_filter,memC,f,mem_insert,mem_singleton,Prod.mk.injEq]
        constructor
        · rintro ⟨h,he | he⟩
          · exact Or.inl ⟨he, h.symm.trans (congrArg around he)⟩
          · have back_around : back (around a)=a := by cases a; simp [around,back]
            exact Or.inr ⟨back_around.symm.trans (congrArg back (h.trans he)),he⟩
        · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
          · exact ⟨(congrArg around h₁).trans h₂.symm,Or.inl h₁⟩
          · exact ⟨(congrArg around h₁).trans ((circ x).2.2.2.trans h₂.symm),Or.inr h₂⟩
      rw [he,card_pair (fun h => (circ x).2.2.1 (congrArg Prod.fst h).symm)]
    have hM : (M.filter f).card=1 := by
      cases h : source x
      · have he : M.filter f = {(mate w x,x)} := by
          ext p
          rcases p with ⟨a,b⟩
          simp only [mem_filter,memM,f,mem_singleton,Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hs,hm⟩,he | he⟩
            · rw [he,h] at hs; contradiction
            · refine ⟨?_,he⟩
              have h' := congrArg (mate w) (hm.trans he)
              simpa only [mate_invol] using h'
          · rintro ⟨h₁,h₂⟩
            rw [h₁,h₂]
            exact ⟨⟨by rw [mate_flip_source,h]; decide,mate_invol w x⟩,Or.inr rfl⟩
        rw [he,card_singleton]
      · have he : M.filter f = {(x,mate w x)} := by
          ext p
          rcases p with ⟨a,b⟩
          simp only [mem_filter,memM,f,mem_singleton,Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hs,hm⟩,rfl | rfl⟩
            · exact ⟨rfl,hm.symm⟩
            · rw [← hm,mate_flip_source,hs] at h
              contradiction
          · rintro ⟨rfl,rfl⟩
            exact ⟨⟨h,rfl⟩,Or.inl rfl⟩
        rw [he,card_singleton]
    have hd : Disjoint (C.filter f) (M.filter f) := sep.mono (filter_subset ..) (filter_subset ..)
    change ((C∪M).filter f).card=3
    rw [filter_union,card_union_of_disjoint hd,hC,hM]

def graph {m l t : Nat} (w : Fin m → Fin t → Bool) : Finset (Node m l t × Node m l t) :=
  (univ.image (fun x => (x,around x))) ∪
    ((univ.filter (fun x => source x=true)).image (fun x => (x,mate w x)))

def edges {m l t : Nat} (w : Fin m → Fin t → Bool) : Finset (V m l t × V m l t) :=
  (graph w).map ((index m l t).prodCongr (index m l t)).toEmbedding

lemma edge_mem {m l t : Nat} (w : Fin m → Fin t → Bool) (u v : Node m l t) :
    (index m l t u,index m l t v)∈edges w ↔ (u,v)∈graph w := by
  exact mem_map' ((index m l t).prodCongr (index m l t)).toEmbedding (a:=(u,v)) (s:=graph w)

lemma edge_properties {m l t : Nat} (w : Fin m → Fin t → Bool) :
    (∀ p∈edges (l:=l) w,p.1≠p.2 ∧ (p.2,p.1)∉edges w) ∧
    (edges (l:=l) w).card=18*m*l*t ∧
    ∀ v : V m l t, ((edges w).filter (fun p => p.1=v ∨ p.2=v)).card=3 := by
  classical
  obtain ⟨hc,hs,hd⟩ := final_count (l:=l) w
  change (graph w).card=18*m*l*t at hc
  change ∀ p∈graph w,p.1≠p.2 ∧ (p.2,p.1)∉graph w at hs
  change ∀ x, ((graph w).filter (fun p => p.1=x ∨ p.2=x)).card=3 at hd
  let f := index m l t
  refine ⟨?_,by simpa only [edges,card_map] using hc,?_⟩
  · rintro ⟨u,v⟩ hp
    obtain ⟨x,rfl⟩ := f.surjective u
    obtain ⟨y,rfl⟩ := f.surjective v
    have he := hs _ ((edge_mem w x y).1 hp)
    exact ⟨fun he' => he.1 (f.injective he'),fun h => he.2 ((edge_mem w y x).1 h)⟩
  · intro v
    obtain ⟨x,rfl⟩ := f.surjective v
    have he : ((edges w).filter (fun p => p.1=f x ∨ p.2=f x)) =
        ((graph w).filter (fun p => p.1=x ∨ p.2=x)).map (f.prodCongr f).toEmbedding := by
      ext p
      obtain ⟨⟨a,b⟩,rfl⟩ := (f.prodCongr f).surjective p
      change (f a,f b)∈(edges w).filter _ ↔
        ((f.prodCongr f).toEmbedding (a,b))∈map _ _
      rw [mem_map',mem_filter,mem_filter,edge_mem]
      simp only [f.injective.eq_iff]
    rw [he,card_map,hd]

abbrev Input (m l : Nat) := Fin l → Equiv.Perm (Fin m)
abbrev Loss (m l t : Nat) := Fin l → Fin m → Finset (Fin (6*t))

def pref {m l : Nat} (π : Input m l) (h : Nat) (i : Fin m) : Fin m :=
  ((List.ofFn π).take h).foldl (fun (v : Fin m) (f : Equiv.Perm (Fin m)) => f v) i

def initial {m l : Nat} (π : Input m l) (h : Nat) : Equiv.Perm (Fin m) :=
  ((List.ofFn π).take h).foldl (fun g f => g.trans f) (Equiv.refl _)

lemma initial_eq {m l : Nat} (π : Input m l) (h : Nat) (i : Fin m) :
    initial π h i = pref π h i := by
  have he : ∀ (L : List (Equiv.Perm (Fin m))) (g : Equiv.Perm (Fin m)),
      (L.foldl (fun g f => g.trans f) g) i =
        L.foldl (fun x f => f x) (g i) := by
    intro L
    induction L with
    | nil => intro g; rfl
    | cons f L ih => intro g; exact ih (g.trans f)
  exact he _ _

lemma initial_step {m l : Nat} (π : Input m l) (b : Fin l) :
    initial π (b.val+1) = (initial π b.val).trans (π b) := by
  unfold initial
  rw [List.take_succ_eq_append_getElem (by simp),List.foldl_append]
  simp

lemma pref_step {m l : Nat} (π : Input m l) (b : Fin l) (i : Fin m) :
    pref π (b.val+1) i = π b (pref π b.val i) := by
  rw [← initial_eq, ← initial_eq, initial_step, Equiv.trans_apply]

def Fits {m l t : Nat} (E : Finset (V m l t × V m l t)) (π : Input m l) (D : Loss m l t) : Prop :=
  ∃ c : V m l t → Fin 3, (∀ p∈E,c p.1≠c p.2) ∧
    ∀ b i a, a∉D b i → c (b,false,i,a) ≠ c (b,true,π b i,a)

abbrev Palette (m l t : Nat) := Fin l → Bool → Fin m → Fin t → Bool → P

def colour {m l t : Nat} (p : Palette m l t) (x : Node m l t) : Fin 3 :=
  p x.layer x.side x.name x.bit x.bank x.slot

def Fixed {m l t : Nat} (hl : 0<l) (w : Fin m → Fin t → Bool) (p : Palette m l t) : Prop :=
  (∀ i k, twisted (w i k) (p (first hl) false i k false) (p (first hl) false i k true)) ∧
  (∀ i k, twisted (w i k) (p (last hl) true i k false) (p (last hl) true i k true)) ∧
  ∀ b (h : b.val+1<l) i k s, full (p b true i k s) (p (next b h) false i k s)

lemma fixed_iff {m l t : Nat} (hl : 0<l) (w : Fin m → Fin t → Bool) (p : Palette m l t) :
    (∀ x, source x=true → colour p x ≠ colour p (mate w x)) ↔ Fixed hl w p := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro i k j
      simpa [colour,source,mate,first,changeBank,twisted,full] using
        h ⟨first hl,false,i,k,false,j⟩ (by simp [source,first])
    · intro i k j
      have hn : (last hl).val+1=l := by simp [last]; omega
      simpa [colour,mate,source,hn,changeBank,twisted,full] using
        h ⟨last hl,true,i,k,false,j⟩ (by simp [source])
    · intro b hb i k s j
      simpa only [mate,ite_true,dite_eq_left hb,colour] using
        h ⟨b,true,i,k,s,j⟩ (by simp [source,hb])
  · rintro h ⟨b,s,i,k,d,j⟩ hs
    cases s
    · by_cases hb : b.val=0
      · have hd : d=false := by simpa [source,hb] using hs
        subst d
        have he : b=first hl := Fin.ext hb
        subst b
        simpa [colour,mate,first,changeBank] using h.1 i k j
      · simp [source,hb] at hs
    · by_cases hb : b.val+1<l
      · simpa only [mate,ite_true,dite_eq_left hb,colour] using h.2.2 b hb i k d j
      · have hd : d=false := by simpa [source,hb] using hs
        subst d
        have he : b=last hl := Fin.ext (by have := b.isLt; change b.val=l-1; omega)
        subst b
        simpa [colour,mate,hb,changeBank] using h.2.1 i k j

def Moving {m l t : Nat} (π : Input m l) (D : Loss m l t) (p : Palette m l t) : Prop :=
  ∀ b i k s j, pack k s j ∉ D b i → p b false i k s j ≠ p b true (π b i) k s j

lemma graph_palettes {m l t : Nat} (hl : 0<l) (w : Fin m → Fin t → Bool)
    (π : Input m l) (D : Loss m l t) :
    Fits (edges w) π D ↔ ∃ p : Palette m l t, Fixed hl w p ∧ Moving π D p := by
  classical
  let f := index m l t
  constructor
  · rintro ⟨c,hC,hM⟩
    let C := c ∘ f
    have H (x : Node m l t) : C x ≠ C (around x) :=
      hC _ ((edge_mem w x _).2 (mem_union.2 (Or.inl (mem_image_of_mem _ (mem_univ _)))))
    have inject (b : Fin l) (s : Bool) (i : Fin m) (k : Fin t) (u : Bool) :
        Function.Injective (fun j : Fin 3 => C ⟨b,s,i,k,u,j⟩) := by
      intro j j' h
      by_contra hn
      rcases tri_positions j j' hn with h₁ | h₁
      · subst j'
        exact H ⟨b,s,i,k,u,j⟩ h
      · subst j
        exact H ⟨b,s,i,k,u,j'⟩ h.symm
    let P' : Palette m l t := fun b s i k u => Equiv.ofBijective _ ⟨inject b s i k u,
      Finite.surjective_of_injective (inject b s i k u)⟩
    refine ⟨P',(fixed_iff hl w P').1 ?_,?_⟩
    · intro x hx
      change C x ≠ C (mate w x)
      exact hC _ ((edge_mem w x _).2 (mem_union.2 (Or.inr
        (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _,hx⟩)))))
    · intro b i k s j h
      exact hM b i (pack k s j) h
  · rintro ⟨p,hp,hm⟩
    let c := colour p ∘ f.symm
    refine ⟨c,?_,?_⟩
    · rintro ⟨u,v⟩ hu
      obtain ⟨x,rfl⟩ := f.surjective u
      obtain ⟨y,rfl⟩ := f.surjective v
      change colour p (f.symm (f x)) ≠ colour p (f.symm (f y))
      rw [f.symm_apply_apply, f.symm_apply_apply]
      have h := (edge_mem w x y).1 hu
      rcases mem_union.1 h with h | h
      · obtain ⟨z,_,hz⟩ := mem_image.1 h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
        exact fun he => (tri_pred z.slot).2.2.1 ((p z.layer z.side z.name z.bit z.bank).injective he.symm)
      · obtain ⟨z,hz,he⟩ := mem_image.1 h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact (fixed_iff hl w p).2 hp z (mem_filter.1 hz).2
    · intro b i a ha
      let k := (unpack a).1
      let s := (unpack a).2.1
      let j := (unpack a).2.2
      have H : pack k s j=a := pack_unpack a
      rw [← H] at ha ⊢
      change colour p (f.symm (f ⟨b,false,i,k,s,j⟩)) ≠ colour p (f.symm (f ⟨b,true,π b i,k,s,j⟩))
      rw [f.symm_apply_apply,f.symm_apply_apply]
      exact hm b i k s j ha

def cut {m l t : Nat} (π : Input m l) (D : Loss m l t) (i : Fin m) (k : Fin t) (b : Fin l) (s : Bool) :
    Finset (Fin 3) := univ.filter (fun j => pack k s j∈D b (pref π b.val i))

lemma cut_iff {m l t : Nat} (π : Input m l) (D : Loss m l t) (i : Fin m) (k : Fin t) :
    (∃ b s j, j∈cut π D i k b s) ↔
    ∃ b : Fin l, ∃ a∈D b (pref π b.val i), a.val/6=k.val := by
  constructor
  · rintro ⟨b,s,j,hj⟩
    exact ⟨b,pack k s j,(mem_filter.1 hj).2,pack_bit k s j⟩
  · rintro ⟨b,a,ha,hk⟩
    let s := (unpack a).2.1
    let j := (unpack a).2.2
    have he : (unpack a).1=k := Fin.ext hk
    have hp : pack k s j=a := by rw [← he]; exact pack_unpack a
    exact ⟨b,s,j,mem_filter.2 ⟨mem_univ _,hp.symm ▸ ha⟩⟩

def permits {m l t : Nat} (w : Fin m → Fin t → Bool) (π : Input m l) (D : Loss m l t) : Prop :=
  ∀ i k, w i k≠w (pref π l i) k →
    ∃ b : Fin l, ∃ a∈D b (pref π b.val i), a.val/6=k.val

def clock {l : Nat} (b : Fin l) (side : Bool) := b.val+if side then 1 else 0

lemma fits_permits {m l t : Nat} (hl : 0<l) (w : Fin m → Fin t → Bool)
    (π : Input m l) (D : Loss m l t) :
    Fits (edges w) π D ↔ permits w π D := by
  classical
  rw [graph_palettes hl w π D]
  have fl : clock (first hl) false=0 := rfl
  have lr : clock (last hl) true=l := by simp [last,clock]; omega
  have nxt (b : Fin l) (hb : b.val+1<l) : clock b true=clock (next b hb) false := rfl
  have p0 (i : Fin m) : pref π 0 i=i := rfl
  have q0 (i : Fin m) : (initial π 0).symm i=i := rfl
  constructor
  · rintro ⟨p,hp,hm⟩ i k he
    let r (b : Fin l) (d s : Bool) := p b d (pref π (clock b d) i) k s
    have HR : Track hl (w i k) (w (pref π l i) k) (cut π D i k) r := by
      refine ⟨?_,?_,?_,?_⟩
      · simpa only [r,fl,p0] using hp.1 i k
      · simpa only [r,lr] using hp.2.1 (pref π l i) k
      · intro b hb s
        simpa only [r,← nxt b hb] using hp.2.2 b hb (pref π (clock b true) i) k s
      · intro b s j hc
        have hn : pack k s j ∉ D b (pref π b.val i) := fun hh => hc (mem_filter.2 ⟨mem_univ _,hh⟩)
        simpa only [r,clock,ite_true, Bool.false_eq_true,ite_false,Nat.add_zero,pref_step] using
          hm b (pref π b.val i) k s j hn
    exact (cut_iff π D i k).1 (track_necessary hl _ _ _ r HR he)
  · intro h
    have HT : ∀ i k, ∃ r, Track hl (w i k) (w (pref π l i) k) (cut π D i k) r :=
      fun i k => track_sufficient hl _ _ _ (fun he => (cut_iff π D i k).2 (h i k he))
    choose r HR using HT
    let p : Palette m l t := fun b d i k s =>
      r ((initial π (clock b d)).symm i) k b d s
    refine ⟨p,⟨?_,?_,?_⟩,?_⟩
    · intro i k
      simpa only [p,fl,q0] using (HR i k).1
    · intro i k
      let a := (initial π l).symm i
      have he : pref π l a=i := (initial_eq π l a).symm.trans ((initial π l).apply_symm_apply _)
      simpa only [p,lr,he] using (HR a k).2.1
    · intro b hb i k s
      simpa only [p,← nxt b hb] using (HR ((initial π (clock b true)).symm i) k).2.2.1 b hb s
    · intro b i k s j hnot
      let a := (initial π b.val).symm i
      have he : pref π b.val a=i := (initial_eq π b.val a).symm.trans ((initial π b.val).apply_symm_apply _)
      have hi : (initial π (b.val+1)).symm (π b i)=a := by
        rw [initial_step, Equiv.symm_trans_apply,Equiv.symm_apply_apply]
      have hn : j ∉ cut π D a k b s := by simpa [cut,he] using hnot
      simpa only [p,clock,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero,hi] using
        (HR a k).2.2.2 b s j hn

def distance {m t : Nat} (w : Fin m → Fin t → Bool) (i j : Fin m) : Finset (Fin t) :=
  univ.filter (fun k => w i k≠w j k)

def ID {m l : Nat} (π : Input m l) : Prop := ∀ i, pref π l i=i

lemma permitted_budget {m l t : Nat} (w : Fin m → Fin t → Bool) (π : Input m l) (D : Loss m l t)
    (e : Fin l → Nat) (hd : ∀ b i, (D b i).card≤e b) (h : permits w π D) (i : Fin m) :
    (distance w i (pref π l i)).card ≤ ∑ b, e b := by
  let F (b : Fin l) := (D b (pref π b.val i)).image (fun a => (unpack a).1)
  have hs : distance w i (pref π l i) ⊆ univ.biUnion F := by
    intro k hk
    obtain ⟨b,a,ha,he⟩ := h i k (mem_filter.1 hk).2
    exact mem_biUnion.2 ⟨b,mem_univ _,mem_image.2 ⟨a,ha,Fin.ext he⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum
    (fun b _ => card_image_le.trans (hd b _))))

def once {m l : Nat} (i j : Fin m) (b : Fin l) : Equiv.Perm (Fin m) :=
  if b.val=0 then Equiv.swap i j else Equiv.refl _

lemma once_product {m l : Nat} (hl : 0<l) (i j a : Fin m) :
    pref (once (l:=l) i j) l a=Equiv.swap i j a := by
  have H : ∀ h, 0<h → h≤l → pref (once (l:=l) i j) h a=Equiv.swap i j a := by
    intro h
    induction h with
    | zero => omega
    | succ h ih =>
      intro hp hh
      let b : Fin l := ⟨h,by omega⟩
      change pref (once i j) (b.val+1) a=_
      rw [pref_step,once]
      by_cases he : h=0
      · have hz : b.val=0 := he
        rw [ite_eq_left hz,hz]
        rfl
      · have hz : b.val≠0 := he
        rw [ite_eq_right hz]
        exact ih (Nat.pos_of_ne_zero he) (by omega)
  exact H l hl le_rfl

lemma allocation {m l t : Nat} (w : Fin m → Fin t → Bool) (i j : Fin m)
    (e : Fin l → Nat) (hd : (distance w i j).card ≤ ∑ b, e b) :
    ∃ D : Loss m l t, (∀ b a, (D b a).card≤e b) ∧
      ∀ k∈distance w i j, ∃ b : Fin l, ∀ a : Fin m, pack k false 0∈D b a := by
  classical
  let K := ↥(distance w i j)
  let S := Σ b : Fin l, Fin (e b)
  have hs : Fintype.card K≤Fintype.card S := by simpa [K,S,Fintype.card_sigma] using hd
  let f := Fintype.equivFin K
  let g := Fintype.equivFin S
  let A (k : K) : S := g.symm (Fin.castLE hs (f k))
  have hi : Function.Injective A := by
    intro u v he
    have hh := g.symm.injective he
    apply f.injective
    apply Fin.ext
    exact congrArg (fun p : Fin (Fintype.card S) => p.val) hh
  let pool (b : Fin l) := (univ : Finset K).filter (fun k => (A k).1=b)
  let D (b : Fin l) (_ : Fin m) := (pool b).image (fun k => pack k.val false 0)
  refine ⟨D,?_,?_⟩
  · intro b a
    have hpool : (pool b).card≤e b := by
      let C := ↥(pool b)
      let S' (k : C) : Fin (e b) :=
        ((mem_filter.1 k.prop).2 : (A k.val).1=b) ▸ (A k.val).2
      have transport {a b : Fin l} (h : a=b) (x : Fin (e a)) :
          HEq (h ▸ x : Fin (e b)) x := by cases h; rfl
      have hA : Function.Injective S' := by
        intro k k' h
        apply Subtype.ext
        apply hi
        have hk : (A k.val).1=b := (mem_filter.1 k.prop).2
        have hk' : (A k'.val).1=b := (mem_filter.1 k'.prop).2
        apply Sigma.ext (hk.trans hk'.symm)
        have hh : HEq (S' k) (A k.val).2 := transport hk (A k.val).2
        have hh' : HEq (S' k') (A k'.val).2 := transport hk' (A k'.val).2
        exact hh.symm.trans (heq_of_eq h |>.trans hh')
      have hh := Fintype.card_le_of_injective S' hA
      simpa [C] using hh
    exact card_image_le.trans hpool
  · intro k hk
    let u : K := ⟨k,hk⟩
    exact ⟨(A u).1,fun _ => mem_image.2 ⟨u,mem_filter.2 ⟨mem_univ _,rfl⟩,rfl⟩⟩

lemma budget_iff {m l t : Nat} (hl : 0<l) (w : Fin m → Fin t → Bool) (e : Fin l → Nat) :
    (∀ (π : Input m l) (D : Loss m l t), (∀ b i, (D b i).card ≤ e b) →
      (permits w π D ↔ ID π)) ↔
    ∀ i j : Fin m, i≠j → (∑ b, e b)<(distance w i j).card := by
  constructor
  · intro h i j hne
    by_contra! hn
    obtain ⟨D,hD,ha⟩ := allocation w i j e hn
    let π := once (l:=l) i j
    have hp : permits w π D := by
      intro a k hk
      have he : pref π l a=Equiv.swap i j a := once_product hl i j a
      have hbit : k∈distance w i j := by
        apply mem_filter.2
        refine ⟨mem_univ _,?_⟩
        rw [he] at hk
        by_cases h₁ : a=i
        · subst a
          rwa [Equiv.swap_apply_left] at hk
        by_cases h₂ : a=j
        · subst a
          rw [Equiv.swap_apply_right] at hk
          exact hk.symm
        · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at hk
          exact (hk rfl).elim
      obtain ⟨b,hb⟩ := ha k hbit
      exact ⟨b,pack k false 0,hb _,pack_bit k false 0⟩
    have hid := (h π D hD).1 hp i
    rw [once_product hl i j i,Equiv.swap_apply_left] at hid
    exact hne hid.symm
  · intro h π D hD
    constructor
    · intro hp i
      by_contra hn
      exact (not_le_of_gt (h i (pref π l i) (Ne.symm hn))) (permitted_budget w π D e hD hp i)
    · intro hID i k hne
      rw [hID i] at hne
      exact (hne rfl).elim

end PEqualNP.Outside.L_lib_2060_aux

theorem PEqualNP.Outside.L_lib_2060 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m l t : Nat), 0 < l → 0 < t →
  let I := Fin m
  let B := Fin l
  let Q := Fin (6*t)
  let V := B × Bool × I × Q
  let Input := B → Equiv.Perm I
  let Loss := B → I → Finset Q
  let pref := fun (π : Input) (h : Nat) (i : I) =>
    ((List.ofFn π).take h).foldl (fun (v : I) (f : Equiv.Perm I) => f v) i
  let fits := fun (E : Finset (V × V)) (π : Input) (D : Loss) =>
    ∃ c : V → Fin 3, (∀ p ∈ E, c p.1 ≠ c p.2) ∧
      ∀ b i a, a ∉ D b i → c (b,false,i,a) ≠ c (b,true,π b i,a)
  ∀ w : I → Fin t → Bool,
    ∃ E : Finset (V × V),
      (∀ p ∈ E, p.1 ≠ p.2 ∧ (p.2,p.1) ∉ E) ∧
      E.card = 18*m*l*t ∧ (∀ v, (E.filter (fun p => p.1 = v ∨ p.2 = v)).card = 3) ∧
      (∀ (π : Input) (D : Loss), fits E π D ↔
        ∀ i k, w i k ≠ w (pref π l i) k →
          ∃ b : B, ∃ a ∈ D b (pref π b.val i), a.val / 6 = k.val) ∧
      (∀ e : B → Nat,
        (∀ (π : Input) (D : Loss), (∀ b i, (D b i).card ≤ e b) →
          (fits E π D ↔ ∀ i, pref π l i = i)) ↔
        ∀ i j : I, i ≠ j →
          Finset.univ.sum e < (Finset.univ.filter (fun k => w i k ≠ w j k)).card) := by
  intro m l t hl ht I B Q V Input Loss pref fits w
  let E := PEqualNP.Outside.L_lib_2060_aux.edges (l:=l) w
  obtain ⟨hs,hc,hd⟩ := PEqualNP.Outside.L_lib_2060_aux.edge_properties (l:=l) w
  refine ⟨E,hs,hc,?_,?_,?_⟩
  · intro v
    convert hd v using 2 <;> apply Finset.filter_congr_decidable
  · exact PEqualNP.Outside.L_lib_2060_aux.fits_permits hl w
  · intro e
    have he := PEqualNP.Outside.L_lib_2060_aux.budget_iff hl w e
    have hf (π : Input) (D : Loss) : fits E π D ↔ PEqualNP.Outside.L_lib_2060_aux.permits w π D :=
      PEqualNP.Outside.L_lib_2060_aux.fits_permits hl w π D
    simp_rw [hf]
    convert he using 4
    · rfl
    · unfold PEqualNP.Outside.L_lib_2060_aux.distance
      apply Iff.of_eq
      congr 2
      apply Finset.filter_congr_decidable
