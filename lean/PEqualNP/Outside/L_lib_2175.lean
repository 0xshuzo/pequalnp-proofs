import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2175_aux

open Finset
open scoped Classical

noncomputable section

abbrev C := Nat  →  Nat  →  Fin 3

def color (a : Int) : Fin 3 := ⟨(a % 3).toNat,by omega⟩

theorem color_val (a : Int) : ((color a).val : Int)=a % 3 := by
  change ((a % 3).toNat : Int)=a % 3
  omega

theorem color_eq (a b : Int) : color a=color b ↔ a % 3=b % 3 := by
  constructor
  · intro h
    rw [←color_val a,←color_val b,h]
  · intro h
    apply Fin.ext
    change (a % 3).toNat=(b % 3).toNat
    rw [h]

theorem color_affine (a : Nat) : (color a).val = a % 3 := by
  change ((a:Int) % 3).toNat=a % 3
  omega

def step (a b : Fin 3) := if (a.val+1)%3=b.val then (1:Int) else -1
def dx (f : C) (x y : Nat) := step (f x y) (f (x+1) y)
def dy (f : C) (x y : Nat) := step (f x y) (f x (y+1))

theorem step_cases (a b : Fin 3) : step a b=1 ∨ step a b=-1 := by unfold step; split <;> simp

theorem step_flip : ∀ a b : Fin 3, a≠b  →  step a b = -step b a := by decide +kernel

theorem step_two : ∀ a b c d : Fin 3,
    a≠b  →  b≠d  →  a≠c  →  c≠d  →  step a b + step b d=step a c + step c d := by decide +kernel

theorem fin_advance : ∀ a b : Fin 3, a≠b  →  color ((a.val:Int)+step a b)=b := by decide +kernel

theorem advance (a : Int) (b : Fin 3) (h : color a≠b) : color (a+step (color a) b)=b := by
  have e := fin_advance (color a) b h
  rw [color_val] at e
  let d := step (color a) b
  change color (a+d)=b
  exact ((color_eq _ _).mpr (show (a+d) % 3=(a % 3+d) % 3 by omega)).trans e

theorem step_pos (a : Int) : step (color a) (color (a+1))=1 := by
  unfold step
  have h := color_val a
  have e := color_val (a+1)
  rw [ite_eq_left (by omega)]

theorem step_neg (a : Int) : step (color a) (color (a-1))=-1 := by
  unfold step
  have h := color_val a
  have e := color_val (a-1)
  rw [ite_eq_right (by omega)]

theorem step_height {a b : Int} (h : b-a=1 ∨ b-a=-1) : step (color a) (color b)=b-a := by
  rcases h with h | h
  · rw [show b=a+1 by omega,step_pos]; omega
  · rw [show b=a-1 by omega,step_neg]; omega

theorem notequal {a b : Int} (h : b-a=1 ∨ b-a=-1 ∨ b-a=5) : color a≠color b := by
  intro e
  have e' := (color_eq _ _).mp e
  rcases h with h | h | h <;> omega

theorem square_step (f : C) (x y : Nat)
    (h : f x y ≠ f (x+1) y) (h' : f (x+1) y ≠ f (x+1) (y+1))
    (k : f x y ≠ f x (y+1)) (k' : f x (y+1) ≠ f (x+1) (y+1)) :
    dx f x y + dy f (x+1) y = dx f x (y+1) + dy f x y := by
  unfold dx dy
  rw [add_comm (step (f x (y+1)) _)]
  exact step_two _ _ _ _ h h' k k'

theorem strip (f : C) (a y k : Nat)
    (h : ∀ i < k, dx f (a+i) y + dy f (a+i+1) y =
      dx f (a+i) (y+1) + dy f (a+i) y) :
    (∑ i∈range k, dx f (a+i) y) + dy f (a+k) y =
      (∑ i∈range k, dx f (a+i) (y+1)) + dy f a y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have e := ih (fun i hi => h i (by omega))
    have h' := h k (by omega)
    simp only [Nat.succ_eq_add_one,←Nat.add_assoc] at *
    omega

def interior (l x : Nat) := 0 < x ∧ x ≤ l

structure Frame (l : Nat) (f : C) (K : Int) : Prop where
  positive : 0 < l
  west : ∀ y, interior l y  →  f 0 y=color (K+y)
  east : ∀ y, interior l y  →  f (l+1) y=color (K+(l+1:Nat)+y-2)
  south : ∀ x, interior l x  →  f x 0=color (K+x)
  north : ∀ x, interior l x  →  f x (l+1)=color (K+x+(l+1:Nat)-2)
  row : ∀ x y, x ≤ l  →  interior l y  →  f x y≠f (x+1) y
  col : ∀ x y, interior l x  →  y ≤ l  →  f x y≠f x (y+1)

namespace Frame

variable {l : Nat} {f : C} {K : Int} (H : Frame l f K)

include H

theorem xside {x : Nat} (hx : interior l x) (hh : x < l) : dx f x 0=1 := by
  unfold dx
  rw [H.south x hx,H.south (x+1) (by unfold interior; omega)]
  convert step_pos (K+x) using 2 <;> push_cast <;> ring

theorem yside {x y : Nat} (hx : x=0 ∨ x=l+1) (hy : interior l y) (hh : y < l) :
    dy f x y=1 := by
  rcases hx with rfl | rfl
  · unfold dy
    rw [H.west y hy,H.west (y+1) (by unfold interior; omega)]
    convert step_pos (K+y) using 2 <;> push_cast <;> ring
  · unfold dy
    rw [H.east y hy,H.east (y+1) (by unfold interior; omega)]
    convert step_pos (K+(l+1:Nat)+y-2) using 2 <;> push_cast <;> ring

theorem rowFirst :
    (∑ i∈range (l+1),dx f i 1)=(l:Int)-1 := by
  have hl := H.positive
  have h1 : interior l 1 := by unfold interior; omega
  have hL : interior l l := ⟨hl,le_rfl⟩
  have h := strip f 1 0 (l-1) (by
    intro i hi
    apply square_step
    · intro e
      have h' := H.xside (x:=1+i) (by unfold interior; omega) (by omega)
      exact notequal (a:=K+↑(1+i)) (b:=K+↑(1+i+1)) (by left; push_cast; ring)
        (by rw [H.south _ (by unfold interior; omega),H.south _ (by unfold interior; omega)] at e
            exact e)
    · exact H.col _ _ (by unfold interior; omega) (by omega)
    · exact H.col _ _ (by unfold interior; omega) (by omega)
    · exact H.row _ _ (by omega) h1)
  have hB : (∑ i∈range (l-1),dx f (1+i) 0)=(l:Int)-1 := by
    have hS (i : Nat) (hi : i∈range (l-1)) : dx f (1+i) 0=(1:Int) :=
      H.xside (by unfold interior; have := mem_range.mp hi; omega) (by have := mem_range.mp hi; omega)
    rw [Finset.sum_congr rfl hS]
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
    omega
  have westSouth : f 0 1=f 1 0 := by rw [H.west _ h1,H.south _ h1]
  have eW : dx f 0 1=dy f 1 0 := by
    unfold dx dy
    rw [westSouth]
  have eastSouth : f (l+1) 1=f l 0 := by
    rw [H.east _ h1,H.south _ hL]
    congr 1
    push_cast
    ring
  have eE : dx f l 1 = -dy f l 0 := by
    unfold dx dy
    rw [eastSouth]
    exact step_flip _ _ (Ne.symm (H.col l 0 hL (by omega)))
  have e : 1+(l-1)=l := by omega
  rw [hB,e] at h
  have hT : (∑ i∈range (l-1),dx f (1+i) 1)=(l:Int)-1+dy f l 0-dy f 1 0 := by
    linarith only [h]
  have decomp : (∑ i∈range l, dx f i 1) =
      (∑ i∈range (l-1), dx f (1+i) 1)+dx f 0 1 := by
    have hd := Finset.sum_range_succ' (fun i => dx f i 1) (l-1)
    rw [show l-1+1=l by omega] at hd
    simpa only [Nat.add_comm 1] using hd
  calc
    (∑ i∈range (l+1),dx f i 1) = (∑ i∈range l,dx f i 1)+dx f l 1 :=
      Finset.sum_range_succ (fun i => dx f i 1) l
    _ = ((∑ i∈range (l-1), dx f (1+i) 1)+dx f 0 1)+dx f l 1 :=
      congrArg (fun t : Int => t+dx f l 1) decomp
    _ = (l:Int)-1 := by rw [eW,eE,hT]; ring

theorem rowSum (y : Nat) (hy : interior l y) :
    (∑ i∈range (l+1),dx f i y)=(l:Int)-1 := by
  induction y with
  | zero => exact False.elim (Nat.lt_irrefl _ hy.1)
  | succ y ih =>
    by_cases h : y=0
    · subst y
      exact H.rowFirst
    have hy' : interior l y := ⟨by omega,Nat.le_of_lt hy.2⟩
    have hv (x : Nat) (hx : x ≤ l+1) : f x y≠f x (y+1) := by
      by_cases hi : interior l x
      · exact H.col _ _ hi hy'.2
      if hz : x=0 then
        subst x
        rw [H.west _ hy',H.west _ hy]
        exact notequal (by left; push_cast; ring)
      else
        have he : x=l+1 := by unfold interior at hi; omega
        subst x
        rw [H.east _ hy',H.east _ hy]
        exact notequal (by left; push_cast; ring)
    have e := strip f 0 y (l+1) (by
      intro i hi
      simp only [Nat.zero_add]
      exact square_step _ _ _ (H.row _ _ (by omega) hy') (hv _ (by omega))
        (hv _ (by omega)) (H.row _ _ (by omega) hy))
    simp only [Nat.zero_add,H.yside (Or.inl rfl) hy' hy.2,H.yside (Or.inr rfl) hy' hy.2] at e
    have he := ih hy'
    omega

omit H

def down (f : C) (y x : Nat) := ∑ i∈range x, (if dx f i y = -1 then (1:Nat) else 0)

theorem down_mono (f : C) (y : Nat) : Monotone (down f y) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)

theorem sum_prefix (f : C) (y x : Nat) :
    (∑ i∈range x,dx f i y)=(x:Int)-2*(down f y x:Int) := by
  induction x with
  | zero => simp [down]
  | succ x ih =>
    rw [Finset.sum_range_succ,ih]
    unfold down
    rw [Finset.sum_range_succ]
    obtain h | h := step_cases (f x y) (f (x+1) y)
    · change dx f x y=1 at h
      rw [h]
      norm_num
      push_cast
      ring
    · change dx f x y=-1 at h
      rw [h]
      norm_num
      push_cast
      ring

include H

theorem down_one {y : Nat} (hy : interior l y) : down f y (l+1)=1 := by
  have h := H.rowSum y hy
  rw [sum_prefix] at h
  omega

theorem down_le {x y : Nat} (hy : interior l y) (hx : x ≤ l+1) :
    down f y x ≤ 1 := (down_mono f y hx).trans (H.down_one hy).le

theorem row_value {y : Nat} (hy : interior l y) (x : Nat) (hx : x ≤ l+1) :
    f x y=color (K+x+y-2*(down f y x:Int)) := by
  have e : f x y=color (K+y+∑ i∈range x,dx f i y) := by
    induction x with
    | zero => simpa using H.west y hy
    | succ x ih =>
      let a := K+y+∑ i∈range x,dx f i y
      have he : f x y=color a := ih (by omega)
      have hv : color a≠f (x+1) y := he ▸ H.row x y (by omega) hy
      have h := advance a (f (x+1) y) hv
      rw [←he] at h
      simpa only [a,dx,Finset.sum_range_succ,Int.add_assoc] using h.symm
  rw [e,sum_prefix]
  congr 1
  ring

theorem down_adj {x y : Nat} (hx : interior l x) (hy : interior l y) (hy' : y < l) :
    down f y x ≤ down f (y+1) x := by
  have hy'' : interior l (y+1) := ⟨by omega,by omega⟩
  have a := H.down_le hy (show x ≤ l+1 by have := hx.2; omega)
  have b := H.down_le hy'' (show x ≤ l+1 by have := hx.2; omega)
  by_contra hn
  have hA : down f y x=1 := by omega
  have hB : down f (y+1) x=0 := by omega
  have e₁ := H.row_value hy x (show x ≤ l+1 by have := hx.2; omega)
  have e₂ := H.row_value hy'' x (show x ≤ l+1 by have := hx.2; omega)
  rw [hA] at e₁
  rw [hB] at e₂
  apply H.col x y hx hy.2
  rw [e₁,e₂,color_eq]
  push_cast
  omega

end Frame

abbrev Code (l : Nat) := {d : Fin l  →  Fin (l+1) // Antitone d}

def chosen (l : Nat) : Finset (Finset (Fin (2*l))) := (Finset.univ : Finset (Fin (2*l))).powersetCard l

def numbered {l : Nat} (d : Code l) (i : Fin l) : Fin (2*l) :=
  ⟨l-(d.val i).val+i.val,by have ha := i.isLt; omega⟩

theorem numbered_strict {l : Nat} (d : Code l) : StrictMono (numbered d) := by
  intro i j hij
  have h : (d.val j).val ≤ (d.val i).val := d.property hij.le
  have h' : i.val < j.val := hij
  change l-(d.val i).val+i.val < l-(d.val j).val+j.val
  omega

theorem nat_gap {l : Nat} (g : Fin l  →  Nat) (hs : StrictMono g) {i j : Fin l} (h : i ≤ j) :
    g i+(j.val-i.val) ≤ g j := by
  have hi : ∀ u : Nat, (hq : u < l)  →  i.val ≤ u  →  g i+(u-i.val) ≤ g ⟨u,hq⟩ := by
    intro u
    induction u with
    | zero =>
      intro hu ho
      have e : i.val=0 := by omega
      have eq : i=⟨0,hu⟩ := Fin.ext e
      rw [eq]
      simp
    | succ u ihu =>
      intro hu hL
      by_cases he : i.val=u+1
      · have eq : i=⟨u+1,hu⟩ := Fin.ext he
        rw [eq]
        simp
      · have ht : u < l := by omega
        have e := ihu ht (by omega)
        have a := hs (show (⟨u,ht⟩ : Fin l) < ⟨u+1,hu⟩ from Nat.lt_succ_self u)
        omega
  exact hi j.val j.isLt h

def encoded {l : Nat} (d : Code l) : {S : Finset (Fin (2*l)) // S ∈ chosen l} :=
  ⟨Finset.univ.image (numbered d),by
    simp [chosen,Finset.card_image_of_injective _ (numbered_strict d).injective]⟩

def orderNum {l : Nat} (S : {S : Finset (Fin (2*l)) // S ∈ chosen l}) : Fin l ↪o Fin (2*l) :=
  S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2

theorem order_lo {l : Nat} (S : {S : Finset (Fin (2*l)) // S ∈ chosen l}) (i : Fin l) :
    i.val ≤ (orderNum S i).val := by
  let z : Fin l := ⟨0,by have := i.isLt; omega⟩
  have h : z  ≤  i := Nat.zero_le _
  have e := nat_gap (fun k => (orderNum S k).val) (orderNum S).strictMono h
  change (orderNum S z).val+(i.val-0) ≤ (orderNum S i).val at e
  omega

theorem order_hi {l : Nat} (S : {S : Finset (Fin (2*l)) // S ∈ chosen l}) (i : Fin l) :
    (orderNum S i).val-i.val ≤ l := by
  have hj : l-1 < l := by have := i.isLt; omega
  let j : Fin l := ⟨l-1,hj⟩
  have h : i ≤ j := by change i.val ≤ l-1; have := i.isLt; omega
  have e := nat_gap (fun k => (orderNum S k).val) (orderNum S).strictMono h
  have hB := (orderNum S j).isLt
  change (orderNum S i).val+(l-1-i.val) ≤ (orderNum S j).val at e
  omega

def decoded {l : Nat} (S : {S : Finset (Fin (2*l)) // S ∈ chosen l}) : Code l :=
  ⟨fun i => ⟨l-((orderNum S i).val-i.val),by omega⟩,by
    intro i j h
    have ho := order_lo S i
    have hi := nat_gap (fun k => (orderNum S k).val) (orderNum S).strictMono h
    have h' : i.val ≤ j.val := h
    change l-((orderNum S j).val-j.val) ≤ l-((orderNum S i).val-i.val)
    omega⟩

def code_equiv (l : Nat) : Code l ≃ {S : Finset (Fin (2*l)) // S ∈ chosen l} where
  toFun := encoded
  invFun := decoded
  left_inv d := by
    have e : numbered d = orderNum (encoded d) := Finset.orderEmbOfFin_unique _
      (fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) (numbered_strict d)
    apply Subtype.ext
    funext i
    apply Fin.ext
    change l-((orderNum (encoded d) i).val-i.val)=(d.val i).val
    rw [←e]
    change l-((l-(d.val i).val+i.val)-i.val)=(d.val i).val
    have := (d.val i).isLt
    omega
  right_inv S := by
    have e : numbered (decoded S) = orderNum S := by
      funext i
      apply Fin.ext
      have lo := order_lo S i
      have hi := order_hi S i
      change l-(l-((orderNum S i).val-i.val))+i.val=(orderNum S i).val
      omega
    apply Subtype.ext
    change Finset.univ.image (numbered (decoded S))=S.val
    rw [e]
    exact Finset.image_orderEmbOfFin_univ _ _

theorem card_code (l : Nat) : Fintype.card (Code l)=Nat.choose (2*l) l := by
  rw [Fintype.card_congr (code_equiv l),Fintype.card_coe]
  simp [chosen,Finset.card_powersetCard]

def profile {l : Nat} (d : Code l) (x y : Nat) : Nat :=
  if h : interior l y then
    if x=0 then 0 else if x=l+1 then 1 else
      if (d.val ⟨y-1,by have := h.1; have := h.2; omega⟩).val < x then 1 else 0
  else if y=0 then 0 else 1

theorem profile_le {l : Nat} (d : Code l) (x y : Nat) : profile d x y ≤ 1 := by
  unfold profile
  split <;> (repeat' split) <;> omega

theorem profile_in {l : Nat} (d : Code l) {x y : Nat} (hx : interior l x) (hy : interior l y) :
    profile d x y=if (d.val ⟨y-1,by have := hy.1; have := hy.2; omega⟩).val < x then 1 else 0 := by
  unfold profile
  rw [dite_eq_left hy,ite_eq_right (by have := hx.1; omega),ite_eq_right (by have := hx.2; omega)]

theorem profile_x {l : Nat} (d : Code l) {x y : Nat} (hx : x ≤ l) (hy : interior l y) :
    profile d x y ≤ profile d (x+1) y := by
  by_cases h : x=0
  · subst x
    simp [profile,hy]
  by_cases h' : x=l
  · subst x
    exact (profile_le d l y).trans (by simp [profile,hy])
  have hX : interior l x := ⟨by omega,hx⟩
  have hY : interior l (x+1) := ⟨by omega,by omega⟩
  rw [profile_in d hX hy,profile_in d hY hy]
  split <;> split <;> omega

theorem profile_y {l : Nat} (d : Code l) {x y : Nat} (hx : interior l x) (hy : y ≤ l) :
    profile d x y ≤ profile d x (y+1) := by
  by_cases h : y=0
  · subst y
    simp [profile,interior]
  by_cases h' : y=l
  · subst y
    exact (profile_le d x l).trans (by simp [profile,interior])
  have hX : interior l y := ⟨by omega,hy⟩
  have hY : interior l (y+1) := ⟨by omega,by omega⟩
  rw [profile_in d hx hX,profile_in d hx hY]
  have e : (d.val ⟨y+1-1,by omega⟩).val  ≤  (d.val ⟨y-1,by omega⟩).val :=
    d.property (by change y-1 ≤ y+1-1; omega)
  split <;> split <;> omega

def conCode (l : Nat) (a : Fin (l+1)) : Code l := ⟨fun _ => a,fun _ _ _ => le_rfl⟩

def siteCode {l : Nat} (y : Fin l) (u : Fin (l+1)) : Code l :=
  ⟨fun i => if i < y then Fin.last l else if y < i then 0 else u,by
    intro i j h
    dsimp only
    by_cases hi : i < y
    · rw [ite_eq_left hi]
      exact Fin.le_last _
    · by_cases hj : y < j
      · rw [ite_eq_right (not_lt_of_ge hj.le),ite_eq_left hj]
        exact Fin.zero_le _
      · have hh : i=y := le_antisymm (h.trans (le_of_not_gt hj)) (le_of_not_gt hi)
        have he : j=y := le_antisymm (le_of_not_gt hj) (hh ▸ h)
        rw [hh,he]⟩

namespace Frame

variable {l : Nat} {f : C} {K : Int} (H : Frame l f K)

def downs (f : C) (y n : Nat) := (range n).filter (fun i => dx f i y = -1)

theorem down_card (f : C) (y n : Nat) : (downs f y n).card=down f y n := by
  simp [downs,down]

include H

theorem unique_down {y : Nat} (hy : interior l y) :
    ∃ e : Fin (l+1), downs f y (l+1)={e.val} := by
  have h : (downs f y (l+1)).card=1 := (down_card f y _).trans (H.down_one hy)
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
  have h' : i∈downs f y (l+1) := by rw [hi]; simp
  exact ⟨⟨i,Finset.mem_range.mp (Finset.mem_filter.mp h').1⟩,hi⟩

def edgeDown (i : Fin l) : Fin (l+1) :=
  Classical.choose (H.unique_down (y:=i.val+1) ⟨by omega,i.isLt⟩)

theorem down_calc (i : Fin l) (x : Nat) (hx : x ≤ l+1) :
    down f (i.val+1) x = if (H.edgeDown i).val < x then 1 else 0 := by
  have eq := Classical.choose_spec (H.unique_down (y:=i.val+1) ⟨by omega,i.isLt⟩)
  change downs f (i.val+1) (l+1) = {(H.edgeDown i).val} at eq
  have key : downs f (i.val+1) x = if (H.edgeDown i).val < x then {(H.edgeDown i).val} else ∅ := by
    ext v
    have ht (hv : v < x) : dx f v (i.val+1) = -1 ↔ v=(H.edgeDown i).val := by
      have e : v ∈ downs f (i.val+1) (l+1) ↔ v=(H.edgeDown i).val := by rw [eq,Finset.mem_singleton]
      simpa only [downs,Finset.mem_filter,Finset.mem_range,show v < l+1 by omega,true_and] using e
    by_cases he : (H.edgeDown i).val < x
    · rw [ite_eq_left he,Finset.mem_singleton]
      change (v∈(range x).filter _) ↔ _
      rw [Finset.mem_filter,Finset.mem_range]
      exact ⟨fun h => (ht h.1).mp h.2,fun h => ⟨h.symm ▸ he,(ht (h.symm ▸ he)).mpr h⟩⟩
    · rw [ite_eq_right he]
      constructor
      · intro h
        obtain ⟨hv,h⟩ := Finset.mem_filter.mp h
        have hv' := Finset.mem_range.mp hv
        have e := (ht hv').mp h
        exact (he (e ▸ hv')).elim
      · intro h
        exact (Finset.notMem_empty _ h).elim
  rw [←down_card,key]
  split <;> simp

theorem down_col {x y z : Nat} (hx : interior l x) (hy : interior l y) (hz : z ≤ l) (hyz : y ≤ z) :
    down f y x ≤ down f z x := by
  induction z with
  | zero => exact False.elim (by have := hy.1; omega)
  | succ z ih =>
    by_cases he : y=z+1
    · simp [he]
    · have hl : y ≤ z := by omega
      exact (ih (by omega) hl).trans (H.down_adj hx ⟨by have := hy.1; omega,by omega⟩ (by omega))

theorem edge_anti : Antitone H.edgeDown := by
  intro i j hij
  have hi : i.val ≤ j.val := hij
  by_contra hn
  let x := (H.edgeDown i).val+1
  have hj := (H.edgeDown j).isLt
  have hn' : (H.edgeDown i).val < (H.edgeDown j).val := Nat.lt_of_not_ge hn
  have hx : interior l x := ⟨by unfold x; omega,by unfold x; omega⟩
  have h := H.down_col hx (y:=i.val+1) (z:=j.val+1) ⟨by omega,i.isLt⟩ j.isLt (by omega)
  rw [H.down_calc i x (by have := hx.2; omega),H.down_calc j x (by have := hx.2; omega),
    ite_eq_left (show (H.edgeDown i).val < x by unfold x; omega),
    ite_eq_right (show ¬ (H.edgeDown j).val < x by unfold x; omega)] at h
  omega

def label : Code l := ⟨H.edgeDown,H.edge_anti⟩

theorem label_value (x y : Fin l) :
    f (x.val+1) (y.val+1) =
      color (K+(x.val+1:Nat)+(y.val+1:Nat)-2*(if (H.label.val y).val < x.val+1 then 1 else 0)) := by
  rw [H.row_value (y:=y.val+1) ⟨by omega,y.isLt⟩ (x.val+1) (by have := x.isLt; omega),
    H.down_calc y (x.val+1) (by have := x.isLt; omega)]
  change color (K+↑(x.val+1)+↑(y.val+1)-2*↑(if (H.edgeDown y).val < x.val+1 then (1:Nat) else 0)) =
    color (K+↑(x.val+1)+↑(y.val+1)-2*(if (H.edgeDown y).val < x.val+1 then (1:Int) else 0))
  split <;> simp_all

end Frame

structure Mesh where
  s : Nat
  b : Nat
  hs : 2  ≤  s
  hb : 0 < b

namespace Mesh

variable (M : Mesh)

def p := M.b+3
def l := M.b+1
def D := M.s*M.p+M.b
def q (x : Nat) := x/M.p
def r (x : Nat) := x % M.p
def band (x : Nat) := M.r x ≤ M.b
def inner (x : Nat) := 0 < M.q x ∧ M.q x < M.s
def border (x : Nat) := x ≤ M.b ∨ M.s*M.p ≤ x
def V (x y : Nat) := x ≤ M.D ∧ y ≤ M.D ∧ (M.band x ∨ M.band y)
def J (x y : Nat) := M.V x y ∧ M.band x ∧ M.band y ∧ ¬M.border x ∧ ¬M.border y
def proper (f : C) := ∀ x y, M.V x y  → 
  (M.V (x+1) y  →  f x y≠f (x+1) y) ∧ (M.V x (y+1)  →  f x y≠f x (y+1))

abbrev Cell (M : Mesh) := Fin (M.s-1) × Fin (M.s-1)

def k (i : Fin (M.s-1)) := i.val+1
def orig (i : Fin (M.s-1)) := M.k i*M.p-1
def bias (a b : Nat) : Int := if (a+b)%2=0 then 0 else 2
def sh (x y : Nat) : Int := if M.inner y then
    if M.r x=M.b+1 then bias (M.q x) (M.q y)-2 else bias (M.q x+1) (M.q y)
  else 0
def shift (x y : Nat) := if M.band x then (if M.band y then 0 else M.sh y x)
    else if M.band y then M.sh x y else 0
def height (x y : Nat) : Int := (x:Int)+y+M.shift x y
def ref (x y : Nat) := color (M.height x y)

theorem ppos : 0 < M.p := by unfold p; omega
theorem decomp (x : Nat) : x=M.q x*M.p+M.r x := by
  unfold q r
  simpa [Nat.add_comm,Nat.mul_comm] using (Nat.mod_add_div x M.p).symm

theorem rem_le (x : Nat) : M.r x ≤ M.b+2 := by
  have h := Nat.mod_lt x M.ppos
  unfold r p at *
  omega

theorem coord (a r : Nat) (h : r < M.p) :
    M.q (a*M.p+r)=a ∧ M.r (a*M.p+r)=r := by
  unfold q Mesh.r
  rw [Nat.mul_comm a M.p,Nat.mul_add_div M.ppos,Nat.div_eq_of_lt h]
  simp [Nat.add_mod,Nat.mod_eq_of_lt h]

theorem move_inside (x : Nat) (h : M.r x < M.b+2) :
    M.q (x+1)=M.q x ∧ M.r (x+1)=M.r x+1 := by
  have he := M.coord (M.q x) (M.r x+1) (by unfold p; omega)
  rwa [←Nat.add_assoc,←M.decomp x] at he

theorem move_cross (x : Nat) (h : M.r x=M.b+2) :
    M.q (x+1)=M.q x+1 ∧ M.r (x+1)=0 := by
  have e : x+1=(M.q x+1)*M.p+0 := by
    conv_lhs => rw [M.decomp x]
    rw [Nat.add_mul,h]
    unfold p
    omega
  rw [e]
  exact M.coord _ _ M.ppos

theorem no_border {x : Nat} (hx : M.band x) : (¬M.border x) ↔ M.inner x := by
  have hd := M.decomp x
  have hr : M.r x ≤ M.b := hx
  unfold border inner
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    by_cases hz : M.q x=0
    · rw [hz,zero_mul,zero_add] at hd
      exact h (Or.inl (hd ▸ hr))
    · have hQ : M.s ≤ M.q x := by omega
      have hb := Nat.mul_le_mul_right M.p hQ
      exact h (Or.inr (by omega))
  · rintro ⟨h₀,h₁⟩ (hl | hl)
    · have he : 1*M.p ≤ M.q x*M.p := Nat.mul_le_mul_right M.p h₀
      rw [one_mul] at he
      unfold p at *
      omega
    · have he : (M.q x+1)*M.p ≤ M.s*M.p := Nat.mul_le_mul_right M.p h₁
      rw [Nat.add_mul,one_mul] at he
      unfold p at *
      omega

theorem bias_cases (a b : Nat) : bias a b=0 ∨ bias a b=2 := by unfold bias; split <;> simp
theorem bias_symm (a b : Nat) : bias a b=bias b a := by simp [bias,Nat.add_comm]
theorem bias_next (a b : Nat) : bias (a+1) b=2-bias a b := by
  unfold bias
  split <;> split <;> omega

theorem shift_ref {x y : Nat} (h : M.V x y)
    (hr : M.border x ∨ M.border y ∨ M.band x ∧ M.band y) : M.shift x y=0 := by
  by_cases hx : M.band x <;> by_cases hy : M.band y
  · simp [shift,hx,hy]
  · have hk := M.rem_le y
    have hRy : M.b < M.r y := Nat.lt_of_not_ge hy
    have hd := M.decomp y
    have sy : ¬ M.border y := by
      intro e
      rcases e with e | e
      · omega
      · have hQ : M.s ≤ M.q y := (Nat.le_div_iff_mul_le M.ppos).mpr e
        have ha := Nat.mul_le_mul_right M.p hQ
        unfold V D at h
        omega
    rcases hr with hr | hr | hr
    · have hn : ¬M.inner x := fun e => ((M.no_border hx).mpr e) hr
      simp [shift,hx,hy,sh,hn]
    · exact False.elim (sy hr)
    · exact False.elim (hy hr.2)
  · have hk := M.rem_le x
    have hRx : M.b < M.r x := Nat.lt_of_not_ge hx
    have hd := M.decomp x
    have sx : ¬ M.border x := by
      intro e
      rcases e with e | e
      · omega
      · have hQ : M.s ≤ M.q x := (Nat.le_div_iff_mul_le M.ppos).mpr e
        have ha := Nat.mul_le_mul_right M.p hQ
        unfold V D at h
        omega
    rcases hr with hr | hr | hr
    · exact False.elim (sx hr)
    · have hn : ¬M.inner y := fun e => ((M.no_border hy).mpr e) hr
      simp [shift,hx,hy,sh,hn]
    · exact False.elim (hx hr.1)
  · exact False.elim (h.2.2.elim hx hy)

theorem symmetry (x y : Nat) : M.height x y=M.height y x := by
  unfold height shift
  by_cases hx : M.band x <;> by_cases hy : M.band y <;> simp [hx,hy,add_comm (x:Int)]

theorem edge_ref {x y : Nat} (h₀ : M.V x y) (h₁ : M.V (x+1) y) :
    M.ref x y ≠ M.ref (x+1) y := by
  apply notequal
  have hr := M.rem_le x
  by_cases hy : M.band y
  · by_cases h : M.r x=M.b+2
    · obtain ⟨hq,hr'⟩ := M.move_cross x h
      have hx : ¬ M.band x := by unfold band; omega
      have hx' : M.band (x+1) := by unfold band; omega
      have ne : M.r x≠M.b+1 := by omega
      unfold height shift sh
      simp only [hy,hx,hx',ite_false,ite_true,ne,ite_eq_right ne,Nat.cast_add,Nat.cast_one]
      by_cases hj : M.inner y
      · simp only [ite_eq_left hj]
        rcases bias_cases (M.q x+1) (M.q y) with h | h <;> rw [h] <;> omega
      · rw [ite_eq_right hj]; omega
    · obtain ⟨hq,hr'⟩ := M.move_inside x (by omega)
      by_cases hb : M.r x < M.b
      · have hx : M.band x := by unfold band; omega
        have hx' : M.band (x+1) := by unfold band; omega
        left
        simp [height,shift,hx,hx',hy]
      · rcases (show M.r x=M.b ∨ M.r x=M.b+1 by omega) with he | he
        · have hx : M.band x := by unfold band; omega
          have hx' : ¬M.band (x+1) := by unfold band; omega
          have e : M.r (x+1)=M.b+1 := by omega
          unfold height shift sh
          simp only [hx,hx',hy,ite_false,ite_true,e,ite_eq_left rfl,hq,Nat.cast_add,Nat.cast_one]
          by_cases hj : M.inner y
          · simp only [ite_eq_left hj]
            rcases bias_cases (M.q x) (M.q y) with h | h <;> rw [h] <;> omega
          · simp only [ite_eq_right hj]; omega
        · have hx : ¬M.band x := by unfold band; omega
          have hx' : ¬M.band (x+1) := by unfold band; omega
          have e : M.r (x+1)≠M.b+1 := by omega
          unfold height shift sh
          simp only [hx,hx',hy,ite_false,ite_true,he,ite_eq_left rfl,ite_eq_right e,hq,Nat.cast_add,Nat.cast_one]
          by_cases hj : M.inner y
          · simp only [ite_eq_left hj,bias_next]
            rcases bias_cases (M.q x) (M.q y) with h | h <;> rw [h] <;> omega
          · simp only [ite_eq_right hj]; omega
  · obtain hx := h₀.2.2.resolve_right hy
    obtain hx' := h₁.2.2.resolve_right hy
    have h : M.r x < M.b+2 := by have := hx; unfold band at this; omega
    obtain ⟨hq,hr⟩ := M.move_inside x h
    left
    simp only [height,shift,hx,hx',hy,ite_false,ite_true,sh,inner,hq,Nat.cast_add,Nat.cast_one]
    ring

theorem ref_good : M.proper M.ref := by
  intro x y h
  refine ⟨fun hx => M.edge_ref h hx,fun hy hx => ?_⟩
  have h₁ : M.V y x := ⟨h.2.1,h.1,h.2.2.symm⟩
  have h₂ : M.V (y+1) x := ⟨hy.2.1,hy.1,hy.2.2.symm⟩
  apply M.edge_ref h₁ h₂
  unfold ref at *
  rwa [←M.symmetry x y,←M.symmetry x (y+1)]

theorem k_valid (a : Fin (M.s-1)) : 0 < M.k a ∧ M.k a < M.s := by
  have h := a.isLt
  unfold k
  omega

theorem full_rhs (a : Fin (M.s-1)) : M.orig a + (M.l+1) ≤ M.D := by
  have h := (M.k_valid a).2
  have H : (M.k a+1)*M.p ≤ M.s*M.p := Nat.mul_le_mul_right M.p (Nat.succ_le_of_lt h)
  have c := Nat.mul_pos (M.k_valid a).1 M.ppos
  rw [Nat.add_mul,one_mul] at H
  unfold orig l D p at *
  omega

theorem curr (a : Fin (M.s-1)) {u : Nat} (h : interior M.l u) :
    M.q (M.orig a+u)=M.k a ∧ M.r (M.orig a+u)=u-1 := by
  have A := Nat.mul_pos (M.k_valid a).1 M.ppos
  have e : M.orig a+u=M.k a*M.p+(u-1) := by unfold orig; have := h.1; omega
  rw [e]
  exact M.coord _ _ (by have := h.2; unfold l p at *; omega)

theorem prev (a : Fin (M.s-1)) :
    M.q (M.orig a)=M.k a-1 ∧ M.r (M.orig a)=M.b+2 := by
  have e : M.orig a=(M.k a-1)*M.p+(M.b+2) := by
    have h : M.k a= (M.k a-1)+1 := by have := (M.k_valid a).1; omega
    have ee := congrArg (fun i => i*M.p) h
    change M.k a*M.p=((M.k a-1)+1)*M.p at ee
    rw [Nat.add_mul,one_mul] at ee
    unfold orig p at *
    omega
  rw [e]
  exact M.coord _ _ (by unfold p; omega)

theorem after (a : Fin (M.s-1)) :
    M.q (M.orig a+(M.l+1))=M.k a ∧ M.r (M.orig a+(M.l+1))=M.b+1 := by
  have h := Nat.mul_pos (M.k_valid a).1 M.ppos
  have e : M.orig a+(M.l+1)=M.k a*M.p+(M.b+1) := by unfold orig l; omega
  rw [e]
  exact M.coord _ _ (by unfold p; omega)

theorem tile_inner (a : Fin (M.s-1)) {u : Nat} (h : interior M.l u) :
    M.band (M.orig a+u) ∧ M.inner (M.orig a+u) := by
  obtain ⟨hq,hr⟩ := M.curr a h
  refine ⟨?_,?_⟩
  · unfold band; rw [hr]; have := h.2; unfold l at *; omega
  · unfold inner; rw [hq]; exact M.k_valid a

theorem tileV (a : Cell M) {x y : Nat} (hx : x ≤ M.l+1) (hy : y ≤ M.l+1)
    (h : interior M.l x ∨ interior M.l y) : M.V (M.orig a.1+x) (M.orig a.2+y) :=
  ⟨(Nat.add_le_add_left hx (M.orig a.1)).trans (M.full_rhs a.1),
    (Nat.add_le_add_left hy (M.orig a.2)).trans (M.full_rhs a.2),
    h.imp (fun h => (M.tile_inner _ h).1) (fun h => (M.tile_inner _ h).1)⟩

theorem tileJ (a : Cell M) {x y : Nat} (hx : interior M.l x) (hy : interior M.l y) :
    M.J (M.orig a.1+x) (M.orig a.2+y) := by
  have hX := M.tile_inner a.1 hx
  have hY := M.tile_inner a.2 hy
  exact ⟨M.tileV a (x:=x) (y:=y) (by have := hx.2; omega) (by have := hy.2; omega) (Or.inl hx),
    hX.1,hY.1,(M.no_border hX.1).mpr hX.2,(M.no_border hY.1).mpr hY.2⟩

def cell (x y : Nat) (h : M.J x y) : Cell M :=
  ⟨⟨M.q x-1,by obtain ⟨h₀,h₁⟩ := (M.no_border h.2.1).mp h.2.2.2.1; omega⟩,
   ⟨M.q y-1,by obtain ⟨h₀,h₁⟩ := (M.no_border h.2.2.1).mp h.2.2.2.2; omega⟩⟩

theorem cell_local {x y : Nat} (h : M.J x y) :
    x=M.orig (M.cell x y h).1+(M.r x+1) ∧ y=M.orig (M.cell x y h).2+(M.r y+1) := by
  have hX := ((M.no_border h.2.1).mp h.2.2.2.1).1
  have hY := ((M.no_border h.2.2.1).mp h.2.2.2.2).1
  have hKx : M.k (M.cell x y h).1=M.q x := by simp [k,cell]; omega
  have hKy : M.k (M.cell x y h).2=M.q y := by simp [k,cell]; omega
  have ax := Nat.mul_pos hX M.ppos
  have ay := Nat.mul_pos hY M.ppos
  constructor <;> unfold orig <;> first | rw [hKx]; have := M.decomp x; omega | rw [hKy]; have := M.decomp y; omega

theorem which_cell (a : Cell M) {x y : Nat} (hx : interior M.l x) (hy : interior M.l y) :
    M.cell (M.orig a.1+x) (M.orig a.2+y) (M.tileJ a hx hy)=a := by
  have e := (M.curr a.1 hx).1
  have f := (M.curr a.2 hy).1
  rcases a with ⟨a,b⟩
  apply Prod.ext <;> apply Fin.ext <;> simp [cell,k,e,f]

def K (a : Cell M) : Int := (M.orig a.1:Int)+M.orig a.2+bias (M.k a.1) (M.k a.2)
def tile (a : Cell M) (f : C) (u v : Nat) : Fin 3 := f (M.orig a.1+u) (M.orig a.2+v)

theorem tile_westH (a : Cell M) {v : Nat} (hv : interior M.l v) :
    M.height (M.orig a.1+0) (M.orig a.2+v) = M.K a+v := by
  obtain ⟨hq,hr⟩ := M.prev a.1
  obtain ⟨hy,hy'⟩ := M.tile_inner a.2 hv
  have hq' := (M.curr a.2 hv).1
  have hx : ¬M.band (M.orig a.1) := by unfold band; omega
  have hne : M.r (M.orig a.1)≠M.b+1 := by omega
  have hK : M.k a.1 - 1 + 1 = M.k a.1 := by have := (M.k_valid a.1).1; omega
  unfold height shift sh K
  simp only [Nat.add_zero,hx,hy,ite_false,ite_true,ite_eq_left hy',ite_eq_right hne,hq,hq',hK,Nat.cast_add]
  ring

theorem tile_eastH (a : Cell M) {v : Nat} (hv : interior M.l v) :
    M.height (M.orig a.1+(M.l+1)) (M.orig a.2+v) = M.K a+(M.l+1:Nat)+v-2 := by
  obtain ⟨hq,hr⟩ := M.after a.1
  obtain ⟨hy,hy'⟩ := M.tile_inner a.2 hv
  have hq' := (M.curr a.2 hv).1
  have hx : ¬M.band (M.orig a.1+(M.l+1)) := by unfold band; omega
  unfold height shift sh K
  simp only [hx,hy,ite_false,ite_true,ite_eq_left hy',ite_eq_left hr,hq,hq',Nat.cast_add,Nat.cast_one]
  ring

theorem tile_southH (a : Cell M) {u : Nat} (hu : interior M.l u) :
    M.height (M.orig a.1+u) (M.orig a.2+0) = M.K a+u := by
  have e := M.tile_westH (a.2,a.1) hu
  rw [M.symmetry]
  change M.height (M.orig (a.2,a.1).1+0) (M.orig (a.2,a.1).2+u) = _
  rw [e]
  simp only [K,Prod.fst,Prod.snd,bias_symm (M.k a.2) (M.k a.1)]
  ring

theorem tile_northH (a : Cell M) {u : Nat} (hu : interior M.l u) :
    M.height (M.orig a.1+u) (M.orig a.2+(M.l+1)) = M.K a+u+(M.l+1:Nat)-2 := by
  have e := M.tile_eastH (a.2,a.1) hu
  rw [M.symmetry]
  change M.height (M.orig (a.2,a.1).1+(M.l+1)) (M.orig (a.2,a.1).2+u) = _
  rw [e]
  simp only [K,Prod.fst,Prod.snd,bias_symm (M.k a.2) (M.k a.1)]
  ring

def fits (f : C) := M.proper f ∧ ∀ x y, M.V x y  →  ¬M.J x y  →  f x y=M.ref x y

theorem frame (a : Cell M) {f : C} (hf : M.fits f) : Frame M.l (M.tile a f) (M.K a) := by
  refine ⟨by unfold l; omega,?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    have hv := M.tileV a (x:=0) (by omega) (by have := hy.2; omega) (Or.inr hy)
    have hn : ¬M.J (M.orig a.1+0) (M.orig a.2+y) := by
      intro e
      have h := (M.prev a.1).2
      have H := e.2.1
      unfold band at H
      simp only [Nat.add_zero] at H
      omega
    exact (hf.2 _ _ hv hn).trans (congrArg color (M.tile_westH a hy))
  · intro y hy
    have hv := M.tileV a (x:=M.l+1) le_rfl (by have := hy.2; omega) (Or.inr hy)
    have hn : ¬M.J (M.orig a.1+(M.l+1)) (M.orig a.2+y) := by
      intro e
      have h := (M.after a.1).2
      have H := e.2.1
      unfold band at H
      omega
    exact (hf.2 _ _ hv hn).trans (congrArg color (M.tile_eastH a hy))
  · intro x hx
    have hv := M.tileV a (y:=0) (by have := hx.2; omega) (by omega) (Or.inl hx)
    have hn : ¬M.J (M.orig a.1+x) (M.orig a.2+0) := by
      intro e
      have h := (M.prev a.2).2
      have H := e.2.2.1
      unfold band at H
      simp only [Nat.add_zero] at H
      omega
    exact (hf.2 _ _ hv hn).trans (congrArg color (M.tile_southH a hx))
  · intro x hx
    have hv := M.tileV a (y:=M.l+1) (by have := hx.2; omega) le_rfl (Or.inl hx)
    have hn : ¬M.J (M.orig a.1+x) (M.orig a.2+(M.l+1)) := by
      intro e
      have h := (M.after a.2).2
      have H := e.2.2.1
      unfold band at H
      omega
    exact (hf.2 _ _ hv hn).trans (congrArg color (M.tile_northH a hx))
  · intro x y hx hy
    have h₀ := M.tileV a (x:=x) (by omega) (by have := hy.2; omega) (Or.inr hy)
    have h₁ := M.tileV a (x:=x+1) (by omega) (by have := hy.2; omega) (Or.inr hy)
    exact (hf.1 _ _ h₀).1 ((Nat.add_assoc ..).symm ▸ h₁)
  · intro x y hx hy
    have h₀ := M.tileV a (y:=y) (by have := hx.2; omega) (by omega) (Or.inl hx)
    have h₁ := M.tileV a (y:=y+1) (by have := hx.2; omega) (by omega) (Or.inl hx)
    exact (hf.1 _ _ h₀).2 ((Nat.add_assoc ..).symm ▸ h₁)

def board (f : C) (hf : M.fits f) (a : Cell M) := (M.frame a hf).label

def fillH (T : Cell M  →  Code M.l) (x y : Nat) : Int :=
  if h : M.J x y then
    (x:Int)+y+bias (M.q x) (M.q y)-2*profile (T (M.cell x y h)) (M.r x+1) (M.r y+1)
  else M.height x y

def fill (T : Cell M  →  Code M.l) (x y : Nat) := color (M.fillH T x y)

theorem shift_of_inner {x y : Nat} (hx : M.band x) (hy : M.band y) : M.shift x y=0 := by
  simp [shift,hx,hy]

theorem side_band {a : Fin (M.s-1)} {x : Nat} (h : x=0 ∨ x=M.l+1) :
    ¬M.band (M.orig a+x) := by
  rcases h with rfl | rfl
  · have e := (M.prev a).2
    simp [band,e]
  · have e := (M.after a).2
    simp [band,e]

theorem tile_height (T : Cell M  →  Code M.l) (a : Cell M) {x y : Nat}
    (hx : x ≤ M.l+1) (hy : y ≤ M.l+1) (hV : interior M.l x ∨ interior M.l y) :
    M.fillH T (M.orig a.1+x) (M.orig a.2+y) =
      M.K a+x+y-2*(profile (T a) x y:Int) := by
  by_cases hx' : interior M.l x <;> by_cases hy' : interior M.l y
  · have h := M.tileJ a hx' hy'
    have e := M.which_cell a hx' hy'
    obtain ⟨hq,hr⟩ := M.curr a.1 hx'
    obtain ⟨hq',hr'⟩ := M.curr a.2 hy'
    have hx₀ : x-1+1=x := by have := hx'.1; omega
    have hy₀ : y-1+1=y := by have := hy'.1; omega
    unfold fillH
    rw [dite_eq_left h,e,hq,hq',hr,hr',hx₀,hy₀]
    unfold K
    push_cast
    ring
  · have he : y=0 ∨ y=M.l+1 := by unfold interior at hy'; omega
    have hB : ¬M.J (M.orig a.1+x) (M.orig a.2+y) := fun h => M.side_band he h.2.2.1
    unfold fillH
    rw [dite_eq_right hB]
    rcases he with rfl | rfl
    · rw [M.tile_southH a hx']
      simp [profile,interior]
    · rw [M.tile_northH a hx']
      simp [profile,hy']
  · have he : x=0 ∨ x=M.l+1 := by unfold interior at hx'; omega
    have hB : ¬M.J (M.orig a.1+x) (M.orig a.2+y) := fun h => M.side_band he h.2.1
    unfold fillH
    rw [dite_eq_right hB]
    rcases he with rfl | rfl
    · rw [M.tile_westH a hy']
      simp [profile,hy']
    · rw [M.tile_eastH a hy']
      simp [profile,hy']
  · exact False.elim (hV.elim hx' hy')

theorem locate_x {x y : Nat} (h : M.J x y ∨ M.J (x+1) y) :
    ∃ (a : Cell M) (u v : Nat), x=M.orig a.1+u ∧ y=M.orig a.2+v ∧ u ≤ M.l ∧ interior M.l v := by
  rcases h with h | h
  · obtain ⟨e,h'⟩ := M.cell_local h
    refine ⟨M.cell x y h,M.r x+1,M.r y+1,e,h',?_,?_⟩
    · have hr : M.r x ≤ M.b := h.2.1
      unfold l; omega
    · have hr : M.r y ≤ M.b := h.2.2.1
      unfold interior l; omega
  · obtain ⟨e,h'⟩ := M.cell_local h
    refine ⟨M.cell (x+1) y h,M.r (x+1),M.r y+1,by omega,h',?_,?_⟩
    · have hr : M.r (x+1) ≤ M.b := h.2.1
      unfold l; omega
    · have hr : M.r y ≤ M.b := h.2.2.1
      unfold interior l; omega

theorem J_sym {x y : Nat} (h : M.J x y) : M.J y x :=
  ⟨⟨h.1.2.1,h.1.1,h.1.2.2.symm⟩,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩

theorem gap_x (T : Cell M → Code M.l) {x y : Nat} (h : M.J x y ∨ M.J (x+1) y) :
    M.fillH T (x+1) y-M.fillH T x y=1 ∨ M.fillH T (x+1) y-M.fillH T x y=-1 := by
  obtain ⟨a,u,v,rfl,rfl,hu,hv⟩ := M.locate_x h
  rw [Nat.add_assoc, M.tile_height T a (by omega) (by have := hv.2; omega) (Or.inr hv),
    M.tile_height T a (by omega) (by have := hv.2; omega) (Or.inr hv)]
  have e := profile_x (T a) hu hv
  have s := profile_le (T a) (u+1) v
  push_cast
  omega

theorem gap_y (T : Cell M → Code M.l) {x y : Nat} (h : M.J x y ∨ M.J x (y+1)) :
    M.fillH T x (y+1)-M.fillH T x y=1 ∨ M.fillH T x (y+1)-M.fillH T x y=-1 := by
  obtain ⟨a,v,u,hy,hx,hv,hu⟩ := M.locate_x (h.imp M.J_sym M.J_sym)
  let a' : Cell M := (a.2,a.1)
  change x=M.orig a'.1+u at hx
  change y=M.orig a'.2+v at hy
  rw [hx,hy,Nat.add_assoc,M.tile_height T a' (by have := hu.2; omega) (by omega) (Or.inl hu),
    M.tile_height T a' (by have := hu.2; omega) (by omega) (Or.inl hu)]
  have e := profile_y (T a') hu hv
  have s := profile_le (T a') u (v+1)
  push_cast
  omega

theorem fill_fixed (T : Cell M → Code M.l) {x y : Nat} (h : ¬ M.J x y) :
    M.fill T x y=M.ref x y := by simp [fill,fillH,h,ref]

theorem fill_fits (T : Cell M → Code M.l) : M.fits (M.fill T) := by
  refine ⟨?_,fun _ _ _ h => M.fill_fixed T h⟩
  intro x y hV
  constructor
  · intro he
    by_cases hh : M.J x y ∨ M.J (x+1) y
    · exact notequal ((M.gap_x T hh).imp_right Or.inl)
    · push_neg at hh
      rw [M.fill_fixed T hh.1,M.fill_fixed T hh.2]
      exact (M.ref_good x y hV).1 he
  · intro he
    by_cases hh : M.J x y ∨ M.J x (y+1)
    · exact notequal ((M.gap_y T hh).imp_right Or.inl)
    · push_neg at hh
      rw [M.fill_fixed T hh.1,M.fill_fixed T hh.2]
      exact (M.ref_good x y hV).2 he

theorem tile_value (T : Cell M → Code M.l) (a : Cell M) (x y : Fin M.l) :
    M.tile a (M.fill T) (x.val+1) (y.val+1) =
      color (M.K a+(x.val+1:Nat)+(y.val+1:Nat)-2*(if ((T a).val y).val < x.val+1 then 1 else 0)) := by
  have hx : interior M.l (x.val+1) := ⟨by omega,x.isLt⟩
  have hy : interior M.l (y.val+1) := ⟨by omega,y.isLt⟩
  unfold tile fill
  rw [M.tile_height T a (by have := hx.2; omega) (by have := hy.2; omega) (Or.inl hx),profile_in _ hx hy]
  have ey : (⟨y.val+1-1,by omega⟩ : Fin M.l)=y := Fin.ext (by simp)
  rw [ey]
  split <;> simp

theorem reconstruct (f : C) (hf : M.fits f) {x y : Nat} (h : M.V x y) :
    M.fill (M.board f hf) x y=f x y := by
  by_cases hJ : M.J x y
  · let a := M.cell x y hJ
    let ix : Fin M.l := ⟨M.r x,by have h : M.r x ≤ M.b := hJ.2.1; unfold l; omega⟩
    let iy : Fin M.l := ⟨M.r y,by have h : M.r y ≤ M.b := hJ.2.2.1; unfold l; omega⟩
    obtain ⟨ex,ey⟩ := M.cell_local hJ
    change x=M.orig a.1+(ix.val+1) at ex
    change y=M.orig a.2+(iy.val+1) at ey
    rw [ex,ey]
    exact (M.tile_value (M.board f hf) a ix iy).trans ((M.frame a hf).label_value ix iy).symm
  · exact (M.fill_fixed _ hJ).trans (hf.2 x y h hJ).symm

def baseCodes (a : Cell M) : Code M.l :=
  conCode _ (if bias (M.k a.1) (M.k a.2)=0 then Fin.last _ else 0)

theorem base_heights (x y : Nat) : M.fillH M.baseCodes x y=M.height x y := by
  unfold fillH
  split
  · rename_i h
    have hx : interior M.l (M.r x+1) := by
      have hr : M.r x ≤ M.b := h.2.1
      unfold l interior
      omega
    have hy : interior M.l (M.r y+1) := by
      have hr : M.r y ≤ M.b := h.2.2.1
      unfold l interior
      omega
    have hKx : M.k (M.cell x y h).1=M.q x := by
      have ho := ((M.no_border h.2.1).mp h.2.2.2.1).1
      simp [k,cell]; omega
    have hKy : M.k (M.cell x y h).2=M.q y := by
      have ho := ((M.no_border h.2.2.1).mp h.2.2.2.2).1
      simp [k,cell]; omega
    unfold height
    rw [M.shift_of_inner h.2.1 h.2.2.1,profile_in _ hx hy]
    simp only [baseCodes,conCode,hKx,hKy]
    rcases bias_cases (M.q x) (M.q y) with b | b
    · have hn : ¬M.l < M.r x+1 := Nat.not_lt_of_ge hx.2
      simp [b,hn]
    · have h := hx.1
      simp [b,h]
  · rfl

def delta (T : Cell M → Code M.l) (x y : Nat) := M.fillH T x y-M.height x y

theorem dx_delta (T : Cell M → Code M.l) (x y : Nat) :
    dx (M.fill T) x y = dx M.ref x y + (M.delta T (x+1) y-M.delta T x y) := by
  by_cases h : M.J x y ∨ M.J (x+1) y
  · have refH := M.gap_x M.baseCodes h
    rw [M.base_heights,M.base_heights] at refH
    unfold dx fill ref delta
    rw [step_height (M.gap_x T h),step_height refH]
    ring
  · push_neg at h
    simp [dx,delta,fillH,h.1,h.2,M.fill_fixed T h.1,M.fill_fixed T h.2]

theorem dy_delta (T : Cell M → Code M.l) (x y : Nat) :
    dy (M.fill T) x y = dy M.ref x y + (M.delta T x (y+1)-M.delta T x y) := by
  by_cases h : M.J x y ∨ M.J x (y+1)
  · have refH := M.gap_y M.baseCodes h
    rw [M.base_heights,M.base_heights] at refH
    unfold dy fill ref delta
    rw [step_height (M.gap_y T h),step_height refH]
    ring
  · push_neg at h
    simp [dy,delta,fillH,h.1,h.2,M.fill_fixed T h.1,M.fill_fixed T h.2]

def verts := (((range (M.D+1)) ×ˢ (range (M.D+1))).filter (fun v => M.band v.1 ∨ M.band v.2))
def row (f : C) := M.verts.image (fun v => (v,f v.1 v.2))
def fillings := Finset.univ.image (M.row ∘ M.fill)

theorem mem_verts (x y : Nat) : (x,y)∈M.verts ↔ M.V x y := by
  simp [verts,V,Finset.mem_filter,Finset.mem_product,Nat.lt_succ_iff,and_assoc]

theorem same_row {f g : C} : M.row f=M.row g ↔ ∀ x y, M.V x y  →  f x y=g x y := by
  constructor
  · intro h x y hv
    have ha : ((x,y),f x y)∈M.row f := Finset.mem_image.mpr ⟨_,(M.mem_verts x y).mpr hv,rfl⟩
    rw [h] at ha
    obtain ⟨v,hv,e⟩ := Finset.mem_image.mp ha
    obtain ⟨rfl,e⟩ := Prod.mk.inj e
    exact e.symm
  · intro h
    apply Finset.image_congr
    rintro ⟨x,y⟩ hx
    simp only [Prod.mk.injEq,true_and]
    exact h x y ((M.mem_verts x y).mp hx)

theorem fillings_mem (R : Finset ((Nat×Nat)×Fin 3)) :
    R∈M.fillings ↔ ∃ f : C, M.fits f ∧ R=M.row f := by
  unfold fillings
  constructor
  · rintro he
    obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp he
    exact ⟨M.fill T,M.fill_fits T,rfl⟩
  · rintro ⟨f,hf,rfl⟩
    exact Finset.mem_image.mpr ⟨M.board f hf,Finset.mem_univ _,
      M.same_row.mpr (fun _ _ h => M.reconstruct f hf h)⟩

theorem row_inj : Function.Injective (M.row ∘ M.fill) := by
  intro A B h
  have eq := M.same_row.mp h
  funext a
  apply Subtype.ext
  funext i
  apply le_antisymm
  · by_contra hn
    have hlt : ((B a).val i).val < ((A a).val i).val := Nat.lt_of_not_ge hn
    let j : Fin M.l := ⟨((B a).val i).val,by have := ((A a).val i).isLt; omega⟩
    have hx : interior M.l (j.val+1) := ⟨by omega,j.isLt⟩
    have hy : interior M.l (i.val+1) := ⟨by omega,i.isLt⟩
    have hE := eq _ _ (M.tileJ a hx hy).1
    change M.tile a (M.fill A) (j.val+1) (i.val+1)=M.tile a (M.fill B) (j.val+1) (i.val+1) at hE
    have hb : ((B a).val i).val < j.val+1 :=
      show ((B a).val i).val < ((B a).val i).val+1 from Nat.lt_succ_self _
    rw [M.tile_value,M.tile_value,ite_eq_right (by change ¬ ((A a).val i).val < ((B a).val i).val+1; omega),
      ite_eq_left hb,color_eq] at hE
    omega
  · by_contra hn
    have hlt : ((A a).val i).val < ((B a).val i).val := Nat.lt_of_not_ge hn
    let j : Fin M.l := ⟨((A a).val i).val,by have := ((B a).val i).isLt; omega⟩
    have hx : interior M.l (j.val+1) := ⟨by omega,j.isLt⟩
    have hy : interior M.l (i.val+1) := ⟨by omega,i.isLt⟩
    have hE := eq _ _ (M.tileJ a hx hy).1
    change M.tile a (M.fill A) (j.val+1) (i.val+1)=M.tile a (M.fill B) (j.val+1) (i.val+1) at hE
    have hb : ((A a).val i).val < j.val+1 :=
      show ((A a).val i).val < ((A a).val i).val+1 from Nat.lt_succ_self _
    rw [M.tile_value,M.tile_value,ite_eq_left hb,
      ite_eq_right (by change ¬ ((B a).val i).val < ((A a).val i).val+1; omega),color_eq] at hE
    omega

theorem fillings_card : M.fillings.card=(Nat.choose (2*M.l) M.l)^((M.s-1)^2) := by
  unfold fillings
  rw [Finset.card_image_of_injective _ M.row_inj]
  simp [Fintype.card_fun,Fintype.card_prod,card_code,Cell,pow_two]

def loop (f : C) (x y : Nat) := ∑ i∈range 3,
  (dx f (x+i) y+dy f (x+3) (y+i)-dx f (x+i) (y+3)-dy f x (y+i))

theorem loop_fill (T : Cell M → Code M.l) (x y : Nat) :
    loop (M.fill T) x y=loop M.ref x y := by
  unfold loop
  simp only [M.dx_delta,M.dy_delta,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceAdd]
  simp only [Nat.add_assoc]
  ring

def origin (a : Fin M.s) := a.val*M.p+M.b

theorem hole_extent (a : Fin M.s) (i : Nat) (hi : i ≤ 3) : M.origin a+i ≤ M.D := by
  have h := a.isLt
  have h' : (a.val+1)*M.p ≤ M.s*M.p := Nat.mul_le_mul_right M.p (Nat.succ_le_of_lt h)
  rw [Nat.add_mul,one_mul] at h'
  unfold D origin p at *
  omega

theorem rim_band (a : Fin M.s) : M.band (M.origin a) ∧ M.band (M.origin a+3) := by
  have e := (M.coord a.val M.b (by unfold p; omega)).2
  have h : M.origin a+3=(a.val+1)*M.p+0 := by
    unfold origin p
    rw [Nat.add_mul,one_mul]
    omega
  unfold band
  refine ⟨e.le,?_⟩
  rw [h,(M.coord _ _ M.ppos).2]
  omega

theorem loop_fits (f : C) (hf : M.fits f) (a b : Fin M.s) :
    loop f (M.origin a) (M.origin b)=loop M.ref (M.origin a) (M.origin b) := by
  let x := M.origin a
  let y := M.origin b
  let T := M.board f hf
  have hx (i : Nat) (h : i ≤ 3) : x+i ≤ M.D := M.hole_extent a i h
  have hy (i : Nat) (h : i ≤ 3) : y+i ≤ M.D := M.hole_extent b i h
  have hxB := M.rim_band a
  have hyB := M.rim_band b
  change M.band x ∧ M.band (x+3) at hxB
  change M.band y ∧ M.band (y+3) at hyB
  have Hx (i : Nat) (hi : i ≤ 3) :
      M.fill T (x+i) y=f (x+i) y ∧ M.fill T (x+i) (y+3)=f (x+i) (y+3) :=
    ⟨M.reconstruct f hf ⟨hx i hi,by simpa using hy 0 (by decide),Or.inr hyB.1⟩,
     M.reconstruct f hf ⟨hx i hi,hy 3 (by decide),Or.inr hyB.2⟩⟩
  have Hy (i : Nat) (hi : i ≤ 3) :
      M.fill T x (y+i)=f x (y+i) ∧ M.fill T (x+3) (y+i)=f (x+3) (y+i) :=
    ⟨M.reconstruct f hf ⟨by simpa using hx 0 (by decide),hy i hi,Or.inl hxB.1⟩,
     M.reconstruct f hf ⟨hx 3 (by decide),hy i hi,Or.inl hxB.2⟩⟩
  have hF : loop (M.fill T) x y=loop f x y := by
    unfold loop
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    simp only [dx,dy,Nat.add_assoc,(Hx i (by omega)).1,(Hx i (by omega)).2,
      (Hx (i+1) (by omega)).1,(Hx (i+1) (by omega)).2,
      (Hy i (by omega)).1,(Hy i (by omega)).2,(Hy (i+1) (by omega)).1,(Hy (i+1) (by omega)).2]
  exact hF.symm.trans (M.loop_fill T x y)

theorem flip_single {x y : Nat} (h : M.J x y) :
    ∃ f g : C, M.fits f ∧ M.fits g ∧ f x y≠g x y ∧
      ∀ i j, M.V i j  →  (i,j)≠(x,y)  →  f i j=g i j := by
  let a := M.cell x y h
  let u : Fin M.l := ⟨M.r x,by have h : M.r x ≤ M.b := h.2.1; unfold l; omega⟩
  let v : Fin M.l := ⟨M.r y,by have h : M.r y ≤ M.b := h.2.2.1; unfold l; omega⟩
  let Z : Code M.l := conCode _ (Fin.last _)
  let d₀ := siteCode v (⟨u.val,by have := u.isLt; omega⟩ : Fin (M.l+1))
  let d₁ := siteCode v (⟨u.val+1,by have := u.isLt; omega⟩ : Fin (M.l+1))
  let T₀ : Cell M → Code M.l := fun b => if b=a then d₀ else Z
  let T₁ : Cell M → Code M.l := fun b => if b=a then d₁ else Z
  have dh₀ : ((T₀ a).val v).val=u.val := by simp [T₀,d₀,siteCode]
  have dh₁ : ((T₁ a).val v).val=u.val+1 := by simp [T₁,d₁,siteCode]
  obtain ⟨ex,ey⟩ := M.cell_local h
  change x=M.orig a.1+(u.val+1) at ex
  change y=M.orig a.2+(v.val+1) at ey
  refine ⟨M.fill T₀,M.fill T₁,M.fill_fits T₀,M.fill_fits T₁,?_,?_⟩
  · rw [ex,ey]
    change M.tile a (M.fill T₀) (u.val+1) (v.val+1) ≠ M.tile a (M.fill T₁) (u.val+1) (v.val+1)
    rw [M.tile_value,M.tile_value,dh₀,dh₁,ite_eq_left (Nat.lt_succ_self _),ite_eq_right (Nat.lt_irrefl _)]
    intro hEq
    have ee := (color_eq _ _).mp hEq
    omega
  · intro i j _ hij
    by_cases hJ : M.J i j
    · let b := M.cell i j hJ
      let t : Fin M.l := ⟨M.r i,by have h : M.r i ≤ M.b := hJ.2.1; unfold l; omega⟩
      let w : Fin M.l := ⟨M.r j,by have h : M.r j ≤ M.b := hJ.2.2.1; unfold l; omega⟩
      obtain ⟨ei,ej⟩ := M.cell_local hJ
      change i=M.orig b.1+(t.val+1) at ei
      change j=M.orig b.2+(w.val+1) at ej
      rw [ei,ej]
      change M.tile b (M.fill T₀) (t.val+1) (w.val+1) = M.tile b (M.fill T₁) (t.val+1) (w.val+1)
      rw [M.tile_value,M.tile_value]
      by_cases hb : b=a
      · rw [hb]
        by_cases hy : w=v
        · rw [hy,dh₀,dh₁]
          have hne : t.val≠u.val := by
            intro e
            have htw : t=u := Fin.ext e
            apply hij
            rw [ex,ey,ei,ej,htw,hy,hb]
          split <;> split <;> first | rfl | omega
        · have q : ((T₀ a).val w).val=((T₁ a).val w).val := by
            have hvw : w < v ∨ v < w := lt_or_gt_of_ne hy
            rcases hvw with e | e <;> simp [T₀,T₁,d₀,d₁,siteCode,e,not_lt_of_ge e.le]
          rw [q]
      · simp [T₀,T₁,hb]
    · rw [M.fill_fixed T₀ hJ,M.fill_fixed T₁ hJ]

end Mesh

end

end PEqualNP.Outside.L_lib_2175_aux

theorem PEqualNP.Outside.L_lib_2175 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s b : Nat, 2 ≤ s → 0 < b →
  let p := b+3
  let D := s*p+b
  let F := Fin s × Fin s
  let C := Nat → Nat → Fin 3
  let band := fun (x : Nat) => x % p ≤ b
  let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
  let V := ((Finset.range (D+1)) ×ˢ (Finset.range (D+1))).filter
    (fun v => band v.1 ∨ band v.2)
  let affine := fun (x y : Nat) => (x+y) % 3
  let proper := fun (f : C) => ∀ v ∈ V,
    ((v.1+1,v.2) ∈ V → f v.1 v.2 ≠ f (v.1+1) v.2) ∧
    ((v.1,v.2+1) ∈ V → f v.1 v.2 ≠ f v.1 (v.2+1))
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : Int) else -1
  let dx := fun (f : C) x y => step (f x y) (f (x+1) y)
  let dy := fun (f : C) x y => step (f x y) (f x (y+1))
  let wind := fun (f : C) (a : F) =>
    let x := a.1.val*p+b
    let y := a.2.val*p+b
    (∑ i ∈ Finset.range 3, (dx f (x+i) y + dy f (x+3) (y+i) -
      dx f (x+i) (y+3) - dy f x (y+i))) / 6
  let agree := fun (U : Finset (Nat × Nat)) (f g : C) => ∀ v ∈ U, f v.1 v.2 = g v.1 v.2
  let J := V.filter (fun v => band v.1 ∧ band v.2 ∧ ¬ border v.1 ∧ ¬ border v.2)
  let row := fun (f : C) => V.image (fun v => (v,f v.1 v.2))
  ∃ a : C, proper a ∧
    (∀ v ∈ V, border v.1 ∨ border v.2 ∨ (band v.1 ∧ band v.2) →
      (a v.1 v.2).val = affine v.1 v.2) ∧
    (let fits := fun (f : C) => proper f ∧ agree (V \ J) f a
     (∀ f : C, fits f → wind f = wind a) ∧
     (∃ S : Finset (Finset ((Nat × Nat) × Fin 3)),
       (∀ R, R ∈ S ↔ ∃ f : C, fits f ∧ R = row f) ∧
       S.card = (Nat.choose (2*(b+1)) (b+1))^((s-1)^2)) ∧
     ∀ v ∈ J, ∃ f g : C, fits f ∧ fits g ∧ f v.1 v.2 ≠ g v.1 v.2 ∧ agree (V.erase v) f g) := by
  intro s b hs hb p D F C band border V affine proper step dx dy wind agree J row
  exact open PEqualNP.Outside.L_lib_2175_aux in by
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let M : Mesh := ⟨s,b,hs,hb⟩
    have vertsEq : V=M.verts := by
      ext ⟨x,y⟩
      rw [M.mem_verts]
      simp only [V,Finset.mem_filter,Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff]
      exact and_assoc
    have mv (x y : Nat) : (x,y)∈V ↔ M.V x y := by rw [vertsEq,M.mem_verts]
    have mj (x y : Nat) : (x,y)∈J ↔ M.J x y := by
      unfold J Mesh.J
      rw [Finset.mem_filter,mv x y]
      rfl
    have legal (f : C) : proper f ↔ M.proper f := by
      constructor
      · intro h x y hv
        have hf := h (x,y) ((mv x y).mpr hv)
        exact ⟨fun hx => hf.1 ((mv (x+1) y).mpr hx),fun hy => hf.2 ((mv x (y+1)).mpr hy)⟩
      · rintro h ⟨x,y⟩ hv
        have hf := h x y ((mv x y).mp hv)
        exact ⟨fun hx => hf.1 ((mv (x+1) y).mp hx),fun hy => hf.2 ((mv x (y+1)).mp hy)⟩
    have fitsEq (f : C) : (proper f ∧ agree (V \ J) f M.ref) ↔ M.fits f := by
      constructor
      · rintro ⟨h,h'⟩
        refine ⟨(legal f).mp h,fun x y hv hj => h' (x,y) ?_⟩
        exact Finset.mem_sdiff.mpr ⟨(mv x y).mpr hv,fun hf => hj ((mj x y).mp hf)⟩
      · intro h
        refine ⟨(legal f).mpr h.1,?_⟩
        rintro ⟨x,y⟩ hv
        obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp hv
        exact h.2 x y ((mv x y).mp hv) (fun hj => hn ((mj x y).mpr hj))
    have rowEq (f : C) : row f=M.row f := by
      ext v
      unfold row Mesh.row
      simp only [Finset.mem_image,vertsEq]
    have st (a c : Fin 3) : step a c=L_lib_2175_aux.step a c := by
      unfold step L_lib_2175_aux.step
      by_cases h : (a.val+1) % 3=c.val <;> simp [h]
    have wx (f : C) (x y : Nat) : dx f x y=L_lib_2175_aux.dx f x y := st _ _
    have wy (f : C) (x y : Nat) : dy f x y=L_lib_2175_aux.dy f x y := st _ _
    have wi (f : C) (a : F) : wind f a =
        Mesh.loop f (M.origin a.1) (M.origin a.2) / 6 := by
      unfold wind Mesh.loop
      simp_rw [wx,wy]
      rfl
    refine ⟨M.ref,(legal _).mpr M.ref_good,?_,?_⟩
    · rintro ⟨x,y⟩ hv h
      have h' : M.border x ∨ M.border y ∨ M.band x ∧ M.band y := h
      have h'' := M.shift_ref ((mv x y).mp hv) h'
      change (color (M.height x y)).val=(x+y) % 3
      unfold Mesh.height
      rw [h'',add_zero,←Int.natCast_add,color_affine]
    · refine ⟨?_,?_,?_⟩
      · intro f hf
        funext a
        rw [wi,wi,M.loop_fits f ((fitsEq f).mp hf) a.1 a.2]
      · refine ⟨M.fillings,fun R => ?_,M.fillings_card⟩
        rw [M.fillings_mem]
        constructor
        · rintro ⟨f,hf,he⟩
          exact ⟨f,(fitsEq f).mpr hf,he.trans (rowEq f).symm⟩
        · rintro ⟨f,hf,he⟩
          exact ⟨f,(fitsEq f).mp hf,he.trans (rowEq f)⟩
      · rintro ⟨x,y⟩ hv
        obtain ⟨f,g,hf,hg,he,ha⟩ := M.flip_single ((mj x y).mp hv)
        refine ⟨f,g,(fitsEq f).mpr hf,(fitsEq g).mpr hg,he,?_⟩
        rintro ⟨i,j⟩ hj
        obtain ⟨hne,hv⟩ := Finset.mem_erase.mp hj
        exact ha i j ((mv i j).mp hv) hne
