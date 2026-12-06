import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2201_aux

open Finset
open scoped Classical

abbrev C := Fin 3
abbrev Paint := ℕ→ℕ→C
abbrev Marks := ℕ→ℕ→Bool
abbrev Key := ℕ×ℕ
abbrev Profile (s : ℕ) := (Fin s×Fin s)→ℤ

def step (a z : C) : ℤ := if (a.val+1)%3=z.val then 1 else -1
def ht (c : Paint) (x y : ℕ) : Bool := decide (step (c x y) (c (x+1) y) = -1)
def vt (c : Paint) (x y : ℕ) : Bool := decide (step (c x y) (c x (y+1)) = -1)
def bit (a : Bool) : ℤ := if a then 1 else 0

theorem bit_nonneg (a : Bool) : 0≤bit a := by cases a <;> decide
theorem bit_le (a : Bool) : bit a≤1 := by cases a <;> decide
theorem step_bit (a z : C) : step a z = 1-2*bit (decide (step a z = -1)) := by
  by_cases h : (a.val+1)%3=z.val <;> simp [step,bit,h]

def loc (b l i : ℕ) := i*(b+l)+b
def dim (s b l : ℕ) := s*(b+l)+b
def inside (b l x y : ℕ) := x%(b+l)≤b ∨ y%(b+l)≤b

def legal (D b l : ℕ) (c : Paint) : Prop :=
  ∀ x≤D,∀ y≤D,inside b l x y →
    (x<D → inside b l (x+1) y → c x y≠c (x+1) y) ∧
    (y<D → inside b l x (y+1) → c x y≠c x (y+1))

def rim (D : ℕ) (c : Paint) : Prop :=
  ∀ x≤D,∀ y≤D,x=0 ∨ x=D ∨ y=0 ∨ y=D → (c x y).val=(x+y)%3

def around (l : ℕ) (c : Paint) (x y : ℕ) : ℤ :=
  (∑ i∈range l,step (c (x+i) y) (c (x+i+1) y)) +
  (∑ i∈range l,step (c (x+l) (y+i)) (c (x+l) (y+i+1))) -
  (∑ i∈range l,step (c (x+i) (y+l)) (c (x+i+1) (y+l))) -
  (∑ i∈range l,step (c x (y+i)) (c x (y+i+1)))

def net (h v : Marks) (x y n : ℕ) : ℤ :=
  ∑ d ∈ range n, (bit (h (x+d) (y+n)) + bit (v x (y+d)) -
    bit (h (x+d) y) - bit (v (x+n) (y+d)))

def rect (h v : Marks) (x y nx ny : ℕ) : ℤ :=
  (∑ d ∈ range nx, (bit (h (x+d) (y+ny)) - bit (h (x+d) y))) +
  (∑ d ∈ range ny, (bit (v x (y+d)) - bit (v (x+nx) (y+d))))

theorem rect_square (h v : Marks) (x y n : ℕ) : rect h v x y n n = net h v x y n := by
  rw [rect, net, ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem rect_x (h v : Marks) (x y a b ny : ℕ) :
    rect h v x y (a+b) ny = rect h v x y a ny + rect h v (x+a) y b ny := by
  unfold rect
  rw [sum_range_add]
  simp only [Nat.add_assoc,sum_sub_distrib]
  abel

theorem rect_y (h v : Marks) (x y nx a b : ℕ) :
    rect h v x y nx (a+b) = rect h v x y nx a + rect h v x (y+a) nx b := by
  unfold rect
  rw [sum_range_add]
  simp only [Nat.add_assoc,sum_sub_distrib]
  abel

theorem rect_rows (h v : Marks) (x y nx ny : ℕ) :
    rect h v x y nx ny =
      ∑ i ∈ range nx, ∑ j ∈ range ny, net h v (x+i) (y+j) 1 := by
  have one (x : ℕ) :
      rect h v x y 1 ny = ∑ j ∈ range ny, net h v x (y+j) 1 := by
    induction ny with
    | zero => simp [rect]
    | succ n ih =>
      rw [rect_y h v x y 1 n 1,ih,rect_square,sum_range_succ]
  induction nx with
  | zero => simp [rect]
  | succ n ih =>
    rw [rect_x h v x y n 1 ny,ih,one,sum_range_succ]

theorem mod_block {a p u : ℕ} (h : u < p) : (a*p+u)%p = u := by
  rw [Nat.mul_comm a p,Nat.mul_add_mod,Nat.mod_eq_of_lt h]

theorem div_block {a p u : ℕ} (hp : 0<p) (h : u < p) : (a*p+u)/p = a := by
  rw [Nat.mul_comm a p,Nat.mul_add_div hp,Nat.div_eq_of_lt h,Nat.add_zero]

theorem mul_block (f : ℕ→ℤ) (p k : ℕ) :
    ∑ i ∈ range (k*p), f i = ∑ j ∈ range k, ∑ u ∈ range p, f (j*p+u) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem collapse (f : ℕ→ℤ) (b l k b' : ℕ) (hb' : b'≤b) :
    let p := b+l
    (∀ i<k*p+b',i%p<b→f i=0) →
    ∑ i ∈ range (k*p+b'), f i =
      ∑ j ∈ range k, ∑ u ∈ range l, f (j*p+b+u) := by
  intro p hz
  rw [sum_range_add,mul_block]
  have zero : (∑ u ∈ range b', f (k*p+u)) = 0 := by
    apply sum_eq_zero
    intro u hu
    have hu' := mem_range.mp hu
    have up : u < p := by dsimp [p]; omega
    exact hz _ (by omega) (by rw [mod_block up]; omega)
  rw [zero,add_zero]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have mul : (j+1)*p ≤ k*p := Nat.mul_le_mul_right _ (by omega)
  have bound : j*p+p ≤ k*p+b' := by rw [Nat.add_mul,one_mul] at mul; omega
  dsimp only [p] at bound hz ⊢
  rw [sum_range_add]
  have vac : (∑ u ∈ range b, f (j*(b+l)+u)) = 0 := by
    apply sum_eq_zero
    intro u hu
    have hu' := mem_range.mp hu
    exact hz _ (by omega) (by rw [mod_block (by omega : u < b+l)]; omega)
  rw [vac,zero_add]
  exact sum_congr rfl (fun u _ => by congr 1; omega)

theorem loc_end (b l i : ℕ) : loc b l i+l=(i+1)*(b+l) := by unfold loc; ring
theorem loc_bound {b l s i : ℕ} (hi : i < s) : loc b l i+l ≤ s*(b+l) := by
  rw [loc_end]
  exact Nat.mul_le_mul_right _ (by omega)

def Ordinary (D b l : ℕ) (h v : Marks) :=
  ∀ x<D,∀ y<D,x%(b+l)<b ∨ y%(b+l)<b → net h v x y 1=0

def Border (D : ℕ) (h v : Marks) :=
  ∀ i<D,h i 0=false ∧ h i D=false ∧ v 0 i=false ∧ v D i=false

theorem prefix_rect (s b l i j x' y' : ℕ) (hi : i ≤ s) (hj : j ≤ s) (hx' : x' ≤ b) (hy' : y' ≤ b)
    (h v : Marks) (ord : Ordinary (dim s b l) b l h v) :
    rect h v 0 0 (i*(b+l)+x') (j*(b+l)+y') =
      ∑ a ∈ range i, ∑ c ∈ range j, net h v (loc b l a) (loc b l c) l := by
  have ib : i*(b+l)+x' ≤ dim s b l := Nat.add_le_add (Nat.mul_le_mul_right _ hi) hx'
  have jb : j*(b+l)+y' ≤ dim s b l := Nat.add_le_add (Nat.mul_le_mul_right _ hj) hy'
  rw [rect_rows]
  simp only [Nat.zero_add]
  rw [collapse (fun x => ∑ y ∈ range (j*(b+l)+y'),net h v x y 1) b l i x' hx' (by
    intro x hx hb
    apply sum_eq_zero
    intro y hy
    exact ord x (hx.trans_le ib) y ((mem_range.mp hy).trans_le jb) (Or.inl hb))]
  apply sum_congr rfl
  intro a ha
  have hA (u : ℕ) (hu : u∈range l) : loc b l a+u<dim s b l := by
    have e := loc_bound (b := b) (l := l) ((mem_range.mp ha).trans_le hi)
    have := mem_range.mp hu
    unfold dim
    omega
  simp only [loc] at hA ⊢
  calc
    _ = ∑ u ∈ range l, ∑ c ∈ range j, ∑ w ∈ range l,
          net h v (a*(b+l)+b+u) (c*(b+l)+b+w) 1 := by
      apply sum_congr rfl
      intro u hu
      exact collapse _ b l j y' hy' (fun y hy hb =>
        ord _ (hA u hu) y (hy.trans_le jb) (Or.inr hb))
    _ = ∑ c ∈ range j, ∑ u ∈ range l, ∑ w ∈ range l,
          net h v (a*(b+l)+b+u) (c*(b+l)+b+w) 1 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro c _
      rw [← rect_rows,rect_square]

theorem turn_zero : ∀ a u v d : C, a≠u → a≠v → u≠d → v≠d →
    step a u+step u d-step v d-step a v=0 := by
  unfold step
  decide +kernel

theorem next_coord {x p : ℕ} (hp : 0<p) :
    (x%p+1<p ∧ (x+1)/p=x/p ∧ (x+1)%p=x%p+1) ∨
      (x%p+1=p ∧ (x+1)/p=x/p+1 ∧ (x+1)%p=0) := by
  have hx := Nat.mod_lt x hp
  have hd : x+1=(x/p)*p+(x%p+1) := by have h := Nat.div_add_mod x p; rw [Nat.mul_comm] at h; omega
  by_cases hs : x%p+1<p
  · exact Or.inl ⟨hs,by rw [hd,div_block hp hs],by rw [hd,mod_block hs]⟩
  · have he : x%p+1=p := by omega
    have hS : x+1=(x/p+1)*p+0 := by rw [hd,he,Nat.add_mul,one_mul,Nat.add_zero]
    refine Or.inr ⟨he,?_ ,?_⟩
    · conv_lhs => rw [hS,div_block hp hp]
    · conv_lhs => rw [hS,mod_block hp]

theorem around_net (l : ℕ) (c : Paint) (x y : ℕ) :
    around l c x y=2*net (ht c) (vt c) x y l := by
  unfold around net
  have hStep (x y : ℕ) : step (c x y) (c (x+1) y) = 1-2*bit (ht c x y) := step_bit _ _
  have vStep (x y : ℕ) : step (c x y) (c x (y+1)) = 1-2*bit (vt c x y) := step_bit _ _
  simp only [hStep,vStep]
  simp only [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum]
  ring

theorem ord_color {s b l : ℕ} (hl : 0<l) {c : Paint}
    (h : legal (dim s b l) b l c) : Ordinary (dim s b l) b l (ht c) (vt c) := by
  intro x hx y hy hp
  have HP : 0<b+l := by omega
  have horiz (a : ℕ) (ha : a%(b+l)<b) :
      a%(b+l)≤b ∧ (a+1)%(b+l)≤b := by
    rcases next_coord HP (x := a) with ⟨_,_,h⟩|⟨_,_,h⟩ <;> rw [h] <;> omega
  have quad : inside b l x y ∧ inside b l (x+1) y ∧
      inside b l x (y+1) ∧ inside b l (x+1) (y+1) := by
    rcases hp with hp|hp
    · exact ⟨Or.inl (horiz _ hp).1,Or.inl (horiz _ hp).2,Or.inl (horiz _ hp).1,Or.inl (horiz _ hp).2⟩
    · exact ⟨Or.inr (horiz _ hp).1,Or.inr (horiz _ hp).1,Or.inr (horiz _ hp).2,Or.inr (horiz _ hp).2⟩
  have h₀ := h x hx.le y hy.le quad.1
  have h₁ := (h (x+1) (by omega) y hy.le quad.2.1).2 hy quad.2.2.2
  have h₂ := (h x hx.le (y+1) (by omega) quad.2.2.1).1 hx quad.2.2.2
  have et := turn_zero _ _ _ _ (h₀.1 hx quad.2.1) (h₀.2 hy quad.2.2.1) h₁ h₂
  have he := around_net 1 c x y
  simp only [around,sum_range_one,zero_add,add_zero] at he
  omega

theorem rim_color {D : ℕ} {c : Paint} (hr : rim D c) : Border D (ht c) (vt c) := by
  intro i hi
  have move (a b : C) (z : ℕ) (ha : a.val=z%3) (hb : b.val=(z+1)%3) : step a b=1 := by
    unfold step
    rw [ha,hb]
    have hh : (z%3+1)%3=(z+1)%3 := by simpa using Nat.mod_add_mod z 1 3
    rw [hh]
    simp
  have h₀ := move (c i 0) (c (i+1) 0) i (by simpa using hr i hi.le 0 (Nat.zero_le _) (Or.inr (Or.inr (Or.inl rfl))))
    (by simpa using hr (i+1) (by omega) 0 (Nat.zero_le _) (Or.inr (Or.inr (Or.inl rfl))))
  have h₁ := move (c i D) (c (i+1) D) (i+D) (hr i hi.le D le_rfl (Or.inr (Or.inr (Or.inr rfl))))
    (by simpa [Nat.add_right_comm] using hr (i+1) (by omega) D le_rfl (Or.inr (Or.inr (Or.inr rfl))))
  have h₂ := move (c 0 i) (c 0 (i+1)) i (by simpa using hr 0 (Nat.zero_le _) i hi.le (Or.inl rfl))
    (by simpa using hr 0 (Nat.zero_le _) (i+1) (by omega) (Or.inl rfl))
  have h₃ := move (c D i) (c D (i+1)) (D+i) (hr D le_rfl i hi.le (Or.inr (Or.inl rfl)))
    (by simpa [Nat.add_assoc] using hr D le_rfl (i+1) (by omega) (Or.inr (Or.inl rfl)))
  simp [ht,vt,h₀,h₁,h₂,h₃]

structure Flow (s l : ℕ) where
  h : ℕ→ℕ→ℕ
  v : ℕ→ℕ→ℕ
  capH : ∀ i j, h i j≤l
  capV : ∀ i j, v i j≤l
  stopH : ∀ i, h i 0=0 ∧ h i s=0
  stopV : ∀ j, v 0 j=0 ∧ v s j=0

def flowNet {s l : ℕ} (F : Flow s l) (i j : ℕ) : ℤ :=
  (F.h i (j+1):ℤ)+F.v i j-F.h i j-F.v (i+1) j

def DrawH {s l : ℕ} (F : Flow s l) (b : ℕ) (x y : ℕ) : Bool :=
  decide (b≤x%(b+l) ∧ x%(b+l)-b<F.h (x/(b+l)) (y/(b+l)) ∧ y%(b+l)≤b)
def DrawV {s l : ℕ} (F : Flow s l) (b : ℕ) (x y : ℕ) : Bool :=
  decide (b≤y%(b+l) ∧ y%(b+l)-b<F.v (x/(b+l)) (y/(b+l)) ∧ x%(b+l)≤b)

abbrev F3 := ZMod 3

def colPrefix {s l : ℕ} (F : Flow s l) (i j : ℕ) : F3 := ∑ z∈range j, (F.v i z:F3)

def correction {s l : ℕ} (F : Flow s l) (b x y : ℕ) : F3 :=
  let p:=b+l
  colPrefix F (x/p) (y/p) +
    ((min (y%p-b) (F.v (x/p) (y/p)):ℕ):F3) +
    ((min (x%p-b) (F.h (x/p) (y/p)):ℕ):F3)

def paint {s l : ℕ} (F : Flow s l) (b : ℕ) (x y : ℕ) : F3 :=
  (x:F3)+(y:F3)-2*correction F b x y

theorem step_draw : ∀ (x : F3) (a : Bool),
    x≠x+1-2*(if a then 1 else 0) ∧
      step x ((x+1-2*(if a then 1 else 0)):F3)=1-2*bit a := by
  unfold step bit
  decide +kernel

theorem min_inc (a b n : ℕ) :
    min (a+1-b) n = min (a-b) n + (if b≤a ∧ a-b<n then 1 else 0) := by
  by_cases h : b≤a ∧ a-b<n <;> simp [h] <;> omega

theorem col_delta {s l : ℕ} (F : Flow s l) (h : ∀ i<s,∀ j<s,(3:ℤ)∣flowNet F i j)
    (i : ℕ) (hi : i < s) (j : ℕ) (hj : j ≤ s) :
    colPrefix F (i+1) j = colPrefix F i j + (F.h i j:F3) := by
  induction j with
  | zero => simp [colPrefix,(F.stopH i).1]
  | succ j ih =>
    have he := h i hi j (by omega)
    obtain ⟨u,hu⟩ := he
    have hcast : ((flowNet F i j : ℤ):F3)=0 := by
      rw [hu,Int.cast_mul,show ((3:ℤ):F3)=0 by decide,zero_mul]
    unfold flowNet at hcast
    push_cast at hcast
    unfold colPrefix at *
    rw [sum_range_succ,sum_range_succ,ih (by omega)]
    linear_combination -hcast

theorem div_bound {s b l x : ℕ} (hl : 0<l) (hx : x≤dim s b l) : x/(b+l) ≤ s := by
  have hp : 0<b+l := by omega
  exact (Nat.div_le_div_right hx).trans_eq (div_block hp (by omega : b<b+l))

theorem last_cast {l a : ℕ} (hl : 0<l) (h : a≤l) :
    (a:F3) = ((min (l-1) a:ℕ):F3) + (if l-1<a then 1 else 0) := by
  by_cases ha : l-1<a
  · have e : a=min (l-1) a+1 := by omega
    simp only [ite_eq_left ha]
    simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun n : ℕ => (n:F3)) e
  · have e : a=min (l-1) a := by omega
    simp only [ite_eq_right ha,add_zero]
    exact congrArg (fun n : ℕ => (n:F3)) e

theorem correct_h {s l : ℕ} (F : Flow s l) (b : ℕ) (hl : 2≤l)
    (h : ∀ i<s,∀ j<s, (3:ℤ) ∣ flowNet F i j) (x y : ℕ)
    (hx : x<dim s b l) (hy : y≤dim s b l) (hm : inside b l x y) (hm' : inside b l (x+1) y) :
    correction F b (x+1) y = correction F b x y + (if DrawH F b x y then 1 else 0) := by
  have hp : 0<b+l := by omega
  rcases next_coord hp (x := x) with ⟨hr,hdiv,hmod⟩|⟨hr,hdiv,hmod⟩
  · unfold correction
    simp only [hdiv,hmod,min_inc,Nat.cast_add]
    by_cases hh : b≤x%(b+l) ∧ x%(b+l)-b<F.h (x/(b+l)) (y/(b+l))
    · have hy' : y%(b+l)≤b := by
        rcases hm' with hx'|hy'
        · change (x+1)%(b+l) ≤ b at hx'
          rw [hmod] at hx'
          omega
        · exact hy'
      simp [DrawH,hh,hy',add_assoc]
    · have hn : ¬(b≤x%(b+l) ∧ x%(b+l)-b<F.h (x/(b+l)) (y/(b+l)) ∧ y%(b+l)≤b) :=
        fun h => hh ⟨h.1,h.2.1⟩
      simp only [DrawH,decide_eq_true_eq,if_neg hn,if_neg hh,Nat.cast_zero,add_zero]
  · have xb : x%(b+l)>b := by omega
    have yb : y%(b+l)≤b := hm.resolve_left (not_le_of_gt xb)
    have yi : y/(b+l) ≤ s := div_bound (by omega) hy
    have xi : x/(b+l)<s := by
      have hd := Nat.div_add_mod x (b+l)
      by_contra! hs
      have hmul := Nat.mul_le_mul_left (b+l) hs
      have hd' : x < (b+l)*s+b := by simpa [dim,Nat.mul_comm] using hx
      omega
    have lift := col_delta F h _ xi _ yi
    have hsub : x%(b+l)-b=l-1 := by omega
    have gLeft : (if DrawH F b x y then (1:F3) else 0) =
        if l-1<F.h (x/(b+l)) (y/(b+l)) then 1 else 0 := by
      simp [DrawH,xb.le,hsub,yb]
    simp only [correction,hdiv,hmod,Nat.zero_sub,Nat.zero_min,Nat.cast_zero,add_zero,
      Nat.sub_eq_zero_of_le yb,hsub,lift,gLeft,add_assoc]
    rw [← last_cast (by omega) (F.capH (x/(b+l)) (y/(b+l)))]

theorem correct_v {s l : ℕ} (F : Flow s l) (b : ℕ) (hl : 2≤l) (x y : ℕ)
    (hm : inside b l x y) (hm' : inside b l x (y+1)) :
    correction F b x (y+1) = correction F b x y + (if DrawV F b x y then 1 else 0) := by
  have hp : 0<b+l := by omega
  by_cases xB : x%(b+l)≤b
  · rcases next_coord hp (x := y) with ⟨hr,hdiv,hmod⟩|⟨hr,hdiv,hmod⟩
    · simp only [correction,hdiv,hmod,Nat.sub_eq_zero_of_le xB,Nat.zero_min,Nat.cast_zero,add_zero,
        min_inc,Nat.cast_add]
      by_cases hh : b≤y%(b+l) ∧ y%(b+l)-b<F.v (x/(b+l)) (y/(b+l))
      · simp [DrawV,hh,xB,add_assoc]
      · simp [DrawV,hh,xB]
    · have hb : b≤y%(b+l) := by omega
      have hsub : y%(b+l)-b=l-1 := by omega
      have flag : (if DrawV F b x y then (1:F3) else 0) =
          if l-1<F.v (x/(b+l)) (y/(b+l)) then 1 else 0 := by
        simp [DrawV,hb,xB,hsub]
      simp only [correction,hdiv,hmod,Nat.sub_eq_zero_of_le xB,Nat.zero_sub,Nat.zero_min,
        Nat.cast_zero,add_zero,hsub,flag,colPrefix,sum_range_succ,add_assoc]
      rw [← last_cast (by omega) (F.capV (x/(b+l)) (y/(b+l)))]
  · have yB : y%(b+l)≤b := hm.resolve_left xB
    have yB' : (y+1)%(b+l)≤b := hm'.resolve_left xB
    have hn : y%(b+l)+1<b+l := by omega
    have hd : (y+1)/(b+l)=y/(b+l) := by
      rcases next_coord hp (x := y) with h|h
      · exact h.2.1
      · exact (by omega : False).elim
    simp [correction,DrawV,hd,yB,yB',xB]

theorem shift_arith {R : Type*} [CommRing R] (x y z d : R) :
    ((x+1)+y-2*(z+d) = (x+y-2*z)+1-2*d) ∧
      (x+(y+1)-2*(z+d) = (x+y-2*z)+1-2*d) := by
  constructor <;> ring

theorem paint_h {s l : ℕ} (F : Flow s l) (b : ℕ) (hl : 2≤l)
    (h : ∀ i<s,∀ j<s, (3:ℤ) ∣ flowNet F i j) (x y : ℕ)
    (hx : x<dim s b l) (hy : y≤dim s b l) (hm : inside b l x y) (hm' : inside b l (x+1) y) :
    paint F b x y≠paint F b (x+1) y ∧
      step (paint F b x y) (paint F b (x+1) y) = 1-2*bit (DrawH F b x y) := by
  have eq : (paint F b (x+1) y : F3) =
      (paint F b x y:F3)+1-2*(if DrawH F b x y then 1 else 0) := by
    unfold paint
    rw [correct_h F b hl h x y hx hy hm hm',Nat.cast_add,Nat.cast_one]
    exact (shift_arith (R := F3) _ _ _ _).1
  rw [eq]
  exact step_draw _ _

theorem paint_v {s l : ℕ} (F : Flow s l) (b : ℕ) (hl : 2≤l) (x y : ℕ)
    (hm : inside b l x y) (hm' : inside b l x (y+1)) :
    paint F b x y≠paint F b x (y+1) ∧
      step (paint F b x y) (paint F b x (y+1)) = 1-2*bit (DrawV F b x y) := by
  have eq : (paint F b x (y+1) : F3) =
      (paint F b x y:F3)+1-2*(if DrawV F b x y then 1 else 0) := by
    unfold paint
    rw [correct_v F b hl x y hm hm',Nat.cast_add,Nat.cast_one]
    exact (shift_arith (R := F3) _ _ _ _).2
  rw [eq]
  exact step_draw _ _

theorem paint_legal {s l : ℕ} (F : Flow s l) (b : ℕ) (hl : 2≤l)
    (h : ∀ i<s,∀ j<s, (3:ℤ) ∣ flowNet F i j) :
    legal (dim s b l) b l (paint F b) := by
  intro x hx y hy hm
  exact ⟨fun hx h' => (paint_h F b hl h x y hx hy hm h').1,
    fun _ h' => (paint_v F b hl x y hm h').1⟩

theorem paint_rim {s l : ℕ} (F : Flow s l) (b : ℕ) (hl : 2≤l)
    (h : ∀ i<s,∀ j<s, (3:ℤ) ∣ flowNet F i j) : rim (dim s b l) (paint F b) := by
  intro x hx y hy hb
  let p := b+l
  have hp : 0<p := by unfold p; omega
  have hb' : b<p := by unfold p; omega
  have HD : dim s b l / (b+l)=s := div_block hp hb'
  have HR : dim s b l % (b+l)=b := mod_block hb'
  have hZ : correction F b x y = 0 := by
    rcases hb with rfl|rfl|rfl|rfl
    · simp [correction,colPrefix,F.stopV]
    · simp only [correction,HD,HR,Nat.sub_self,Nat.zero_min,Nat.cast_zero,add_zero]
      simp [colPrefix,F.stopV]
    · simp [correction,colPrefix,F.stopH]
    · simp only [correction,HD,HR,Nat.sub_self,Nat.zero_min,Nat.cast_zero,add_zero,(F.stopH _).2,Nat.min_zero]
      have ht (i : ℕ) (hi : i ≤ s) : colPrefix F i s=0 := by
        induction i with
        | zero => simp [colPrefix,F.stopV]
        | succ i ih =>
          rw [col_delta F h i (by omega) s le_rfl,ih (by omega),(F.stopH i).2,Nat.cast_zero,add_zero]
      exact ht _ (div_bound (by omega) hx)
  have e : (paint F b x y : F3) = ((x+y:ℕ):F3) := by
    unfold paint
    rw [hZ,mul_zero,sub_zero,Nat.cast_add]
  rw [e]
  exact ZMod.val_natCast 3 (x+y)

theorem clip_sum {l n : ℕ} (hn : n≤l) :
    (∑ i∈range l, bit (decide (i<n))) = (n:ℤ) := by
  have eq : (range l).filter (fun i => i<n) = range n := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp only [bit,decide_eq_true_eq,← sum_filter,eq,sum_const,card_range]
  simp

theorem draw_net {s l : ℕ} (F : Flow s l) (b : ℕ) (hl : 2≤l)
    (h : ∀ i<s,∀ j<s, (3:ℤ) ∣ flowNet F i j) (i j : ℕ) (hi : i<s) (hj : j<s) :
    around l (paint F b) (loc b l i) (loc b l j)=2*flowNet F i j := by
  let p := b+l
  have hp : 0<p := by unfold p; omega
  have hB : b<p := by unfold p; omega
  let x := loc b l i
  let y := loc b l j
  have xb : x%p=b := mod_block hB
  have yb : y%p=b := mod_block hB
  have xd : x/p=i := div_block hp hB
  have yd : y/p=j := div_block hp hB
  have xe : x+l=(i+1)*p := loc_end _ _ _
  have ye : y+l=(j+1)*p := loc_end _ _ _
  have xte : (x+l)%p=0 := by rw [xe]; simp
  have yte : (y+l)%p=0 := by rw [ye]; simp
  have xdi : (x+l)/p=i+1 := by rw [xe,Nat.mul_div_cancel _ hp]
  have ydi : (y+l)/p=j+1 := by rw [ye,Nat.mul_div_cancel _ hp]
  have Xbd := loc_bound (b := b) (l := l) hi
  have Ybd := loc_bound (b := b) (l := l) hj
  have H (z : ℕ) (hz : z%p≤b) (hb : z≤dim s b l) :
      (∑ a∈range l, step (paint F b (x+a) z) (paint F b (x+a+1) z)) =
        (l:ℤ)-2*F.h i (z/p) := by
    have eq : ∀ a∈range l, step (paint F b (x+a) z) (paint F b (x+a+1) z) =
        1-2*bit (decide (a<F.h i (z/p))) := by
      intro a ha
      have ha' := mem_range.mp ha
      have he : x+a=i*p+(b+a) := by simp [x,loc,p,Nat.add_assoc]
      have hm : (x+a)%p=b+a := he ▸ mod_block (by unfold p; omega : b+a<p)
      have hd : (x+a)/p=i := he ▸ div_block hp (by unfold p; omega : b+a<p)
      have HS := (paint_h F b hl h (x+a) z (by unfold dim; change x+l≤_ at Xbd; omega)
        hb (Or.inr hz) (Or.inr hz)).2
      have Hdraw : DrawH F b (x+a) z=decide (a<F.h i (z/p)) := by
        unfold DrawH
        simp [hm,hd,hz,p]
      rwa [Hdraw] at HS
    rw [sum_congr rfl eq,Finset.sum_sub_distrib,← Finset.mul_sum,clip_sum (F.capH _ _)]
    simp
  have V (z : ℕ) (hz : z%p≤b) :
      (∑ a∈range l, step (paint F b z (y+a)) (paint F b z (y+a+1))) =
        (l:ℤ)-2*F.v (z/p) j := by
    have eq : ∀ a∈range l, step (paint F b z (y+a)) (paint F b z (y+a+1)) =
        1-2*bit (decide (a<F.v (z/p) j)) := by
      intro a ha
      have ha' := mem_range.mp ha
      have he : y+a=j*p+(b+a) := by simp [y,loc,p,Nat.add_assoc]
      have hm : (y+a)%p=b+a := he ▸ mod_block (by unfold p; omega : b+a<p)
      have hd : (y+a)/p=j := he ▸ div_block hp (by unfold p; omega : b+a<p)
      have HV := (paint_v F b hl z (y+a) (Or.inl hz) (Or.inl hz)).2
      have Hdraw : DrawV F b z (y+a)=decide (a<F.v (z/p) j) := by
        unfold DrawV
        simp [hm,hd,hz,p]
      rwa [Hdraw] at HV
    rw [sum_congr rfl eq,Finset.sum_sub_distrib,← Finset.mul_sum,clip_sum (F.capV _ _)]
    simp
  change around l (paint F b) x y=_
  unfold around
  rw [H y (by omega) (by unfold dim; change y+l≤_ at Ybd; omega),V (x+l) (by omega),
    H (y+l) (by omega) (by unfold dim; exact Ybd.trans (by omega)),V x (by omega),
    yd,xdi,ydi,xd,flowNet]
  ring

abbrev Table := ℕ→ℕ→ℤ

def lSide (x y : ℕ) := x=0 ∧ y=1
def vSide (x y : ℕ) := x=1 ∧ y=2
def middle (x y : ℕ) := x=1 ∧ y=1
def far (x y : ℕ) := x=2 ∧ y=0

noncomputable def localW (q : ℕ) (u : Bool) (x y : ℕ) : ℤ :=
  if lSide x y ∨ vSide x y then -(q:ℤ)-(if u then 1 else 0)
  else if middle x y then 2*q+(if u then 1 else 0)
  else if far x y then (if u then 1 else 0) else 0

def locH (q : ℕ) (u : Bool) (x y : ℕ) : ℕ :=
  if x=1 ∧ y=2 then (3*q+if u then 2 else 0)
  else if u ∧ ((x=0 ∧ y=1) ∨ (x=1 ∧ y=1) ∨ (x=2 ∧ (y=1 ∨ y=2))) then 1 else 0

def locV (q : ℕ) (u : Bool) (x y : ℕ) : ℕ :=
  if x=1 ∧ y=1 then (3*q+if u then 2 else 0)
  else if u ∧ (x=2 ∧ y=0) then 2
  else if u ∧ ((x=1 ∧ y=0) ∨ (x=2 ∧ y=2)) then 1 else 0

theorem flowH_cap (q : ℕ) (u : Bool) (x y : ℕ) : locH q u x y≤3*q+2 := by
  cases u <;> unfold locH <;> split <;> simp_all <;> split <;> omega

theorem flowV_cap (q : ℕ) (u : Bool) (x y : ℕ) : locV q u x y≤3*q+2 := by
  cases u <;> unfold locV <;> split <;> simp_all <;> split <;> simp_all <;> split <;> omega

theorem edgeH_zero (q : ℕ) (u : Bool) (x : ℕ) : locH q u x 0=0 := by simp [locH]
theorem edgeV_zero (q : ℕ) (u : Bool) (y : ℕ) : locV q u 0 y=0 := by simp [locV]

theorem local_div (q : ℕ) (u : Bool) (a b : Fin 3) :
    (locH q u a.val ((b.val+1)%3):ℤ)+(locV q u a.val b.val:ℤ)-
      (locH q u a.val b.val:ℤ)-(locV q u ((a.val+1)%3) b.val:ℤ) = 3*localW q u a.val b.val := by
  fin_cases a <;> fin_cases b <;> cases u <;>
    simp [locH,locV,localW,lSide,vSide,middle,far] <;> ring

noncomputable def mode {k : ℕ} (u : Finset (Fin k×Fin k)) (x y : ℕ) : Bool :=
  if hx : x/3<k then if hy : y/3<k then decide ((⟨x/3,hx⟩,⟨y/3,hy⟩)∈u) else false else false

noncomputable def tiled (q : ℕ) {k : ℕ} (u : Finset (Fin k×Fin k)) (x y : ℕ) : ℤ :=
  localW q (mode u x y) (x%3) (y%3)

noncomputable def plot (q : ℕ) {k : ℕ} (u : Finset (Fin k×Fin k)) : Profile (3*k) :=
  fun t => tiled q u t.1.val t.2.val

noncomputable def layoutFlow (q : ℕ) {k : ℕ} (u : Finset (Fin k×Fin k)) : Flow (3*k) (3*q+2) where
  h x y := locH q (mode u x y) (x%3) (y%3)
  v x y := locV q (mode u x y) (x%3) (y%3)
  capH := fun _ _ => flowH_cap _ _ _ _
  capV := fun _ _ => flowV_cap _ _ _ _
  stopH := fun i => by
    have h : (3*k)%3=0 := Nat.mul_mod_right 3 k
    simpa only [Nat.zero_mod,h] using And.intro (edgeH_zero q (mode u i 0) _) (edgeH_zero q (mode u i (3*k)) _)
  stopV := fun j => by
    have h : (3*k)%3=0 := Nat.mul_mod_right 3 k
    simpa only [Nat.zero_mod,h] using And.intro (edgeV_zero q (mode u 0 j) _) (edgeV_zero q (mode u (3*k) j) _)

theorem tiled_net (q : ℕ) {k : ℕ} (u : Finset (Fin k×Fin k)) (x y : ℕ) :
    flowNet (layoutFlow q u) x y=3*tiled q u x y := by
  have modX : (x+1)%3=(x%3+1)%3 := by rw [Nat.add_mod x 1 3]
  have modY : (y+1)%3=(y%3+1)%3 := by rw [Nat.add_mod y 1 3]
  have sameH : locH q (mode u x (y+1)) (x%3) ((y+1)%3) =
      locH q (mode u x y) (x%3) ((y%3+1)%3) := by
    rcases next_coord (by decide : 0<3) (x := y) with ⟨_,hd,_⟩|⟨_,_,he⟩
    · have hm : mode u x (y+1)=mode u x y := by simp [mode,hd]
      rw [hm,modY]
    · simp [he,← modY,edgeH_zero]
  have sameV : locV q (mode u (x+1) y) ((x+1)%3) (y%3) =
      locV q (mode u x y) ((x%3+1)%3) (y%3) := by
    rcases next_coord (by decide : 0<3) (x := x) with ⟨_,hd,_⟩|⟨_,_,he⟩
    · have hm : mode u (x+1) y=mode u x y := by simp [mode,hd]
      rw [hm,modX]
    · simp [he,← modX,edgeV_zero]
  unfold flowNet
  simp only [layoutFlow,sameH,sameV]
  exact local_div q (mode u x y) ⟨x%3,Nat.mod_lt _ (by decide)⟩ ⟨y%3,Nat.mod_lt _ (by decide)⟩

def fits (s b l : ℕ) (w : Profile s) :=
  ∃ c : Paint, legal (dim s b l) b l c ∧ rim (dim s b l) c ∧
    ∀ i : Fin s×Fin s, around l c (loc b l i.1.val) (loc b l i.2.val)=6*w i

theorem plot_fits (q b : ℕ) {k : ℕ} (u : Finset (Fin k×Fin k)) :
    fits (3*k) b (3*q+2) (plot q u) := by
  let F := layoutFlow q u
  have h : ∀ i<3*k,∀ j<3*k, (3:ℤ) ∣ flowNet F i j :=
    fun i _ j _ => ⟨_,tiled_net q u i j⟩
  refine ⟨paint F b,paint_legal F b (by omega) h,paint_rim F b (by omega) h,?_⟩
  rintro ⟨i,j⟩
  rw [draw_net F b (by omega) h _ _ i.isLt j.isLt]
  change 2*flowNet (layoutFlow q u) i.val j.val=6*tiled q u i.val j.val
  rw [tiled_net]
  ring

theorem local_sum (q : ℕ) (u : Bool) :
    (∑ x∈range 3,∑ y∈range 3, localW q u x y)=0 := by
  cases u <;> simp [sum_range_succ,sum_range_one,localW,lSide,vSide,middle,far] <;> ring

theorem mode_tile {k : ℕ} (u : Finset (Fin k×Fin k)) (a b x y : ℕ) (hx : x<3) (hy : y<3) :
    mode u (3*a+x) (3*b+y)=mode u (3*a) (3*b) := by
  have hx' : (3*a+x)/3=a := by rw [Nat.mul_comm]; exact div_block (by decide) hx
  have hy' : (3*b+y)/3=b := by rw [Nat.mul_comm]; exact div_block (by decide) hy
  simp [mode,hx',hy']

theorem tile_value (q : ℕ) {k : ℕ} (u : Finset (Fin k×Fin k)) (a b x y : ℕ) (hx : x<3) (hy : y<3) :
    tiled q u (3*a+x) (3*b+y)=localW q (mode u (3*a) (3*b)) x y := by
  have h₁ : (3*a+x)%3=x := by rw [Nat.mul_comm]; exact mod_block hx
  have h₂ : (3*b+y)%3=y := by rw [Nat.mul_comm]; exact mod_block hy
  simp only [tiled,mode_tile u a b x y hx hy,h₁,h₂]

theorem tile_sum (q : ℕ) {k : ℕ} (u : Finset (Fin k×Fin k)) (a b : ℕ) :
    (∑ x∈range 3,∑ y∈range 3, tiled q u (3*a+x) (3*b+y))=0 := by
  have he : (∑ x∈range 3,∑ y∈range 3, tiled q u (3*a+x) (3*b+y)) =
      ∑ x∈range 3,∑ y∈range 3, localW q (mode u (3*a) (3*b)) x y :=
    sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => tile_value q u a b x y (mem_range.mp hx) (mem_range.mp hy)))
  rw [he,local_sum]

def rowSum (f : ℕ→Bool) (n : ℕ) : ℤ := ∑ i∈range n,bit (f i)

def segSum (f : ℕ→Bool) (a b : ℕ) := rowSum f b-rowSum f a

theorem sum_zero_face (f : ℕ→Bool) (n : ℕ) (h : ∀ i<n,f i=false) : rowSum f n=0 := by
  apply sum_eq_zero
  intro i hi
  simp [h i (mem_range.mp hi),bit]

theorem seg_bound (f : ℕ→Bool) {a b : ℕ} (h : a≤b) :
    0 ≤ segSum f a b ∧ segSum f a b ≤ (b-a:ℕ) := by
  have he : segSum f a b = ∑ i∈range (b-a),bit (f (a+i)) := by
    unfold segSum rowSum
    conv_lhs => rw [show b=a+(b-a) by omega,sum_range_add]
    abel
  rw [he]
  exact ⟨sum_nonneg (fun _ _ => bit_nonneg _),
    (sum_le_sum (fun i _ => bit_le (f (a+i)))).trans_eq (by simp)⟩

theorem seg_mono (f : ℕ→Bool) (i : ℕ) {a b : ℕ} (h : a≤b) :
    segSum f i a ≤ segSum f i b := by
  have h := (seg_bound f h).1
  unfold segSum at *
  omega

def total (w : Table) (x y : ℕ) := ∑ a∈range x,∑ b∈range y,w a b

def blockSum (w : Table) (a b x y : ℕ) := ∑ i∈range x,∑ j∈range y,w (a+i) (b+j)

theorem prefix_sub (w : Table) (a b x y : ℕ) :
    total w (a+x) (b+y)-total w a (b+y)-total w (a+x) b+total w a b=blockSum w a b x y := by
  unfold total blockSum
  rw [sum_range_add,sum_range_add]
  have h (i : ℕ) : (∑ j∈range (b+y),w (a+i) j) =
      (∑ j∈range b,w (a+i) j)+(∑ j∈range y,w (a+i) (b+j)) := sum_range_add _ _ _
  simp only [h,sum_add_distrib]
  abel

theorem total_tiles (w : Table)
    (h : ∀ a b, blockSum w (3*a) (3*b) 3 3=0) (x y : ℕ) :
    total w (3*x) (3*y)=0 := by
  unfold total
  rw [Nat.mul_comm 3 x,Nat.mul_comm 3 y,mul_block]
  apply sum_eq_zero
  intro a _
  simp_rw [mul_block (p := 3) (k := y)]
  rw [sum_comm]
  exact sum_eq_zero (fun b _ => by simpa [blockSum,Nat.mul_comm] using h a b)

structure FluxFor (s b l : ℕ) (w : Table) where
  H : Marks
  V : Marks
  ord : Ordinary (dim s b l) b l H V
  rimMarks : Border (dim s b l) H V
  netW : ∀ i<s,∀ j<s, net H V (loc b l i) (loc b l j) l=3*w i j

theorem from_paint {s b l : ℕ} (hl : 0<l) (w : Profile s) (W : Table)
    (hEq : ∀ i : Fin s×Fin s, w i=W i.1.val i.2.val) (hF : fits s b l w) :
    Nonempty (FluxFor s b l W) := by
  obtain ⟨c,hC,hR,hW⟩ := hF
  refine ⟨⟨ht c,vt c,ord_color hl hC,rim_color hR,?_⟩⟩
  intro i hi j hj
  have hw := hW (⟨i,hi⟩,⟨j,hj⟩)
  rw [around_net,hEq] at hw
  change 2*net (ht c) (vt c) (loc b l i) (loc b l j) l=6*W i j at hw
  omega

theorem flux_prefix {s b l : ℕ} {w : Table} (F : FluxFor s b l w)
    (i j x y : ℕ) (hi : i ≤ s) (hj : j ≤ s) (hx : x≤b) (hy : y≤b) :
    rowSum (fun x' => F.H x' (j*(b+l)+y)) (i*(b+l)+x) -
      rowSum (F.V (i*(b+l)+x)) (j*(b+l)+y) = 3*total w i j := by
  have h := prefix_rect s b l i j x y hi hj hx hy F.H F.V F.ord
  have ih : i*(b+l)+x≤dim s b l := Nat.add_le_add (Nat.mul_le_mul_right _ hi) hx
  have jh : j*(b+l)+y≤dim s b l := Nat.add_le_add (Nat.mul_le_mul_right _ hj) hy
  have hH := sum_zero_face (fun t => F.H t 0) _ (fun a ha => (F.rimMarks a (ha.trans_le ih)).1)
  have hV := sum_zero_face (F.V 0) _ (fun a ha => (F.rimMarks a (ha.trans_le jh)).2.2.1)
  have he : ∑ a∈range i,∑ c∈range j,net F.H F.V (loc b l a) (loc b l c) l=3*total w i j := by
    unfold total
    simp only [Finset.mul_sum]
    exact sum_congr rfl (fun a ha => sum_congr rfl (fun c hc => F.netW _ ((mem_range.mp ha).trans_le hi)
      _ ((mem_range.mp hc).trans_le hj)))
  rw [he] at h
  unfold rect at h
  simp only [Nat.zero_add,sum_sub_distrib] at h
  change rowSum (fun t => F.H t (j*(b+l)+y)) (i*(b+l)+x)-rowSum (fun t => F.H t 0) (i*(b+l)+x) +
    (rowSum (F.V 0) (j*(b+l)+y)-rowSum (F.V (i*(b+l)+x)) (j*(b+l)+y)) = _ at h
  rw [hH,hV,sub_zero,zero_sub] at h
  simpa only [sub_eq_add_neg] using h

theorem prefix_sign_x {s b l : ℕ} {w : Table} (F : FluxFor s b l w) (i : ℕ) (hi : i ≤ s) :
    total w i s ≤ 0 := by
  have hD : i*(b+l)+0≤dim s b l := Nat.add_le_add (Nat.mul_le_mul_right _ hi) (Nat.zero_le _)
  have h := flux_prefix F i s 0 b hi le_rfl (Nat.zero_le _) le_rfl
  have h0 := sum_zero_face _ _ (fun a ha => (F.rimMarks a (ha.trans_le hD)).2.1)
  change rowSum (fun x => F.H x (dim s b l)) _=0 at h0
  unfold dim at h0
  rw [h0] at h
  have he : 0≤rowSum (F.V (i*(b+l)+0)) (dim s b l) := sum_nonneg (fun _ _ => bit_nonneg _)
  unfold dim at he
  omega

theorem prefix_sign_y {s b l : ℕ} {w : Table} (F : FluxFor s b l w) (j : ℕ) (hj : j ≤ s) :
    0 ≤ total w s j := by
  have hD : j*(b+l)+0≤dim s b l := Nat.add_le_add (Nat.mul_le_mul_right _ hj) (Nat.zero_le _)
  have h := flux_prefix F s j b 0 le_rfl hj le_rfl (Nat.zero_le _)
  have h0 := sum_zero_face (F.V (dim s b l)) _ (fun a ha => (F.rimMarks a (ha.trans_le hD)).2.2.2)
  unfold dim at h0
  rw [h0] at h
  have he : 0≤rowSum (fun x => F.H x (j*(b+l)+0)) (dim s b l) := sum_nonneg (fun _ _ => bit_nonneg _)
  unfold dim at he
  omega

theorem vertex_zero_cut {s b l : ℕ} {w : Table} (F : FluxFor s b l w) (i : ℕ) (hi : i ≤ s)
    (hx : total w i s=0) (y : ℕ) (hy : y≤dim s b l) :
    rowSum (F.V (i*(b+l))) y=0 := by
  have hD : i*(b+l)+0≤dim s b l := Nat.add_le_add (Nat.mul_le_mul_right _ hi) (Nat.zero_le _)
  have h := flux_prefix F i s 0 b hi le_rfl (Nat.zero_le _) le_rfl
  have h0 := sum_zero_face (fun t => F.H t (dim s b l)) _ (fun a ha => (F.rimMarks a (ha.trans_le hD)).2.1)
  unfold dim at h0
  rw [h0,hx] at h
  have he : rowSum (F.V (i*(b+l))) (dim s b l)=0 := by
    simp only [Nat.add_zero,mul_zero,zero_sub,neg_eq_zero] at h
    exact h
  have hh : 0≤rowSum (F.V (i*(b+l))) y := sum_nonneg (fun _ _ => bit_nonneg _)
  have hh' := (seg_bound (F.V (i*(b+l))) hy).1
  unfold segSum at hh'
  omega

theorem horizontal_zero_cut {s b l : ℕ} {w : Table} (F : FluxFor s b l w) (i : ℕ) (hi : i ≤ s)
    (hx : total w s i=0) (x : ℕ) (hy : x≤dim s b l) :
    rowSum (fun t => F.H t (i*(b+l))) x=0 := by
  have hD : i*(b+l)+0≤dim s b l := Nat.add_le_add (Nat.mul_le_mul_right _ hi) (Nat.zero_le _)
  have h := flux_prefix F s i b 0 le_rfl hi le_rfl (Nat.zero_le _)
  have h0 := sum_zero_face (F.V (dim s b l)) _ (fun a ha => (F.rimMarks a (ha.trans_le hD)).2.2.2)
  unfold dim at h0
  rw [h0,hx] at h
  have he : rowSum (fun t => F.H t (i*(b+l))) (dim s b l)=0 := by simpa [dim] using h
  have hh : 0≤rowSum (fun t => F.H t (i*(b+l))) x := sum_nonneg (fun _ _ => bit_nonneg _)
  have hh' := (seg_bound (fun t => F.H t (i*(b+l))) hy).1
  unfold segSum at hh'
  omega

theorem tile_prefix_flux {s b l : ℕ} {w : Table} (F : FluxFor s b l w)
    (i j x y u v : ℕ) (hi : i+x ≤ s) (hj : j+y ≤ s) (hu : u≤b) (hv : v≤b)
    (hX : total w i s=0) (hY : total w s j=0) :
    segSum (fun t => F.H t ((j+y)*(b+l)+v)) (i*(b+l)) ((i+x)*(b+l)+u) -
      segSum (F.V ((i+x)*(b+l)+u)) (j*(b+l)) ((j+y)*(b+l)+v) =
      3*blockSum w i j x y := by
  have hlx : i ≤ s := by omega
  have hly : j ≤ s := by omega
  have xBd : (i+x)*(b+l)+u≤dim s b l := Nat.add_le_add (Nat.mul_le_mul_right _ hi) hu
  have yBd : (j+y)*(b+l)+v≤dim s b l := Nat.add_le_add (Nat.mul_le_mul_right _ hj) hv
  have xBd' : i*(b+l)+0≤dim s b l := Nat.add_le_add (Nat.mul_le_mul_right _ hlx) (Nat.zero_le _)
  have yBd' : j*(b+l)+0≤dim s b l := Nat.add_le_add (Nat.mul_le_mul_right _ hly) (Nat.zero_le _)
  have H₁ := flux_prefix F (i+x) (j+y) u v hi hj hu hv
  have H₂ := flux_prefix F i (j+y) 0 v hlx hj (Nat.zero_le _) hv
  have H₃ := flux_prefix F (i+x) j u 0 hi hly hu (Nat.zero_le _)
  have H₄ := flux_prefix F i j 0 0 hlx hly (Nat.zero_le _) (Nat.zero_le _)
  simp only [Nat.add_zero] at H₂ H₃ H₄
  have vx := vertex_zero_cut F i hlx hX _ yBd
  have vy := vertex_zero_cut F i hlx hX _ yBd'
  have hx := horizontal_zero_cut F j hly hY _ xBd
  have hy := horizontal_zero_cut F j hly hY _ xBd'
  simp only [Nat.add_zero] at vy hy
  rw [vx,sub_zero] at H₂
  rw [hx,zero_sub] at H₃
  rw [hy,vy] at H₄
  have ht := prefix_sub w i j x y
  unfold segSum
  omega

def cutH {s b l : ℕ} {w : Table} (F : FluxFor s b l w) (i j x y u v : ℕ) :=
  segSum (fun t => F.H t ((j+y)*(b+l)+v)) (i*(b+l)) ((i+x)*(b+l)+u)

def cutV {s b l : ℕ} {w : Table} (F : FluxFor s b l w) (i j x y u v : ℕ) :=
  segSum (F.V ((i+x)*(b+l)+u)) (j*(b+l)) ((j+y)*(b+l)+v)

theorem cutH_nonneg {s b l : ℕ} {w : Table} (F : FluxFor s b l w) (i j x y u v : ℕ) :
    0 ≤ cutH F i j x y u v :=
  (seg_bound _ ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))).1

theorem cutV_nonneg {s b l : ℕ} {w : Table} (F : FluxFor s b l w) (i j x y u v : ℕ) :
    0 ≤ cutV F i j x y u v :=
  (seg_bound _ ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))).1

theorem cutH_mono {s b l : ℕ} {w : Table} (F : FluxFor s b l w) (i j y v : ℕ) {x x' u u' : ℕ}
    (h : (i+x)*(b+l)+u≤(i+x')*(b+l)+u') :
    cutH F i j x y u v ≤ cutH F i j x' y u' v :=
  seg_mono _ _ h

theorem cutV_mono {s b l : ℕ} {w : Table} (F : FluxFor s b l w) (i j x u : ℕ) {y y' v v' : ℕ}
    (h : (j+y)*(b+l)+v≤(j+y')*(b+l)+v') :
    cutV F i j x y u v ≤ cutV F i j x y' u v' :=
  seg_mono _ _ h

theorem cut_eq {s b l : ℕ} {w : Table} (F : FluxFor s b l w)
    (i j x y u v : ℕ) (hi : i+x ≤ s) (hj : j+y ≤ s) (hu : u≤b) (hv : v≤b)
    (hX : total w i s=0) (hY : total w s j=0) :
    cutH F i j x y u v-cutV F i j x y u v=3*blockSum w i j x y :=
  tile_prefix_flux F i j x y u v hi hj hu hv hX hY

theorem cutV_zero {s b l : ℕ} {w : Table} (F : FluxFor s b l w)
    (i j x y v : ℕ) (hi : i+x ≤ s) (hj : j+y ≤ s) (hv : v≤b)
    (hX : total w (i+x) s=0) :
    cutV F i j x y 0 v=0 := by
  have h₁ : (j+y)*(b+l)+v≤dim s b l := Nat.add_le_add (Nat.mul_le_mul_right _ hj) hv
  have h₂ : j*(b+l)≤dim s b l := by
    exact (Nat.mul_le_mul_right _ (show j ≤ j+y by omega)).trans ((Nat.le_add_right _ _).trans h₁)
  simp only [cutV,segSum,Nat.add_zero,vertex_zero_cut F _ hi hX _ h₁,vertex_zero_cut F _ hi hX _ h₂,sub_zero]

theorem cutH_zero {s b l : ℕ} {w : Table} (F : FluxFor s b l w)
    (i j x y u : ℕ) (hi : i+x ≤ s) (hj : j+y ≤ s) (hu : u≤b)
    (hY : total w s (j+y)=0) :
    cutH F i j x y u 0=0 := by
  have h₁ : (i+x)*(b+l)+u≤dim s b l := Nat.add_le_add (Nat.mul_le_mul_right _ hi) hu
  have h₂ : i*(b+l)≤dim s b l := by
    exact (Nat.mul_le_mul_right _ (show i ≤ i+x by omega)).trans ((Nat.le_add_right _ _).trans h₁)
  simp only [cutH,segSum,Nat.add_zero,horizontal_zero_cut F _ hj hY _ h₁,
    horizontal_zero_cut F _ hj hY _ h₂,sub_zero]

theorem shoulder (a b l : ℕ) : (a+1)*(b+l)+b+l=(a+2)*(b+l) := by ring

theorem cutV_gap {s b l : ℕ} {w : Table} (F : FluxFor s b l w) (i j x u : ℕ) :
    cutV F i j x 2 u 0-cutV F i j x 1 u b ≤ (l:ℤ) := by
  unfold cutV segSum
  simp only [Nat.add_zero]
  have he := shoulder j b l
  have hb := (seg_bound (F.V ((i+x)*(b+l)+u))
    (show (j+1)*(b+l)+b ≤ (j+2)*(b+l) by omega)).2
  have hn : (j+2)*(b+l)-((j+1)*(b+l)+b)=l := by omega
  rw [hn] at hb
  unfold segSum at hb
  omega

theorem cutH_gap {s b l : ℕ} {w : Table} (F : FluxFor s b l w) (i j y v : ℕ) :
    cutH F i j 2 y 0 v-cutH F i j 1 y b v ≤ (l:ℤ) := by
  unfold cutH segSum
  simp only [Nat.add_zero]
  have he := shoulder i b l
  have hb := (seg_bound (fun t => F.H t ((j+y)*(b+l)+v))
    (show (i+1)*(b+l)+b ≤ (i+2)*(b+l) by omega)).2
  have hn : (i+2)*(b+l)-((i+1)*(b+l)+b)=l := by omega
  rw [hn] at hb
  unfold segSum at hb
  omega

theorem bad_left {s b q : ℕ} {w : Table} (F : FluxFor s b (3*q+2) w) (i j : ℕ)
    (hi : i+3 ≤ s) (hj : j+3 ≤ s) (hX : total w i s=0) (hY : total w s j=0)
    (hR : total w (i+3) s=0)
    (h₁ : blockSum w i j 3 1=0) (h₂ : blockSum w i j 1 1=0)
    (h₃ : blockSum w i j 1 2=-(q:ℤ)-1) : False := by
  have E₁ := cut_eq F i j 3 1 0 b hi (by omega) (Nat.zero_le _) le_rfl hX hY
  have E₂ := cut_eq F i j 1 1 0 b (by omega) (by omega) (Nat.zero_le _) le_rfl hX hY
  have E₃ := cut_eq F i j 1 2 0 0 (by omega) (by omega) (Nat.zero_le _) (Nat.zero_le _) hX hY
  rw [cutV_zero F i j 3 1 b hi (by omega) le_rfl hR,h₁] at E₁
  rw [h₂] at E₂
  rw [h₃] at E₃
  have L := cutH_mono F i j 1 b (x := 1) (x' := 3) (u := 0) (u' := 0)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
  have N := cutV_nonneg F i j 1 1 0 b
  have N' := cutH_nonneg F i j 1 2 0 0
  have B := cutV_gap F i j 1 0
  omega

theorem bad_top {s b q : ℕ} {w : Table} (F : FluxFor s b (3*q+2) w) (i j : ℕ)
    (hi : i+3 ≤ s) (hj : j+3 ≤ s) (hX : total w i s=0) (hY : total w s j=0)
    (hT : total w s (j+3)=0)
    (h₁ : blockSum w i j 2 3=0) (h₂ : blockSum w i j 1 3=-(q:ℤ))
    (h₃ : blockSum w i j 1 2=-(q:ℤ)) (h₄ : blockSum w i j 2 2=(q:ℤ)+1) : False := by
  have E₁ := cut_eq F i j 2 3 0 0 (by omega) hj (Nat.zero_le _) (Nat.zero_le _) hX hY
  have E₂ := cut_eq F i j 1 3 b 0 (by omega) hj le_rfl (Nat.zero_le _) hX hY
  have E₃ := cut_eq F i j 1 2 b 0 (by omega) (by omega) le_rfl (Nat.zero_le _) hX hY
  have E₄ := cut_eq F i j 2 2 0 0 (by omega) (by omega) (Nat.zero_le _) (Nat.zero_le _) hX hY
  rw [cutH_zero F i j 2 3 0 (by omega) hj (Nat.zero_le _) hT,h₁] at E₁
  rw [cutH_zero F i j 1 3 b (by omega) hj le_rfl hT,h₂] at E₂
  rw [h₃] at E₃
  rw [h₄] at E₄
  have L := cutV_mono F i j 1 b (y := 2) (y' := 3) (v := 0) (v' := 0)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
  have N := cutV_nonneg F i j 2 2 0 0
  have N' := cutH_nonneg F i j 1 2 b 0
  have B := cutH_gap F i j 2 0
  omega

def coord {s : ℕ} (t : Fin s×Fin s) : Key := (t.1.val,t.2.val)

theorem coord_inj {s : ℕ} : Function.Injective (coord (s := s)) := by
  intro a b h
  apply Prod.ext
  · exact Fin.ext (congrArg Prod.fst h)
  · exact Fin.ext (congrArg Prod.snd h)

def delta (t : Key) (x y : ℕ) : ℤ := if (x,y)=t then 1 else 0

def shift (w : Table) (up down : Key) (x y : ℕ) :=
  w x y+delta up x y-delta down x y

def exchange {s : ℕ} (w : Profile s) (i j a : Fin s×Fin s) :=
  w a - (if a=i then 1 else 0) + (if a=j then 1 else 0)

theorem exchange_plot (q : ℕ) {k : ℕ} (u : Finset (Fin k×Fin k)) (i j t : Fin (3*k)×Fin (3*k)) :
    exchange (plot q u) i j t = shift (tiled q u) (coord j) (coord i) t.1.val t.2.val := by
  have h (a : Fin (3*k)×Fin (3*k)) :
      (coord t=coord a) ↔ t=a := ⟨fun ha => coord_inj ha,congrArg coord⟩
  unfold exchange plot shift delta
  change _ = tiled q u t.1.val t.2.val+(if coord t=coord j then 1 else 0)-
    (if coord t=coord i then 1 else 0)
  simp only [h]
  ring

theorem sum_delta_one (a n : ℕ) :
    (∑ i∈range n, if i=a then (1:ℤ) else 0) = if a<n then 1 else 0 := by
  simp

theorem total_delta (t : Key) (m n : ℕ) :
    total (delta t) m n = if t.1 < m ∧ t.2 < n then 1 else 0 := by
  have h (i j : ℕ) : delta t i j = (if i=t.1 then 1 else 0)*(if j=t.2 then 1 else 0) := by
    rcases t with ⟨a,b⟩
    by_cases h₁ : i=a <;> by_cases h₂ : j=b <;> simp [delta,h₁,h₂]
  calc
    total (delta t) m n =
        (∑ i∈range m, if i=t.1 then (1:ℤ) else 0)*(∑ j∈range n, if j=t.2 then (1:ℤ) else 0) := by
      simp only [total,h,Finset.sum_mul,Finset.mul_sum]
      rw [sum_comm]
    _ = _ := by
      rw [sum_delta_one,sum_delta_one]
      by_cases h₁ : t.1 < m <;> by_cases h₂ : t.2 < n <;> simp [h₁,h₂]

theorem total_shift (w : Table) (up down : Key) (m n : ℕ) :
    total (shift w up down) m n = total w m n+
      (if up.1 < m ∧ up.2 < n then 1 else 0)-(if down.1 < m ∧ down.2 < n then 1 else 0) := by
  rw [← total_delta up m n,← total_delta down m n]
  simp only [shift,total,sum_sub_distrib,sum_add_distrib]

theorem total_tiled (q : ℕ) {k : ℕ} (u : Finset (Fin k×Fin k)) (i j : ℕ) :
    total (tiled q u) (3*i) (3*j)=0 :=
  total_tiles _ (tile_sum q u) i j

theorem no_tile_crossing {q b k : ℕ} {u v : Finset (Fin k×Fin k)}
    {i j : Fin (3*k)×Fin (3*k)}
    (X : FluxFor (3*k) b (3*q+2) (shift (tiled q u) (coord j) (coord i)))
    (Y : FluxFor (3*k) b (3*q+2) (shift (tiled q v) (coord i) (coord j))) :
    j.1.val/3=i.1.val/3 ∧ j.2.val/3=i.2.val/3 := by
  have hx (a : ℕ) (ha : a ≤ k) : i.1.val < 3*a ↔ j.1.val < 3*a := by
    have L := prefix_sign_x X (3*a) (by omega)
    have R := prefix_sign_x Y (3*a) (by omega)
    rw [total_shift,total_tiled] at L R
    change 0 + (if j.1.val < 3*a ∧ j.2.val < 3*k then 1 else 0) -
      (if i.1.val < 3*a ∧ i.2.val < 3*k then 1 else 0) ≤ 0 at L
    change 0 + (if i.1.val < 3*a ∧ i.2.val < 3*k then 1 else 0) -
      (if j.1.val < 3*a ∧ j.2.val < 3*k then 1 else 0) ≤ 0 at R
    by_cases hi : i.1.val < 3*a <;> by_cases hj : j.1.val < 3*a <;>
      simp [hi,hj,i.2.isLt,j.2.isLt] at *
  have hy (a : ℕ) (ha : a ≤ k) : i.2.val < 3*a ↔ j.2.val < 3*a := by
    have L := prefix_sign_y X (3*a) (by omega)
    have R := prefix_sign_y Y (3*a) (by omega)
    rw [total_shift,total_tiled] at L R
    change 0 ≤ 0 + (if j.1.val < 3*k ∧ j.2.val < 3*a then 1 else 0) -
      (if i.1.val < 3*k ∧ i.2.val < 3*a then 1 else 0) at L
    change 0 ≤ 0 + (if i.1.val < 3*k ∧ i.2.val < 3*a then 1 else 0) -
      (if j.1.val < 3*k ∧ j.2.val < 3*a then 1 else 0) at R
    by_cases hi : i.2.val < 3*a <;> by_cases hj : j.2.val < 3*a <;>
      simp [hi,hj,i.1.isLt,j.1.isLt] at *
  have H₁ := hx (i.1.val/3) (by have := i.1.isLt; omega)
  have H₂ := hx (i.1.val/3+1) (by have := i.1.isLt; omega)
  have H₃ := hy (i.2.val/3) (by have := i.2.isLt; omega)
  have H₄ := hy (i.2.val/3+1) (by have := i.2.isLt; omega)
  omega

def cell {k : ℕ} (a : Fin k×Fin k) (x y : Fin 3) : Fin (3*k)×Fin (3*k) :=
  (⟨3*a.1.val+x.val,by have h := a.1.isLt; have h' := x.isLt; omega⟩,
    ⟨3*a.2.val+y.val,by have h := a.2.isLt; have h' := y.isLt; omega⟩)

theorem mode_cell {k : ℕ} (u : Finset (Fin k×Fin k)) (a : Fin k×Fin k) :
    mode u (3*a.1.val) (3*a.2.val) = decide (a∈u) := by
  have h₁ : (3*a.1.val)/3=a.1.val := by omega
  have h₂ : (3*a.2.val)/3=a.2.val := by omega
  simp [mode,h₁,h₂,a.1.isLt,a.2.isLt]

theorem plot_cell (q : ℕ) {k : ℕ} (u : Finset (Fin k×Fin k)) (a : Fin k×Fin k) (x y : Fin 3) :
    plot q u (cell a x y)=localW q (decide (a∈u)) x.val y.val := by
  unfold plot cell
  rw [tile_value q u _ _ _ _ x.isLt y.isLt, mode_cell]

theorem no_local_rise (q : ℕ) (x y : ℕ) (h : localW q true x y < localW q false x y) :
    (x=0 ∧ y=1) ∨ (x=1 ∧ y=2) := by
  by_cases hn : lSide x y ∨ vSide x y
  · exact hn
  · by_cases hm : middle x y <;> by_cases hf : far x y <;> simp [localW,hn,hm,hf] at h

theorem tile_shift_sum (q : ℕ) {k : ℕ} (u : Finset (Fin k×Fin k)) (a : Fin k×Fin k)
    (ha : a∉u) (d e x y : ℕ) (hx : x ≤ 3) (hy : y ≤ 3) :
    blockSum (shift (tiled q u) (3*a.1.val+1,3*a.2.val+1) (3*a.1.val+d,3*a.2.val+e))
      (3*a.1.val) (3*a.2.val) x y =
    blockSum (shift (localW q false) (1,1) (d,e)) 0 0 x y := by
  unfold blockSum
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have he := tile_value q u a.1.val a.2.val i j ((mem_range.mp hi).trans_le hx) ((mem_range.mp hj).trans_le hy)
  rw [mode_cell,decide_eq_false_iff_not.mpr ha] at he
  simp [shift,delta,he]

theorem tile_borders (q : ℕ) {k : ℕ} (u : Finset (Fin k×Fin k)) (a : Fin k×Fin k)
    (d e : ℕ) (hd : d<3) (he : e<3) :
    let w := shift (tiled q u) (3*a.1.val+1,3*a.2.val+1) (3*a.1.val+d,3*a.2.val+e)
    total w (3*a.1.val) (3*k)=0 ∧ total w (3*k) (3*a.2.val)=0 ∧
      total w (3*a.1.val+3) (3*k)=0 ∧ total w (3*k) (3*a.2.val+3)=0 := by
  intro w
  have hX := a.1.isLt
  have hY := a.2.isLt
  dsimp only [w]
  rw [show 3*a.1.val+3=3*(a.1.val+1) by omega,show 3*a.2.val+3=3*(a.2.val+1) by omega]
  simp only [total_shift,total_tiled,Prod.fst,Prod.snd]
  repeat' constructor <;> split_ifs <;> omega

theorem bad_tile (q b : ℕ) {k : ℕ} (u : Finset (Fin k×Fin k)) (a : Fin k×Fin k)
    (ha : a∉u) (d e : ℕ) (h : (d=0 ∧ e=1) ∨ (d=1 ∧ e=2))
    (Y : FluxFor (3*k) b (3*q+2)
      (shift (tiled q u) (3*a.1.val+1,3*a.2.val+1) (3*a.1.val+d,3*a.2.val+e))) :
    False := by
  have hi : 3*a.1.val+3 ≤ 3*k := by have := a.1.isLt; omega
  have hj : 3*a.2.val+3 ≤ 3*k := by have := a.2.isLt; omega
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨hX,hY,hR,_⟩ := tile_borders q u a 0 1 (by decide) (by decide)
    refine bad_left Y _ _ hi hj hX hY hR ?_ ?_ ?_ <;>
      rw [tile_shift_sum q u a ha _ _ _ _ (by decide) (by decide)] <;>
      simp [blockSum,sum_range_succ,shift,delta,localW,lSide,vSide,middle,far] <;> ring
  · obtain ⟨hX,hY,_,hT⟩ := tile_borders q u a 1 2 (by decide) (by decide)
    refine bad_top Y _ _ hi hj hX hY hT ?_ ?_ ?_ ?_ <;>
      rw [tile_shift_sum q u a ha _ _ _ _ (by decide) (by decide)] <;>
      simp [blockSum,sum_range_succ,shift,delta,localW,lSide,vSide,middle,far] <;> ring

theorem cannot_share (q b : ℕ) {k : ℕ} (u v : Finset (Fin k×Fin k)) (a : Fin k×Fin k)
    (hu : a∈u) (hv : a∉v) (S : Set (Profile (3*k))) (hU : plot q u∈S) (hV : plot q v∈S)
    (insideS : ∀ w∈S, fits (3*k) b (3*q+2) w)
    (ex : ∀ x y, x∈S → y∈S → ∀ i, y i<x i →
      ∃ j, x j<y j ∧ exchange x i j∈S ∧ exchange y j i∈S) : False := by
  have hC : plot q v (cell a 1 1)<plot q u (cell a 1 1) := by
    rw [plot_cell,plot_cell]
    simp [hu,hv,localW,lSide,vSide,middle,far]
  obtain ⟨j,hJ,hU',hV'⟩ := ex _ _ hU hV _ hC
  obtain ⟨X⟩ := from_paint (by omega) _ _
    (exchange_plot q u (cell a 1 1) j) (insideS _ hU')
  obtain ⟨Y⟩ := from_paint (by omega) _ _
    (exchange_plot q v j (cell a 1 1)) (insideS _ hV')
  obtain ⟨hx,hy⟩ := no_tile_crossing X Y
  change j.1.val/3=(3*a.1.val+1)/3 at hx
  change j.2.val/3=(3*a.2.val+1)/3 at hy
  let d := j.1.val-3*a.1.val
  let e := j.2.val-3*a.2.val
  have hd : d<3 := by dsimp [d]; omega
  have he : e<3 := by dsimp [e]; omega
  have hj : j=cell a ⟨d,hd⟩ ⟨e,he⟩ := by
    apply coord_inj
    exact Prod.ext (by change j.1.val=3*a.1.val+d; dsimp [d]; omega)
      (by change j.2.val=3*a.2.val+e; dsimp [e]; omega)
  rw [hj] at hJ Y
  rw [plot_cell,plot_cell,decide_eq_true_eq.mpr hu,decide_eq_false_iff_not.mpr hv] at hJ
  exact bad_tile q b v a hv d e (no_local_rise q d e hJ) Y

theorem family_count (k b q r : ℕ) (U : Fin r→Set (Profile (3*k)))
    (ex : ∀ h x y, x∈U h → y∈U h → ∀ i, y i<x i →
      ∃ j, x j<y j ∧ exchange x i j∈U h ∧ exchange y j i∈U h)
    (cover : ∀ w, fits (3*k) b (3*q+2) w ↔ ∃ h,w∈U h) : 2^(k*k) ≤ r := by
  have H (u : Finset (Fin k×Fin k)) : ∃ h, plot q u∈U h := (cover _).mp (plot_fits q b u)
  let f (u : Finset (Fin k×Fin k)) : Fin r := Classical.choose (H u)
  have hF (u : Finset (Fin k×Fin k)) : plot q u∈U (f u) := Classical.choose_spec (H u)
  have different {u v : Finset (Fin k×Fin k)} (h : f u=f v) (a : Fin k×Fin k)
      (hu : a∈u) (hv : a∉v) : False :=
    cannot_share q b u v a hu hv (U (f u)) (hF u) (h ▸ hF v)
      (fun w hw => (cover w).mpr ⟨_,hw⟩) (ex _)
  have inj : Function.Injective f := by
    intro u v h
    ext a
    exact ⟨fun ha => Classical.byContradiction (different h a ha),
      fun ha => Classical.byContradiction (different h.symm a ha)⟩
  simpa using Fintype.card_le_of_injective f inj

end PEqualNP.Outside.L_lib_2201_aux

theorem PEqualNP.Outside.L_lib_2201 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k b q : ℕ, 0 < b →
  let l := 3*q+2
  let p := b+l
  let D := (3*k)*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin (3*k) × Fin (3*k)
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let move := fun (w : V) (i j a : F) =>
    w a - (if a = i then 1 else 0) + (if a = j then 1 else 0)
  ∀ (r : ℕ) (U : Fin r → Set V),
    (∀ h x y, x ∈ U h → y ∈ U h → ∀ i, y i < x i →
      ∃ j, x j < y j ∧ move x i j ∈ U h ∧ move y j i ∈ U h) →
    (∀ w, fits w ↔ ∃ h, w ∈ U h) → 2^(k*k) ≤ r := by
  classical
  intro k b q _ l p D mesh C legal rim step hx vy around F V fits move r U ex cover
  apply PEqualNP.Outside.L_lib_2201_aux.family_count k b q r U
  · have e (w : V) (i j : F) : PEqualNP.Outside.L_lib_2201_aux.exchange w i j = move w i j := by
      funext a
      by_cases h₁ : a=i <;> by_cases h₂ : a=j <;>
        simp [PEqualNP.Outside.L_lib_2201_aux.exchange,move,h₁,h₂]
    simpa only [e] using ex
  · intro w
    rw [← cover]
    unfold fits PEqualNP.Outside.L_lib_2201_aux.fits
    apply exists_congr
    intro f
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    apply forall_congr'
    intro i
    have hs (a c : Fin 3) : PEqualNP.Outside.L_lib_2201_aux.step a c = step a c := by
      by_cases h : (a.val+1)%3=c.val <;> simp [PEqualNP.Outside.L_lib_2201_aux.step,step,h]
    simp only [PEqualNP.Outside.L_lib_2201_aux.around,PEqualNP.Outside.L_lib_2201_aux.loc,hs,around,hx,vy,l,p]
