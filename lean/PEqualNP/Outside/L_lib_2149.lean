import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2149_aux

open Finset
open scoped BigOperators

abbrev Port := Fin 4
abbrev Point := ℕ × ℕ
abbrev Color := ℕ → ℕ → Fin 3
abbrev Weight := Port → Port → ℤ

def minimum {α : Type*} [Fintype α] [Nonempty α] (f : α → ℤ) : ℤ :=
  univ.inf' univ_nonempty f

theorem minimum_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℤ) (a : α) :
    minimum f≤f a := inf'_le _ (mem_univ a)

theorem minimum_ge {α : Type*} [Fintype α] [Nonempty α] (f : α → ℤ) {z : ℤ}
    (h : ∀ a, z ≤ f a) : z ≤ minimum f := le_inf' _ _ (fun a _ => h a)

theorem minimum_at {α : Type*} [Fintype α] [Nonempty α] (f : α → ℤ) :
    ∃ a, minimum f=f a := by
  obtain ⟨a,_,he⟩ := exists_mem_eq_inf' (s:=(univ : Finset α)) univ_nonempty f
  exact ⟨a,he⟩

def Potential (w : Weight) := ∃ z : Port → ℤ, ∀ i j, z j-z i≤w i j

def Cycles (w : Weight) :=
  ∀ n : ℕ, 0<n → n≤4 → ∀ a : ℕ → Port,
    0≤∑ r∈range n, w (a r) (a ((r+1)%n))

theorem telescope (f : ℕ → ℤ) (n : ℕ) :
    (∑ r∈range n, (f (r+1)-f r))=f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

theorem telescope_cycle (f : ℕ → ℤ) {n : ℕ} (hn : 0<n) :
    (∑ r∈range n, (f ((r+1)%n)-f r))=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [sum_range_succ,Nat.mod_self]
  have h : (∑ r∈range k, (f ((r+1)%(k+1))-f r))=∑ r∈range k, (f (r+1)-f r) := by
    apply sum_congr rfl
    intro i hi
    rw [Nat.mod_eq_of_lt (by have := mem_range.mp hi; omega)]
  rw [h,telescope]
  ring

theorem potentials_to_cycles {w : Weight} (h : Potential w) : Cycles w := by
  obtain ⟨z,hz⟩ := h
  intro n hn _ a
  have he := telescope_cycle (fun i => z (a i)) hn
  have h := sum_le_sum (s:=range n) (fun i _ => hz (a i) (a ((i+1)%n)))
  exact he ▸ h

def tuple (a b c d : Port) (i : ℕ) : Port :=
  if i=0 then a else if i=1 then b else if i=2 then c else d

theorem cycles_extract {w : Weight} (hc : Cycles w) :
    (∀ a, 0≤w a a) ∧ (∀ a b, 0≤w a b+w b a) ∧
    (∀ a b c, 0≤w a b+w b c+w c a) ∧
    ∀ a b c d, 0≤w a b+w b c+w c d+w d a := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    simpa [sum_range_succ] using hc 1 (by decide) (by decide) (fun _ => a)
  · intro a b
    simpa [tuple,sum_range_succ] using hc 2 (by decide) (by decide) (tuple a b b b)
  · intro a b c
    simpa [tuple,sum_range_succ] using hc 3 (by decide) (by decide) (tuple a b c c)
  · intro a b c d
    simpa [tuple,sum_range_succ] using hc 4 (by decide) (by decide) (tuple a b c d)

def no_loop (w : Weight) (i j : Port) : ℤ := if i=j then 0 else w i j

theorem modified_cycles (w : Weight) (hc : Cycles w) :
    let W := no_loop w
    (∀ a b, 0≤W a b+W b a) ∧ (∀ a b c, 0≤W a b+W b c+W c a) ∧
    ∀ a b c d, 0≤W a b+W b c+W c d+W d a := by
  intro W
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cycles_extract hc
  have diag (a : Port) : W a a=0 := if_pos rfl
  have off (a b : Port) (h : a≠b) : W a b=w a b := if_neg h
  have C2 (a b : Port) : 0≤W a b+W b a := by
    by_cases h : a=b
    · subst b
      simp [diag]
    · rw [off _ _ h,off _ _ (Ne.symm h)]
      exact h₂ a b
  have C3 (a b c : Port) : 0≤W a b+W b c+W c a := by
    by_cases h : a=b
    · subst b
      simpa [diag] using C2 a c
    by_cases h' : b=c
    · subst c
      simpa [diag] using C2 a b
    by_cases h'' : c=a
    · subst c
      simpa [diag] using C2 a b
    · rw [off _ _ h,off _ _ h',off _ _ h'']
      exact h₃ a b c
  refine ⟨C2,C3,?_⟩
  intro a b c d
  by_cases h : a=b
  · subst b
    simpa [diag] using C3 a c d
  by_cases h' : b=c
  · subst c
    simpa [diag] using C3 a b d
  by_cases h'' : c=d
  · subst d
    simpa [diag] using C3 a b c
  by_cases ha : d=a
  · subst d
    simpa [diag] using C3 a b c
  · rw [off _ _ h,off _ _ h',off _ _ h'',off _ _ ha]
    exact h₄ a b c d

set_option maxRecDepth 10000 in
theorem repeats : ∀ a b c d e : Port,
    a=b ∨ a=c ∨ a=d ∨ a=e ∨ b=c ∨ b=d ∨ b=e ∨ c=d ∨ c=e ∨ d=e := by decide +kernel

def weight3 (w : Weight) (j : Port) (p : Port × Port × Port) :=
  w p.1 p.2.1+w p.2.1 p.2.2+w p.2.2 j

theorem shorten (w : Weight) (h0 : ∀ a, w a a=0)
    (h₂ : ∀ a b, 0≤w a b+w b a) (h₃ : ∀ a b c, 0≤w a b+w b c+w c a)
    (h₄ : ∀ a b c d, 0≤w a b+w b c+w c d+w d a) (a b c d e : Port) :
    ∃ p, weight3 w e p≤w a b+w b c+w c d+w d e := by
  rcases repeats a b c d e with h|h|h|h|h|h|h|h|h|h
  · subst b
    exact ⟨(a,c,d),by simp [weight3,h0]⟩
  · subst c
    exact ⟨(a,a,d),by have H := h₂ a b; simp [weight3,h0]; omega⟩
  · subst d
    exact ⟨(a,a,a),by have H := h₃ a b c; simp [weight3,h0]; omega⟩
  · subst e
    exact ⟨(a,a,a),by have H := h₄ a b c d; simp [weight3,h0]; omega⟩
  · subst c
    exact ⟨(a,b,d),by simp [weight3,h0]⟩
  · subst d
    exact ⟨(a,a,b),by have H := h₂ b c; simp [weight3,h0]; omega⟩
  · subst e
    exact ⟨(a,a,a),by have H := h₃ b c d; simp [weight3,h0]; omega⟩
  · subst d
    exact ⟨(a,b,c),by simp [weight3,h0]⟩
  · subst e
    exact ⟨(a,a,b),by have H := h₂ c d; simp [weight3,h0]; omega⟩
  · subst e
    exact ⟨(a,b,c),by simp [weight3,h0]⟩

theorem cycles_potential {w : Weight} (h : Cycles w) : Potential w := by
  let W := no_loop w
  have h0 (a : Port) : W a a=0 := if_pos rfl
  have hP (i j : Port) : W i j≤w i j := by
    by_cases h' : i=j
    · subst j
      rw [h0]
      exact (cycles_extract h).1 i
    · exact (if_neg h').le
  obtain ⟨h₂,h₃,h₄⟩ := modified_cycles w h
  let z (j : Port) := minimum (weight3 W j)
  refine ⟨z,fun i j => ?_⟩
  obtain ⟨⟨a,b,c⟩,he⟩ := minimum_at (weight3 W i)
  obtain ⟨p,hC⟩ := shorten W h0 h₂ h₃ h₄ a b c i j
  have hZ := (minimum_le (weight3 W j) p).trans hC
  have hi : z i=W a b+W b c+W c i := he
  have hj : z j≤W a b+W b c+W c i+W i j := hZ
  have hp := hP i j
  omega

def DiffAt {b : ℕ} (cap : Port → Port → Fin (b+1) → Fin (b+1) → ℤ) :=
  ∃ z : Port → ℤ, ∀ i j u v, z j-z i≤cap i j u v

def CyclesAt {b : ℕ} (cap : Port → Port → Fin (b+1) → Fin (b+1) → ℤ) :=
  ∀ n : ℕ, 0<n → n≤4 → ∀ a : ℕ → Port, ∀ u v : ℕ → Fin (b+1),
    0≤∑ r∈range n, cap (a r) (a ((r+1)%n)) (u r) (v r)

theorem diff_cycles {b : ℕ} (cap : Port → Port → Fin (b+1) → Fin (b+1) → ℤ) :
    DiffAt cap ↔ CyclesAt cap := by
  constructor
  · rintro ⟨z,hz⟩ n hn _ a u v
    have H := telescope_cycle (fun i => z (a i)) hn
    exact H ▸ sum_le_sum (s:=range n) (fun r _ => hz (a r) (a ((r+1)%n)) (u r) (v r))
  · intro h
    classical
    let w (i j : Port) := minimum (fun p : Fin (b+1)×Fin (b+1) => cap i j p.1 p.2)
    have hMin (i j : Port) : ∃ p : Fin (b+1)×Fin (b+1), w i j=cap i j p.1 p.2 :=
      minimum_at _
    choose p hp using hMin
    have hc : Cycles w := by
      intro n hn hb a
      have H := h n hn hb a (fun r => (p (a r) (a ((r+1)%n))).1) (fun r => (p (a r) (a ((r+1)%n))).2)
      simpa only [← hp] using H
    obtain ⟨z,hz⟩ := cycles_potential hc
    exact ⟨z,fun i j u v => (hz i j).trans (minimum_le (fun p => cap i j p.1 p.2) (u,v))⟩

def read (f : Color) (p : Point) := f p.1 p.2
def parity (p : Point) : ℤ := (p.1 : ℤ)+p.2
def distance (u v : Point) : ℕ := Nat.dist u.1 v.1+Nat.dist u.2 v.2

def step (a c : Fin 3) : ℤ := if (a.val+1)%3=c.val then 1 else -1

theorem step_choices (a c : Fin 3) : step a c=1 ∨ step a c= -1 := by
  unfold step
  split <;> simp

theorem step_mod : ∀ a c : Fin 3, a≠c → step a c%3=((c.val : ℤ)-a.val)%3 := by decide

theorem square : ∀ a b c d : Fin 3, a≠b → a≠c → b≠d → c≠d →
    step a b+step b d=step a c+step c d := by decide

def trace (f : ℕ → Fin 3) (j : ℕ) : ℤ := ∑ i∈range j, step (f i) (f (i+1))

theorem trace_succ (f : ℕ → Fin 3) (j : ℕ) :
    trace f (j+1)=trace f j+step (f j) (f (j+1)) := by rw [trace,sum_range_succ,trace]

theorem trace_zero (f : ℕ → Fin 3) : trace f 0=0 := by simp [trace]

def Rect (l r b t : ℕ) (u : Point) := l≤u.1 ∧ u.1≤r ∧ b≤u.2 ∧ u.2≤t
def hMove (u : Point) : Point := (u.1+1,u.2)
def vMove (u : Point) : Point := (u.1,u.2+1)

theorem rect_induct {P : Point → Prop} {l r b t : ℕ} (hl : l≤r) (hb : b≤t)
    (h0 : P (l,b))
    (hH : ∀ u, Rect l r b t u → u.1<r → P u → P (hMove u))
    (hV : ∀ u, Rect l r b t u → u.2<t → P u → P (vMove u)) :
    ∀ u, Rect l r b t u → P u := by
  have hh (j : ℕ) (hj : b+j≤t) : P (l,b+j) := by
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      exact hV (l,b+j) ⟨le_rfl,hl,by omega,by omega⟩ (by dsimp; omega) (ih (by omega))
  have hg (i j : ℕ) (hi : l+i≤r) (hj : b+j≤t) : P (l+i,b+j) := by
    induction i with
    | zero => simpa using hh j hj
    | succ i ih =>
      exact hH (l+i,b+j) ⟨by omega,by omega,by omega,hj⟩ (by dsimp; omega) (ih (by omega))
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hx',hy,hy'⟩ := h
  change l≤x at hx
  change x≤r at hx'
  change b≤y at hy
  change y≤t at hy'
  have H := hg (x-l) (y-b) (by omega) (by omega)
  rwa [show l+(x-l)=x by omega,show b+(y-b)=y by omega] at H

def ValidBox (f : Color) (w h : ℕ) :=
  ∀ x≤w, ∀ y≤h,
    (x<w → f x y≠f (x+1) y) ∧ (y<h → f x y≠f x (y+1))

def rectify (f : Color) (z : ℤ) (x y : ℕ) : ℤ :=
  z+trace (f 0) y+trace (fun i => f i y) x

theorem rectify_h (f : Color) (z : ℤ) (x y : ℕ) :
    rectify f z (x+1) y-rectify f z x y=step (f x y) (f (x+1) y) := by
  rw [rectify,trace_succ,rectify]
  ring

theorem rectify_v (f : Color) (w h : ℕ) (hf : ValidBox f w h) (z : ℤ)
    (x y : ℕ) (hx : x≤w) (hy : y<h) :
    rectify f z x (y+1)-rectify f z x y=step (f x y) (f x (y+1)) := by
  induction x with
  | zero =>
    simp only [rectify,trace_zero,add_zero,trace_succ]
    ring
  | succ x ih =>
    have hx' : x<w := by omega
    have sq := square (f x y) (f (x+1) y) (f x (y+1)) (f (x+1) (y+1))
      ((hf x hx'.le y hy.le).1 hx') ((hf x hx'.le y hy.le).2 hy)
      ((hf (x+1) hx y hy.le).2 hy) ((hf x hx'.le (y+1) (by omega)).1 hx')
    have h1 := rectify_h f z x y
    have h2 := rectify_h f z x (y+1)
    have he := ih hx'.le
    omega

def RectProper (f : Color) (l r b t : ℕ) :=
  ∀ u, Rect l r b t u → (u.1<r → read f u≠read f (hMove u)) ∧
    (u.2<t → read f u≠read f (vMove u))

def Height (f : Color) (l r b t : ℕ) (z : Point → ℤ) :=
  (∀ u, Rect l r b t u → z u%3=(read f u).val ∧ z u%2=parity u%2) ∧
  (∀ u, Rect l r b t u → u.1<r → z (hMove u)-z u=step (read f u) (read f (hMove u))) ∧
  ∀ u, Rect l r b t u → u.2<t → z (vMove u)-z u=step (read f u) (read f (vMove u))

theorem step_preserves {a c : Fin 3} {u v p : ℤ}
    (h : a≠c) (hu : u%3=a.val) (hp : u%2=p%2) (hs : v-u=step a c) :
    v%3=c.val ∧ v%2=(p+1)%2 := by
  have hm := step_mod _ _ h
  have ha := a.isLt
  have hc := c.isLt
  rcases step_choices a c with he | he <;> rw [he] at hm hs <;> omega

theorem rect_height (f : Color) {l r b t : ℕ} (hl : l≤r) (hb : b≤t)
    (hf : RectProper f l r b t) (a : ℤ)
    (h3 : a%3=(f l b).val) (h2 : a%2=parity (l,b)%2) :
    ∃ z, Height f l r b t z ∧ z (l,b)=a := by
  let g (i j : ℕ) := f (l+i) (b+j)
  have gP : ValidBox g (r-l) (t-b) := by
    intro i hi j hj
    have h := hf (l+i,b+j) ⟨by omega,by omega,by omega,by omega⟩
    exact ⟨fun hh => h.1 (by dsimp; omega),fun hh => h.2 (by dsimp; omega)⟩
  let z (u : Point) := rectify g a (u.1-l) (u.2-b)
  have he : z (l,b)=a := by simp [z,rectify,trace_zero]
  have hH (u : Point) (hu : Rect l r b t u) (_ : u.1<r) :
      z (hMove u)-z u=step (read f u) (read f (hMove u)) := by
    obtain ⟨hx,_,hy,_⟩ := hu
    change rectify g a (u.1+1-l) (u.2-b)-rectify g a (u.1-l) (u.2-b)=_
    rw [show u.1+1-l=(u.1-l)+1 by omega,rectify_h]
    simp [g,read,hMove,show l+(u.1-l)=u.1 by omega,show b+(u.2-b)=u.2 by omega,
      show l+(u.1-l+1)=u.1+1 by omega]
  have hV (u : Point) (hu : Rect l r b t u) (hv : u.2<t) :
      z (vMove u)-z u=step (read f u) (read f (vMove u)) := by
    obtain ⟨hx,hx',hy,hy'⟩ := hu
    change rectify g a (u.1-l) (u.2+1-b)-rectify g a (u.1-l) (u.2-b)=_
    rw [show u.2+1-b=(u.2-b)+1 by omega,rectify_v g _ _ gP _ _ _ (by omega) (by omega)]
    simp [g,read,vMove,show l+(u.1-l)=u.1 by omega,show b+(u.2-b)=u.2 by omega,
      show b+(u.2-b+1)=u.2+1 by omega]
  refine ⟨z,⟨?_,hH,hV⟩,he⟩
  refine rect_induct (P:=fun u => z u%3=(read f u).val ∧ z u%2=parity u%2) hl hb ?_ ?_ ?_
  · rw [he]
    exact ⟨h3,h2⟩
  · intro u hu hR ⟨hm,hp⟩
    have h := step_preserves ((hf u hu).1 hR) hm hp (hH u hu hR)
    refine ⟨h.1,?_⟩
    simpa [parity,hMove,Nat.cast_add,add_assoc,add_comm,add_left_comm] using h.2
  · intro u hu hT ⟨hm,hp⟩
    have h := step_preserves ((hf u hu).2 hT) hm hp (hV u hu hT)
    refine ⟨h.1,?_⟩
    simpa [parity,vMove,Nat.cast_add,add_assoc] using h.2

theorem adj_bounded {u v : ℤ} {a b : Fin 3} (h : v-u=step a b) :
    v-u≤1 ∧ u-v≤1 := by
  rcases step_choices a b with e|e <;> omega

theorem axis_lip {l r : ℕ} (z : ℕ → ℤ)
    (h : ∀ x, l≤x → x<r → z (x+1)-z x≤1 ∧ z x-z (x+1)≤1)
    {x y : ℕ} (hx : l≤x) (hx' : x≤r) (hy : l≤y) (hy' : y≤r) :
    z y-z x≤(Nat.dist x y : ℤ) := by
  have increasing (a b : ℕ) (ha : l≤a) (hb : b≤r) (hab : a≤b) :
      z b-z a≤(b-a : ℕ) ∧ z a-z b≤(b-a : ℕ) := by
    have H (k : ℕ) (hk : a+k≤r) : z (a+k)-z a≤(k : ℤ) ∧ z a-z (a+k)≤(k : ℤ) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := h (a+k) (by omega) (by omega)
        obtain ⟨h2,h3⟩ := ih (by omega)
        change z (a+k+1)-z a≤(k+1 : ℕ) ∧ z a-z (a+k+1)≤(k+1 : ℕ)
        push_cast
        omega
    have th := H (b-a) (by omega)
    rwa [show a+(b-a)=b by omega] at th
  rcases le_total x y with he | he
  · have hd : Nat.dist x y=y-x := by unfold Nat.dist; omega
    rw [hd]
    exact (increasing x y hx hy' he).1
  · have hd : Nat.dist x y=x-y := by unfold Nat.dist; omega
    rw [hd]
    exact (increasing y x hy hx' he).2

theorem box_lip {f : Color} {l r b t : ℕ} {z : Point → ℤ} (h : Height f l r b t z)
    {u v : Point} (hu : Rect l r b t u) (hv : Rect l r b t v) :
    z v-z u≤(distance u v : ℤ) := by
  obtain ⟨hx,hx',hy,hy'⟩ := hu
  obtain ⟨hz,hz',hw,hw'⟩ := hv
  have h₁ := axis_lip (fun j => z (j,u.2))
    (fun x ho ht => adj_bounded (h.2.1 (x,u.2) ⟨ho,ht.le,hy,hy'⟩ ht))
    hx hx' hz hz'
  have h₂ := axis_lip (fun j => z (v.1,j))
    (fun y ho ht => adj_bounded (h.2.2 (v.1,y) ⟨hz,hz',ho,ht.le⟩ ht))
    hy hy' hw hw'
  unfold distance
  push_cast
  have e₁ : z (v.1,u.2)-z u≤(Nat.dist u.1 v.1 : ℤ) := h₁
  have e₂ : z v-z (v.1,u.2)≤(Nat.dist u.2 v.2 : ℤ) := h₂
  omega

theorem dist_zero (u : Point) : distance u u=0 := by simp [distance]

theorem dist_triangle (u v w : Point) : distance u w≤distance u v+distance v w := by
  have h₁ : Nat.dist u.1 w.1≤Nat.dist u.1 v.1+Nat.dist v.1 w.1 := by
    unfold Nat.dist
    omega
  have h₂ : Nat.dist u.2 w.2≤Nat.dist u.2 v.2+Nat.dist v.2 w.2 := by
    unfold Nat.dist
    omega
  unfold distance
  omega

theorem dist_parity (u v : Point) : ((distance u v : ℤ)+parity v)%2=parity u%2 := by
  unfold distance parity Nat.dist
  push_cast
  omega

def paint (z : ℤ) : Fin 3 :=
  ⟨(z%3).toNat,by
    have a := Int.emod_nonneg z (by decide : (3 : ℤ)≠0)
    have b := Int.emod_lt_of_pos z (by decide : (0 : ℤ)<3)
    omega⟩

theorem paint_val (z : ℤ) : ((paint z).val : ℤ)=z%3 := by
  unfold paint
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

theorem paint_same (z : ℤ) (a : Fin 3) (h : z%3=a.val) : paint z=a := by
  apply Fin.ext
  have hv := paint_val z
  omega

theorem paint_step (z z' : ℤ) (h : z'-z=1 ∨ z'-z= -1) : paint z≠paint z' := by
  intro e
  have e' : ((paint z).val : ℤ)=(paint z').val := congrArg (fun a : Fin 3 => (a.val : ℤ)) e
  rw [paint_val,paint_val] at e'
  omega

def pitch (b l : ℕ) := b+l
def limit (b l : ℕ) := 2*pitch b l+b
def frame (b l x y : ℕ) := x≤b ∨ 2*pitch b l≤x ∨ y≤b ∨ 2*pitch b l≤y
def mesh (b l x y : ℕ) := x%pitch b l≤b ∨ y%pitch b l≤b

def Legal (D : ℕ) (S : ℕ → ℕ → Prop) (f : Color) :=
  ∀ x≤D, ∀ y≤D, S x y →
    (x<D → S (x+1) y → f x y≠f (x+1) y) ∧
    (y<D → S x (y+1) → f x y≠f x (y+1))

def Middle (b l x : ℕ) := pitch b l≤x ∧ x≤pitch b l+b
def Border (b l x : ℕ) := x≤b ∨ 2*pitch b l≤x
def Horizontal (b l : ℕ) := Rect b (2*pitch b l) (pitch b l) (pitch b l+b)
def Vertical (b l : ℕ) := Rect (pitch b l) (pitch b l+b) b (2*pitch b l)

theorem frame_iff (b l x y : ℕ) : frame b l x y ↔ Border b l x ∨ Border b l y := by
  simp only [frame,Border,or_assoc]

noncomputable def port (b l : ℕ) (i : Port) (j : ℕ) : Point :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let p := pitch b l
  if i=0 then (p+j,b) else if i=1 then (2*p,p+j)
  else if i=2 then (p+j,2*p) else (b,p+j)

theorem four_ports : ∀ i : Port, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide

theorem port_bottom (b l j : ℕ) : port b l 0 j=(pitch b l+j,b) := by simp [port]
theorem port_right (b l j : ℕ) : port b l 1 j=(2*pitch b l,pitch b l+j) := by
  have h : (1 : Port)≠0 := by decide
  simp [port,h]
theorem port_top (b l j : ℕ) : port b l 2 j=(pitch b l+j,2*pitch b l) := by
  have h₀ : (2 : Port)≠0 := by decide
  have h₁ : (2 : Port)≠1 := by decide
  simp [port,h₀,h₁]
theorem port_left (b l j : ℕ) : port b l 3 j=(b,pitch b l+j) := by
  have h₀ : (3 : Port)≠0 := by decide
  have h₁ : (3 : Port)≠1 := by decide
  have h₂ : (3 : Port)≠2 := by decide
  simp [port,h₀,h₁,h₂]

theorem mod_middle {b l x : ℕ} (hl : 0<l) (h : Middle b l x) : x%pitch b l≤b := by
  obtain ⟨ha,hb⟩ := h
  have ht : x-pitch b l < pitch b l := by unfold pitch at *; omega
  calc
    x%pitch b l=(pitch b l+(x-pitch b l))%pitch b l := by rw [Nat.add_sub_of_le ha]
    _ = x-pitch b l := by rw [Nat.add_mod,Nat.mod_self,zero_add,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt ht]
    _ ≤ b := by omega

theorem mid_of_mesh {b l x : ℕ} (h : ¬Border b l x) (hm : x%pitch b l≤b) : Middle b l x := by
  change ¬(x≤b ∨ 2*pitch b l≤x) at h
  have hB : b<x := lt_of_not_ge (fun h' => h (Or.inl h'))
  have hP : x<2*pitch b l := lt_of_not_ge (fun h' => h (Or.inr h'))
  have hL : pitch b l≤x := by
    by_contra hn
    rw [Nat.mod_eq_of_lt (lt_of_not_ge hn)] at hm
    omega
  have ht : x-pitch b l < pitch b l := by omega
  have he : x%pitch b l=x-pitch b l := by
    conv_lhs => rw [← Nat.add_sub_of_le hL]
    rw [Nat.add_mod,Nat.mod_self,zero_add,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt ht]
  rw [he] at hm
  exact ⟨hL,by omega⟩

theorem bar_bounds {b l : ℕ} (hl : 0<l) (u : Point)
    (hu : Horizontal b l u ∨ Vertical b l u) :
    u.1≤limit b l ∧ u.2≤limit b l ∧ mesh b l u.1 u.2 := by
  rcases hu with h|h
  · obtain ⟨_,hx,hy,hy'⟩ := h
    exact ⟨by unfold limit; omega,by unfold limit pitch at *; omega,Or.inr (mod_middle hl ⟨hy,hy'⟩)⟩
  · obtain ⟨hx,hx',_,hy⟩ := h
    exact ⟨by unfold limit pitch at *; omega,by unfold limit; omega,Or.inl (mod_middle hl ⟨hx,hx'⟩)⟩

theorem port_inside {b l : ℕ} (i : Port) (j : ℕ) (hj : j≤b) :
    frame b l (port b l i j).1 (port b l i j).2 ∧
      (Horizontal b l (port b l i j) ∨ Vertical b l (port b l i j)) := by
  rcases four_ports i with rfl|rfl|rfl|rfl
  · rw [port_bottom]
    refine ⟨Or.inr (Or.inr (Or.inl le_rfl)),Or.inr ?_⟩
    exact ⟨by dsimp; omega,by dsimp; omega,le_rfl,by unfold pitch; dsimp; omega⟩
  · rw [port_right]
    refine ⟨Or.inr (Or.inl le_rfl),Or.inl ?_⟩
    exact ⟨by unfold pitch; dsimp; omega,le_rfl,by dsimp; omega,by dsimp; omega⟩
  · rw [port_top]
    refine ⟨Or.inr (Or.inr (Or.inr le_rfl)),Or.inr ?_⟩
    exact ⟨by dsimp; omega,by dsimp; omega,by unfold pitch; dsimp; omega,le_rfl⟩
  · rw [port_left]
    refine ⟨Or.inl le_rfl,Or.inl ?_⟩
    exact ⟨le_rfl,by unfold pitch; dsimp; omega,by dsimp; omega,by dsimp; omega⟩

theorem rect_mesh_proper {D l r b t : ℕ} {S : ℕ → ℕ → Prop} {f : Color} (hf : Legal D S f)
    (bounds : ∀ u, Rect l r b t u → u.1≤D ∧ u.2≤D ∧ S u.1 u.2) :
    RectProper f l r b t := by
  intro u hu
  obtain ⟨hx,hY,hs⟩ := bounds u hu
  obtain ⟨hl,hr,hb,ht⟩ := hu
  constructor
  · intro h
    have he : Rect l r b t (hMove u) := ⟨by simp [hMove]; omega,by simp [hMove]; omega,hb,ht⟩
    obtain ⟨he,_,hS⟩ := bounds (hMove u) he
    exact (hf u.1 hx u.2 hY hs).1 (by dsimp [hMove] at he; omega) hS
  · intro h
    have he : Rect l r b t (vMove u) := ⟨hl,hr,by simp [vMove]; omega,by simp [vMove]; omega⟩
    obtain ⟨_,he,hS⟩ := bounds (vMove u) he
    exact (hf u.1 hx u.2 hY hs).2 (by dsimp [vMove] at he; omega) hS

noncomputable def seed (u : Point) (a : Fin 3) : ℤ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ((if a.val % 2 = (u.1+u.2) % 2 then a.val else a.val+3 : ℕ) : ℤ)

theorem seed_spec (u : Point) (a : Fin 3) :
    seed u a%3=a.val ∧ seed u a%2=parity u%2 := by
  unfold seed parity
  have ha := a.isLt
  split <;> push_cast <;> omega

theorem shifted_height {f : Color} {l r b t : ℕ} {X : Point → ℤ}
    (h : Height f l r b t X) (c : ℤ) (hc : c%6=0) :
    Height f l r b t (fun u => X u+c) := by
  refine ⟨?_,?_,?_⟩
  · intro u hu
    obtain ⟨h3,h2⟩ := h.1 _ hu
    dsimp only
    constructor <;> omega
  · intro u hu he
    have H := h.2.1 _ hu he
    dsimp only
    omega
  · intro u hu he
    have H := h.2.2 _ hu he
    dsimp only
    omega

theorem extend_heights {b l : ℕ} (hl : 0<l) {f : Color}
    (hf : Legal (limit b l) (mesh b l) f) :
    ∃ Z : Point → ℤ,
      Height f b (2*pitch b l) (pitch b l) (pitch b l+b) Z ∧
      Height f (pitch b l) (pitch b l+b) b (2*pitch b l) Z ∧
      ∀ u v, (Horizontal b l u ∨ Vertical b l u) → (Horizontal b l v ∨ Vertical b l v) →
        Z v-Z u≤(distance u v : ℤ) := by
  classical
  let p := pitch b l
  have hbp : b≤p := by dsimp [p,pitch]; omega
  have hp2 : p+b≤2*p := by omega
  have fH : RectProper f b (2*p) p (p+b) :=
    rect_mesh_proper hf (fun u hu => bar_bounds hl u (Or.inl hu))
  have fV : RectProper f p (p+b) b (2*p) :=
    rect_mesh_proper hf (fun u hu => bar_bounds hl u (Or.inr hu))
  let a := seed (b,p) (f b p)
  let c := seed (p,b) (f p b)
  obtain ⟨H,hH,_⟩ := rect_height f (show b≤2*p by omega) (show p≤p+b by omega) fH a
    (seed_spec _ _).1 (seed_spec _ _).2
  obtain ⟨V,hV,_⟩ := rect_height f (show p≤p+b by omega) (show b≤2*p by omega) fV c
    (seed_spec _ _).1 (seed_spec _ _).2
  have atH := hH.1 (p,p) ⟨hbp,by dsimp; omega,le_rfl,by dsimp; omega⟩
  have atV := hV.1 (p,p) ⟨le_rfl,by dsimp; omega,hbp,by dsimp; omega⟩
  let d := H (p,p)-V (p,p)
  have hd : d%6=0 := by dsimp [d]; omega
  let V' (u : Point) := V u+d
  have hV' : Height f p (p+b) b (2*p) V' := shifted_height hV d hd
  have eq0 : H (p,p)=V' (p,p) := by dsimp [V',d]; omega
  have core (u : Point) (hu : Rect p (p+b) p (p+b) u) :
      Horizontal b l u ∧ Vertical b l u := by
    obtain ⟨ha,hb,hc,he⟩ := hu
    exact ⟨⟨hbp.trans ha,hb.trans hp2,hc,he⟩,⟨ha,hb,hbp.trans hc,he.trans hp2⟩⟩
  have agree : ∀ u, Rect p (p+b) p (p+b) u → H u=V' u := by
    refine rect_induct (P:=fun u => H u=V' u) (l:=p) (r:=p+b) (b:=p) (t:=p+b)
      (by omega) (by omega) eq0 ?_ ?_
    · intro u hu he hu'
      have aa := hH.2.1 u (core u hu).1 (he.trans_le hp2)
      have bb := hV'.2.1 u (core u hu).2 he
      omega
    · intro u hu he hu'
      have aa := hH.2.2 u (core u hu).1 he
      have bb := hV'.2.2 u (core u hu).2 (he.trans_le hp2)
      omega
  let Z (u : Point) := if Horizontal b l u then H u else V' u
  have zH (u : Point) (hu : Horizontal b l u) : Z u=H u := if_pos hu
  have zV (u : Point) (hu : Vertical b l u) : Z u=V' u := by
    by_cases h : Horizontal b l u
    · rw [zH _ h]
      exact agree u ⟨hu.1,hu.2.1,h.2.2.1,h.2.2.2⟩
    · exact if_neg h
  have transfer (a b c d : ℕ) {X : Point → ℤ} (hX : Height f a b c d X)
      (he : ∀ u, Rect a b c d u → Z u=X u) :
      Height f a b c d Z := by
    refine ⟨fun u hu => ?_,?_,?_⟩
    · rw [he _ hu]
      exact hX.1 _ hu
    · intro u hu hx
      have h : Rect a b c d (hMove u) :=
        ⟨by simpa [hMove] using le_trans hu.1 (Nat.le_succ u.1),
         by simpa [hMove] using Nat.succ_le_of_lt hx,hu.2.2.1,hu.2.2.2⟩
      rw [he _ hu,he _ h]
      exact hX.2.1 u hu hx
    · intro u hu hy
      have h : Rect a b c d (vMove u) :=
        ⟨hu.1,hu.2.1,by simpa [vMove] using le_trans hu.2.2.1 (Nat.le_succ u.2),
          by simpa [vMove] using Nat.succ_le_of_lt hy⟩
      rw [he _ hu,he _ h]
      exact hX.2.2 u hu hy
  have HZ := transfer b (2*p) p (p+b) hH zH
  have VZ := transfer p (p+b) b (2*p) hV' zV
  have hjoin (u v : Point) (hu : Horizontal b l u) (hv : Vertical b l v)
      (j : Point) (hj : j=(v.1,u.2)) :
      distance u j+distance j v=distance u v ∧ Horizontal b l j ∧ Vertical b l j := by
    subst j
    obtain ⟨_,_,ha,hb⟩ := hu
    obtain ⟨hc,hd,_,_⟩ := hv
    exact ⟨by simp [distance],⟨hbp.trans hc,hd.trans hp2,ha,hb⟩,⟨hc,hd,hbp.trans ha,hb.trans hp2⟩⟩
  refine ⟨Z,HZ,VZ,?_⟩
  intro u v hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact box_lip HZ hu hv
  · let j : Point := (v.1,u.2)
    obtain ⟨h₁,h₂,h₃⟩ := hjoin u v hu hv j rfl
    have e := box_lip HZ hu h₂
    have c := box_lip VZ h₃ hv
    omega
  · let j : Point := (u.1,v.2)
    obtain ⟨h₁,h₂,h₃⟩ := hjoin v u hv hu j rfl
    have e := box_lip VZ hu h₃
    have c := box_lip HZ h₂ hv
    have eq (a b : Point) : distance a b=distance b a := by unfold distance Nat.dist; omega
    rw [eq v j,eq j u,eq v u] at h₁
    omega
  · exact box_lip VZ hu hv

theorem dist_sym (u v : Point) : distance u v=distance v u := by
  unfold distance Nat.dist
  omega

theorem parity_h (u : Point) : parity (hMove u)=parity u+1 := by
  unfold parity hMove
  push_cast
  ring

theorem parity_v (u : Point) : parity (vMove u)=parity u+1 := by
  unfold parity vMove
  push_cast
  ring

theorem dist_h (u : Point) : distance u (hMove u)=1 := by unfold distance hMove Nat.dist; omega
theorem dist_v (u : Point) : distance u (vMove u)=1 := by unfold distance vMove Nat.dist; omega

theorem port_move (b l : ℕ) (i : Port) (j : ℕ) :
    port b l i (j+1)=hMove (port b l i j) ∨ port b l i (j+1)=vMove (port b l i j) := by
  rcases four_ports i with rfl|rfl|rfl|rfl
  · exact Or.inl (by simp [port_bottom,hMove,Nat.add_assoc])
  · exact Or.inr (by simp [port_right,vMove,Nat.add_assoc])
  · exact Or.inl (by simp [port_top,hMove,Nat.add_assoc])
  · exact Or.inr (by simp [port_left,vMove,Nat.add_assoc])

theorem port_step {b l : ℕ} {Z : Point → ℤ} {f : Color} (i : Port) (j : ℕ) (hj : j<b)
    (H : Height f b (2*pitch b l) (pitch b l) (pitch b l+b) Z)
    (V : Height f (pitch b l) (pitch b l+b) b (2*pitch b l) Z) :
    Z (port b l i (j+1))-Z (port b l i j)=step (read f (port b l i j)) (read f (port b l i (j+1))) := by
  let p := pitch b l
  have p₀ : b≤p := by dsimp [p,pitch]; omega
  have p₁ : p+b≤2*p := by omega
  have v0 : Vertical b l (p+j,b) := ⟨by dsimp; omega,by dsimp; omega,le_rfl,by dsimp; omega⟩
  have v2 : Vertical b l (p+j,2*p) := ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,le_rfl⟩
  have h1 : Horizontal b l (2*p,p+j) := ⟨by dsimp; omega,le_rfl,by dsimp; omega,by dsimp; omega⟩
  have h3 : Horizontal b l (b,p+j) := ⟨le_rfl,by dsimp; omega,by dsimp; omega,by dsimp; omega⟩
  have dh : (p+j,b).1<p+b := by dsimp; omega
  have dv : (2*p,p+j).2<p+b := by dsimp; omega
  rcases four_ports i with rfl|rfl|rfl|rfl
  · simpa [port_bottom,hMove,p,Nat.add_assoc] using V.2.1 (p+j,b) v0 dh
  · simpa [port_right,vMove,p,Nat.add_assoc] using H.2.2 (2*p,p+j) h1 dv
  · simpa [port_top,hMove,p,Nat.add_assoc] using V.2.1 (p+j,2*p) v2 dh
  · simpa [port_left,vMove,p,Nat.add_assoc] using H.2.2 (b,p+j) h3 dv

noncomputable def rough (a c : Fin 3) : ℤ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  if (a.val+1)%3=c.val then 1 else -1

theorem rough_step (a c : Fin 3) : rough a c=step a c := by
  by_cases h : (a.val+1)%3=c.val <;> simp [rough,step,h]

noncomputable def elevation (b l : ℕ) (B : Color) (i : Port) (j : ℕ) : ℤ :=
  seed (port b l i 0) (read B (port b l i 0))+
  ∑ t∈range j, rough (read B (port b l i t)) (read B (port b l i (t+1)))

theorem elevation_zero (b l : ℕ) (B : Color) (i : Port) :
    elevation b l B i 0=seed (port b l i 0) (read B (port b l i 0)) := by simp [elevation]

theorem elevation_succ (b l : ℕ) (B : Color) (i : Port) (j : ℕ) :
    elevation b l B i (j+1)-elevation b l B i j=
      step (read B (port b l i j)) (read B (port b l i (j+1))) := by
  simp only [elevation,sum_range_succ,rough_step]
  ring

noncomputable def caps (b l : ℕ) (B : Color) (i j : Port) (u v : Fin (b+1)) : ℤ :=
  ((distance (port b l i u.val) (port b l j v.val) : ℤ)+
    elevation b l B i u.val-elevation b l B j v.val)/6

def Continues (b l : ℕ) (B : Color) :=
  ∃ f : Color, Legal (limit b l) (mesh b l) f ∧ ∀ x≤limit b l, ∀ y≤limit b l,
    frame b l x y → f x y=B x y

theorem port_seed {b l : ℕ} (hl : 0<l) (B : Color)
    (hB : Legal (limit b l) (frame b l) B) (i : Port) (j : ℕ) (hj : j≤b) :
    (elevation b l B i j)%3=(read B (port b l i j)).val ∧
      (elevation b l B i j)%2=parity (port b l i j)%2 := by
  induction j with
  | zero => rw [elevation_zero]; exact seed_spec _ _
  | succ j ih =>
    let x := port b l i j
    let y := port b l i (j+1)
    have x0 := port_inside (b:=b) (l:=l) i j (by omega)
    have y0 := port_inside (b:=b) (l:=l) i (j+1) hj
    have hX := bar_bounds hl x x0.2
    have hY := bar_bounds hl y y0.2
    have adj : read B x≠read B y := by
      rcases port_move b l i j with h|h
      · have hx : y=hMove x := h
        have hD : x.1<limit b l := by rw [hx] at hY; dsimp [hMove] at hY; omega
        have hF : frame b l y.1 y.2 := y0.1
        rw [hx] at hF
        rw [hx]
        exact (hB _ hX.1 _ hX.2.1 x0.1).1 hD hF
      · have hx : y=vMove x := h
        have hD : x.2<limit b l := by rw [hx] at hY; dsimp [vMove] at hY; omega
        have hF : frame b l y.1 y.2 := y0.1
        rw [hx] at hF
        rw [hx]
        exact (hB _ hX.1 _ hX.2.1 x0.1).2 hD hF
    have hp : parity y=parity x+1 := by
      rcases port_move b l i j with h|h
      · exact (congrArg parity h).trans (parity_h x)
      · exact (congrArg parity h).trans (parity_v x)
    have h := ih (by omega)
    have E := step_preserves adj h.1 h.2 (elevation_succ b l B i j)
    rw [← hp] at E
    exact E

theorem necessary {b l : ℕ} (hl : 0<l) (B : Color) :
    Continues b l B → DiffAt (caps b l B) := by
  rintro ⟨f,hf,hExt⟩
  obtain ⟨Z,H,V,hLip⟩ := extend_heights hl hf
  have eq (i : Port) (j : ℕ) (hj : j≤b) :
      read f (port b l i j)=read B (port b l i j) := by
    obtain ⟨hFrame,hBar⟩ := port_inside (b:=b) (l:=l) i j hj
    have hb := bar_bounds hl _ hBar
    exact hExt _ hb.1 _ hb.2.1 hFrame
  let z (i : Port) := (Z (port b l i 0)-elevation b l B i 0)/6
  have hStart (i : Port) : Z (port b l i 0)=elevation b l B i 0+6*z i := by
    have hPa := (port_inside (b:=b) (l:=l) i 0 (Nat.zero_le _)).2
    have h0 : Z (port b l i 0)%3=(read f (port b l i 0)).val ∧
        Z (port b l i 0)%2=parity (port b l i 0)%2 :=
      hPa.elim (H.1 _) (V.1 _)
    rw [eq i 0 (by omega)] at h0
    have h₀ : (elevation b l B i 0)%3=(read B (port b l i 0)).val ∧
        (elevation b l B i 0)%2=parity (port b l i 0)%2 := by
      rw [elevation_zero]
      exact seed_spec _ _
    dsimp only [z]
    omega
  have every (i : Port) (j : ℕ) (hj : j≤b) :
      Z (port b l i j)=elevation b l B i j+6*z i := by
    induction j with
    | zero => exact hStart i
    | succ j ih =>
      have he := port_step i j (by omega) H V
      rw [eq i j (by omega),eq i (j+1) hj,ih (by omega),← elevation_succ] at he
      omega
  refine ⟨z,?_⟩
  intro i j u v
  have h₁ : u.val≤b := by have := u.isLt; omega
  have h₂ : v.val≤b := by have := v.isLt; omega
  have c := hLip (port b l i u.val) (port b l j v.val)
    (port_inside i _ h₁).2 (port_inside j _ h₂).2
  rw [every i _ h₁,every j _ h₂] at c
  unfold caps
  omega

theorem boundary_axis {b l x y : ℕ} (hl : 2≤l)
    (hF : Border b l x) (hN : ¬Border b l y) (h : x+1=y ∨ y+1=x) :
    (x=b ∨ x=2*pitch b l) ∧ ¬Middle b l y := by
  unfold Border Middle pitch at *
  omega

def OnPort (b l : ℕ) (u : Point) :=
  ∃ i : Port, ∃ j : Fin (b+1), u=port b l i j.val

theorem axis_port {b l x y z : ℕ} (hl : 2≤l)
    (hF : Border b l x) (hN : ¬Border b l y) (hZ : ¬Border b l z)
    (h : x+1=y ∨ y+1=x) (hm : mesh b l y z) :
    OnPort b l (x,z) ∧ OnPort b l (z,x) := by
  obtain ⟨hp,hp'⟩ := boundary_axis hl hF hN h
  have hz : z%pitch b l≤b := hm.resolve_left (fun hy => hp' (mid_of_mesh hN hy))
  obtain ⟨ha,hb⟩ := mid_of_mesh hZ hz
  let j : Fin (b+1) := ⟨z-pitch b l,by omega⟩
  have hj : pitch b l+j.val=z := by dsimp [j]; omega
  rcases hp with rfl|rfl
  · exact ⟨⟨3,j,by rw [port_left,hj]⟩,⟨0,j,by rw [port_bottom,hj]⟩⟩
  · exact ⟨⟨1,j,by rw [port_right,hj]⟩,⟨2,j,by rw [port_top,hj]⟩⟩

theorem horizontal_port {b l x y z : ℕ} (hl : 2≤l) (h : x+1=y ∨ y+1=x)
    (hF : frame b l x z) (hN : ¬frame b l y z) (hm : mesh b l y z) :
    OnPort b l (x,z) := by
  have hNy : ¬Border b l y := fun h => hN ((frame_iff ..).mpr (Or.inl h))
  have hNz : ¬Border b l z := fun h => hN ((frame_iff ..).mpr (Or.inr h))
  have hFx : Border b l x := ((frame_iff ..).mp hF).resolve_right hNz
  exact (axis_port hl hFx hNy hNz h hm).1

theorem vertical_port {b l x y z : ℕ} (hl : 2≤l) (h : x+1=y ∨ y+1=x)
    (hF : frame b l z x) (hN : ¬frame b l z y) (hm : mesh b l z y) :
    OnPort b l (z,x) := by
  have hNy : ¬Border b l y := fun h => hN ((frame_iff ..).mpr (Or.inr h))
  have hNz : ¬Border b l z := fun h => hN ((frame_iff ..).mpr (Or.inl h))
  have hFx : Border b l x := ((frame_iff ..).mp hF).resolve_left hNz
  exact (axis_port hl hFx hNy hNz h hm.symm).2

abbrev Samples (b : ℕ) := Port × Fin (b+1)

noncomputable def position (b l : ℕ) (s : Samples b) :=
  port b l s.1 s.2.val

def envelope {α : Type*} [Fintype α] [Nonempty α] (P : α → Point) (a : α → ℤ) (u : Point) :=
  minimum (fun i => a i+(distance u (P i) : ℤ))

theorem envelope_at {α : Type*} [Fintype α] [Nonempty α] (P : α → Point) (a : α → ℤ)
    (h : ∀ i j, a j-a i≤(distance (P i) (P j) : ℤ)) (i : α) :
    envelope P a (P i)=a i := by
  apply le_antisymm
  · have hE := minimum_le (fun j => a j+(distance (P i) (P j) : ℤ)) i
    simpa [dist_zero,envelope] using hE
  · apply minimum_ge
    intro j
    have he := h j i
    rw [dist_sym (P j) (P i)] at he
    omega

theorem envelope_lip {α : Type*} [Fintype α] [Nonempty α] (P : α → Point) (a : α → ℤ) (u v : Point) :
    envelope P a v-envelope P a u≤(distance u v : ℤ) := by
  obtain ⟨i,hi⟩ := minimum_at (fun i => a i+(distance u (P i) : ℤ))
  have he := minimum_le (fun j => a j+(distance v (P j) : ℤ)) i
  have ht := dist_triangle v u (P i)
  rw [dist_sym v u] at ht
  change envelope P a u=a i+(distance u (P i) : ℤ) at hi
  change envelope P a v≤a i+(distance v (P i) : ℤ) at he
  omega

theorem envelope_parity {α : Type*} [Fintype α] [Nonempty α] (P : α → Point) (a : α → ℤ)
    (h : ∀ i, (a i)%2=parity (P i)%2) (u : Point) :
    (envelope P a u)%2=parity u%2 := by
  obtain ⟨i,hi⟩ := minimum_at (fun i => a i+(distance u (P i) : ℤ))
  change envelope P a u=a i+(distance u (P i) : ℤ) at hi
  have h₀ := h i
  have h₁ := dist_parity u (P i)
  omega

theorem sufficient {b l : ℕ} (hl : 2≤l) (B : Color) (hB : Legal (limit b l) (frame b l) B) :
    DiffAt (caps b l B) → Continues b l B := by
  classical
  rintro ⟨z,hz⟩
  let p := position b l
  let a (s : Samples b) := elevation b l B s.1 s.2.val+6*z s.1
  let Z := envelope p a
  have hL (i j : Samples b) : a j-a i≤(distance (p i) (p j) : ℤ) := by
    have h := hz i.1 j.1 i.2 j.2
    dsimp only [caps] at h
    dsimp only [a,p,position]
    omega
  have hPar (i : Samples b) : (a i)%2=parity (p i)%2 := by
    have h := port_seed (by omega : 0<l) B hB i.1 i.2.val (by have := i.2.isLt; omega)
    dsimp only [a,p,position]
    omega
  have hPaint (u : Point) (h : OnPort b l u) : paint (Z u)=read B u := by
    obtain ⟨i,j,rfl⟩ := h
    let s : Samples b := (i,j)
    have hE : Z (p s)=a s := envelope_at p a hL s
    change paint (Z (p s))=read B (p s)
    rw [hE]
    apply paint_same
    have T := port_seed (by omega : 0<l) B hB i j.val (by have := j.isLt; omega)
    change (elevation b l B i j.val+6*z i)%3=(read B (port b l i j.val)).val
    omega
  have hStep (u v : Point) (hD : distance u v=1) (hP : parity v=parity u+1) :
      paint (Z u)≠paint (Z v) := by
    have h₁ := envelope_lip p a u v
    have h₂ := envelope_lip p a v u
    rw [dist_sym v u,hD] at h₂
    rw [hD] at h₁
    have h₃ := envelope_parity p a hPar u
    have h₄ := envelope_parity p a hPar v
    change Z v-Z u≤(1 : ℕ) at h₁
    change Z u-Z v≤(1 : ℕ) at h₂
    change (Z u)%2=parity u%2 at h₃
    change (Z v)%2=parity v%2 at h₄
    exact paint_step _ _ (by omega)
  let f (x y : ℕ) := if frame b l x y then B x y else paint (Z (x,y))
  have pin (x y : ℕ) (h : frame b l x y) : f x y=B x y := if_pos h
  have interior (x y : ℕ) (h : ¬frame b l x y) : f x y=paint (Z (x,y)) := if_neg h
  have portal (x y : ℕ) (hp : OnPort b l (x,y)) : f x y=paint (Z (x,y)) := by
    by_cases he : frame b l x y
    · exact (pin x y he).trans (hPaint (x,y) hp).symm
    · exact interior x y he
  refine ⟨f,?_,fun x _ y _ h => pin x y h⟩
  intro x hx y hy hm
  constructor
  · intro hdx hM
    have hs : paint (Z (x,y))≠paint (Z (x+1,y)) :=
      hStep (x,y) (hMove (x,y)) (dist_h _) (parity_h _)
    by_cases hF : frame b l x y <;> by_cases hG : frame b l (x+1) y
    · rw [pin _ _ hF,pin _ _ hG]
      exact (hB x hx y hy hF).1 hdx hG
    · rw [portal _ _ (horizontal_port hl (Or.inl rfl) hF hG hM),interior _ _ hG]
      exact hs
    · rw [interior _ _ hF,portal _ _ (horizontal_port hl (Or.inr rfl) hG hF hm)]
      exact hs
    · rw [interior _ _ hF,interior _ _ hG]
      exact hs
  · intro hdy hM
    have hs : paint (Z (x,y))≠paint (Z (x,y+1)) :=
      hStep (x,y) (vMove (x,y)) (dist_v _) (parity_v _)
    by_cases hF : frame b l x y <;> by_cases hG : frame b l x (y+1)
    · rw [pin _ _ hF,pin _ _ hG]
      exact (hB x hx y hy hF).2 hdy hG
    · rw [portal _ _ (vertical_port hl (Or.inl rfl) hF hG hM),interior _ _ hG]
      exact hs
    · rw [interior _ _ hF,portal _ _ (vertical_port hl (Or.inr rfl) hG hF hm)]
      exact hs
    · rw [interior _ _ hF,interior _ _ hG]
      exact hs

end PEqualNP.Outside.L_lib_2149_aux

set_option maxHeartbeats 500000 in
theorem PEqualNP.Outside.L_lib_2149 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ b l : Nat, 0 < b → 2 ≤ l →
  let p := b+l
  let D := 2*p+b
  let C := Nat → Nat → Fin 3
  let frame := fun (x y : Nat) => x ≤ b ∨ 2*p ≤ x ∨ y ≤ b ∨ 2*p ≤ y
  let mesh := fun (x y : Nat) => x % p ≤ b ∨ y % p ≤ b
  let legal := fun (T : Nat → Nat → Prop) (f : C) => ∀ x ≤ D, ∀ y ≤ D, T x y →
    (x < D → T (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → T x (y+1) → f x y ≠ f x (y+1))
  let port := fun (i : Fin 4) (j : Nat) =>
    if i = 0 then (p+j,b) else if i = 1 then (2*p,p+j)
    else if i = 2 then (p+j,2*p) else (b,p+j)
  let dist := fun (u v : Nat × Nat) => Nat.dist u.1 v.1 + Nat.dist u.2 v.2
  ∀ B : C, legal frame B →
    let col := fun (i : Fin 4) (j : Nat) => B (port i j).1 (port i j).2
    let H := fun (i : Fin 4) (j : Nat) =>
      let a := (col i 0).val
      let v := port i 0
      ((if a % 2 = (v.1+v.2) % 2 then a else a+3 : Nat) : Int) +
        ∑ t ∈ Finset.range j, (if ((col i t).val+1) % 3 = (col i (t+1)).val then (1 : Int) else -1)
    let cap := fun (i j : Fin 4) (u v : Fin (b+1)) =>
      ((dist (port i u.val) (port j v.val) : Int) + H i u.val - H j v.val) / 6
    let canExtend := ∃ f : C, legal mesh f ∧ ∀ x ≤ D, ∀ y ≤ D, frame x y → f x y = B x y
    let differences := ∃ z : Fin 4 → Int, ∀ i j u v, z j - z i ≤ cap i j u v
    let cycles := ∀ n : Nat, 0 < n → n ≤ 4 → ∀ a : Nat → Fin 4,
      ∀ u v : Nat → Fin (b+1), 0 ≤ ∑ r ∈ Finset.range n,
        cap (a r) (a ((r+1) % n)) (u r) (v r)
    (canExtend ↔ differences) ∧ (differences ↔ cycles) := by
  open PEqualNP.Outside.L_lib_2149_aux in
  dsimp only
  intro b l _ hl B hB
  have hp : 0<l := by omega
  exact ⟨⟨necessary hp B,sufficient hl B hB⟩,diff_cycles (caps b l B)⟩
