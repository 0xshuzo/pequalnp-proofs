import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25510_aux

open Finset
open scoped Classical

private abbrev Table (V : Type) := V→V→Bool
private abbrev Bit := ZMod 2



private abbrev Grid (k : ℕ) := Fin k × Fin k
private abbrev Edge (k : ℕ) := Grid k × Bool

private def next {k : ℕ} (x : Fin k) : Fin k :=
  if h : x.val+1 < k then ⟨x.val+1,h⟩ else ⟨0,Nat.zero_lt_of_lt x.isLt⟩

private def prev {k : ℕ} (x : Fin k) : Fin k :=
  if x.val = 0 then ⟨k-1,by have := x.isLt; omega⟩ else ⟨x.val-1,by have := x.isLt; omega⟩

private theorem next_prev {k : ℕ} (x : Fin k) : next (prev x) = x := by
  have hx := x.isLt
  by_cases hz : x.val=0
  · have hp : (prev x).val=k-1 := by rw [prev,if_pos hz]
    have hn : ¬ (prev x).val+1 < k := by rw [hp]; omega
    apply Fin.ext
    rw [next,dif_neg hn]
    exact hz.symm
  · have hp : (prev x).val=x.val-1 := by rw [prev,if_neg hz]
    have hn : (prev x).val+1 < k := by rw [hp]; omega
    apply Fin.ext
    rw [next,dif_pos hn]
    change (prev x).val+1=x.val
    rw [hp]
    omega

private theorem prev_next {k : ℕ} (x : Fin k) : prev (next x) = x := by
  have hx := x.isLt
  apply Fin.ext
  unfold prev next
  split_ifs <;> dsimp at * <;> omega

private theorem next_ne {k : ℕ} (h : 2 ≤ k) (x : Fin k) : next x ≠ x := by
  intro e
  have he := congrArg Fin.val e
  have := x.isLt
  unfold next at he
  split_ifs at he <;> simp_all <;> omega

private theorem prev_ne {k : ℕ} (h : 2 ≤ k) (x : Fin k) : prev x ≠ x := by
  intro e
  exact next_ne h x ((congrArg next e).symm.trans (next_prev x))

private def dst {k : ℕ} : Edge k → Grid k
  | ((i,j),false) => (i,next j)
  | ((i,j),true) => (next i,j)

private def inc {k : ℕ} (v : Grid k) (s : Fin 4) : Edge k :=
  ![(v,false),(v,true),((prev v.1,v.2),true),((v.1,prev v.2),false)] s

private theorem incident {k : ℕ} (v : Grid k) (e : Edge k) :
    (∃ s, inc v s = e) ↔ e.1 = v ∨ dst e = v := by
  constructor
  · rintro ⟨s,rfl⟩
    fin_cases s <;> simp [inc,dst,next_prev]
  · rcases e with ⟨⟨i,j⟩,t⟩
    rintro (rfl|rfl) <;> cases t
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨3,by simp [inc,dst,prev_next]⟩
    · exact ⟨2,by simp [inc,dst,prev_next]⟩

private theorem inc_inj {k : ℕ} (h : 2 ≤ k) (v : Grid k) : Function.Injective (inc v) := by
  rcases v with ⟨i,j⟩
  rintro s t he
  fin_cases s <;> fin_cases t <;> simp_all [inc,prev_ne h,(prev_ne h _).symm]

private def level {k : ℕ} (g x : Fin k) :=
  if g.val < x.val then x.val-(g.val+1) else x.val+k-(g.val+1)

private theorem level_lt {k : ℕ} (g x : Fin k) : level g x < k := by
  have := g.isLt
  have := x.isLt
  unfold level
  split_ifs <;> omega

private theorem level_next {k : ℕ} {g x : Fin k} (h : x ≠ g) :
    level g (next x) = level g x+1 := by
  have hh : x.val ≠ g.val := fun e => h (Fin.ext e)
  have := g.isLt
  have := x.isLt
  unfold level next
  split_ifs <;> simp_all <;> omega

private theorem reach_ring {k : ℕ} (g : Fin k) {R : Fin k → Fin k → Prop}
    (rr : ∀ x, R x x) (rs : ∀ ⦃x y⦄, R x y → R y x) (rt : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (he : ∀ x, x ≠ g → R x (next x)) : ∀ x y, R x y := by
  suffices hh : ∀ x, R x g by exact fun x y => rt (hh x) (rs (hh y))
  intro x
  generalize hd : k - level g x = d
  induction d using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    by_cases h : x = g
    · subst x; exact rr g
    · exact rt (he x h) (ih (k - level g (next x)) (by have := level_lt g x; rw [level_next h]; omega) _ rfl)

private theorem bit_twice (x : Bit) : x+x=0 := by fin_cases x <;> decide
private theorem bit_one_add (x : Bit) : x+1 ≠ x := by
  revert x
  decide +kernel

private def δ {X : Type} [DecidableEq X] (x y : X) : Bit := if x = y then 1 else 0

private def boundary {k : ℕ} (a : Edge k → Bit) (v : Grid k) : Bit :=
  a (inc v 0) + a (inc v 1) + a (inc v 2) + a (inc v 3)

private theorem boundary_add {k : ℕ} (a b : Edge k → Bit) (v : Grid k) :
    boundary (a+b) v = boundary a v + boundary b v := by
  unfold boundary
  simp only [Pi.add_apply]
  ring

private theorem boundary_mul {k : ℕ} (a : Edge k → Bit) (b : Bit) (v : Grid k) :
    boundary (fun e => b*a e) v = b * boundary a v := by
  unfold boundary
  ring

private theorem dst_ne {k : ℕ} (hk : 2 ≤ k) (e : Edge k) : dst e ≠ e.1 := by
  rcases e with ⟨⟨i,j⟩,b⟩
  cases b <;> simp [dst,next_ne hk]

private theorem boundary_delta {k : ℕ} (hk : 2 ≤ k) (e : Edge k) (v : Grid k) :
    boundary (δ e) v = δ e.1 v + δ (dst e) v := by
  have h := dst_ne hk e
  unfold boundary
  rw [←Fin.sum_univ_four (fun s : Fin 4 => δ e (inc v s))]
  by_cases hv : e.1 = v ∨ dst e = v
  · obtain ⟨s,hs⟩ := (incident v e).2 hv
    have h₁ : (∑ t : Fin 4, δ e (inc v t)) = 1 := by
      rw [Finset.sum_eq_single s]
      · simp [δ,hs]
      · intro t _ ht
        exact if_neg (fun he => ht (inc_inj hk v (he.symm.trans hs.symm)))
      · simp
    rw [h₁]
    rcases hv with hv|hv
    · simp [δ,hv,show dst e ≠ v from fun hg => h (hg.trans hv.symm)]
    · simp [δ,hv,show e.1 ≠ v from fun hg => h (hv.trans hg.symm)]
  · have hv' (s : Fin 4) : δ e (inc v s)=0 :=
      if_neg (fun h => hv ((incident v e).1 ⟨s,h.symm⟩))
    simp only [hv',Finset.sum_const_zero]
    simp [δ,(not_or.mp hv).1,(not_or.mp hv).2]

private def edgePres {U V : Type} (f : U → V) (D : Table U) (E : Table V) : Prop :=
  ∀ u v, D u v = true → E (f u) (f v) = true

private theorem sum_boundary {k : ℕ} (a : Edge k → Bit) : (∑ v, boundary a v)=0 := by
  let E : Fin k ≃ Fin k := ⟨prev,next,next_prev,prev_next⟩
  let F := E.prodCongr (Equiv.refl (Fin k))
  let G := (Equiv.refl (Fin k)).prodCongr E
  have h₂ : (∑ v : Grid k, a (inc v 2)) = ∑ v : Grid k, a (inc v 1) :=
    F.sum_comp (fun v => a (inc v 1))
  have h₃ : (∑ v : Grid k, a (inc v 3)) = ∑ v : Grid k, a (inc v 0) :=
    G.sum_comp (fun v => a (inc v 0))
  unfold boundary
  simp only [Finset.sum_add_distrib]
  rw [h₂,h₃]
  let x := ∑ v : Grid k, a (inc v 0)
  let y := ∑ v : Grid k, a (inc v 1)
  change x+y+y+x=0
  rw [show x+y+y+x = (x+y)+(x+y) by ring,bit_twice]

private abbrev Tag := Bool × Bit × Bit
private abbrev Obj (k : ℕ) := (Edge k × Bit) ⊕ (Grid k × Tag)
private abbrev Gadget := (Fin 4 × Bit) ⊕ Tag

private def slot (h b : Bool) : Fin 4 := if h then if b then 3 else 2 else if b then 1 else 0

private def cross (c : Bit) (x y : Tag) : Prop :=
  (x.1 = y.1 ∧ x.2.2 = y.2.2 ∧ x.2.1 ≠ y.2.1) ∨
  (x.1 ≠ y.1 ∧ x.2.1 + x.2.2 + y.2.1 + y.2.2 + c = 1)

private instance (c : Bit) (x y : Tag) : Decidable (cross c x y) := by
  unfold cross; infer_instance

private def wire {k : ℕ} (e : Edge k) (a : Bit) (v : Grid k) (t : Tag) : Prop :=
  (e = inc v (slot t.1 false) ∧ a = t.2.1) ∨ (e = inc v (slot t.1 true) ∧ a = t.2.2)

private instance {k : ℕ} (e : Edge k) (a : Bit) (v : Grid k) (t : Tag) : Decidable (wire e a v t) := by
  unfold wire; infer_instance

private def adj {k : ℕ} (c : Grid k → Bit) : Table (Obj k)
  | .inl (e,a),.inl (f,b) => decide (e=f ∧ a≠b)
  | .inl (e,a),.inr (v,t) => decide (wire e a v t)
  | .inr (v,t),.inl (e,a) => decide (wire e a v t)
  | .inr (v,t),.inr (w,s) => decide (v=w ∧ cross (c v) t s)

private def flipTag {k : ℕ} (a : Edge k → Bit) (v : Grid k) (t : Tag) : Tag :=
  (t.1,t.2.1 + a (inc v (slot t.1 false)),t.2.2 + a (inc v (slot t.1 true)))

private def flip {k : ℕ} (a : Edge k → Bit) : Obj k → Obj k
  | .inl (e,b) => .inl (e,b+a e)
  | .inr (v,t) => .inr (v,flipTag a v t)

private theorem sum_slots {k : ℕ} (a : Edge k → Bit) (v : Grid k) {h h' : Bool} (hn : h ≠ h') :
    a (inc v (slot h false)) + a (inc v (slot h true)) +
      a (inc v (slot h' false)) + a (inc v (slot h' true)) = boundary a v := by
  cases h <;> cases h' <;> simp_all [slot,boundary] <;> ring

private theorem flip_cross {k : ℕ} (a : Edge k → Bit) (v : Grid k) (c : Bit) (t s : Tag) :
    cross c t s ↔ cross (c+boundary a v) (flipTag a v t) (flipTag a v s) := by
  rcases t with ⟨h,x,y⟩
  rcases s with ⟨h',u,w⟩
  by_cases hh : h=h'
  · subst h'; simp [cross,flipTag,add_right_cancel_iff]
  · have hS := sum_slots a v hh
    simp only [cross,flipTag,hh,not_false_eq_true,false_and,true_and,false_or]
    rw [show x + a (inc v (slot h false)) + (y+a (inc v (slot h true))) +
      (u+a (inc v (slot h' false))) + (w+a (inc v (slot h' true))) + (c+boundary a v) =
      x+y+u+w+c+(boundary a v+boundary a v) by rw [←hS]; ring,bit_twice,add_zero]

private theorem flip_wire {k : ℕ} (a : Edge k → Bit) (e : Edge k) (b : Bit)
    (v : Grid k) (t : Tag) : wire e b v t ↔ wire e (b+a e) v (flipTag a v t) := by
  unfold wire flipTag
  refine or_congr (and_congr_right (fun h => ?_)) (and_congr_right (fun h => ?_))
  · rw [h]; exact add_right_cancel_iff.symm
  · rw [h]; exact add_right_cancel_iff.symm

private theorem flip_adj {k : ℕ} (a : Edge k → Bit) (c : Grid k → Bit) :
    edgePres (flip a) (adj c) (adj (fun v => c v+boundary a v)) := by
  rintro (⟨e,b⟩|⟨v,t⟩) (⟨f,d⟩|⟨w,s⟩) h <;> simp only [flip,adj,decide_eq_true_eq] at h ⊢
  · rcases h with ⟨rfl,h⟩
    exact ⟨rfl,fun hh => h (add_right_cancel hh)⟩
  · exact (flip_wire ..).mp h
  · exact (flip_wire ..).mp h
  · rcases h with ⟨rfl,h⟩
    exact ⟨rfl,(flip_cross ..).mp h⟩

private def bit (n : ℕ) : Bit := ⟨n % 2,Nat.mod_lt _ (by decide)⟩

private abbrev literal {k : ℕ} (e : Edge k) (b : Bit) : Obj k := .inl (e,b)

private abbrev gridEq (k : ℕ) : Grid k ≃ Fin (k*k) := finProdFinEquiv

private def boolEq : Bool ≃ Fin 2 :=
  ⟨fun b => ⟨b.toNat,by cases b <;> decide⟩,fun i => decide (i.val=1),
    by decide,by decide⟩

private def edgeEq (k : ℕ) : Edge k ≃ Fin (2*k*k) :=
  ((gridEq k).prodCongr boolEq).trans (finProdFinEquiv.trans (finCongr (by ring)))

private def tagEq : Tag ≃ Fin 8 :=
  (boolEq.prodCongr (finProdFinEquiv (m := 2) (n := 2))).trans finProdFinEquiv

private def encode (k : ℕ) : Obj k ≃ Fin (2*(2*k*k)+8*(k*k)) :=
  (Equiv.sumCongr
    (((edgeEq k).prodCongr (Equiv.refl (Fin 2))).trans (finProdFinEquiv.trans (finCongr (by ring))))
    (((gridEq k).prodCongr tagEq).trans (finProdFinEquiv.trans (finCongr (by ring))))).trans
    finSumFinEquiv

private def natInc (k v s : ℕ) :=
  if s=0 then 2*v else if s=1 then 2*v+1
  else if s=2 then 2*(((v/k+k-1) % k)*k+v % k)+1
  else 2*((v/k)*k+(v % k+k-1) % k)

private abbrev numAdj (k : ℕ) (c : ℕ → ℕ) (x y : ℕ) : Prop :=
    let nb := k*k
    let ne := 2*k*k
    let inc := natInc k
    let L := 2*ne
    (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
    (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
    (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
    (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
      (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
       ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))

private theorem prev_val {k : ℕ} (x : Fin k) : (prev x).val = (x.val+k-1) % k := by
  have hx := x.isLt
  by_cases hz : x.val=0
  · rw [prev,if_pos hz,hz]
    change k-1=(0+k-1) % k
    simpa using (Nat.mod_eq_of_lt (show k-1 < k by omega)).symm
  · rw [prev,if_neg hz,show x.val+k-1=x.val-1+k by omega,Nat.add_mod_right]
    exact (Nat.mod_eq_of_lt (show x.val-1 < k by omega)).symm

private theorem grid_val {k : ℕ} (v : Grid k) : (gridEq k v).val=v.2.val+k*v.1.val := rfl

private theorem grid_div {k : ℕ} (v : Grid k) :
    (gridEq k v).val/k=v.1.val := by
  rw [grid_val,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt v.1.isLt),Nat.div_eq_of_lt v.2.isLt,zero_add]

private theorem grid_mod {k : ℕ} (v : Grid k) :
    (gridEq k v).val % k=v.2.val := by
  rw [grid_val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v.2.isLt]

private theorem edge_val {k : ℕ} (e : Edge k) : (edgeEq k e).val=2*(gridEq k e.1).val+e.2.toNat := by
  change e.2.toNat+2*(gridEq k e.1).val=_
  omega

private theorem incidence_number {k : ℕ} (v : Grid k) (s : Fin 4) :
    natInc k (gridEq k v).val s.val = (edgeEq k (inc v s)).val := by
  rcases v with ⟨i,j⟩
  fin_cases s
  · simp [natInc,inc,edge_val]
  · simp [natInc,inc,edge_val]
  · change 2*((( (gridEq k (i,j)).val/k+k-1) % k)*k+(gridEq k (i,j)).val % k)+1 =
      (edgeEq k ((prev i,j),true)).val
    rw [grid_div,grid_mod,edge_val,grid_val,prev_val]
    change 2*(((i.val+k-1) % k)*k+j.val)+1=2*(j.val+k*((i.val+k-1) % k))+1
    ring
  · change 2*((gridEq k (i,j)).val/k*k+((gridEq k (i,j)).val % k+k-1) % k) =
      (edgeEq k ((i,prev j),false)).val
    rw [grid_div,grid_mod,edge_val,grid_val,prev_val]
    change 2*(i.val*k+((j.val+k-1) % k))=2*(((j.val+k-1) % k)+k*i.val)+0
    ring

private theorem tag_val (t : Tag) : (tagEq t).val=4*t.1.toNat+2*t.2.1.val+t.2.2.val := by
  change t.2.2.val+2*t.2.1.val+4*t.1.toNat=_
  omega

private theorem slots_val (h b : Bool) : (slot h b).val = 2*h.toNat+b.toNat := by
  cases h <;> cases b <;> decide

private theorem encode_lit {k : ℕ} (e : Edge k) (b : Bit) :
    (encode k (literal e b)).val < 2*(2*k*k) ∧
    (encode k (literal e b)).val/2=(edgeEq k e).val ∧
    (encode k (literal e b)).val % 2=b.val := by
  have h₁ := (edgeEq k e).isLt
  have h₂ := ZMod.val_lt b
  change b.val+2*(edgeEq k e).val < 2*(2*k*k) ∧
    (b.val+2*(edgeEq k e).val)/2=(edgeEq k e).val ∧ (b.val+2*(edgeEq k e).val) % 2=b.val
  omega

private theorem encode_tag {k : ℕ} (v : Grid k) (t : Tag) :
    let L := 2*(2*k*k)
    let x := (encode k (.inr (v,t))).val
    L ≤ x ∧ (x-L)/8=(gridEq k v).val ∧ (x-L)/4 % 2=t.1.toNat ∧
    (x-L)/2 % 2=t.2.1.val ∧ (x-L) % 2=t.2.2.val := by
  dsimp only
  have hh : t.1.toNat < 2 := by cases t.1 <;> decide
  have ha := ZMod.val_lt t.2.1
  have hb := ZMod.val_lt t.2.2
  have hx : (encode k (.inr (v,t))).val =
      2*(2*k*k)+((tagEq t).val+8*(gridEq k v).val) := rfl
  rw [hx,tag_val]
  omega

private theorem eq_num {X : Type} {n : ℕ} (F : X ≃ Fin n) (x y : X) :
    (F x).val=(F y).val ↔ x=y := by
  exact ⟨fun h => F.injective (Fin.ext h),fun h => congrArg (fun x => (F x).val) h⟩

private theorem bit_eq_val (x y : Bit) : x.val=y.val ↔ x=y :=
  ⟨Fin.ext,congrArg ZMod.val⟩

private theorem cast_bit (n : ℕ) : (n : Bit)=bit n := by
  apply (bit_eq_val _ _).1
  rw [ZMod.val_natCast]
  rfl

private theorem bit_val_cast (b : Bit) : (b.val : Bit)=b := by
  apply (bit_eq_val _ _).1
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (ZMod.val_lt b)]

private theorem parity_calc (q : ℕ) (a b g h : Bit) :
    (a.val+b.val+g.val+h.val+q) % 2=1 ↔ a+b+g+h+bit q=1 := by
  rw [←cast_bit]
  calc
    _ ↔ ((a.val+b.val+g.val+h.val+q : ℕ) : Bit) = ((1 : ℕ) : Bit) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).symm
    _ ↔ _ := by simp only [Nat.cast_add,bit_val_cast,Nat.cast_one]

private theorem wire_number {k : ℕ} (e : Edge k) (b : Bit) (v : Grid k) (t : Tag) :
    ((natInc k (gridEq k v).val (2*t.1.toNat) = (edgeEq k e).val ∧ b.val=t.2.1.val) ∨
     (natInc k (gridEq k v).val (2*t.1.toNat+1) = (edgeEq k e).val ∧ b.val=t.2.2.val)) ↔
    wire e b v t := by
  have h (p : Bool) : natInc k (gridEq k v).val (2*t.1.toNat+p.toNat)=(edgeEq k e).val ↔ e=inc v (slot t.1 p) := by
    rw [←slots_val,incidence_number,eq_num]
    exact eq_comm
  simpa only [wire,bit_eq_val,Bool.toNat_false,add_zero,Bool.toNat_true] using
    or_congr (and_congr_left' (h false)) (and_congr_left' (h true))

private theorem encode_adj {k : ℕ} (c : ℕ → ℕ) (u w : Obj k) :
    adj (fun v => bit (c (gridEq k v).val)) u w=true ↔
    numAdj k c (encode k u).val (encode k w).val := by
  rcases u with ⟨e,b⟩|⟨v,t⟩ <;> rcases w with ⟨f,d⟩|⟨z,s⟩
  · obtain ⟨A,B,C⟩ := encode_lit e b
    obtain ⟨A',B',C'⟩ := encode_lit f d
    simp only [adj,decide_eq_true_eq,numAdj,A,A',not_le.mpr A,not_le.mpr A',B,B',
      true_and,false_and,or_false,eq_num]
    constructor
    · rintro ⟨rfl,h⟩
      exact ⟨rfl,fun h' => h (Prod.mk.inj (Sum.inl.inj ((eq_num _ _ _).1 h'))).2⟩
    · rintro ⟨rfl,h⟩
      exact ⟨rfl,fun he => h ((eq_num _ _ _).2 (by rw [he]))⟩
  · obtain ⟨A,B,C⟩ := encode_lit e b
    obtain ⟨M,N,P,Q,R⟩ := encode_tag z s
    simpa only [adj,decide_eq_true_eq,numAdj,A,B,C,M,N,P,Q,R,not_le.mpr A,not_lt.mpr M,
      true_and,false_and,or_false,false_or,(gridEq k z).isLt] using (wire_number e b z s).symm
  · obtain ⟨A,B,C⟩ := encode_lit f d
    obtain ⟨M,N,P,Q,R⟩ := encode_tag v t
    simpa only [adj,decide_eq_true_eq,numAdj,A,B,C,M,N,P,Q,R,not_le.mpr A,not_lt.mpr M,
      true_and,false_and,or_false,false_or,(gridEq k v).isLt] using (wire_number f d v t).symm
  · obtain ⟨M,N,P,Q,R⟩ := encode_tag v t
    obtain ⟨M',N',P',Q',R'⟩ := encode_tag z s
    have hb (h h' : Bool) : h.toNat=h'.toNat ↔ h=h' := by cases h <;> cases h' <;> decide
    rw [adj,decide_eq_true_eq]
    simp only [numAdj,M,N,P,Q,R,M',N',P',Q',R',not_lt.mpr M,not_lt.mpr M',
      true_and,false_and,or_false,false_or,(gridEq k v).isLt,eq_num,ne_eq,hb,bit_eq_val,cross,parity_calc]

private abbrev LPath := List (Edge 5 × Bool)

private def origin : Grid 5 := (2,2)
private def finish : Grid 5 := (2,3)
private def middle : Edge 5 := (origin,false)

private def fromStep {k : ℕ} (u : Edge k × Bool) := if u.2 then u.1.1 else dst u.1
private def toStep {k : ℕ} (u : Edge k × Bool) := if u.2 then dst u.1 else u.1.1

private def endWalk {k : ℕ} (a : Grid k) : List (Edge k × Bool) → Option (Grid k)
  | [] => some a
  | u :: tl => if fromStep u=a then endWalk (toStep u) tl else none

private def internal (e : Edge 5) : Bool :=
  if e.2 then decide (e.1.1.val<4) else decide (e.1.2.val<4)

private def edgeSet (p : LPath) : Finset (Edge 5) := (p.map Prod.fst).toFinset

private def path1 : LPath := [(((1,2),true),false),(((1,2),false),true),(((1,3),true),true)]
private def path2 : LPath := [(((2,2),true),true),(((3,2),false),true),(((2,3),true),false)]
private def path3 : LPath := [(((2,1),false),false),(((1,1),true),false),(((0,1),true),false),(((0,1),false),true),(((0,2),false),true),(((0,3),false),true),(((0,4),true),true),(((1,4),true),true),(((2,3),false),false)]
private def bypasses : List LPath :=
  [path1,path2,path3,
    [(((2,1),false),false),(((2,1),true),true),(((3,1),false),true),(((3,2),false),true),(((2,3),true),false)],
    [(((2,2),true),true),(((3,2),true),true),(((4,2),false),true),(((3,3),true),false),(((2,3),true),false)],
    [(((2,2),true),true),(((3,2),false),true),(((3,3),false),true),(((2,4),true),false),(((2,3),false),false)],
    [(((2,1),false),false),(((1,1),true),false),(((1,1),false),true),(((1,2),false),true),(((1,3),true),true)],
    [(((1,2),true),false),(((0,2),true),false),(((0,2),false),true),(((0,3),true),true),(((1,3),true),true)],
    [(((1,2),true),false),(((1,2),false),true),(((1,3),false),true),(((1,4),true),true),(((2,3),false),false)]
  ]

private theorem valid_paths :
    ∀ p ∈ bypasses, endWalk origin p=some finish ∧ ∀ e ∈ edgeSet p, internal e=true := by
  decide

private theorem primary_paths :
    middle ∉ edgeSet path1 ∧ middle ∉ edgeSet path2 ∧ middle ∉ edgeSet path3 ∧
    Disjoint (edgeSet path1) (edgeSet path2) ∧
    Disjoint (edgeSet path1) (edgeSet path3) ∧ Disjoint (edgeSet path2) (edgeSet path3) := by decide

private def choicesOK (a b c : Edge 5) : Bool :=
  let T : Finset (Edge 5) := {middle,a,b,c}
  (List.finRange 4).all (fun i => decide (inc origin i∈T)) ||
    (List.finRange 4).all (fun i => decide (inc finish i∈T)) ||
    bypasses.any (fun p => p.all (fun u => decide (u.1∉T)))

private theorem choice_certificate :
    (path1.all (fun a => path2.all (fun b => path3.all (fun c => choicesOK a.1 b.1 c.1))))=true := by
  decide

private theorem cover_choices :
    ∀ a ∈ edgeSet path1, ∀ b ∈ edgeSet path2, ∀ c ∈ edgeSet path3,
    let T := ({middle,a,b,c} : Finset (Edge 5))
    ((∀ i : Fin 4, inc origin i∈T) ∨ (∀ i : Fin 4, inc finish i∈T)) ∨
      ∃ p ∈ bypasses, Disjoint (edgeSet p) T := by
  intro a ha b hb c hc
  obtain ⟨a',ha',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  obtain ⟨b',hb',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  obtain ⟨c',hc',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp choice_certificate a' ha') b' hb') c' hc'
  simp only [choicesOK,Bool.or_eq_true,List.all_eq_true, List.any_eq_true,decide_eq_true_eq] at h
  rcases h with (h|h)|⟨p,hp,h⟩
  · exact Or.inl (Or.inl (fun i => h i (List.mem_finRange i)))
  · exact Or.inl (Or.inr (fun i => h i (List.mem_finRange i)))
  · refine Or.inr ⟨p,hp,disjoint_left.mpr ?_⟩
    intro u hu
    obtain ⟨u',hu',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    exact h u' hu'

private theorem small_bypass (T : Finset (Edge 5)) (hT : T.card ≤ 4) (he : middle ∈ T)
    (h0 : ¬ ∀ i : Fin 4, inc origin i ∈ T)
    (h1 : ¬ ∀ i : Fin 4, inc finish i ∈ T) :
    ∃ p ∈ bypasses, Disjoint (edgeSet p) T := by
  by_contra! h
  have hit (p : LPath) (hp : p∈bypasses) := not_disjoint_iff.mp (h p hp)
  have p1m : path1∈bypasses := by simp [bypasses]
  have p2m : path2∈bypasses := by simp [bypasses]
  have p3m : path3∈bypasses := by simp [bypasses]
  obtain ⟨a,ha,haT⟩ := hit path1 p1m
  obtain ⟨b,hb,hbT⟩ := hit path2 p2m
  obtain ⟨c,hc,hcT⟩ := hit path3 p3m
  obtain ⟨hm1,hm2,hm3,h12,h13,h23⟩ := primary_paths
  have ea : middle ≠ a := fun h => hm1 (h ▸ ha)
  have eb : middle ≠ b := fun h => hm2 (h ▸ hb)
  have ec : middle ≠ c := fun h => hm3 (h ▸ hc)
  have eab : a≠b := fun h => disjoint_left.mp h12 ha (h ▸ hb)
  have eac : a≠c := fun h => disjoint_left.mp h13 ha (h ▸ hc)
  have ebc : b≠c := fun h => disjoint_left.mp h23 hb (h ▸ hc)
  have incl : ({middle,a,b,c} : Finset (Edge 5)) ⊆ T :=
    insert_subset he (insert_subset haT (insert_subset hbT (singleton_subset_iff.mpr hcT)))
  have eq : ({middle,a,b,c} : Finset (Edge 5)) = T :=
    eq_of_subset_of_card_le incl (by simpa [ea,eb,ec,eab,eac,ebc] using hT)
  rcases cover_choices a ha b hb c hc with (h'|h')|⟨p,hp,hd⟩
  · exact h0 (fun i => eq ▸ h' i)
  · exact h1 (fun i => eq ▸ h' i)
  · exact h p hp (eq ▸ hd)

private def moveCoord {k : ℕ} (x : Fin k) (j : Fin 5) : Fin k :=
  ⟨((x.val+k-2)+j.val) % k,Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

private theorem move_mid {k : ℕ} (hk : 5≤k) (x : Fin k) : moveCoord x 2=x := by
  apply Fin.ext
  change ((x.val+k-2)+2) % k=x.val
  rw [show x.val+k-2+2=x.val+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt x.isLt]

private theorem next_val {k : ℕ} (x : Fin k) : (next x).val=(x.val+1) % k := by
  unfold next
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · have he : x.val+1=k := by have := x.isLt; omega
    simp [he]

private theorem move_next {k : ℕ} (x : Fin k) (j : Fin 5) (h : j.val<4) :
    moveCoord x (next j)=next (moveCoord x j) := by
  apply Fin.ext
  rw [next_val]
  change (x.val+k-2+(next j).val) % k=(((x.val+k-2+j.val) % k)+1) % k
  rw [next_val,Nat.mod_eq_of_lt (show j.val+1<5 by omega),←Nat.add_assoc,
    Nat.mod_add_mod]

private theorem move_inj {k : ℕ} (hk : 5≤k) (x : Fin k) : Function.Injective (moveCoord x) := by
  intro a b e
  have h : x.val+k-2+a.val ≡ x.val+k-2+b.val [MOD k] := congrArg Fin.val e
  have e' := Nat.ModEq.add_left_cancel' (x.val+k-2) h
  have ha := a.isLt
  have hb := b.isLt
  exact Fin.ext (by
    change a.val % k=b.val % k at e'
    simpa only [Nat.mod_eq_of_lt (show a.val<k by omega),
      Nat.mod_eq_of_lt (show b.val<k by omega)] using e')

private def patchV {k : ℕ} (e : Edge k) (v : Grid 5) : Grid k :=
  if e.2 then (moveCoord e.1.1 v.2,moveCoord e.1.2 v.1)
  else (moveCoord e.1.1 v.1,moveCoord e.1.2 v.2)

private def patchE {k : ℕ} (e : Edge k) (f : Edge 5) : Edge k :=
  (patchV e f.1, f.2 != e.2)

private theorem patch_inj {k : ℕ} (hk : 5≤k) (e : Edge k) : Function.Injective (patchE e) := by
  rintro ⟨⟨a,b⟩,s⟩ ⟨⟨c,d⟩,t⟩ he
  have h₁ := congrArg (fun x : Edge k => x.1.1) he
  have h₂ := congrArg (fun x : Edge k => x.1.2) he
  have hd := congrArg (fun x : Edge k => x.2) he
  simp only [patchE,patchV] at h₁ h₂ hd
  cases ht : e.2
  · simp only [ht,ite_false] at h₁ h₂
    exact Prod.ext (Prod.ext (move_inj hk _ h₁) (move_inj hk _ h₂))
      (by cases s <;> cases t <;> simp_all)
  · simp only [ht,ite_true] at h₁ h₂
    exact Prod.ext (Prod.ext (move_inj hk _ h₂) (move_inj hk _ h₁))
      (by cases s <;> cases t <;> simp_all)

private theorem patch_dst {k : ℕ} (e : Edge k) (f : Edge 5) (h : internal f=true) :
    dst (patchE e f)=patchV e (dst f) := by
  rcases f with ⟨⟨i,j⟩,b⟩
  cases hd : e.2 <;> cases b <;>
    simp [internal,dst,patchE,patchV,hd] at h ⊢ <;>
    simp [move_next _ _ h]

private theorem patch_origin {k : ℕ} (hk : 5≤k) (e : Edge k) :
    patchV e origin=e.1 := by
  cases h : e.2 <;> simp [patchV,origin,h,move_mid hk]

private theorem patch_middle {k : ℕ} (hk : 5≤k) (e : Edge k) :
    patchE e middle=e := by
  rw [patchE,middle,patch_origin hk]
  cases e <;> rename_i v b <;> cases b <;> rfl

private theorem patch_finish {k : ℕ} (hk : 5≤k) (e : Edge k) :
    patchV e finish=dst e := by
  conv_rhs => rw [← patch_middle hk e]
  rw [patch_dst e middle (by decide)]
  rfl

private theorem move_prev {k : ℕ} (x : Fin k) (j : Fin 5) (h : j.val≠0) :
    moveCoord x (prev j)=prev (moveCoord x j) := by
  have a : (prev j).val<4 := by
    have hu := j.isLt
    simp [prev,h]
    omega
  have he := move_next x (prev j) a
  rw [next_prev] at he
  rw [he,prev_next]

private theorem targets_safe (v : Grid 5) (h0 : v.1.val≠0 ∧ v.2.val≠0)
    (h1 : v.1.val<4 ∧ v.2.val<4) {k : ℕ} (e : Edge k) :
    ∀ i : Fin 4, ∃ j : Fin 4, patchE e (inc v j)=inc (patchV e v) i := by
  rcases v with ⟨x,y⟩
  intro i
  cases he : e.2
  · refine ⟨i,?_⟩
    fin_cases i <;> simp [inc,patchE,patchV,he,move_prev _ _ h0.1,move_prev _ _ h0.2]
  · fin_cases i
    · exact ⟨1,by simp [inc,patchE,patchV,he]⟩
    · exact ⟨0,by simp [inc,patchE,patchV,he]⟩
    · exact ⟨3,by simp [inc,patchE,patchV,he,move_prev _ _ h0.2]⟩
    · exact ⟨2,by simp [inc,patchE,patchV,he,move_prev _ _ h0.1]⟩

private def AdjE {k : ℕ} (S : Finset (Edge k)) (u v : Grid k) : Prop :=
  ∃ e ∉ S, (e.1=u ∧ dst e=v) ∨ (e.1=v ∧ dst e=u)

private abbrev Reach {k : ℕ} (S : Finset (Edge k)) :=
  Relation.ReflTransGen (AdjE S)

private theorem reach_step {k : ℕ} (S : Finset (Edge k)) {e : Edge k} (h : e∉S) :
    Reach S e.1 (dst e) := Relation.ReflTransGen.single ⟨e,h,Or.inl ⟨rfl,rfl⟩⟩

private theorem reach_flip {k : ℕ} {S : Finset (Edge k)} {u v : Grid k} (h : Reach S u v) :
    Reach S v u := by
  induction h with
  | refl => exact .refl
  | tail h he ih =>
    obtain ⟨e,he,h⟩ := he
    exact (Relation.ReflTransGen.single ⟨e,he,h.symm⟩).trans ih

private theorem reach_lift {k : ℕ} {S T : Finset (Edge k)}
    (h : ∀ e∉S, Reach T e.1 (dst e)) {u v : Grid k} (hr : Reach S u v) : Reach T u v := by
  induction hr with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨e,hm,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := he
    · exact ih.trans (h e hm)
    · exact ih.trans (reach_flip (h e hm))

private theorem lift_walk {k : ℕ} (e : Edge k) (S : Finset (Edge k)) (p : LPath)
    (u v : Grid 5) (hp : endWalk u p=some v) (hi : ∀ f∈edgeSet p, internal f=true)
    (hg : ∀ f∈edgeSet p, patchE e f∉S) : Reach S (patchV e u) (patchV e v) := by
  induction p generalizing u with
  | nil =>
    have hh : u=v := Option.some.inj hp
    subst v
    exact .refl
  | cons h t ih =>
    simp only [endWalk] at hp
    split_ifs at hp with eq
    have havg : ∀ f∈edgeSet t, f∈edgeSet (h::t) := by
      intro f hf
      simpa only [edgeSet,List.map_cons,List.toFinset_cons,mem_insert] using
        (Or.inr hf : f=h.1 ∨ f∈edgeSet t)
    have he : h.1∈edgeSet (h::t) := by simp [edgeSet]
    have hs := reach_step S (hg _ he)
    have hd := patch_dst e h.1 (hi _ he)
    have hST : Reach S (patchV e (fromStep h)) (patchV e (toStep h)) := by
      by_cases hh : h.2
      · rw [hd] at hs
        simpa only [fromStep,toStep,hh,if_pos,patchE] using hs
      · simp only [fromStep,toStep,if_neg hh]
        exact reach_flip (by rw [←hd]; exact hs)
    rw [eq] at hST
    exact hST.trans (ih (toStep h) hp (fun f hf => hi f (havg f hf))
      (fun f hf => hg f (havg f hf)))

private def admissibleSet {k : ℕ} (T : Finset (Edge k)) :=
  T.card≤4 ∧ ∀ v : Grid k, ¬ ∀ j : Fin 4, inc v j∈T

private theorem admissible_sub {k : ℕ} {S T : Finset (Edge k)} (h : S⊆T) :
    admissibleSet T → admissibleSet S := fun ⟨hc,hn⟩ =>
  ⟨(card_le_card h).trans hc,fun v hv => hn v fun j => h (hv j)⟩

private theorem patch_bypass {k : ℕ} (hk : 5≤k) (T : Finset (Edge k))
    (hT : admissibleSet T) {e : Edge k} (he : e∈T) :
    ∃ p ∈ bypasses, ∀ f∈edgeSet p, patchE e f∉T := by
  let U := (univ : Finset (Edge 5)).filter (fun f => patchE e f∈T)
  have hm (f : Edge 5) : f∈U ↔ patchE e f∈T := by simp [U]
  have hs : U.card≤4 := by
    rw [← card_map (f:=⟨patchE e,patch_inj hk e⟩)]
    refine (card_le_card ?_).trans hT.1
    intro f hf
    obtain ⟨g,hg,rfl⟩ := mem_map.mp hf
    exact (hm _).mp hg
  have hmid : middle∈U := (hm _).mpr (by rwa [patch_middle hk])
  have hstar (v : Grid 5) (h0 : v.1.val≠0 ∧ v.2.val≠0) (h1 : v.1.val<4 ∧ v.2.val<4) :
      ¬ ∀ i : Fin 4, inc v i∈U := by
    intro h
    apply hT.2 (patchV e v)
    intro i
    obtain ⟨j,he⟩ := targets_safe v h0 h1 e i
    exact he ▸ (hm _).mp (h j)
  obtain ⟨p,hp,hd⟩ := small_bypass U hs hmid
    (hstar origin (by decide) (by decide)) (hstar finish (by decide) (by decide))
  exact ⟨p,hp,fun f hf ht => disjoint_left.mp hd hf ((hm _).mpr ht)⟩


private theorem move_center_inj {k : ℕ} (hk : 5≤k) (j : Fin 5) :
    Function.Injective (fun x : Fin k => moveCoord x j) := by
  intro x y he
  have h : x.val+k-2+j.val ≡ y.val+k-2+j.val [MOD k] := congrArg Fin.val he
  have hx := x.isLt
  have hy := y.isLt
  rw [show x.val+k-2+j.val=x.val+((k-2)+j.val) by omega,
    show y.val+k-2+j.val=y.val+((k-2)+j.val) by omega] at h
  have e := Nat.ModEq.add_right_cancel' _ h
  apply Fin.ext
  change x.val % k=y.val % k at e
  simpa only [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using e

private theorem patch_center_inj {k : ℕ} (hk : 5≤k) (p : Edge 5) :
    Function.Injective (fun e : Edge k => patchE e p) := by
  rintro ⟨⟨a,b⟩,s⟩ ⟨⟨c,d⟩,t⟩ he
  have h₁ := congrArg (fun x : Edge k => x.1.1) he
  have h₂ := congrArg (fun x : Edge k => x.1.2) he
  have hd := congrArg (fun x : Edge k => x.2) he
  simp only [patchE,patchV] at h₁ h₂ hd
  have h : s=t := by cases p.2 <;> cases s <;> cases t <;> simp_all
  subst t
  cases s <;> try simp only [ite_true,ite_false] at h₁ h₂
  all_goals exact Prod.ext (Prod.ext (move_center_inj hk _ h₁) (move_center_inj hk _ h₂)) rfl

private def box {k : ℕ} (e : Edge k) : Finset (Edge k) := univ.image (patchE e)
private def backBox {k : ℕ} (e : Edge k) : Finset (Edge k) := univ.filter (fun f => e∈box f)
private def nbr {k : ℕ} (e : Edge k) : Finset (Edge k) := box e ∪ backBox e
private def area {k : ℕ} (S : Finset (Edge k)) : Finset (Edge k) := S.biUnion nbr

private theorem card_edge5 : Fintype.card (Edge 5)=50 := by decide

private theorem nbr_card {k : ℕ} (hk : 5≤k) (e : Edge k) : (nbr e).card ≤ 100 := by
  have hf : ∀ f : backBox e, ∃ p : Edge 5, patchE f.val p=e := by
    intro f
    obtain ⟨p,_,he⟩ := mem_image.mp ((mem_filter.mp f.property).2)
    exact ⟨p,he⟩
  choose p hp using hf
  have hi : Function.Injective p := by
    intro a b h
    apply Subtype.ext
    apply patch_center_inj hk (p b)
    change patchE a.val (p b)=patchE b.val (p b)
    exact (congrArg (patchE a.val) h.symm).trans ((hp a).trans (hp b).symm)
  have hB := Fintype.card_le_of_injective p hi
  rw [card_edge5,Fintype.card_coe] at hB
  have hA : (box e).card≤50 := by
    refine card_image_le.trans ?_
    rw [card_univ,card_edge5]
  have := card_union_le (box e) (backBox e)
  unfold nbr
  omega

private theorem nbr_symm {k : ℕ} (e f : Edge k) : f∈nbr e ↔ e∈nbr f := by
  simp [nbr,backBox,or_comm]

private theorem self_nbr {k : ℕ} (hk : 5≤k) (e : Edge k) : e∈nbr e :=
  mem_union_left _ (mem_image.mpr ⟨middle,mem_univ _,patch_middle hk e⟩)

private theorem area_incl {k : ℕ} (hk : 5≤k) (S : Finset (Edge k)) : S⊆area S :=
  fun e he => mem_biUnion.mpr ⟨e,he,self_nbr hk e⟩

private theorem area_card {k : ℕ} (hk : 5≤k) (S : Finset (Edge k)) :
    (area S).card ≤ 100*S.card := by
  unfold area
  exact card_biUnion_le.trans ((sum_le_sum (fun e _ => nbr_card hk e)).trans_eq (by simp [mul_comm]))

private abbrev Seed (k : ℕ) := Edge k → Bool × Bit

private noncomputable def removed {k : ℕ} (q : Seed k) : Finset (Edge k) :=
  univ.filter (fun e => (q e).1=true ∧ ∃ p∈bypasses, ∀ f∈edgeSet p, (q (patchE e f)).1=false)

private def agrees {E : Type} (S : Finset E) (a b : E→Bit) := ∀ e∈S, a e=b e

private def fits {k : ℕ} (q : Seed k) (a : Edge k→Bit) :=
  agrees (removed q) a (fun e => (q e).2)

private theorem mark_mem {k : ℕ} {q : Seed k} {e : Edge k} :
    e∈removed q → (q e).1=true := fun h => (mem_filter.mp h).2.1

private theorem mask_nonlocal {k : ℕ} (hk : 5≤k) (q : Seed k) (S : Finset (Edge k))
    {e : Edge k} (h : e∉area S) : Reach (removed q∪S) e.1 (dst e) := by
  have hS : e∉S := fun he => h (area_incl hk S he)
  by_cases he : e∈removed q
  · obtain ⟨_,p,hp,hm⟩ := (mem_filter.mp he).2
    have H := (valid_paths _ hp)
    have hh (f : Edge 5) (hf : f∈edgeSet p) : patchE e f∉removed q∪S := by
      intro hbad
      rcases mem_union.mp hbad with hbad|hbad
      · exact Bool.noConfusion ((mark_mem hbad).symm.trans (hm f hf))
      · have ht : patchE e f∈nbr e := mem_union_left _ (mem_image_of_mem _ (mem_univ f))
        exact h (mem_biUnion.mpr ⟨patchE e f,hbad,(nbr_symm _ _).mp ht⟩)
    simpa only [patch_origin hk,patch_finish hk] using lift_walk e _ p _ _ H.1 H.2 hh
  · exact reach_step _ (fun hh => (mem_union.mp hh).elim he hS)

private theorem connect_mask {k : ℕ} (hk : 5≤k) (q : Seed k) (S : Finset (Edge k))
    {u v : Grid k} (h : Reach (area S) u v) : Reach (removed q∪S) u v :=
  reach_lift (fun _ he => mask_nonlocal hk q S he) h

private theorem row_path {k : ℕ} (S : Finset (Edge k)) (i g : Fin k)
    (h : i∉S.image (fun e => e.1.1)) : ∀ a b : Fin k, Reach S (i,a) (i,b) := by
  refine reach_ring g (R:=fun a b => Reach S (i,a) (i,b))
    (fun _ => .refl) (by intro _ _ r; exact reach_flip r) (by intro _ _ _ r s; exact r.trans s)
    fun x _ => ?_
  exact reach_step S (e:=((i,x),false)) (fun hh => h (mem_image_of_mem _ hh))

private theorem col_path {k : ℕ} (S : Finset (Edge k)) (j g : Fin k)
    (h : j∉S.image (fun e => e.1.2)) : ∀ a b : Fin k, Reach S (a,j) (b,j) := by
  refine reach_ring g (R:=fun a b => Reach S (a,j) (b,j))
    (fun _ => .refl) (by intro _ _ r; exact reach_flip r) (by intro _ _ _ r s; exact r.trans s)
    fun x _ => ?_
  exact reach_step S (e:=((x,j),true)) (fun hh => h (mem_image_of_mem _ hh))

private theorem torus_connected {k : ℕ} {u v : Grid k} : Reach ∅ u v := by
  have h := col_path ∅ u.2 u.1 (by simp) u.1 v.1
  exact h.trans (row_path ∅ v.1 v.2 (by simp) u.2 v.2)

private theorem mask_connected {k : ℕ} (hk : 5≤k) (q : Seed k) {u v : Grid k} :
    Reach (removed q) u v := by
  have hh : Reach (area (∅ : Finset (Edge k))) u v := by
    simpa [area] using (torus_connected (u:=u) (v:=v))
  simpa only [union_empty] using connect_mask hk q ∅ hh

private noncomputable def component {k : ℕ} (S : Finset (Edge k)) (v : Grid k) : Finset (Grid k) :=
  univ.filter (Reach S v)

private def big {k : ℕ} (S : Finset (Edge k)) (v : Grid k) : Prop :=
  k*k<2*(component S v).card

private theorem mem_component {k : ℕ} {S : Finset (Edge k)} {x y : Grid k} :
    y∈component S x ↔ Reach S x y := by simp [component]

private theorem big_reach {k : ℕ} {S : Finset (Edge k)} {u v : Grid k}
    (hu : big S u) (hv : big S v) : Reach S u v := by
  have hcard : (univ : Finset (Grid k)).card=k*k := by simp [Fintype.card_prod]
  unfold big at hu hv
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ component S u, z ∈ component S v := by
    have h := inter_nonempty_of_card_lt_card_add_card
      (subset_univ (component S u)) (subset_univ (component S v)) (by omega)
    obtain ⟨z,hz⟩ := h
    exact ⟨z,(mem_inter.mp hz).1,(mem_inter.mp hz).2⟩
  exact (mem_component.mp hz).trans (reach_flip (mem_component.mp hz'))

private theorem reach_mono {k : ℕ} {S T : Finset (Edge k)} (h : S⊆T) {u v : Grid k}
    (he : Reach T u v) : Reach S u v :=
  reach_lift (fun _ ht => reach_step _ (fun ee => ht (h ee))) he

private theorem big_mono {k : ℕ} {S T : Finset (Edge k)} (h : S⊆T) {u : Grid k}
    (he : big T u) : big S u := by
  have hc : (component T u).card ≤ (component S u).card :=
    card_le_card (fun _ hv => mem_component.mpr (reach_mono h (mem_component.mp hv)))
  unfold big at *
  omega

private theorem robust_big {k : ℕ} (hk : 5≤k) (q : Seed k) (S : Finset (Edge k))
    (hS : 200*S.card<k) : ∃ v, big (removed q∪S) v := by
  let T := area S
  let A := (univ : Finset (Fin k)) \ T.image (fun e => e.1.1)
  let B := (univ : Finset (Fin k)) \ T.image (fun e => e.1.2)
  have hA : A.card + T.card ≥ k := by
    have h := card_le_card_sdiff_add_card (s:=(univ : Finset (Fin k))) (t:= T.image (fun e => e.1.1))
    rw [card_univ,Fintype.card_fin] at h
    exact h.trans (Nat.add_le_add_left card_image_le _)
  have hB : B.card + T.card ≥ k := by
    have h := card_le_card_sdiff_add_card (s:=(univ : Finset (Fin k))) (t:= T.image (fun e => e.1.2))
    rw [card_univ,Fintype.card_fin] at h
    exact h.trans (Nat.add_le_add_left card_image_le _)
  have hd : 2*T.card<k := by
    have h : T.card ≤ 100*S.card := area_card hk S
    omega
  obtain ⟨i,hi⟩ : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨j,hj⟩ : B.Nonempty := card_pos.mp (by omega)
  refine ⟨(i,j),?_⟩
  have hincl : A ×ˢ (univ : Finset (Fin k)) ⊆ component (removed q∪S) (i,j) := by
    rintro ⟨x,y⟩ hxy
    have hx := (mem_sdiff.mp (mem_product.mp hxy).1).2
    have hj' := (mem_sdiff.mp hj).2
    exact mem_component.mpr (connect_mask hk q S ((col_path T j i hj' i x).trans
      (row_path T x j hx j y)))
  have hc := card_le_card hincl
  rw [card_product,card_univ,Fintype.card_fin] at hc
  have hh : k<2*A.card := by omega
  have hh := Nat.mul_lt_mul_of_pos_right hh (show 0<k by omega)
  unfold big
  rw [Nat.mul_assoc] at hh
  exact hh.trans_le (Nat.mul_le_mul_left 2 hc)

private theorem add_flow {k : ℕ} (hk : 2≤k) {S : Finset (Edge k)} {u v : Grid k}
    (h : Reach S u v) :
    ∃ a : Edge k→Bit, (∀ e∈S, a e=0) ∧
      ∀ x : Grid k, boundary a x=δ u x+δ v x := by
  induction h with
  | refl =>
    exact ⟨fun _ => 0,fun _ _ => rfl,by simp [boundary,bit_twice]⟩
  | @tail x y _ he ih =>
    obtain ⟨a,ha,hb⟩ := ih
    obtain ⟨e,hS,⟨ex,ey⟩|⟨ey,ex⟩⟩ := he <;>
      refine ⟨a+δ e,fun f hf => ?_,fun w => ?_⟩
    all_goals first
      | have hne : e≠f := fun hh => hS (hh ▸ hf)
        simp [Pi.add_apply,ha f hf,δ,hne]
      | rw [boundary_add,hb,boundary_delta hk e,ex,ey]
        have eh := bit_twice (δ x w)
        linear_combination eh

private theorem boundary_sum_fin {k : ℕ} {V : Type} (S : Finset V) (a : V→Edge k→Bit)
    (v : Grid k) : boundary (∑ e∈S, a e) v=∑ e∈S, boundary (a e) v := by
  induction S using Finset.induction_on with
  | empty => simp [boundary]
  | @insert x S hx ih =>
    rw [sum_insert hx,sum_insert hx,boundary_add,ih]

private theorem consistent_fixed {k : ℕ} (hk : 5≤k) (q : Seed k) :
    ∃ a : Edge k→Bit, fits q a ∧ ∀ u, boundary a u=0 := by
  let S := removed q
  have hs (e : Edge k) :
      ∃ a : Edge k→Bit, (∀ f∈S, a f=δ e f) ∧ ∀ u, boundary a u=0 := by
    obtain ⟨f,hf,hg⟩ := add_flow (show 2≤k by omega) (mask_connected hk q (u:=e.1) (v:=dst e))
    refine ⟨f+δ e,fun x hx => by simp [Pi.add_apply,hf x hx],fun u => ?_⟩
    rw [boundary_add,hg,boundary_delta (show 2≤k by omega)]
    exact bit_twice _
  choose a ha hp using hs
  refine ⟨∑ e∈S, (q e).2 • a e,?_,fun u => ?_⟩
  · intro e he
    change e∈S at he
    rw [Finset.sum_apply,sum_eq_single_of_mem e he]
    · simp [Pi.smul_apply,ha e e he,δ]
    · intro f _ hne
      simp [Pi.smul_apply,ha f e he,δ,hne]
  · rw [boundary_sum_fin]
    apply sum_eq_zero
    intro e _
    change boundary (fun f => (q e).2*a e f) u=0
    rw [boundary_mul,hp,mul_zero]


private noncomputable def outcomes {Ω : Type} [Fintype Ω] (P : Ω→Prop) : Finset Ω :=
  @Finset.filter Ω P (Classical.decPred P) univ

private theorem is_outcome {Ω : Type} [Fintype Ω] {P : Ω→Prop} {x : Ω} :
    x∈outcomes P ↔ P x := by simp [outcomes]

private noncomputable def prob {Ω : Type} [Fintype Ω] (P : Ω→Prop) : ℝ :=
  ((outcomes P).card : ℝ) / (Fintype.card Ω : ℝ)

private theorem prob_mono {Ω : Type} [Fintype Ω] {P Q : Ω→Prop}
    (h : ∀ ω, P ω → Q ω) : prob P ≤ prob Q := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (fun ω hω => is_outcome.mpr (h ω (is_outcome.mp hω)))

private theorem prob_eq {Ω : Type} [Fintype Ω] {P Q : Ω→Prop}
    (h : ∀ ω, P ω ↔ Q ω) : prob P=prob Q :=
  le_antisymm (prob_mono fun ω => (h ω).mp) (prob_mono fun ω => (h ω).mpr)

private theorem prob_true {Ω : Type} [Fintype Ω] [Nonempty Ω] :
    prob (fun _ : Ω => True)=1 := by
  have h : (Fintype.card Ω : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp [prob,outcomes,h]

private theorem prob_not {Ω : Type} [Fintype Ω] [Nonempty Ω] (P : Ω→Prop) :
    prob (fun ω => ¬P ω)=1-prob P := by
  have hc : (Fintype.card Ω : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have h := @card_filter_add_card_filter_not Ω univ P (Classical.decPred P)
    (Classical.decPred fun x => ¬P x)
  rw [card_univ] at h
  have eq : (↑(outcomes P).card : ℝ) + ↑(outcomes fun ω => ¬P ω).card = Fintype.card Ω := by
    change (outcomes P).card + (outcomes fun ω => ¬P ω).card = _ at h
    exact_mod_cast h
  unfold prob
  rw [eq_sub_iff_add_eq,←add_div,add_comm,eq,div_self hc]

private theorem prob_union {Ω I : Type} [Fintype Ω] (U : Finset I) (P : I→Ω→Prop) :
    prob (fun ω => ∃ i∈U, P i ω) ≤ ∑ i∈U, prob (P i) := by
  have eq : (outcomes fun ω => ∃ i∈U, P i ω)=U.biUnion (fun i => outcomes (P i)) := by
    ext ω
    simp [mem_biUnion,is_outcome]
  unfold prob
  rw [eq,←sum_div,←Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) (by positivity)

private theorem prob_nonneg {Ω : Type} [Fintype Ω] (P : Ω→Prop) : 0≤prob P := by
  unfold prob
  positivity

private theorem prob_lt_one {Ω : Type} [Fintype Ω] [Nonempty Ω] {P : Ω→Prop} (h : prob P<1) :
    ∃ ω, ¬P ω := by
  by_contra! he
  have e := prob_eq (P:=P) (Q:=fun _ => True) (fun ω => iff_true_intro (he ω))
  rw [prob_true] at e
  exact h.ne e

private noncomputable def splitFun {E V : Type} (S : Finset E) :
    (E→V) ≃ ((↥S→V)×({e : E // e∉S}→V)) where
  toFun f := (fun e => f e.val,fun e => f e.val)
  invFun g e := if h : e∈S then g.1 ⟨e,h⟩ else g.2 ⟨e,h⟩
  left_inv f := by funext e; by_cases he : e∈S <;> simp [he]
  right_inv := by
    rintro ⟨f,g⟩
    apply Prod.ext <;> funext e
    · simp [e.property]
    · simp [e.property]

private theorem prob_split {E V : Type} [DecidableEq E] [Fintype E] [Fintype V] [Nonempty V] (S : Finset E)
    (P : (↥S→V)→Prop) (Q : ({e : E // e∉S}→V)→Prop) :
    prob (fun q : E→V => P (fun e => q e.val) ∧ Q (fun e => q e.val))=prob P*prob Q := by
  let T : Type := ↥S→V
  let U : Type := {e : E // e∉S}→V
  let e := splitFun (V:=V) S
  let X : Finset T := outcomes P
  let Y : Finset U := outcomes Q
  have hN : Fintype.card (E→V)=Fintype.card T * Fintype.card U := by
    rw [Fintype.card_congr e,Fintype.card_prod]
  have hNum :
      (outcomes (fun q : E→V => P (fun e => q e.val) ∧ Q (fun e => q e.val))).card =
      X.card*Y.card := by
    rw [←card_product,←card_map (f:=e.toEmbedding)]
    apply congrArg card
    ext a
    rw [mem_map,mem_product]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hP,hQ⟩ := is_outcome.mp hx
      exact ⟨is_outcome.mpr hP,is_outcome.mpr hQ⟩
    · rintro ⟨hP,hQ⟩
      refine ⟨e.symm a,is_outcome.mpr ?_,e.apply_symm_apply a⟩
      change P (e (e.symm a)).1 ∧ Q (e (e.symm a)).2
      rw [e.apply_symm_apply]
      exact ⟨is_outcome.mp hP,is_outcome.mp hQ⟩
  unfold prob
  rw [hNum,hN,Nat.cast_mul,Nat.cast_mul]
  exact (div_mul_div_comm _ _ _ _).symm

private theorem prob_cylinder {E V : Type} [DecidableEq E] [Fintype E] [Fintype V] [Nonempty V]
    (S : Finset E) (P : (↥S→V)→Prop) :
    prob (fun q : E→V => P (fun e => q e.val))=prob P := by
  have h := prob_split S (V:=V) P (fun _ => True)
  rw [prob_true,mul_one] at h
  exact (prob_eq fun q => ⟨fun hp => ⟨hp,trivial⟩,And.left⟩).trans h

private theorem prob_cylinder_right {E V : Type} [DecidableEq E] [Fintype E] [Fintype V] [Nonempty V]
    (S : Finset E) (Q : ({e : E // e∉S}→V)→Prop) :
    prob (fun q : E→V => Q (fun e => q e.val))=prob Q := by
  have h := prob_split S (V:=V) (fun _ => True) Q
  rw [prob_true,one_mul] at h
  exact (prob_eq fun q => ⟨fun hp => ⟨trivial,hp⟩,And.right⟩).trans h

private def matchOn {E V : Type} (S : Finset E) (x y : E→V) :=
  ∀ e∈S, x e=y e

private theorem card_arrow (A V : Type) [DecidableEq A] [Fintype A] [Fintype V] :
    Fintype.card (A→V)=Fintype.card V^(Fintype.card A) := by
  rw [Fintype.card_congr (Equiv.arrowCongr (Fintype.equivFin A) (Equiv.refl V)),Fintype.card_pi_const]

private theorem match_prob {E V : Type} [DecidableEq E] [Fintype E] [Fintype V] [Nonempty V]
    (S : Finset E) (a : E→V) :
    prob (fun q => matchOn S q a) = (1:ℝ) / (Fintype.card V : ℝ)^S.card := by
  have hq (q : E→V) : matchOn S q a ↔
      (fun e : ↥S => q e.val)=(fun e : ↥S => a e.val) := by
    constructor
    · intro h
      funext e
      exact h e.val e.property
    · intro h e he
      exact congrFun h ⟨e,he⟩
  calc
    _ = prob (fun q : E→V => (fun e : ↥S => q e.val)=(fun e : ↥S => a e.val)) := prob_eq hq
    _ = prob (fun q : ↥S→V => q=(fun e : ↥S => a e.val)) :=
      prob_cylinder S (fun q : ↥S→V => q=(fun e : ↥S => a e.val))
    _ = _ := by
      unfold prob
      rw [card_arrow,Fintype.card_coe,Nat.cast_pow]
      have h : (outcomes fun (q : ↥S→V) => q=(fun e : ↥S => a e.val)) =
          {fun e : ↥S => a e.val} := by ext; simp [is_outcome]
      rw [h,card_singleton,Nat.cast_one]

private theorem independent_match {E V I : Type} [DecidableEq E] [Fintype E] [Fintype V] [Nonempty V]
    (U : Finset I) (S : I→Finset E) (a : I→E→V)
    (h : (U : Set I).Pairwise (fun i j => Disjoint (S i) (S j))) :
    prob (fun q : E→V => ∀ i∈U, ¬matchOn (S i) q (a i)) =
      ∏ i∈U, (1-prob (fun q : E→V => matchOn (S i) q (a i))) := by
  induction U using Finset.induction_on with
  | empty => simp [prob_true]
  | @insert i U hi ih =>
    have hU : (U : Set I).Pairwise (fun i j => Disjoint (S i) (S j)) :=
      by intro x hx y hy hne; exact h (mem_insert_of_mem hx) (mem_insert_of_mem hy) hne
    have hdis (j : I) (hj : j∈U) : Disjoint (S i) (S j) :=
      h (mem_insert_self _ _) (mem_insert_of_mem hj) (fun he => hi (he ▸ hj))
    let P (x : ↥(S i)→V) := ¬ ∀ e : ↥(S i), x e=a i e.val
    let Q (y : {e : E // e∉S i}→V) :=
      ∀ (j : I) (hj : j∈U), ¬ ∀ e : ↥(S j),
        y ⟨e.val,fun h => disjoint_left.mp (hdis j hj) h e.property⟩ = a j e.val
    have hh (q : E→V) :
        (∀ j∈insert i U, ¬matchOn (S j) q (a j)) ↔
          P (fun e => q e.val) ∧ Q (fun e => q e.val) := by
      simp only [P,Q,Finset.forall_mem_insert,matchOn]
      constructor
      · rintro ⟨h₀,h₁⟩
        exact ⟨fun hh => h₀ fun e he => hh ⟨e,he⟩,
          fun j hj hh => h₁ j hj fun e he => hh ⟨e,he⟩⟩
      · rintro ⟨h₀,h₁⟩
        exact ⟨fun hh => h₀ fun e => hh e.val e.property,
          fun j hj hh => h₁ j hj fun e => hh e.val e.property⟩
    have eP : prob P=1-prob (fun q : E→V => matchOn (S i) q (a i)) := by
      rw [←prob_cylinder (S i) P,←prob_not]
      apply prob_eq
      intro q
      unfold P matchOn
      exact not_congr ⟨fun h e he => h ⟨e,he⟩,fun h e => h e.val e.property⟩
    have eQ : prob Q=prob (fun q : E→V => ∀ j∈U, ¬matchOn (S j) q (a j)) := by
      rw [←prob_cylinder_right (S i) Q]
      apply prob_eq
      intro q
      constructor
      · intro h j hj hm
        exact h j hj (fun e => hm e.val e.property)
      · intro h j hj hm
        exact h j hj (fun e he => hm ⟨e,he⟩)
    rw [prob_eq hh,prob_split,eP,eQ,ih hU,prod_insert hi]

private abbrev SpinTerm (k : ℕ) := Finset (Edge k) × (Edge k→Bit)

private def fixes {k : ℕ} (q : Seed k) (T : SpinTerm k) :=
  matchOn (area T.1) q (fun e => if e∈T.1 then (true,T.2 e) else (false,0))

private theorem fixes_term {k : ℕ} (hk : 5≤k) {q : Seed k} {T : SpinTerm k}
    (hT : admissibleSet T.1) (hq : fixes q T) :
    ∀ a, fits q a → matchOn T.1 a T.2 := by
  intro a ha e he
  have hh := hq e (area_incl hk T.1 he)
  change q e=(if e∈T.1 then (true,T.2 e) else (false,0)) at hh
  rw [if_pos he] at hh
  obtain ⟨p,hp,hd⟩ := patch_bypass hk T.1 hT he
  have hr : e∈removed q := by
    refine mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst hh,p,hp,?_⟩
    intro f hf
    have hmem : patchE e f∈area T.1 :=
      mem_biUnion.mpr ⟨e,he,mem_union_left _ (mem_image_of_mem _ (mem_univ f))⟩
    have heq := hq _ hmem
    change q (patchE e f)=(if patchE e f∈T.1 then (true,T.2 (patchE e f)) else (false,0)) at heq
    rw [if_neg (hd f hf)] at heq
    exact congrArg Prod.fst heq
  exact (ha e hr).trans (congrArg Prod.snd hh)

private def baseP : ℕ := 4^400

private theorem baseP_pos : 0<baseP := by unfold baseP; positivity

private theorem prob_fixes {k : ℕ} (hk : 5≤k) (T : SpinTerm k) (hT : T.1.card≤4) :
    1/(baseP:ℝ) ≤ prob (fun q => fixes q T) := by
  unfold fixes
  rw [match_prob (area T.1) (fun e : Edge k => if e∈T.1 then (true,T.2 e) else (false,0))]
  have hc : Fintype.card (Bool×Bit)=4 := by decide
  rw [hc]
  have h := (area_card hk T.1).trans (Nat.mul_le_mul_left 100 hT)
  have he : ((4:ℕ):ℝ)^(area T.1).card ≤ baseP := by
    exact_mod_cast (Nat.pow_le_pow_right (show 0<4 by decide) h : 4^(area T.1).card≤baseP)
  exact one_div_le_one_div_of_le (by positivity) he

private theorem pack_failure {k : ℕ} (hk : 5≤k) (U : Finset (SpinTerm k))
    (hc : ∀ T∈U,T.1.card≤4)
    (hdis : (U : Set (SpinTerm k)).Pairwise (fun a b => Disjoint (area a.1) (area b.1))) :
    prob (fun q => ∀ T∈U, ¬fixes q T) ≤ (1-1/(baseP:ℝ))^U.card := by
  unfold fixes
  rw [independent_match (E:=Edge k) (V:=Bool×Bit) U (fun t => area t.1)
    (fun t e => if e∈t.1 then (true,t.2 e) else (false,0)) hdis]
  rw [←prod_const]
  apply prod_le_prod₀
  · intro i _
    exact sub_nonneg.mpr ((prob_mono (Q:=fun _ : Seed k => True) (fun _ _ => trivial)).trans_eq prob_true)
  · intro x hx
    exact sub_le_sub_left (prob_fixes hk x (hc x hx)) _


private inductive Tree (E A : Type)
  | leaf (v : A)
  | ask (e : E) (left right : Tree E A)

private def depth {E A : Type} : Tree E A→ℕ
  | .leaf _ => 0
  | .ask _ l r => 1+max (depth l) (depth r)

private def evalT {E A : Type} (a : E→Bit) : Tree E A→A
  | .leaf b => b
  | .ask e l r => if a e=0 then evalT a l else evalT a r

private theorem one_of_ne_zero : ∀ b : Bit, b≠0 → b=1 := by decide

private def mapT {E A B : Type} (f : A→B) : Tree E A→Tree E B
  | .leaf a => .leaf (f a)
  | .ask e l r => .ask e (mapT f l) (mapT f r)

private theorem depth_mapT {E A B : Type} (f : A→B) (T : Tree E A) :
    depth (mapT f T)=depth T := by induction T <;> simp_all [mapT,depth]

private theorem eval_mapT {E A B : Type} (f : A→B) (T : Tree E A) (a : E→Bit) :
    evalT a (mapT f T)=f (evalT a T) := by
  induction T with
  | leaf => rfl
  | ask _ _ _ hl hr => simp only [evalT,mapT,hl,hr]; split <;> rfl

private theorem query_finset {E A : Type} (H : Finset E) (d : ℕ)
    (t : (↥H→Bit)→Tree E A) (hd : ∀ b, depth (t b)≤d) :
    ∃ T : Tree E A, depth T≤H.card+d ∧
      ∀ a : E→Bit, evalT a T=evalT a (t (fun e => a e.val)) := by
  induction H using Finset.induction_on with
  | empty =>
    let b : (↥(∅ : Finset E)→Bit) := fun _ => 0
    refine ⟨t b,by simpa using hd b,fun a => ?_⟩
    congr 2
    funext e
    exact (notMem_empty _ e.property).elim
  | @insert e H he ih =>
    let g (p : Bit) (a : ↥H→Bit) (x : ↥(insert e H)) : Bit :=
      if hx : x.val=e then p else a ⟨x.val,(mem_insert.mp x.property).resolve_left hx⟩
    obtain ⟨T0,h0,ht0⟩ := ih (fun a => t (g 0 a)) (fun b => hd (g 0 b))
    obtain ⟨T1,h1,ht1⟩ := ih (fun a => t (g 1 a)) (fun b => hd (g 1 b))
    refine ⟨.ask e T0 T1,?_,fun a => ?_⟩
    · rw [depth,card_insert_of_notMem he]
      have e := max_le h0 h1
      omega
    · have eq : g (a e) (fun v => a v.val)=(fun v => a v.val) := by
        funext v
        by_cases he' : v.val=e <;> simp [g,he']
      by_cases za : a e=0
      · rw [evalT,if_pos za,ht0]
        rw [za] at eq
        rw [eq]
      · rw [evalT,if_neg za,ht1]
        rw [one_of_ne_zero _ za] at eq
        rw [eq]

private def formDNF {k : ℕ} (F : Finset (SpinTerm k)) (a : Edge k→Bit) :=
  ∃ t∈F, matchOn t.1 a t.2

private abbrev WitnessTree (k : ℕ) := Tree (Edge k) (Option (SpinTerm k))

private def validates {k : ℕ} (q : Seed k) (F : Finset (SpinTerm k)) (U : WitnessTree k) :=
  ∀ a, fits q a →
    (evalT a U=none → ¬formDNF F a) ∧
    ∀ s, evalT a U=some s → s∈F ∧ matchOn s.1 a s.2

private def smallDNF {k : ℕ} (d : ℕ) (q : Seed k) (F : Finset (SpinTerm k)) :=
  ∃ T : WitnessTree k, depth T≤d ∧ validates q F T

private theorem small_true {k : ℕ} (d : ℕ) (q : Seed k) (F : Finset (SpinTerm k))
    (s : SpinTerm k) (hs : s∈F) (h : ∀ a, fits q a → matchOn s.1 a s.2) : smallDNF d q F :=
  ⟨.leaf (some s),Nat.zero_le _,fun a ha =>
    ⟨fun he => by simp [evalT] at he,
      fun u he => by have hh : s=u := Option.some.inj he; subst u; exact ⟨hs,h a ha⟩⟩⟩

private theorem small_false {k : ℕ} (d : ℕ) (q : Seed k) (F : Finset (SpinTerm k))
    (h : ∀ a, fits q a → ¬formDNF F a) : smallDNF d q F :=
  ⟨.leaf none,Nat.zero_le _,fun a ha =>
    ⟨fun _ => h a ha,fun _ he => by simp [evalT] at he⟩⟩

private noncomputable def reducedDNF {k : ℕ} (F : Finset (SpinTerm k)) (H : Finset (Edge k))
    (p : ↥H→Bit) :=
  (F.filter (fun t => ∀ e : ↥H, e.val∈t.1 → p e=t.2 e.val)).image
    (fun t => (t.1 \ H,t.2))

private theorem reduce_mem {k : ℕ} {F : Finset (SpinTerm k)} {H : Finset (Edge k)}
    {p : ↥H→Bit} {t : SpinTerm k} (h : t∈reducedDNF F H p) :
    ∃ s∈F, (∀ e : ↥H, e.val∈s.1 → p e=s.2 e.val) ∧ t=(s.1\H,s.2) := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp h
  exact ⟨s,(mem_filter.mp hs).1,(mem_filter.mp hs).2,rfl⟩

private theorem reduced_eval {k : ℕ} (F : Finset (SpinTerm k)) (H : Finset (Edge k))
    (a : Edge k→Bit) : formDNF (reducedDNF F H (fun e => a e.val)) a ↔ formDNF F a := by
  constructor
  · rintro ⟨t,ht,hm⟩
    obtain ⟨s,hs,he,rfl⟩ := reduce_mem ht
    refine ⟨s,hs,fun e he' => ?_⟩
    by_cases hH : e∈H
    · exact he ⟨e,hH⟩ he'
    · exact hm e (mem_sdiff.mpr ⟨he',hH⟩)
  · rintro ⟨t,ht,hm⟩
    refine ⟨(t.1\H,t.2),mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,?_⟩,rfl⟩,?_⟩
    · exact fun e he => hm e.val he
    · exact fun e he => hm e (mem_sdiff.mp he).1

private theorem lift_witnesses {k : ℕ} (F : Finset (SpinTerm k)) (H : Finset (Edge k))
    (p : ↥H→Bit) :
    ∃ f : SpinTerm k→SpinTerm k,
      ∀ s∈reducedDNF F H p, (f s)∈F ∧
        ∀ a : Edge k→Bit, (∀ e : ↥H, a e.val=p e) →
          matchOn s.1 a s.2 → matchOn (f s).1 a (f s).2 := by
  have h (s : SpinTerm k) :
      ∃ u : SpinTerm k, s∈reducedDNF F H p →
        u∈F ∧ ∀ a : Edge k→Bit, (∀ e : ↥H, a e.val=p e) → matchOn s.1 a s.2 →
          matchOn u.1 a u.2 := by
    by_cases hs : s∈reducedDNF F H p
    · obtain ⟨v,hv,hp,rfl⟩ := reduce_mem hs
      refine ⟨v,fun _ => ⟨hv,fun a ha hm e he => ?_⟩⟩
      by_cases hE : e∈H
      · exact (ha ⟨e,hE⟩).trans (hp ⟨e,hE⟩ he)
      · exact hm e (mem_sdiff.mpr ⟨he,hE⟩)
    · exact ⟨s,fun hn => (hs hn).elim⟩
  choose f hf using h
  exact ⟨f,hf⟩

private theorem reduced_thin {k : ℕ} (F : Finset (SpinTerm k)) (H : Finset (Edge k))
    (w : ℕ) (hc : ∀ t∈F,t.1.card≤w+1)
    (hh : ∀ t∈F, ∃ e∈t.1, e∈H) (p : ↥H→Bit) {t : SpinTerm k}
    (ht : t∈reducedDNF F H p) : t.1.card≤w := by
  obtain ⟨s,hs,_,rfl⟩ := reduce_mem ht
  obtain ⟨e,he,he'⟩ := hh s hs
  have he₀ : (s.1∩H).Nonempty := ⟨e,mem_inter.mpr ⟨he,he'⟩⟩
  have he₁ : 0<(s.1∩H).card := card_pos.mpr he₀
  have he₂ := card_sdiff_add_card_inter s.1 H
  have h := hc s hs
  change (s.1\H).card≤w
  omega

private def packOK {k : ℕ} (P : Finset (SpinTerm k)) :=
  (P : Set (SpinTerm k)).Pairwise (fun s t => Disjoint (area s.1) (area t.1))

private theorem max_pack {k : ℕ} (F : Finset (SpinTerm k)) :
    ∃ M⊆F, packOK M ∧ ∀ P⊆F, packOK P → P.card≤M.card := by
  let W := F.powerset.filter packOK
  have hw : W.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [packOK]⟩⟩
  obtain ⟨M,hM,hmax⟩ := exists_max_image W card hw
  exact ⟨M,mem_powerset.mp (mem_filter.mp hM).1,(mem_filter.mp hM).2,
    fun P hP hp => hmax P (mem_filter.mpr ⟨mem_powerset.mpr hP,hp⟩)⟩

private def hittingSet {k : ℕ} (M : Finset (SpinTerm k)) : Finset (Edge k) :=
  area (M.biUnion (fun s => area s.1))

private theorem hitting_bound {k : ℕ} (hk : 5≤k) (M : Finset (SpinTerm k))
    (hb : ∀ s∈M, s.1.card≤4) : (hittingSet M).card≤40000*M.card := by
  have h : (M.biUnion (fun s => area s.1)).card ≤ 400*M.card :=
    card_biUnion_le.trans ((sum_le_sum (fun s hs =>
      (area_card hk s.1).trans (Nat.mul_le_mul_left 100 (hb s hs)))).trans_eq (by simp [mul_comm]))
  calc
    _ ≤ 100*(M.biUnion (fun s => area s.1)).card := area_card hk _
    _ ≤ 100*(400*M.card) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

private theorem pack_hits {k : ℕ} (hk : 5≤k) (F M : Finset (SpinTerm k))
    (hm : M⊆F) (hp : packOK M) (hr : ∀ P⊆F, packOK P → P.card≤M.card)
    (he : ∀ s∈F, s.1.Nonempty) :
    ∀ t∈F, ∃ e∈t.1,e∈hittingSet M := by
  intro t ht
  by_cases h : t∈M
  · obtain ⟨e,he⟩ := he t ht
    exact ⟨e,he,area_incl hk _ (mem_biUnion.mpr ⟨t,h,area_incl hk _ he⟩)⟩
  · have hsome : ∃ s∈M, ¬Disjoint (area t.1) (area s.1) := by
      by_contra! hg
      have hs : packOK (insert t M) := by
        intro u hu v hv huv
        rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
        · exact (huv rfl).elim
        · exact hg v hv'
        · exact (hg u hu').symm
        · exact hp hu' hv' huv
      have hh := hr (insert t M) (insert_subset ht hm) hs
      rw [card_insert_of_notMem h] at hh
      omega
    obtain ⟨s,hs,hd⟩ := hsome
    obtain ⟨f,hf,hf'⟩ := not_disjoint_iff.mp hd
    obtain ⟨e,he,he'⟩ := mem_biUnion.mp hf
    exact ⟨e,he,mem_biUnion.mpr ⟨f,mem_biUnion.mpr ⟨s,hs,hf'⟩,(nbr_symm _ _).mp he'⟩⟩

private def queryCost : ℕ := 40000*baseP

private def thinDepth : ℕ→ℕ
  | 0 => 0
  | w+1 => queryCost+(queryCost+1)*thinDepth w

private theorem base_pow_half : (1-1/(baseP:ℝ))^baseP ≤ (1/2:ℝ) := by
  have h : (0:ℝ)<baseP := by exact_mod_cast baseP_pos
  have h₁ : (1:ℝ)≤baseP := by exact_mod_cast baseP_pos
  have hz : (0:ℝ)≤1-1/(baseP:ℝ) := by
    rw [sub_nonneg,div_le_iff₀ h]
    linarith
  have ht := Real.add_one_le_exp (-1/(baseP:ℝ))
  have hp : (1-1/(baseP:ℝ)) ≤ Real.exp (-1/(baseP:ℝ)) := by
    rw [show 1-1/(baseP:ℝ)=-1/(baseP:ℝ)+1 by ring]
    exact ht
  have he : (Real.exp (-1/(baseP:ℝ)))^baseP=Real.exp (-1) := by
    rw [←Real.exp_nat_mul]
    congr 1
    field_simp
  have ht2 : (2:ℝ)<Real.exp 1 := by
    convert Real.add_one_lt_exp (show (1:ℝ)≠0 by norm_num) using 1 <;> norm_num
  refine (pow_le_pow_left₀ hz hp _).trans (le_of_eq_of_le he ?_)
  rw [Real.exp_neg]
  simpa [one_div] using (inv_anti₀ (show (0:ℝ)<2 by norm_num) ht2.le)

set_option maxHeartbeats 600000 in
private theorem thin_failure {k : ℕ} (hk : 5≤k) (w t : ℕ) (F : Finset (SpinTerm k))
    (hs : ∀ s∈F, admissibleSet s.1) (hw : ∀ s∈F,s.1.card≤w) :
    prob (fun q => ¬smallDNF (thinDepth w*t) q F) ≤ (1/2:ℝ)^t := by
  induction w generalizing t F with
  | zero =>
    have hq (q : Seed k) : smallDNF (thinDepth 0*t) q F := by
      by_cases hn : F.Nonempty
      · obtain ⟨s,hs⟩ := hn
        have he : s.1=∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hw s hs))
        exact small_true _ _ _ s hs (fun a _ => by simp [matchOn,he])
      · exact small_false _ _ _ (fun a _ ⟨s,hs,_⟩ => hn ⟨s,hs⟩)
    have hzero : prob (fun q => ¬smallDNF (thinDepth 0*t) q F)=0 := by simp [prob,outcomes,hq]
    rw [hzero]
    positivity
  | succ w ih =>
    by_cases hempty : ∃ s∈F, s.1=∅
    · obtain ⟨s,hs,e⟩ := hempty
      have hq (q : Seed k) : smallDNF (thinDepth (w+1)*t) q F :=
        small_true _ _ _ s hs (fun a _ => by simp [matchOn,e])
      have hzero : prob (fun q => ¬smallDNF (thinDepth (w+1)*t) q F)=0 := by simp [prob,outcomes,hq]
      rw [hzero]
      positivity
    obtain ⟨M,hM,hp,hmax⟩ := max_pack F
    by_cases hlarge : baseP*t≤M.card
    · have himp (q : Seed k) (h : ¬smallDNF (thinDepth (w+1)*t) q F) :
          ∀ s∈M, ¬fixes q s := by
        intro s hsm hg
        exact h (small_true _ _ _ s (hM hsm) (fixes_term hk (hs s (hM hsm)) hg))
      have hq : (0:ℝ)≤1-1/(baseP:ℝ) := by
        have hb : (1:ℝ)≤baseP := by exact_mod_cast baseP_pos
        apply sub_nonneg.mpr
        rw [div_le_iff₀ (by positivity)]
        linarith
      calc
        _ ≤ prob (fun q => ∀ s∈M, ¬fixes q s) := prob_mono himp
        _ ≤ (1-1/(baseP:ℝ))^M.card := pack_failure hk _ (fun s h => (hs s (hM h)).1) hp
        _ ≤ (1-1/(baseP:ℝ))^(baseP*t) :=
          pow_le_pow_of_le_one hq (sub_le_self _ (by positivity)) hlarge
        _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg hq _) base_pow_half _
    · let H := hittingSet M
      have hH : H.card≤queryCost*t := by
        have he := hitting_bound hk M (fun s h => (hs s (hM h)).1)
        exact he.trans (by rw [queryCost,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (le_of_not_ge hlarge))
      have hits : ∀ s∈F, ∃ e∈s.1,e∈H :=
        pack_hits hk F M hM hp hmax (fun s h => nonempty_iff_ne_empty.mpr (fun e => hempty ⟨s,h,e⟩))
      let t' := (queryCost+1)*t
      have ih' (a : ↥H→Bit) :
          prob (fun q => ¬smallDNF (thinDepth w*t') q (reducedDNF F H a)) ≤ (1/2:ℝ)^t' :=
        ih _ _ (by
          intro s h
          obtain ⟨u,hu,_,rfl⟩ := reduce_mem h
          exact admissible_sub sdiff_subset (hs u hu))
          (fun s h => reduced_thin F H w hw hits a h)
      have hImp (q : Seed k) (hq : ¬smallDNF (thinDepth (w+1)*t) q F) :
          ∃ a : ↥H→Bit, ¬smallDNF (thinDepth w*t') q (reducedDNF F H a) := by
        by_contra! h'
        choose T hT he using h'
        choose f hf using fun p : (↥H→Bit) => lift_witnesses F H p
        let G (p : ↥H→Bit) := mapT (Option.map (f p)) (T p)
        have hG (p : ↥H→Bit) : depth (G p)≤thinDepth w*t' := by
          simpa only [G,depth_mapT] using hT p
        obtain ⟨U,hU,hE⟩ := query_finset H _ G hG
        apply hq
        refine ⟨U,hU.trans ?_,fun b hb => ?_⟩
        · dsimp only [thinDepth,t']
          calc
            _ ≤ queryCost*t + thinDepth w*((queryCost+1)*t) := Nat.add_le_add_right hH _
            _ = _ := by ring
        · let p : ↥H→Bit := fun e => b e.val
          have hbEq : evalT b U=Option.map (f p) (evalT b (T p)) := by
            rw [hE]
            exact eval_mapT _ _ _
          have hv := he p b hb
          constructor
          · intro he'
            have hh : evalT b (T p)=none := by
              cases h : evalT b (T p) <;> simpa only [hbEq,h,Option.map_none,Option.map_some,
                reduceCtorEq] using he'
            exact fun hh' => hv.1 hh ((reduced_eval F H b).mpr hh')
          · intro s hs
            rw [hbEq] at hs
            cases e : evalT b (T p) with
            | none => simp [e] at hs
            | some t =>
              rw [e] at hs
              have hst : f p t=s := Option.some.inj hs
              subst s
              obtain ⟨ht,hmatch⟩ := hv.2 t e
              obtain ⟨hf0,hf1⟩ := hf p t ht
              exact ⟨hf0,hf1 b (fun _ => rfl) hmatch⟩
      calc
        _ ≤ prob (fun q => ∃ a∈(univ : Finset (↥H→Bit)), ¬smallDNF
            (thinDepth w*t') q (reducedDNF F H a)) :=
          prob_mono (fun q h => by simpa using hImp q h)
        _ ≤ ∑ a : ↥H→Bit, prob (fun q => ¬smallDNF (thinDepth w*t') q (reducedDNF F H a)) :=
          prob_union univ _
        _ ≤ ∑ _ : ↥H→Bit, (1/2:ℝ)^t' := sum_le_sum fun a _ => ih' a
        _ = (2:ℝ)^H.card * (1/2:ℝ)^t' := by
          rw [sum_const,card_univ,card_arrow,Fintype.card_coe,
            show Fintype.card Bit=2 by decide,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
        _ ≤ (2:ℝ)^(queryCost*t) * (1/2:ℝ)^t' :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hH) (by positivity)
        _ = _ := by
          rw [show t'=queryCost*t+t by dsimp [t'];ring,pow_add,←mul_assoc,←mul_pow]
          norm_num


private theorem next_next_ne {k : ℕ} (hk : 5≤k) (x : Fin k) : next (next x)≠x := by
  intro h
  have he := congrArg Fin.val h
  rw [next_val,next_val,Nat.mod_add_mod] at he
  have ht := x.isLt
  by_cases hb : x.val+2<k
  · rw [Nat.mod_eq_of_lt hb] at he
    omega
  · have hc : x.val+2=(x.val+2-k)+k := by omega
    rw [hc,Nat.add_mod_right,Nat.mod_eq_of_lt (show x.val+2-k<k by omega)] at he
    omega

private theorem no_reverse {k : ℕ} (hk : 5≤k) (v : Grid k) (s t : Bool) :
    dst (dst (v,s),t)≠v := by
  rcases v with ⟨i,j⟩
  cases s <;> cases t <;> simp only [dst,Prod.mk.injEq, true_and, and_true,ne_eq]
  · exact next_next_ne hk j
  · exact fun h => next_ne (by omega) i h.1
  · exact fun h => next_ne (by omega) i h.1
  · exact next_next_ne hk i

private theorem same_ends {k : ℕ} (hk : 5≤k) {e f : Edge k}
    (h₁ : e.1=f.1) (h₂ : dst e=dst f) : e=f := by
  rcases e with ⟨⟨i,j⟩,s⟩
  rcases f with ⟨v,t⟩
  change (i,j)=v at h₁
  subst v
  cases s <;> cases t
  · rfl
  · exact (next_ne (by omega) i (congrArg Prod.fst h₂).symm).elim
  · exact (next_ne (by omega) i (congrArg Prod.fst h₂)).elim
  · rfl

private theorem reverse_ends {k : ℕ} (hk : 5≤k) {e f : Edge k}
    (h₁ : e.1=dst f) (h₂ : dst e=f.1) : False := by
  rcases e with ⟨u,s⟩
  rcases f with ⟨v,t⟩
  change dst (u,s)=v at h₂
  subst v
  exact no_reverse hk u s t h₁.symm

private def incidentSet {k : ℕ} (v : Grid k) : Finset (Edge k) := univ.image (inc v)

private theorem incident_mem {k : ℕ} {v : Grid k} {e : Edge k} :
    e∈incidentSet v ↔ e.1=v ∨ dst e=v := by
  simpa [incidentSet] using (incident v e)

private theorem incident_card {k : ℕ} (hk : 5≤k) (v : Grid k) : (incidentSet v).card=4 := by
  rw [incidentSet,card_image_of_injective _ (inc_inj (by omega) v),card_univ,Fintype.card_fin]

private theorem incidence_inter {k : ℕ} (hk : 5≤k) (v w : Grid k) (h : v≠w) :
    (incidentSet v∩incidentSet w).card≤1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have hh (e : Edge k) (he : e∈incidentSet v∩incidentSet w) :
      (e.1=v ∧ dst e=w) ∨ (e.1=w ∧ dst e=v) := by
    obtain ⟨hv,hw⟩ := mem_inter.mp he
    rw [incident_mem] at hv hw
    rcases hv with hv|hv <;> rcases hw with hw|hw
    · exact (h (hv.symm.trans hw)).elim
    · exact Or.inl ⟨hv,hw⟩
    · exact Or.inr ⟨hw,hv⟩
    · exact (h (hv.symm.trans hw)).elim
  rcases hh a ha with ⟨a₁,a₂⟩|⟨a₁,a₂⟩ <;> rcases hh b hb with ⟨b₁,b₂⟩|⟨b₁,b₂⟩
  · exact same_ends hk (a₁.trans b₁.symm) (a₂.trans b₂.symm)
  · exact (reverse_ends hk (a₁.trans b₂.symm) (a₂.trans b₁.symm)).elim
  · exact (reverse_ends hk (a₁.trans b₂.symm) (a₂.trans b₁.symm)).elim
  · exact same_ends hk (a₁.trans b₁.symm) (a₂.trans b₂.symm)

private def bitColor (b : Bit) : Fin 3 := if b=0 then 0 else 1
private def tagColor (t : Tag) : Fin 3 :=
  if t.2.1=t.2.2 then if t.2.1=0 then 1 else 0 else 2
private def zeroColor {k : ℕ} : Obj k→Fin 3
  | .inl (_,b) => bitColor b
  | .inr (_,t) => tagColor t
private def color {k : ℕ} (a : Edge k→Bit) (u : Obj k) : Fin 3 := zeroColor (flip a u)

private theorem bitColor_diff : ∀ a b : Bit, a≠b → bitColor a≠bitColor b := by decide
private theorem wireColor_diff : ∀ (b : Bit) (t : Tag),
    b=t.2.1 ∨ b=t.2.2 → bitColor b≠tagColor t := by decide
private theorem tagColor_diff : ∀ t u : Tag, cross 0 t u → tagColor t≠tagColor u := by decide

private def sites {k : ℕ} : Obj k→Finset (Grid k)
  | .inl _ => ∅
  | .inr (v,_) => {v}

private def parityOn {k : ℕ} (c : Grid k→Bit) (a : Edge k→Bit) (S : Finset (Grid k)) :=
  ∀ v∈S, boundary a v=c v

private theorem cross_symm (c : Bit) (t u : Tag) : cross c t u ↔ cross c u t := by
  unfold cross
  refine or_congr (and_congr eq_comm (and_congr eq_comm ne_comm))
    (and_congr ne_comm ?_)
  rw [show t.2.1+t.2.2+u.2.1+u.2.2+c=u.2.1+u.2.2+t.2.1+t.2.2+c by ring]

private theorem adj_symm {k : ℕ} (c : Grid k→Bit) (u v : Obj k) : adj c u v=adj c v u := by
  rcases u with ⟨e,a⟩|⟨u,t⟩ <;> rcases v with ⟨f,b⟩|⟨v,s⟩
  · simp [adj,eq_comm,ne_comm]
  · rfl
  · rfl
  · by_cases h : u=v
    · subst v
      simp [adj,cross_symm]
    · simp [adj,h,Ne.symm h]

private theorem adj_refl {k : ℕ} (c : Grid k→Bit) (u : Obj k) : adj c u u=false := by
  rcases u with ⟨e,b⟩|⟨v,t⟩ <;> simp [adj,cross]

private theorem actual_edge_ne {k : ℕ} (c : Grid k→Bit) (a : Edge k→Bit) (u v : Obj k)
    (hp : parityOn c a (sites u ∪ sites v)) (he : adj c u v=true) : color a u≠color a v := by
  have h := flip_adj a c u v he
  unfold color
  rcases u with ⟨e,b⟩|⟨u,t⟩ <;> rcases v with ⟨f,d⟩|⟨v,s⟩ <;>
    simp only [adj,flip,decide_eq_true_eq] at h
  · exact bitColor_diff _ _ h.2
  · exact wireColor_diff _ _ (h.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2))
  · exact (wireColor_diff _ _ (h.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2))).symm
  · obtain ⟨rfl,h⟩ := h
    have hn := hp u (by simp [sites])
    rw [hn,bit_twice] at h
    exact tagColor_diff _ _ h

private def halfSupport {k : ℕ} (v : Grid k) (h : Bool) : Finset (Edge k) :=
  {inc v (slot h false),inc v (slot h true)}

private def colorSupport {k : ℕ} : Obj k→Finset (Edge k)
  | .inl (e,_) => {e}
  | .inr (v,t) => halfSupport v t.1

private theorem half_card {k : ℕ} (v : Grid k) (h : Bool) : (halfSupport v h).card≤2 := by
  unfold halfSupport
  exact (card_insert_le _ _).trans (by simp)

private theorem color_support_card {k : ℕ} (u : Obj k) : (colorSupport u).card≤2 := by
  rcases u with ⟨e,b⟩|⟨v,t⟩
  · simp [colorSupport]
  · exact half_card ..

private theorem half_subset {k : ℕ} (v : Grid k) (b : Bool) : halfSupport v b⊆incidentSet v := by
  intro e he
  simp only [halfSupport,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl <;> exact mem_image_of_mem _ (mem_univ _)

private theorem color_congr {k : ℕ} (u : Obj k) {a b : Edge k→Bit}
    (h : agrees (colorSupport u) a b) : color a u=color b u := by
  rcases u with ⟨e,t⟩|⟨v,t⟩
  · have he := h e (by simp [colorSupport])
    simp [color,flip,he]
  · have h₀ := h (inc v (slot t.1 false)) (by simp [colorSupport,halfSupport])
    have h₁ := h (inc v (slot t.1 true)) (by simp [colorSupport,halfSupport])
    simp [color,flip,flipTag,h₀,h₁]

private def pairSite {k : ℕ} : Obj k→Obj k→Option (Grid k)
  | .inr (v,_),.inr (w,_) => if v=w then some v else none
  | _,_ => none

private theorem pair_symm {k : ℕ} (u v : Obj k) : pairSite u v=pairSite v u := by
  rcases u with ⟨e,b⟩|⟨x,t⟩ <;> rcases v with ⟨f,d⟩|⟨y,s⟩
  all_goals try rfl
  by_cases h : x=y
  · subst y; simp [pairSite]
  · simp [pairSite,h,Ne.symm h]

private theorem pair_some {k : ℕ} {u v : Obj k} {x : Grid k} (h : pairSite u v=some x) :
    ∃ t s : Tag, u=.inr (x,t) ∧ v=.inr (x,s) := by
  rcases u with ⟨e,b⟩|⟨a,t⟩ <;> rcases v with ⟨f,d⟩|⟨b,s⟩
  all_goals simp [pairSite] at h
  obtain ⟨e₁,e₂⟩ := h
  subst b
  subst a
  exact ⟨t,s,rfl,rfl⟩

private def corrected {k : ℕ} (c : Grid k→Bit) (a : Edge k→Bit) (v : Grid k) :=
  Function.update a (inc v 3) (c v+a (inc v 0)+a (inc v 1)+a (inc v 2))

private theorem corrected_eq {k : ℕ} (c : Grid k→Bit) (a : Edge k→Bit) (v : Grid k)
    (h : boundary a v=c v) : corrected c a v=a := by
  have hc : c v+a (inc v 0)+a (inc v 1)+a (inc v 2)=a (inc v 3) :=
    (show ∀ c a b d e : Bit, a+b+d+e=c → c+a+b+d=e by decide) _ _ _ _ _ h
  simp [corrected,hc]

private def three {k : ℕ} (v : Grid k) : Finset (Edge k) := {inc v 0,inc v 1,inc v 2}

private def pairSupport {k : ℕ} (u v : Obj k) : Finset (Edge k) :=
  match pairSite u v with
  | some x => three x
  | none => colorSupport u ∪ colorSupport v

private def normalized {k : ℕ} (c : Grid k→Bit) (a : Edge k→Bit) (u v : Obj k) :=
  match pairSite u v with
  | some x => corrected c a x
  | none => a

private def eqAtom {k : ℕ} (c : Grid k→Bit) (a : Edge k→Bit) (u v : Obj k) :=
  adj c u v=false ∧ color (normalized c a u v) u=color (normalized c a u v) v

private theorem atom_symm {k : ℕ} (c : Grid k→Bit) (a : Edge k→Bit) (u v : Obj k) :
    eqAtom c a u v ↔ eqAtom c a v u := by
  unfold eqAtom
  rw [adj_symm c u v,show normalized c a u v=normalized c a v u by unfold normalized; rw [pair_symm u v]]
  exact and_congr_right fun _ => eq_comm

private theorem atom_refl {k : ℕ} (c : Grid k→Bit) (a : Edge k→Bit) (u : Obj k) :
    eqAtom c a u u := ⟨adj_refl c u,rfl⟩

private theorem atom_correct {k : ℕ} (c : Grid k→Bit) (a : Edge k→Bit) (u v : Obj k)
    (h : parityOn c a (sites u∪sites v)) : eqAtom c a u v ↔ color a u=color a v := by
  have hg : normalized c a u v=a := by
    unfold normalized
    split
    · rename_i x he
      obtain ⟨t,s,rfl,rfl⟩ := pair_some he
      exact corrected_eq _ _ _ (h x (by simp [sites]))
    · rfl
  unfold eqAtom
  rw [hg]
  constructor
  · exact And.right
  · intro h'
    refine ⟨?_,h'⟩
    cases e : adj c u v
    · rfl
    · exact (actual_edge_ne _ _ _ _ h e h').elim

private theorem correction_agrees {k : ℕ} (hk : 5≤k) (c : Grid k→Bit)
    (a b : Edge k→Bit) (x : Grid k) (h : agrees (three x) a b) :
    agrees (incidentSet x) (corrected c a x) (corrected c b x) := by
  intro e hm
  obtain ⟨i,_,rfl⟩ := mem_image.mp hm
  have h0 := h (inc x 0) (by simp [three])
  have h1 := h (inc x 1) (by simp [three])
  have h2 := h (inc x 2) (by simp [three])
  by_cases hi : i=3
  · subst i
    simp [corrected,h0,h1,h2]
  · have hin := (inc_inj (show 2≤k by omega) x).ne hi
    rw [corrected,corrected,Function.update_of_ne hin,Function.update_of_ne hin]
    apply h
    fin_cases i <;> simp_all [three]

private theorem atom_congr {k : ℕ} (hk : 5≤k) (c : Grid k→Bit) (u v : Obj k)
    {a b : Edge k→Bit} (h : agrees (pairSupport u v) a b) :
    eqAtom c a u v ↔ eqAtom c b u v := by
  unfold eqAtom
  have he : color (normalized c a u v) u=color (normalized c b u v) u ∧
      color (normalized c a u v) v=color (normalized c b u v) v := by
    cases hh : pairSite u v with
    | none =>
      simp only [pairSupport,hh,normalized] at h ⊢
      exact ⟨color_congr _ (fun e he => h e (mem_union_left _ he)),
        color_congr _ (fun e he => h e (mem_union_right _ he))⟩
    | some x =>
      simp only [pairSupport,hh,normalized] at h ⊢
      obtain ⟨t,s,rfl,rfl⟩ := pair_some hh
      have hh' := correction_agrees hk c a b x h
      exact ⟨color_congr _ (fun e he => hh' e (half_subset x t.1 he)),
        color_congr _ (fun e he => hh' e (half_subset x s.1 he))⟩
  rw [he.1,he.2]

private theorem safe_small {k : ℕ} (hk : 5≤k) (S : Finset (Edge k)) (hs : S.card≤3) :
    admissibleSet S := by
  refine ⟨by omega,fun x hv => ?_⟩
  have hsub : incidentSet x⊆S := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact hv i
  have hc := card_le_card hsub
  rw [incident_card hk] at hc
  omega

private theorem safe_halves {k : ℕ} (hk : 5≤k) (u v : Grid k) (p q : Bool) (h : u≠v) :
    admissibleSet (halfSupport u p ∪ halfSupport v q) := by
  refine ⟨(card_union_le _ _).trans (Nat.add_le_add (half_card _ _) (half_card _ _)),fun x hfull => ?_⟩
  let A := incidentSet x
  let B := halfSupport u p
  let C := halfSupport v q
  have hh : A ⊆ (B∩A)∪(C∩A) := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    have h := hfull i
    simp only [mem_union,mem_inter]
    rcases mem_union.mp h with h|h
    · exact Or.inl ⟨h,he⟩
    · exact Or.inr ⟨h,he⟩
  have h₀ : 4≤(B∩A).card+(C∩A).card := by
    have hf := (card_le_card hh).trans (card_union_le _ _)
    rw [show A.card=4 from incident_card hk _] at hf
    exact hf
  have b1 : (B∩A).card≤2 := (card_le_card inter_subset_left).trans (half_card _ _)
  have c1 : (C∩A).card≤2 := (card_le_card inter_subset_left).trans (half_card _ _)
  by_cases hx : u=x
  · have hv : v≠x := fun e => h (hx.trans e.symm)
    have h₂ : (C∩A).card≤1 :=
      (card_le_card (inter_subset_inter (half_subset v q) Subset.rfl)).trans (incidence_inter hk v x hv)
    omega
  · have h₂ : (B∩A).card≤1 :=
      (card_le_card (inter_subset_inter (half_subset u p) Subset.rfl)).trans (incidence_inter hk u x hx)
    omega

private theorem atom_safe {k : ℕ} (hk : 5≤k) (u v : Obj k) : admissibleSet (pairSupport u v) := by
  rcases u with ⟨e,b⟩|⟨u,t⟩ <;> rcases v with ⟨f,d⟩|⟨v,s⟩
  · apply safe_small hk
    exact (card_union_le _ _).trans (by simp [pairSupport,pairSite,colorSupport])
  · apply safe_small hk
    exact (card_union_le _ _).trans (by
      have h := half_card v s.1
      change ({e} : Finset (Edge k)).card+(halfSupport v s.1).card≤3
      simp
      omega)
  · apply safe_small hk
    exact (card_union_le _ _).trans (by
      have h := half_card u t.1
      change (halfSupport u t.1).card+({f} : Finset (Edge k)).card≤3
      simp
      omega)
  · by_cases h : u=v
    · subst v
      apply safe_small hk
      simp only [pairSupport,pairSite,ite_true,three]
      exact (card_insert_le _ _).trans
        (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
    · simpa only [pairSupport,pairSite,if_neg h,colorSupport] using safe_halves hk u v t.1 s.1 h

private def evalLine {k : ℕ} (c : Grid k→Bit) (D : Table (Obj k)) (p : Obj k→Obj k)
    (a : Edge k→Bit) : Prop :=
  (∃ u v, D u v=true ∧ eqAtom c a u v) ∨
  (∃ u v, p u=p v ∧ ¬eqAtom c a u v)

private noncomputable def termsLine {k : ℕ} (c : Grid k→Bit) (D : Table (Obj k)) (p : Obj k→Obj k)
    : Finset (SpinTerm k) :=
  (univ : Finset (Obj k×Obj k)).biUnion fun (u,v) =>
    (outcomes (fun a : Edge k→Bit =>
      (D u v=true ∧ eqAtom c a u v) ∨ (p u=p v ∧ ¬eqAtom c a u v))).image
      (fun a => (pairSupport u v,a))

private theorem term_safe {k : ℕ} (hk : 5≤k) (c : Grid k→Bit) (D : Table (Obj k))
    (p : Obj k→Obj k) {T : SpinTerm k} (ht : T∈termsLine c D p) : admissibleSet T.1 := by
  obtain ⟨⟨u,v⟩,_,hs⟩ := mem_biUnion.mp ht
  obtain ⟨a,_,rfl⟩ := mem_image.mp hs
  exact atom_safe hk _ _

private theorem term_eval {k : ℕ} (hk : 5≤k) (c : Grid k→Bit) (D : Table (Obj k))
    (p : Obj k→Obj k) (a : Edge k→Bit) : formDNF (termsLine c D p) a ↔ evalLine c D p a := by
  constructor
  · rintro ⟨T,hT,h⟩
    obtain ⟨⟨u,v⟩,_,ha⟩ := mem_biUnion.mp hT
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    have he := atom_congr hk c u v h
    rcases is_outcome.mp hb with ⟨hd,he'⟩|⟨hp,he'⟩
    · exact Or.inl ⟨u,v,hd,he.mpr he'⟩
    · exact Or.inr ⟨u,v,hp,fun hh => he' (he.mp hh)⟩
  · intro h
    have hm (u v : Obj k) (h' : (D u v=true ∧ eqAtom c a u v) ∨ (p u=p v ∧ ¬eqAtom c a u v)) :
        formDNF (termsLine c D p) a :=
      ⟨(pairSupport u v,a),
        mem_biUnion.mpr ⟨(u,v),mem_univ _,mem_image.mpr ⟨a,is_outcome.mpr h',rfl⟩⟩,
        fun _ _ => rfl⟩
    rcases h with ⟨u,v,hd,he⟩|⟨u,v,hd,he⟩
    · exact hm u v (Or.inl ⟨hd,he⟩)
    · exact hm u v (Or.inr ⟨hd,he⟩)


private def charge {k : ℕ} (r : Grid k) : Grid k→Bit := δ r

private def onlyDefect {k : ℕ} (c : Grid k→Bit) (a : Edge k→Bit) (v : Grid k) :=
  ∀ u, boundary a u=c u+δ v u

private def viable {k : ℕ} (c : Grid k→Bit) (q : Seed k)
    (S : Finset (Edge k)) (ref : Edge k→Bit) :=
  ∃ a : Edge k→Bit, ∃ u : Grid k,
    fits q a ∧ agrees S a ref ∧ onlyDefect c a u ∧ big (removed q∪S) u

private theorem agrees_refl {E : Type} (S : Finset E) (a : E→Bit) : agrees S a a := fun _ _ => rfl
private theorem agrees_symm {E : Type} {S : Finset E} {a b : E→Bit} (h : agrees S a b) :
    agrees S b a := fun e he => (h e he).symm
private theorem agrees_trans {E : Type} {S : Finset E} {a b c : E→Bit}
    (h : agrees S a b) (g : agrees S b c) : agrees S a c := fun e he => (h e he).trans (g e he)
private theorem agrees_sub {E : Type} {S T : Finset E} {a b : E→Bit}
    (h : S⊆T) (hg : agrees T a b) : agrees S a b := fun e he => hg e (h he)

private theorem viable_shrink {k : ℕ} {c : Grid k→Bit} {q : Seed k} {S T : Finset (Edge k)}
    {a : Edge k→Bit} (h : S⊆T) (hv : viable c q T a) : viable c q S a := by
  obtain ⟨x,u,hfit,hx,hd,hb⟩ := hv
  exact ⟨x,u,hfit,agrees_sub h hx,hd,big_mono (union_subset_union Subset.rfl h) hb⟩

private theorem move_defect {k : ℕ} (hk : 5≤k) (c : Grid k→Bit) (q : Seed k)
    (S : Finset (Edge k)) (a : Edge k→Bit) {x y : Grid k}
    (hfit : fits q a) (hd : onlyDefect c a x) (hr : Reach (removed q∪S) x y) :
    ∃ b : Edge k→Bit, fits q b ∧ agrees S b a ∧ onlyDefect c b y := by
  obtain ⟨b,hb,he⟩ := add_flow (show 2≤k by omega) hr
  refine ⟨a+b,?_,?_,fun v => ?_⟩
  · intro e he
    change a e+b e=(q e).2
    rw [hb e (mem_union_left _ he),add_zero,hfit e he]
  · intro e he
    change a e+b e=a e
    rw [hb e (mem_union_right _ he),add_zero]
  · rw [boundary_add,hd v,he v]
    calc
      _ = c v+δ y v+(δ x v+δ x v) := by ring
      _ = _ := by rw [bit_twice,add_zero]

private theorem start_viable {k : ℕ} (hk : 5≤k) (q : Seed k) (r : Grid k) :
    viable (charge r) q ∅ (fun _ => 0) := by
  obtain ⟨a,ha,hb⟩ := consistent_fixed hk q
  refine ⟨a,r,ha,by simp [agrees],fun v => ?_,?_⟩
  · rw [charge,bit_twice,hb]
  · have h : component (removed q∪∅) r=univ := by
      ext v
      rw [mem_component,union_empty]
      simp only [mem_univ,iff_true]
      exact mask_connected hk q
    unfold big
    rw [h,card_univ,Fintype.card_prod,Fintype.card_fin]
    have e : 0<k*k := Nat.mul_pos (by omega) (by omega)
    omega

private theorem enlarge_viable {k : ℕ} (hk : 5≤k) {c : Grid k→Bit} {q : Seed k}
    {S T : Finset (Edge k)} {a : Edge k→Bit} (hst : S⊆T)
    (hv : viable c q S a) (hc : 200*T.card<k) :
    ∃ b : Edge k→Bit, fits q b ∧ agrees S b a ∧ viable c q T b := by
  obtain ⟨a',u,ha',hag,hd,hbig⟩ := hv
  obtain ⟨v,hv⟩ := robust_big hk q T hc
  have he := big_reach hbig (big_mono (union_subset_union Subset.rfl hst) hv)
  obtain ⟨b,hfit,hab,hb⟩ := move_defect hk c q S a' ha' hd he
  exact ⟨b,hfit,agrees_trans hab hag,b,v,hfit,agrees_refl _ _,hb,hv⟩

private theorem avoid_sites {k : ℕ} (hk : 5≤k) {c : Grid k→Bit} {q : Seed k}
    {S : Finset (Edge k)} {a : Edge k→Bit} (hv : viable c q S a)
    (V : Finset (Grid k)) (hV : 2*V.card≤k*k) :
    ∃ b : Edge k→Bit, fits q b ∧ agrees S b a ∧ parityOn c b V := by
  obtain ⟨a',u,ha',hag,hd,hbig⟩ := hv
  have hn : ¬component (removed q∪S) u⊆V := by
    intro h
    have hh := card_le_card h
    unfold big at hbig
    omega
  obtain ⟨v,hv,hNv⟩ := not_subset.mp hn
  obtain ⟨b,hf,hbr,hdb⟩ := move_defect hk c q S a' ha' hd (mem_component.mp hv)
  refine ⟨b,hf,agrees_trans hbr hag,fun w hw => ?_⟩
  have hne : v≠w := fun h => hNv (h ▸ hw)
  rw [hdb w,δ,if_neg hne,add_zero]

private def trail {E A : Type} [DecidableEq E] (a : E→Bit) : Tree E A→Finset E
  | .leaf _ => ∅
  | .ask e l r => insert e (if a e=0 then trail a l else trail a r)

private theorem trail_card {E A : Type} [DecidableEq E] (a : E→Bit) (T : Tree E A) :
    (trail a T).card≤depth T := by
  induction T with
  | leaf => simp [trail,depth]
  | ask e l r hl hr =>
    rw [trail,depth]
    refine (card_insert_le _ _).trans ?_
    by_cases he : a e=0
    · rw [if_pos he]
      have h := hl.trans (le_max_left (depth l) (depth r))
      omega
    · rw [if_neg he]
      have h := hr.trans (le_max_right (depth l) (depth r))
      omega

private theorem trail_fixed {E A : Type} [DecidableEq E] (T : Tree E A) (a b : E→Bit)
    (h : agrees (trail a T) b a) : evalT b T=evalT a T := by
  induction T with
  | leaf => rfl
  | ask e l r hl hr =>
    have he := h e (mem_insert_self _ _)
    rw [evalT,evalT,he]
    by_cases hz : a e=0
    · rw [if_pos hz,if_pos hz]
      apply hl
      intro x hx
      apply h
      rw [trail,if_pos hz]
      exact mem_insert_of_mem hx
    · rw [if_neg hz,if_neg hz]
      apply hr
      intro x hx
      apply h
      rw [trail,if_neg hz]
      exact mem_insert_of_mem hx

private theorem seek {k : ℕ} (hk : 5≤k) {c : Grid k→Bit} {q : Seed k}
    (T : WitnessTree k) (S : Finset (Edge k)) (a : Edge k→Bit) (hv : viable c q S a)
    (hb : 200*(S.card+depth T)<k) :
    ∃ b : Edge k→Bit, fits q b ∧ agrees S b a ∧ viable c q (S∪trail b T) b := by
  induction T generalizing S a with
  | leaf =>
    obtain ⟨b,u,hfit,hag,hd,hbig⟩ := hv
    refine ⟨b,hfit,hag,?_⟩
    simpa only [trail,union_empty] using (show viable c q S b from
      ⟨b,u,hfit,agrees_refl _ _,hd,hbig⟩)
  | ask e l r hl hr =>
    let W := insert e S
    have hw : W.card≤S.card+1 := card_insert_le _ _
    have wl : 200*(W.card+depth l)<k := by
      have h := le_max_left (depth l) (depth r)
      rw [depth] at hb
      omega
    have wr : 200*(W.card+depth r)<k := by
      have h := le_max_right (depth l) (depth r)
      rw [depth] at hb
      omega
    obtain ⟨b,hfb,hba,hvb⟩ := enlarge_viable hk (subset_insert e S) hv (by omega : 200*W.card<k)
    by_cases hbit : b e=0
    · obtain ⟨z,hz,hzb,hvz⟩ := hl W b hvb wl
      refine ⟨z,hz,agrees_trans (agrees_sub (subset_insert e S) hzb) hba,?_⟩
      have he : z e=0 := (hzb e (mem_insert_self _ _)).trans hbit
      apply viable_shrink _ hvz
      rw [trail,if_pos he]
      intro f hf
      rcases mem_union.mp hf with h|h
      · exact mem_union_left _ (mem_insert_of_mem h)
      · rcases mem_insert.mp h with rfl|hm
        · exact mem_union_left _ (mem_insert_self _ _)
        · exact mem_union_right _ hm
    · obtain ⟨z,hz,hzb,hvz⟩ := hr W b hvb wr
      refine ⟨z,hz,agrees_trans (agrees_sub (subset_insert e S) hzb) hba,?_⟩
      have he : z e≠0 := (hzb e (mem_insert_self _ _)).symm ▸ hbit
      apply viable_shrink _ hvz
      rw [trail,if_neg he]
      intro f hf
      rcases mem_union.mp hf with h|h
      · exact mem_union_left _ (mem_insert_of_mem h)
      · rcases mem_insert.mp h with rfl|hm
        · exact mem_union_left _ (mem_insert_self _ _)
        · exact mem_union_right _ hm

private def trueInGame {k : ℕ} (c : Grid k→Bit) (q : Seed k) (T : WitnessTree k) :=
  ∀ a, viable c q (trail a T) a → evalT a T≠none

private theorem seek_true {k : ℕ} (hk : 5≤k) {c : Grid k→Bit} {q : Seed k}
    (T : WitnessTree k) (hT : trueInGame c q T) (S : Finset (Edge k)) (a : Edge k→Bit)
    (hv : viable c q S a) (hb : 200*(S.card+depth T)<k) :
    ∃ b : Edge k→Bit, fits q b ∧ agrees S b a ∧ viable c q (S∪trail b T) b ∧ evalT b T≠none := by
  obtain ⟨b,hf,he,hv⟩ := seek hk T S a hv hb
  exact ⟨b,hf,he,hv,hT b (viable_shrink subset_union_right hv)⟩

private def validLine {k : ℕ} (q : Seed k) (c : Grid k→Bit)
    (D : Table (Obj k)) (p : Obj k→Obj k) (T : WitnessTree k) :=
  validates q (termsLine c D p) T

private theorem eval_none {k : ℕ} (hk : 5≤k) {q : Seed k} {c : Grid k→Bit} {D : Table (Obj k)}
    {p : Obj k→Obj k} {T : WitnessTree k} (h : validLine q c D p T) {a : Edge k→Bit}
    (ha : fits q a) (e : evalT a T=none) : ¬evalLine c D p a :=
  fun hh => (h a ha).1 e ((term_eval hk _ _ _ _).mpr hh)

private theorem eval_some {k : ℕ} (hk : 5≤k) {q : Seed k} {c : Grid k→Bit} {D : Table (Obj k)}
    {p : Obj k→Obj k} {T : WitnessTree k} (h : validLine q c D p T) {a : Edge k→Bit}
    (ha : fits q a) (e : evalT a T≠none) : evalLine c D p a := by
  cases he : evalT a T with
  | none => exact (e he).elim
  | some s =>
    obtain ⟨hmem,hr⟩ := (h a ha).2 s he
    exact (term_eval hk _ _ _ _).mp ⟨s,hmem,hr⟩

private def NoConflict {k : ℕ} (c : Grid k→Bit) (D : Table (Obj k)) (p : Obj k→Obj k)
    (a : Edge k→Bit) :=
  (∀ u v, D u v=true → ¬eqAtom c a u v) ∧ ∀ u v, p u=p v → eqAtom c a u v

private theorem noConflict {k : ℕ} {c : Grid k→Bit} {D : Table (Obj k)} {p : Obj k→Obj k}
    {a : Edge k→Bit} (h : ¬evalLine c D p a) : NoConflict c D p a :=
  ⟨fun u v he e => h (Or.inl ⟨u,v,he,e⟩),fun u v he => by
    by_contra hh
    exact h (Or.inr ⟨u,v,he,hh⟩)⟩

private def baseLine {V : Type} (D : Table V) (p : V→V) :=
  ∃ f : Fin 4→V, ∀ x y, x≠y → ∃ u v, p u=f x ∧ p v=f y ∧ D u v=true

private def separate {V : Type} [DecidableEq V] (D : Table V) (x y : V) : Table V :=
  fun u v => if (u=x∧v=y)∨(u=y∧v=x) then true else D u v

private def mergeP {V : Type} [DecidableEq V] (p : V→V) (x y : V) :=
  fun u => if p u=p y then p x else p u

private def conforms {V : Type} [DecidableEq V] (D : ℕ→Table V) (p : ℕ→V→V) (i : ℕ) :=
  baseLine (D i) (p i) ∨
    (∃ j l, j < i ∧ l < i ∧ ∃ x y, p j=p i ∧ D j=separate (D i) x y ∧
      D l=D i ∧ p l=mergeP (p i) x y) ∨
    (∃ j, j < i ∧ ∃ q : V→V, p i=q ∘ p j ∧ ∀ u v, D j u v=true → D i u v=true)

private theorem base_true {k : ℕ} (hk : 10≤k) {c : Grid k→Bit} {q : Seed k}
    {D : Table (Obj k)} {p : Obj k→Obj k} {T : WitnessTree k} (ht : validLine q c D p T)
    (hb : baseLine D p) : trueInGame c q T := by
  intro a hv hn
  obtain ⟨f,hf⟩ := hb
  have he (x : Fin 4) : ∃ u, p u=f x := by
    let y : Fin 4 := if x=0 then 1 else 0
    have hy : x≠y := by fin_cases x <;> decide
    obtain ⟨u,v,hu,_,_⟩ := hf x y hy
    exact ⟨u,hu⟩
  choose r hr using he
  have h (x y : Fin 4) : ∃ u v, x≠y → p u=f x ∧ p v=f y ∧ D u v=true := by
    by_cases he : x=y
    · exact ⟨r x,r y,fun hd => (hd he).elim⟩
    · obtain ⟨u,v,hu,hv,hd⟩ := hf x y he
      exact ⟨u,v,fun _ => ⟨hu,hv,hd⟩⟩
  choose u v huv using h
  let P := (univ : Finset (Fin 4)).image r ∪
    (univ : Finset (Fin 4×Fin 4)).image (fun z => u z.1 z.2) ∪
    (univ : Finset (Fin 4×Fin 4)).image (fun z => v z.1 z.2)
  let V := P.biUnion sites
  have hP : P.card≤36 := by
    have hR : ((univ : Finset (Fin 4)).image r).card≤4 := card_image_le.trans (by simp)
    have hu : ((univ : Finset (Fin 4×Fin 4)).image (fun z => u z.1 z.2)).card≤16 :=
      card_image_le.trans (by simp [Fintype.card_prod])
    have hv : ((univ : Finset (Fin 4×Fin 4)).image (fun z => v z.1 z.2)).card≤16 :=
      card_image_le.trans (by simp [Fintype.card_prod])
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add hR hu)) hv)
  have hV : V.card≤P.card := card_biUnion_le.trans
    ((sum_le_sum (fun x _ => show (sites x).card≤1 by
      rcases x with ⟨e,b⟩|⟨v,t⟩ <;> simp [sites])).trans_eq (by simp))
  obtain ⟨b,hfit,hagr,hb⟩ := avoid_sites (show 5≤k by omega) hv V
    (by nlinarith only [hP,hV,Nat.mul_le_mul hk hk])
  have conflict := noConflict (eval_none (show 5≤k by omega) ht hfit
    ((trail_fixed T a b hagr).trans hn))
  have hp {x y : Obj k} (hx : x∈P) (hy : y∈P) :
      eqAtom c b x y ↔ color b x=color b y := by
    apply atom_correct
    intro v hv
    rcases mem_union.mp hv with hh|hh
    · exact hb v (mem_biUnion.mpr ⟨x,hx,hh⟩)
    · exact hb v (mem_biUnion.mpr ⟨y,hy,hh⟩)
  have heR (x : Fin 4) : r x∈P := mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ x)))
  have heU (x y : Fin 4) : u x y∈P := mem_union_left _ (mem_union_right _
    (mem_image_of_mem (fun z : Fin 4×Fin 4 => u z.1 z.2) (mem_univ (x,y))))
  have heV (x y : Fin 4) : v x y∈P := mem_union_right _
    (mem_image_of_mem (fun z : Fin 4×Fin 4 => v z.1 z.2) (mem_univ (x,y)))
  have hi : Function.Injective (fun x => color b (r x)) := by
    intro x y he
    by_contra! hxy
    obtain ⟨hU,hV,hD⟩ := huv x y hxy
    have l := (hp (heR x) (heU x y)).mp (conflict.2 _ _ ((hr x).trans hU.symm))
    have m := (hp (heR y) (heV x y)).mp (conflict.2 _ _ ((hr y).trans hV.symm))
    exact conflict.1 _ _ hD ((hp (heU x y) (heV x y)).mpr (l.symm.trans (he.trans m)))
  have := Fintype.card_le_of_injective _ hi
  simp at this

private theorem sep_forces {k : ℕ} {c : Grid k→Bit} {D : Table (Obj k)} {p : Obj k→Obj k}
    {a : Edge k→Bit} (x y : Obj k) (h0 : NoConflict c D p a) (h1 : evalLine c (separate D x y) p a) :
    eqAtom c a x y := by
  rcases h1 with ⟨u,v,hu,h⟩|⟨u,v,hu,h⟩
  · unfold separate at hu
    split_ifs at hu with hxy
    · rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · exact (atom_symm _ _ _ _).mp h
    · exact (h0.1 _ _ hu h).elim
  · exact (h (h0.2 _ _ hu)).elim

private def localFour {k : ℕ} (x y u v : Obj k) : Finset (Grid k) :=
  sites x∪sites y∪sites u∪sites v

private theorem localFour_card {k : ℕ} (x y u v : Obj k) : (localFour x y u v).card≤4 := by
  have b (x : Obj k) : (sites x).card≤1 := by rcases x with ⟨e,b⟩|⟨v,t⟩ <;> simp [sites]
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (b x) (b y))) (b u))) (b v))

private theorem merge_local {k : ℕ} {c : Grid k→Bit} {D : Table (Obj k)} {p : Obj k→Obj k}
    {a : Edge k→Bit} (x y u v : Obj k) (h0 : NoConflict c D p a) (h1 : eqAtom c a x y)
    (hp : parityOn c a (localFour x y u v)) (h : mergeP p x y u=mergeP p x y v) :
    eqAtom c a u v := by
  have full {z w : Obj k} (hz : sites z⊆localFour x y u v) (hw : sites w⊆localFour x y u v) :
      eqAtom c a z w ↔ color a z=color a w :=
    atom_correct c a z w (fun j hj => hp j (union_subset hz hw hj))
  have hx : sites x⊆localFour x y u v := subset_union_left.trans (subset_union_left.trans subset_union_left)
  have hy : sites y⊆localFour x y u v := subset_union_right.trans (subset_union_left.trans subset_union_left)
  have hu : sites u⊆localFour x y u v := subset_union_right.trans subset_union_left
  have hv : sites v⊆localFour x y u v := subset_union_right
  have he := (full hx hy).mp h1
  by_cases eu : p u=p y <;> by_cases ev : p v=p y
  · exact h0.2 _ _ (eu.trans ev.symm)
  · have hEq : p x=p v := by simpa only [mergeP,if_pos eu,if_neg ev] using h
    have l := (full hu hy).mp (h0.2 _ _ eu)
    have r := (full hx hv).mp (h0.2 _ _ hEq)
    exact (full hu hv).mpr (l.trans (he.symm.trans r))
  · have hEq : p u=p x := by simpa only [mergeP,if_neg eu,if_pos ev] using h
    have l := (full hu hx).mp (h0.2 _ _ hEq)
    have r := (full hy hv).mp (h0.2 _ _ ev.symm)
    exact (full hu hv).mpr (l.trans (he.trans r))
  · exact h0.2 _ _ (by simpa only [mergeP,if_neg eu,if_neg ev] using h)

private def transferOK {k : ℕ} (D : Table (Obj k)) (p : Obj k→Obj k) (c : Grid k→Bit)
    (a : Edge k→Bit) (u v : Obj k) :=
  (D u v=true ∧ eqAtom c a u v) ∨ (p u=p v ∧ ¬eqAtom c a u v)

private theorem term_source {k : ℕ} {c : Grid k→Bit} {D : Table (Obj k)} {p : Obj k→Obj k}
    {s : SpinTerm k} (hs : s∈termsLine c D p) :
    ∃ (u v : Obj k) (a : Edge k→Bit), s=(pairSupport u v,a) ∧ transferOK D p c a u v := by
  obtain ⟨⟨u,v⟩,_,hg⟩ := mem_biUnion.mp hs
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
  have he : transferOK D p c a u v :=
    (is_outcome (P:=fun z => transferOK D p c z u v) (x:=a)).mp ha
  exact ⟨u,v,a,rfl,he⟩

private theorem transfer_term {k : ℕ} (hk : 5≤k) (c : Grid k→Bit) (D : Table (Obj k))
    (p : Obj k→Obj k) (u v : Obj k) (a b : Edge k→Bit) (hg : agrees (pairSupport u v) a b)
    (hm : transferOK D p c b u v) : transferOK D p c a u v := by
  have eq := atom_congr hk c u v hg
  rcases hm with ⟨hd,he⟩|⟨hp,he⟩
  · exact Or.inl ⟨hd,eq.mpr he⟩
  · exact Or.inr ⟨hp,fun h => he (eq.mp h)⟩

private theorem split_true {k : ℕ} (hk : 10≤k) {c : Grid k→Bit} {q : Seed k}
    (D : Table (Obj k)) (p : Obj k→Obj k) (x y : Obj k)
    (d : ℕ) (hdk : 600*d<k) (T T₁ T₂ : WitnessTree k)
    (hd : depth T≤d) (hd₁ : depth T₁≤d) (hd₂ : depth T₂≤d)
    (h0 : validLine q c D p T) (h1 : validLine q c (separate D x y) p T₁)
    (h2 : validLine q c D (mergeP p x y) T₂)
    (hs₁ : trueInGame c q T₁) (hs₂ : trueInGame c q T₂) :
    trueInGame c q T := by
  have h5 : 5≤k := by omega
  intro a ha he
  let S := trail a T
  have hS : S.card≤d := (trail_card _ _).trans hd
  obtain ⟨b,hb,hba,hvb,hTb⟩ := seek_true h5 T₁ hs₁ S a ha (by omega)
  let R := S∪trail b T₁
  have hR : R.card≤2*d := by
    have h := (card_union_le S (trail b T₁)).trans (Nat.add_le_add hS ((trail_card _ _).trans hd₁))
    change R.card≤d+d at h
    omega
  obtain ⟨f,hf,hfb,hvf,hTf⟩ := seek_true h5 T₂ hs₂ R b hvb (by omega)
  let G := R∪trail f T₂
  obtain ⟨s,hs⟩ : ∃ s, evalT f T₂=some s := by
    cases e : evalT f T₂
    · exact (hTf e).elim
    · exact ⟨_,rfl⟩
  obtain ⟨u,v,w,rfl,hw⟩ := term_source ((h2 f hf).2 s hs).1
  have hp : 2*(localFour x y u v).card≤k*k :=
    (Nat.mul_le_mul_left 2 (localFour_card ..)).trans
      ((by decide : 2*4≤10*10).trans (Nat.mul_le_mul hk hk))
  obtain ⟨z,hz,hzf,hpar⟩ := avoid_sites h5 hvf (localFour x y u v) hp
  have hzb : agrees R z b := agrees_trans (agrees_sub subset_union_left hzf) hfb
  have hza : agrees S z a := agrees_trans (agrees_sub subset_union_left hzb) hba
  have nf := noConflict (eval_none h5 h0 hz ((trail_fixed T a z hza).trans he))
  have hsep : evalLine c (separate D x y) p z :=
    eval_some h5 h1 hz (fun he => hTb ((trail_fixed T₁ b z (agrees_sub subset_union_right hzb)).symm.trans he))
  have hxy := sep_forces x y nf hsep
  have hleaf : evalT z T₂=some (pairSupport u v,w) :=
    (trail_fixed T₂ f z (agrees_sub subset_union_right hzf)).trans hs
  have hmatch := ((h2 z hz).2 _ hleaf).2
  rcases transfer_term h5 c D (mergeP p x y) u v z w hmatch hw with ⟨hd,he⟩|⟨hp,he⟩
  · exact nf.1 _ _ hd he
  · exact he (merge_local x y u v nf hxy hpar hp)

private theorem weaken_true {k : ℕ} (hk : 5≤k) {c : Grid k→Bit} {q : Seed k}
    (D D' : Table (Obj k)) (p p' : Obj k→Obj k) (f : Obj k→Obj k)
    (pEq : p=f ∘ p') (hedge : ∀ u v, D' u v=true → D u v=true)
    (d : ℕ) (hdk : 600*d<k) (T T' : WitnessTree k)
    (hd : depth T≤d) (hd' : depth T'≤d)
    (ht : validLine q c D p T) (ht' : validLine q c D' p' T')
    (hv' : trueInGame c q T') : trueInGame c q T := by
  intro a ha he
  let S := trail a T
  have hS : S.card≤d := (trail_card _ _).trans hd
  obtain ⟨b,hb,hba,hvb,hTi⟩ := seek_true hk T' hv' S a ha (by omega)
  have n := noConflict (eval_none hk ht hb ((trail_fixed T a b hba).trans he))
  rcases eval_some hk ht' hb hTi with ⟨u,v,h,e⟩|⟨u,v,h,e⟩
  · exact n.1 _ _ (hedge _ _ h) e
  · exact e (n.2 _ _ (by rw [pEq]; exact congrArg f h))

private theorem all_lines_true {k : ℕ} (hk : 10≤k) {c : Grid k→Bit} {q : Seed k}
    (d : ℕ) (hdk : 600*d<k) (len : ℕ) (D : ℕ→Table (Obj k)) (p : ℕ→Obj k→Obj k)
    (hD : ∀ i<len, conforms D p i) (T : Fin len→WitnessTree k) (hT : ∀ i, depth (T i)≤d)
    (hV : ∀ i : Fin len, validLine q c (D i.val) (p i.val) (T i)) :
    ∀ j : Fin len, trueInGame c q (T j) := by
  suffices h : ∀ j : ℕ, ∀ hj : j<len, trueInGame c q (T ⟨j,hj⟩) by
    exact fun j => h j.val j.isLt
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    let a : Fin len := ⟨j,hj⟩
    rcases hD j hj with h|⟨i,l,hi,hl,x,y,hiq,hid,hld,hlq⟩|⟨i,hi,f,hp,he⟩
    · exact base_true hk (hV a) h
    · let b : Fin len := ⟨i,hi.trans hj⟩
      let e : Fin len := ⟨l,hl.trans hj⟩
      have hb : validLine q c (separate (D j) x y) (p j) (T b) := by
        have h' := hV b
        change validLine q c (D i) (p i) (T b) at h'
        rwa [hid,hiq] at h'
      have he : validLine q c (D j) (mergeP (p j) x y) (T e) := by
        have h' := hV e
        change validLine q c (D l) (p l) (T e) at h'
        rwa [hld,hlq] at h'
      exact split_true hk (D j) (p j) x y d hdk _ _ _ (hT a) (hT b) (hT e)
        (hV a) hb he (ih i hi _) (ih l hl _)
    · let b : Fin len := ⟨i,hi.trans hj⟩
      exact weaken_true (by omega) (D j) (D i) (p j) (p i) f hp he d hdk
        _ _ (hT a) (hT b) (hV a) (hV b) (ih i hi _)

private def cst : ℕ := 600*thinDepth 4+10

private theorem lower_bound {k : ℕ} (len : ℕ) (D : ℕ→Table (Obj k)) (p : ℕ→Obj k→Obj k)
    (hl : 0<len) (r : Grid k) (hp : p (len-1)=id) (hd : D (len-1)=adj (charge r))
    (hD : ∀ i<len, conforms D p i) : 2^(k/cst)≤len := by
  let t := k/cst
  change 2^t≤len
  by_cases ht : t=0
  · simp [ht]; exact hl
  by_contra! hn
  let d := thinDepth 4*t
  have hlen : cst*t≤k := Nat.mul_div_le _ _
  have hc : 0<t := Nat.pos_of_ne_zero ht
  have hk : 10≤k := by
    have he : cst≤cst*t := by simpa using Nat.mul_le_mul_left cst hc
    have h₁ := he.trans hlen
    unfold cst at h₁
    omega
  have hdk : 600*d<k := by
    have e : cst*t=600*d+10*t := by unfold cst d; ring
    rw [e] at hlen
    omega
  let F (i : Fin len) := termsLine (charge r) (D i.val) (p i.val)
  have hb (i : Fin len) : prob (fun q => ¬smallDNF d q (F i))≤(1/2:ℝ)^t :=
    thin_failure (by omega) 4 t _ (fun _ h => term_safe (by omega) _ _ _ h)
      (fun _ h => (term_safe (by omega) _ _ _ h).1)
  have he : prob (fun q => ∃ i : Fin len, ¬smallDNF d q (F i))<1 := by
    have he := prob_union (univ : Finset (Fin len)) (fun i q => ¬smallDNF d q (F i))
    simp only [mem_univ,true_and] at he
    refine lt_of_le_of_lt (he.trans (sum_le_sum fun i _ => hb i)) ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,one_pow]
    have hh : (len:ℝ)<(2:ℝ)^t := by exact_mod_cast hn
    rw [mul_one_div,(div_lt_iff₀ (by positivity : (0:ℝ)<2^t)),one_mul]
    exact hh
  obtain ⟨q,hq⟩ := prob_lt_one he
  have hq (i : Fin len) : smallDNF d q (F i) := by
    by_contra hn
    exact hq ⟨i,hn⟩
  choose T hT hTor using hq
  let j : Fin len := ⟨len-1,by omega⟩
  have hgame : trueInGame (charge r) q (T j) :=
    all_lines_true hk d hdk len D p hD T hT hTor j
  obtain ⟨b,hfit,_,hv,he⟩ := seek_true (by omega) (T j) hgame ∅ (fun _ => 0)
    (start_viable (by omega) q r) (by have e := hT j; simp; omega)
  have HH := eval_some (by omega : 5≤k) (hTor j) hfit he
  change evalLine (charge r) (D (len-1)) (p (len-1)) b at HH
  rw [hd,hp] at HH
  rcases HH with ⟨u,v,h,e⟩|⟨u,v,h,e⟩
  · have hf := e.1
    rw [h] at hf
    exact Bool.noConfusion hf
  · change u=v at h
    subst v
    exact e (atom_refl _ _ _)

private abbrev N (k : ℕ) := 2*(2*k*k)+8*(k*k)
private def natCharge (v : ℕ) := if v=0 then 1 else 0

private theorem transport_lines {k len : ℕ} (D : ℕ→Table (Fin (N k))) (p : ℕ→Fin (N k)→Fin (N k))
    (hD : ∀ i<len, conforms D p i) :
    let E := encode k
    let D' (i : ℕ) (u v : Obj k) := D i (E u) (E v)
    let p' (i : ℕ) (u : Obj k) := E.symm (p i (E u))
    ∀ i<len, conforms D' p' i := by
  dsimp only
  let E := encode k
  intro i hi
  rcases hD i hi with h|⟨j,l,hj,hl,x,y,hp,hd,hd',hp'⟩|⟨j,hj,q,hp,hd⟩
  · left
    obtain ⟨f,h⟩ := h
    refine ⟨E.symm ∘ f,fun a b hne => ?_⟩
    obtain ⟨u,v,hu,hv,he⟩ := h a b hne
    exact ⟨E.symm u,E.symm v,by simp [E,hu],by simp [E,hv],by simpa [E]⟩
  · right; left
    refine ⟨j,l,hj,hl,E.symm x,E.symm y,?_,?_,?_,?_⟩
    · exact congrArg (fun P => fun u => E.symm (P (E u))) hp
    · funext u v
      have hcut (a : Obj k) (b : Fin (N k)) :
          E a=b ↔ a=E.symm b := ⟨fun h => E.injective (h.trans (E.apply_symm_apply b).symm),
            fun h => (congrArg E h).trans (E.apply_symm_apply b)⟩
      change D j (E u) (E v)=separate (fun s t => D i (E s) (E t)) (E.symm x) (E.symm y) u v
      simp only [hd,separate,hcut]
    · exact congrArg (fun Q => fun u v => Q (E u) (E v)) hd'
    · funext u
      change E.symm (p l (E u)) =
        mergeP (fun s => E.symm (p i (E s))) (E.symm x) (E.symm y) u
      rw [hp']
      simp only [mergeP,Equiv.apply_symm_apply]
      by_cases he : p i (E u)=p i y
      · simp [he]
      · have hn : E.symm (p i (E u))≠E.symm (p i y) := E.symm.injective.ne he
        simp [he,hn]
  · right; right
    refine ⟨j,hj,E.symm ∘ q ∘ E,?_,fun u v h => hd (E u) (E v) h⟩
    funext u
    simp [hp,E,Function.comp_def]

private theorem number_bound (k len : ℕ) (D : ℕ→Table (Fin (N k))) (p : ℕ→Fin (N k)→Fin (N k))
    (hl : 0<len) (hEnd : ∀ u v : Fin (N k), D (len-1) u v=true ↔ numAdj k natCharge u.val v.val)
    (hp : p (len-1)=id) (hD : ∀ i<len, conforms D p i) :
    2^(k/cst)≤len := by
  by_cases hk : k=0
  · simpa [hk] using Nat.succ_le_of_lt hl
  let e := encode k
  let D' (i : ℕ) (u v : Obj k) := D i (e u) (e v)
  let p' (i : ℕ) (u : Obj k) := e.symm (p i (e u))
  let r : Grid k := (⟨0,Nat.pos_of_ne_zero hk⟩,⟨0,Nat.pos_of_ne_zero hk⟩)
  have hc : (fun v => bit (natCharge (gridEq k v).val))=charge r := by
    funext v
    have h : (gridEq k v).val=0 ↔ r=v := by
      have hr : (gridEq k r).val=0 := by simp [r,grid_val]
      rw [←hr]
      exact (eq_num (gridEq k) v r).trans eq_comm
    change bit (if (gridEq k v).val=0 then 1 else 0)=(if r=v then (1:Bit) else 0)
    by_cases hv : r=v
    · rw [if_pos (h.mpr hv),if_pos hv]
      rfl
    · rw [if_neg (fun hh => hv (h.mp hh)),if_neg hv]
      rfl
  have he : D' (len-1)=adj (charge r) := by
    funext u v
    apply Bool.eq_iff_iff.mpr
    rw [←hc,encode_adj]
    exact hEnd (e u) (e v)
  have he' : p' (len-1)=id := by funext u; simp [p',hp]
  exact lower_bound len D' p' hl r he' he (transport_lines D p hD)


end PEqualNP.Outside.L_lib_25510_aux

theorem PEqualNP.Outside.L_lib_25510 :
    ∃ cst : ℕ, 0 < cst ∧ ∀ k : ℕ,
  let nb := k * k
  let ne := 2 * k * k
  let inc : ℕ → ℕ → ℕ := fun v s => if s = 0 then 2 * v else if s = 1 then 2 * v + 1 else if s = 2 then 2 * (((v / k + k - 1) % k) * k + v % k) + 1 else 2 * ((v / k) * k + (v % k + k - 1) % k)
  let c : ℕ → ℕ := fun v => if v = 0 then 1 else 0
  let L := 2 * ne
  let A : (ℕ → ℕ) → ℕ → ℕ → Prop := fun c x y =>
    (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
    (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
    (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
    (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
      (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
       ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))
  let n := L + 8 * nb
  ∀ (len : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n),
    0 < len →
    (∀ u v : Fin n, D (len - 1) u v = true ↔ A c u.val v.val) →
    p (len - 1) = (fun u => u) →
    (∀ i, i < len →
      ((∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → ∃ u v : Fin n, p i u = f x ∧ p i v = f y ∧ D i u v = true) ∨
        (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b : Fin n,
          p i1 = p i ∧
          D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
          D i2 = D i ∧
          p i2 = (fun u => if p i u = p i b then p i a else p i u)) ∨
        (∃ i1 : ℕ, i1 < i ∧ ∃ q : Fin n → Fin n,
          p i = (fun u => q (p i1 u)) ∧ ∀ u v, D i1 u v = true → D i u v = true))) →
    2 ^ (k / cst) ≤ len := by
  refine ⟨PEqualNP.Outside.L_lib_25510_aux.cst, ?_, ?_⟩
  · unfold PEqualNP.Outside.L_lib_25510_aux.cst
    omega
  · intro k
    exact PEqualNP.Outside.L_lib_25510_aux.number_bound k
