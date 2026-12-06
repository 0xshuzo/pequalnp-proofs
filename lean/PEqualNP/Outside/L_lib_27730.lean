import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27730_aux

open Finset

private abbrev B := ZMod 2
private abbrev K := ZMod 3
private theorem bit_cases : ∀ x : B, x=0 ∨ x=1 := by decide
private theorem bit_add_self : ∀ x : B, x+x=0 := by decide
private theorem bit_sum_zero : ∀ a b : B, a+b=0 ↔ a=b := by decide
private theorem bit_add_one : ∀ a : B, a+1≠0 ↔ a=0 := by decide
private def phase (a : B) : K := if a=0 then 1 else -1
private theorem phase_zero : phase 0=1 := by decide
private theorem phase_one : phase 1= -1 := by decide
private theorem phase_add : ∀ a b, phase (a+b)=phase a*phase b := by decide
private theorem phase_sq : ∀ a, phase a*phase a=1 := by decide
private theorem phase_nz : ∀ a, phase a≠0 := by decide

private def supp {I : Type} [Fintype I] (x : I → B) : Finset I :=
  univ.filter (fun i => x i≠0)
private def mass {I : Type} [Fintype I] (x : I → B) := (supp x).card
private theorem supp_mem {I : Type} [Fintype I] {x : I → B} {i : I} : i∈supp x ↔ x i≠0 := by
  simp [supp]
private theorem mass_zero {I : Type} [Fintype I] : mass (0 : I → B)=0 := by simp [mass,supp]
private theorem mass_one {I : Type} [Fintype I] : mass (1 : I → B)=Fintype.card I := by
  simp [mass,supp]
private theorem mass_add {I : Type} [Fintype I] (x y : I → B) :
    mass (x+y) ≤ mass x+mass y := by
  classical
  have h : supp (x+y) ⊆ supp x∪supp y := by
    intro a ha
    by_contra hn
    have H : x a=0 ∧ y a=0 := by simpa only [mem_union,supp_mem,not_or,not_not] using hn
    apply (supp_mem.mp ha)
    simp [H.1,H.2]
  exact (card_le_card h).trans (card_union_le _ _)

private theorem mass_toggle {I : Type} [Fintype I] (x : I → B) :
    mass (x+1)+mass x=Fintype.card I := by
  have e : supp (x+1)=univ.filter (fun i => ¬ x i≠0) := by
    ext i
    simp only [supp_mem,mem_filter,mem_univ,true_and,not_not]
    exact bit_add_one (x i)
  unfold mass
  rw [e,add_comm]
  exact (card_filter_add_card_filter_not (s:=univ) (p:=fun i => x i≠0)).trans card_univ

private theorem add_self {I : Type} (x : I → B) : x+x=0 := funext fun i => bit_add_self (x i)

private abbrev V (s : ℕ) := Fin s × Fin s
private abbrev E (s : ℕ) := V s × Bool
private abbrev Lab (s : ℕ) := V s → B
private abbrev Word (s : ℕ) := E s → B

private def dest {s : ℕ} [NeZero s] (e : E s) : V s :=
  if e.2 then (e.1.1+1,e.1.2) else (e.1.1,e.1.2+1)
private def boundary {s : ℕ} [NeZero s] (a : Lab s) (e : E s) : B := a e.1+a (dest e)
private theorem boundary_add {s : ℕ} [NeZero s] (a b : Lab s) :
    boundary (a+b)=boundary a+boundary b := by
  funext e
  unfold boundary
  change _ = (a e.1+a (dest e))+(b e.1+b (dest e))
  change (a e.1+b e.1)+(a (dest e)+b (dest e)) = _
  abel
private theorem boundary_zero {s : ℕ} [NeZero s] : boundary (0 : Lab s)=0 := by
  funext e
  simp [boundary]
private theorem boundary_one {s : ℕ} [NeZero s] : boundary (1 : Lab s)=0 := by
  funext e
  exact bit_add_self 1

private theorem fin_inc {s i : ℕ} [NeZero s] (hi : i < s) (hs : i+1 < s) :
    (⟨i,hi⟩ : Fin s)+1=⟨i+1,hs⟩ := by
  apply Fin.ext
  rw [Fin.val_add]
  have h : (1 : Fin s).val=1 := Nat.mod_eq_of_lt (by omega : 1 < s)
  rw [h,Nat.mod_eq_of_lt hs]

private theorem line_const {s : ℕ} [NeZero s] (x : Fin s → B)
    (hx : ∀ i, x i+x (i+1)=0) (i : Fin s) : x i=x 0 := by
  obtain ⟨j,hj⟩ := i
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < s := by omega
    have e := hx ⟨j,hj'⟩
    rw [fin_inc hj' hj] at e
    exact ((bit_sum_zero _ _).mp e).symm.trans (ih hj')

private def rowBad {s : ℕ} [NeZero s] (a : Lab s) : Finset (Fin s) :=
  univ.filter (fun i => ∃ j : Fin s, boundary a ((i,j),false)≠0)
private def colBad {s : ℕ} [NeZero s] (a : Lab s) : Finset (Fin s) :=
  univ.filter (fun j => ∃ i : Fin s, boundary a ((i,j),true)≠0)

private theorem row_const {s : ℕ} [NeZero s] (a : Lab s) (i : Fin s) (hi : i∉rowBad a) (j : Fin s) :
    a (i,j)=a (i,0) := by
  apply line_const (fun j => a (i,j)) _ j
  intro k
  change boundary a ((i,k),false)=0
  by_contra h
  exact hi (mem_filter.mpr ⟨mem_univ _,⟨k,h⟩⟩)

private theorem col_const {s : ℕ} [NeZero s] (a : Lab s) (j : Fin s) (hj : j∉colBad a) (i : Fin s) :
    a (i,j)=a (0,j) := by
  apply line_const (fun i => a (i,j)) _ i
  intro k
  change boundary a ((k,j),true)=0
  by_contra h
  exact hj (mem_filter.mpr ⟨mem_univ _,⟨k,h⟩⟩)

private theorem row_bound {s : ℕ} [NeZero s] (a : Lab s) :
    (rowBad a).card ≤ mass (boundary a) := by
  classical
  have choosej (i : ↥(rowBad a)) : ∃ j : Fin s, boundary a ((i.val,j),false)≠0 :=
    (mem_filter.mp i.prop).2
  choose j hj using choosej
  let f (i : ↥(rowBad a)) : E s := ((i.val,j i),false)
  have e : (univ : Finset ↥(rowBad a)).card=(rowBad a).card := by simp
  rw [←e]
  exact card_le_card_of_injOn f (fun i _ => supp_mem.mpr (hj i))
    (fun i _ k _ he => Subtype.ext (congrArg (fun x : E s => x.1.1) he))

private theorem col_bound {s : ℕ} [NeZero s] (a : Lab s) :
    (colBad a).card ≤ mass (boundary a) := by
  classical
  have choosei (j : ↥(colBad a)) : ∃ i : Fin s, boundary a ((i,j.val),true)≠0 :=
    (mem_filter.mp j.prop).2
  choose i hi using choosei
  let f (j : ↥(colBad a)) : E s := ((i j,j.val),true)
  have e : (univ : Finset ↥(colBad a)).card=(colBad a).card := by simp
  rw [←e]
  exact card_le_card_of_injOn f (fun j _ => supp_mem.mpr (hi j))
    (fun j _ k _ he => Subtype.ext (congrArg (fun x : E s => x.1.2) he))

private theorem same_pure {s m : ℕ} [NeZero s] (a : Lab s) (ha : mass (boundary a) ≤ m)
    (hs : m < s) (i j : Fin s) (hi : i∉rowBad a) (hj : j∉rowBad a) :
    a (i,0)=a (j,0) := by
  have cc : (colBad a).card < (univ : Finset (Fin s)).card := by
    simpa using (col_bound a).trans_lt (ha.trans_lt hs)
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card cc
  rw [←row_const a i hi k,←row_const a j hj k,col_const a k hk i,col_const a k hk j]

private theorem small_boundary {s m : ℕ} [NeZero s] (a : Lab s) (ha : mass (boundary a) ≤ m)
    (hs : m < s) : mass a ≤ m*s ∨ mass (a+1) ≤ m*s := by
  have rr : (rowBad a).card < (univ : Finset (Fin s)).card := by
    simpa using (row_bound a).trans_lt (ha.trans_lt hs)
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card rr
  rcases bit_cases (a (i,0)) with h | h
  · left
    have sub : supp a ⊆ (rowBad a).product (univ : Finset (Fin s)) := by
      intro v hv
      refine mem_product.mpr ⟨?_,mem_univ _⟩
      by_contra h'
      exact (supp_mem.mp hv) ((row_const a v.1 h' v.2).trans ((same_pure a ha hs v.1 i h' hi).trans h))
    have H := card_le_card sub
    have e : ((rowBad a).product (univ : Finset (Fin s))).card=(rowBad a).card*s := by
      change ((rowBad a) ×ˢ (univ : Finset (Fin s))).card=_
      simpa only [card_univ,Fintype.card_fin] using Finset.card_product (rowBad a) (univ : Finset (Fin s))
    exact (H.trans_eq e).trans (Nat.mul_le_mul_right _ ((row_bound a).trans ha))
  · right
    have sub : supp (a+1) ⊆ (rowBad a).product (univ : Finset (Fin s)) := by
      intro v hv
      refine mem_product.mpr ⟨?_,mem_univ _⟩
      by_contra h'
      have eq : a v=1 := (row_const a v.1 h' v.2).trans ((same_pure a ha hs v.1 i h' hi).trans h)
      exact (supp_mem.mp hv) (by change a v+1=0; rw [eq]; exact bit_add_self 1)
    have H := card_le_card sub
    have e : ((rowBad a).product (univ : Finset (Fin s))).card=(rowBad a).card*s := by
      change ((rowBad a) ×ˢ (univ : Finset (Fin s))).card=_
      simpa only [card_univ,Fintype.card_fin] using Finset.card_product (rowBad a) (univ : Finset (Fin s))
    exact (H.trans_eq e).trans (Nat.mul_le_mul_right _ ((row_bound a).trans ha))

private theorem boundary_const {s : ℕ} [NeZero s] (a : Lab s) (h : boundary a=0) : a=0 ∨ a=1 := by
  have rr (i : Fin s) : i∉rowBad a := by
    intro hi
    obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
    exact hj (congrFun h _)
  have cc (j : Fin s) : j∉colBad a := by
    intro hj
    obtain ⟨i,hi⟩ := (mem_filter.mp hj).2
    exact hi (congrFun h _)
  have eq (v : V s) : a v=a (0,0) := (row_const a _ (rr _) _).trans (col_const a 0 (cc 0) _)
  exact (bit_cases (a (0,0))).imp (fun h => funext fun t => (eq t).trans h)
    (fun h => funext fun t => (eq t).trans h)

private def limb (s k : ℕ) := 2*k*s
private def room (s k : ℕ) : Prop := 2*k < s ∧ 3*limb s k < s*s
private theorem room_size (k : ℕ) : room (8*k+8) k := by
  refine ⟨by omega,?_⟩
  unfold limb
  rw [← Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ (by omega)
  omega

private def Pairing {s k : ℕ} [NeZero s] (p q : Word s) (a : Lab s) : Prop :=
  mass a ≤ limb s k ∧ boundary a=p+q

private theorem pairing_unique {s k : ℕ} [NeZero s] (h : room s k)
    {p q : Word s} {a b : Lab s} (ha : Pairing (k:=k) p q a) (hb : Pairing (k:=k) p q b) : a=b := by
  have e : boundary (a+b)=0 := by rw [boundary_add,ha.2,hb.2,add_self]
  rcases boundary_const _ e with hz | ho
  · exact funext (fun i => (bit_sum_zero _ _).mp (congrFun hz i))
  · have upper := mass_add a b
    rw [ho,mass_one,Fintype.card_prod,Fintype.card_fin] at upper
    have := ha.1
    have := hb.1
    have := h.2
    omega

private theorem pairing_reverse {s k : ℕ} [NeZero s] {p q : Word s} {a : Lab s}
    (h : Pairing (k:=k) p q a) : Pairing (k:=k) q p a := ⟨h.1,h.2.trans (add_comm _ _)⟩

private theorem pairing_add {s k : ℕ} [NeZero s] (h : room s k)
    {p q r : Word s} {a b : Lab s} (hp : mass p ≤ k) (hr : mass r ≤ k)
    (ha : Pairing (k:=k) p q a) (hb : Pairing (k:=k) q r b) :
    Pairing (k:=k) p r (a+b) := by
  have e : boundary (a+b)=p+r := by
    rw [boundary_add,ha.2,hb.2,add_assoc,←add_assoc q q r,add_self,zero_add]
  refine ⟨?_,e⟩
  have hm : mass (boundary (a+b)) ≤ 2*k := by
    rw [e]
    have hg := mass_add p r
    omega
  rcases small_boundary (a+b) hm h.1 with h' | h'
  · exact h'
  · have hh := mass_toggle (a+b)
    rw [Fintype.card_prod,Fintype.card_fin] at hh
    have up := mass_add a b
    have e₁ := ha.1
    have e₂ := hb.1
    have e₃ := h.2
    unfold limb at e₁ e₂ e₃ ⊢
    omega

private noncomputable def cutWeight {s : ℕ} [NeZero s] (k : ℕ) (d : Word s) : K := by
  classical
  exact if h : ∃ a : Lab s, mass a ≤ limb s k ∧ boundary a=d
    then phase (Classical.choose h (0,0)) else 0

private noncomputable def weight {s : ℕ} [NeZero s] (k : ℕ) (p q : Word s) : K :=
  cutWeight k (p+q)

private theorem weight_at {s k : ℕ} [NeZero s] (h : room s k) {p q : Word s} {a : Lab s}
    (ha : Pairing (k:=k) p q a) : weight k p q=phase (a (0,0)) := by
  unfold weight cutWeight
  have H : ∃ b : Lab s, mass b ≤ limb s k ∧ boundary b=p+q := ⟨a,ha⟩
  rw [dif_pos H,pairing_unique h (Classical.choose_spec H) ha]

private theorem weight_null {s k : ℕ} [NeZero s] {p q : Word s}
    (h : ¬ ∃ a, Pairing (k:=k) p q a) : weight k p q=0 := by
  unfold weight cutWeight
  exact dif_neg h

private theorem weight_refl {s k : ℕ} [NeZero s] (h : room s k) (p : Word s) :
    weight k p p=1 := by
  rw [weight_at h (a:=0) ⟨by rw [mass_zero]; exact Nat.zero_le _,by rw [boundary_zero,add_self]⟩]
  exact phase_zero

private theorem weight_translated {s k : ℕ} [NeZero s] (p q r : Word s) :
    weight k (p+r) (q+r)=weight k p q := by
  have e : (p+r)+(q+r)=p+q := by
    rw [show (p+r)+(q+r)=p+q+(r+r) by abel,add_self,add_zero]
  exact congrArg (cutWeight k) e

private theorem weight_chain {s k : ℕ} [NeZero s] (h : room s k) {p q r : Word s}
    (hp : mass p ≤ k) (hq : mass q ≤ k) (hr : mass r ≤ k)
    (hne : weight k p q≠0) : weight k p r=weight k p q*weight k q r := by
  have hPQ : ∃ a, Pairing (k:=k) p q a := by
    by_contra no
    exact hne (weight_null no)
  obtain ⟨a,ha⟩ := hPQ
  by_cases hQR : ∃ b, Pairing (k:=k) q r b
  · obtain ⟨b,hb⟩ := hQR
    rw [weight_at h ha,weight_at h hb,weight_at h (pairing_add h hp hr ha hb)]
    exact phase_add _ _
  · have hPR : ¬ ∃ b, Pairing (k:=k) p r b := by
      rintro ⟨b,hb⟩
      exact hQR ⟨_,pairing_add h hq hr (pairing_reverse ha) hb⟩
    rw [weight_null hQR,weight_null hPR,mul_zero]

private abbrev Alg (s : ℕ) := AddMonoidAlgebra K (Word s)
private noncomputable abbrev mono {s : ℕ} (x : Word s) (a : K) : Alg s := AddMonoidAlgebra.single x a

private theorem coeff_sum {s : ℕ} {α : Type} (b : Finset α) (f : α → Alg s) (p : Word s) :
    (∑ x ∈ b, f x).coeff p=∑ x ∈ b,(f x).coeff p := by
  classical
  induction b using Finset.induction_on with
  | empty => simp
  | insert a b ha ih => simp [ha,ih,AddMonoidAlgebra.coeff_add]

private theorem expansion {s : ℕ} (a : Alg s) : a=∑ p : Word s, mono p (a.coeff p) := by
  classical
  ext b
  simp [coeff_sum,AddMonoidAlgebra.coeff_single_apply]

private def Narrow {s : ℕ} (r : ℕ) (f : Alg s) : Prop := ∀ p, r < mass p → f.coeff p=0
private theorem narrow_zero {s r : ℕ} : Narrow r (0 : Alg s) := fun _ _ => rfl
private theorem narrow_add {s r : ℕ} {f g : Alg s} (hf : Narrow r f) (hg : Narrow r g) :
    Narrow r (f+g) := by
  intro p hp
  change f.coeff p+g.coeff p=0
  rw [hf p hp,hg p hp,zero_add]
private theorem narrow_smul {s r : ℕ} {f : Alg s} (hf : Narrow r f) (a : K) :
    Narrow r (a • f) := by
  intro p hp
  change a*f.coeff p=0
  rw [hf p hp,mul_zero]
private theorem narrow_mono {s r : ℕ} {p : Word s} (hp : mass p ≤ r) (a : K) : Narrow r (mono p a) := by
  classical
  intro q hq
  have he : p≠q := fun e => (Nat.not_lt_of_ge (e ▸ hp)) hq
  simp [AddMonoidAlgebra.coeff_single_apply,he]
private theorem narrow_1 {s : ℕ} : Narrow 0 (1 : Alg s) := by
  exact narrow_mono (by rw [mass_zero]) 1
private theorem narrow_raise {s r t : ℕ} {f : Alg s} (h : r ≤ t) (hf : Narrow r f) : Narrow t f :=
  fun p hp => hf p (lt_of_le_of_lt h hp)
private theorem narrow_sum {s r : ℕ} {α : Type} (M : Finset α) (f : α → Alg s)
    (hm : ∀ a∈M,Narrow r (f a)) : Narrow r (∑ a ∈ M, f a) := by
  intro p hp
  rw [coeff_sum]
  exact sum_eq_zero fun a ha => hm a ha p hp
private theorem narrow_neg {s r : ℕ} {f : Alg s} (hf : Narrow r f) : Narrow r (-f) := by
  intro p hp
  simp [hf p hp]
private theorem narrow_sub {s r : ℕ} {f g : Alg s} (hf : Narrow r f) (hg : Narrow r g) : Narrow r (f-g) := by
  rw [sub_eq_add_neg]
  exact narrow_add hf (narrow_neg hg)
private theorem narrow_mul {s r t : ℕ} {f g : Alg s} (hf : Narrow r f) (hg : Narrow t g) :
    Narrow (r+t) (f*g) := by
  intro p hp
  rw [expansion f,expansion g,sum_mul]
  simp only [mul_sum,AddMonoidAlgebra.single_mul_single,coeff_sum]
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro b _
  by_cases ha : r < mass a
  · simp [hf _ ha]
  by_cases hb : t < mass b
  · simp [hg _ hb]
  have ne : a+b≠p := fun e => by
    have hh := mass_add a b
    rw [e] at hh
    omega
  simp [AddMonoidAlgebra.coeff_single_apply,ne]
private theorem narrow_pow {s r : ℕ} {f : Alg s} (hf : Narrow r f) (n : ℕ) :
    Narrow (r*n) (f^n) := by
  induction n with
  | zero => simpa using (narrow_1 (s:=s))
  | succ n ih => simpa only [pow_succ,Nat.mul_succ] using narrow_mul ih hf

private noncomputable def want {s : ℕ} [NeZero s] (k : ℕ) (t : Word s) : Alg s →ₗ[K] K where
  toFun f := ∑ p, f.coeff p * weight k t p
  map_add' f g := by
    change (∑ p : Word s, (f.coeff p+g.coeff p)*weight k t p)=_
    simp only [add_mul,sum_add_distrib]
  map_smul' a f := by
    change (∑ p : Word s, (a*f.coeff p)*weight k t p)=a*∑ p : Word s, f.coeff p*weight k t p
    simp only [mul_sum,mul_assoc]

private theorem want_mono {s : ℕ} [NeZero s] (k : ℕ) (t p : Word s) (a : K) :
    want k t (mono p a)=a*weight k t p := by
  classical
  change (∑ q : Word s, (mono p a).coeff q*weight k t q)=_
  rw [sum_eq_single p]
  · simp
  · intro b _ he
    simp [AddMonoidAlgebra.coeff_single_apply,he.symm]
  · simp

private theorem want_mul_mono {s : ℕ} [NeZero s] (k : ℕ) (t c : Word s) (a : K) (f : Alg s) :
    want k t (mono c a*f) = ∑ p : Word s, a*f.coeff p*weight k t (c+p) := by
  conv_lhs => rw [expansion f]
  simp [mul_sum,map_sum,AddMonoidAlgebra.single_mul_single,want_mono]

private def Zeroed {s : ℕ} [NeZero s] (k : ℕ) (f : Alg s) := ∀ t, mass t ≤ k → want k t f=0
private theorem zeroed_zero {s k : ℕ} [NeZero s] : Zeroed k (0 : Alg s) := by
  intro t _
  exact map_zero _
private theorem zeroed_add {s k : ℕ} [NeZero s] {f g : Alg s}
    (hf : Zeroed k f) (hg : Zeroed k g) : Zeroed k (f+g) := by
  intro t ht
  rw [map_add,hf t ht,hg t ht,zero_add]
private theorem zeroed_smul {s k : ℕ} [NeZero s] {f : Alg s}
    (hf : Zeroed k f) (b : K) : Zeroed k (b • f) := by
  intro t ht
  rw [LinearMap.map_smul,hf t ht,smul_zero]
private theorem zeroed_sum {s k : ℕ} [NeZero s] {α : Type} (P : Finset α) (f : α → Alg s)
    (h : ∀ p∈P,Zeroed k (f p)) : Zeroed k (∑ p ∈ P, f p) := by
  intro t ht
  rw [map_sum]
  exact sum_eq_zero fun p hp => h p hp t ht

private theorem zeroed_mul_one {s k r d : ℕ} [NeZero s] (h : room s k) {f : Alg s}
    (hr : Narrow r f) (hf : Zeroed k f) (hc : r+d ≤ k) (x : Word s) (hx : mass x ≤ d) (a : K) :
    Zeroed k (mono x a*f) := by
  classical
  intro t ht
  rw [want_mul_mono]
  by_cases any : ∃ p, mass p ≤ r ∧ weight k t (x+p)≠0
  · obtain ⟨y,hy,he⟩ := any
    have ysmall : mass (x+y) ≤ k := (mass_add x y).trans (by omega)
    have ww (p : Word s) (hp : mass p ≤ r) :
        weight k t (x+p)=weight k t (x+y)*weight k y p := by
      have ps : mass (x+p) ≤ k := (mass_add x p).trans (by omega)
      rw [weight_chain h ht ysmall ps he,add_comm x y,add_comm x p,weight_translated]
    have HH : (∑ p : Word s, a*f.coeff p*weight k t (x+p)) =
        ∑ p : Word s, (a*weight k t (x+y))*(f.coeff p*weight k y p) := by
      apply sum_congr rfl
      intro p _
      by_cases hp : mass p ≤ r
      · rw [ww _ hp]
        ring
      · rw [hr _ (Nat.lt_of_not_ge hp)]
        simp
    rw [HH,←mul_sum]
    change (a*weight k t (x+y))*want k y f=0
    rw [hf _ (by omega),mul_zero]
  · apply sum_eq_zero
    intro p _
    by_cases hp : mass p ≤ r
    · have hh : weight k t (x+p)=0 := by
        by_contra hn
        exact any ⟨p,hp,hn⟩
      rw [hh,mul_zero]
    · rw [hr _ (Nat.lt_of_not_ge hp)]
      simp

private theorem zeroed_mul {s k r d : ℕ} [NeZero s] (h : room s k) {f g : Alg s}
    (hr : Narrow r f) (hf : Zeroed k f) (hd : Narrow d g) (hsize : r+d ≤ k) :
    Zeroed k (g*f) := by
  have H : g*f = ∑ x : Word s, mono x (g.coeff x)*f := by
    conv_lhs => rw [expansion g]
    rw [sum_mul]
  rw [H]
  apply zeroed_sum
  intro x _
  by_cases hx : mass x ≤ d
  · exact zeroed_mul_one h hr hf hsize x hx _
  · simp [hd _ (Nat.lt_of_not_ge hx),zeroed_zero]

private theorem not_zeroed_one {s k : ℕ} [NeZero s] (h : room s k) :
    ¬ Zeroed k (1 : Alg s) := by
  intro hz
  have he := hz 0 (by rw [mass_zero]; exact Nat.zero_le _)
  change want k 0 (mono 0 1)=0 at he
  rw [want_mono,weight_refl h,one_mul] at he
  exact one_ne_zero he

private def unit {s : ℕ} (e : E s) : Word s := fun i => if i=e then 1 else 0
private theorem unit_mass {s : ℕ} (e : E s) : mass (unit e)=1 := by
  have eq : supp (unit e)={e} := by ext i; simp [supp_mem,unit]
  rw [mass,eq,card_singleton]

private noncomputable def dot {s : ℕ} (u v : Word s) : B := ∑ e, u e*v e
private theorem dot_zero {s : ℕ} (x : Word s) : dot 0 x=0 := by simp [dot]
private theorem dot_left {s : ℕ} (u v x : Word s) : dot (u+v) x=dot u x+dot v x := by
  simp only [dot,Pi.add_apply,add_mul,sum_add_distrib]
private theorem dot_right {s : ℕ} (u x y : Word s) : dot u (x+y)=dot u x+dot u y := by
  simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]
private theorem dot_unit {s : ℕ} (e : E s) (x : Word s) : dot (unit e) x=x e := by
  classical
  simp [dot,unit,ite_mul]
private theorem dot_unit_right {s : ℕ} (e : E s) (x : Word s) : dot x (unit e)=x e := by
  classical
  simp [dot,unit,mul_ite]
private noncomputable def character {s : ℕ} (p x : Word s) : K := phase (dot p x)
private theorem char_left {s : ℕ} (p q x : Word s) :
    character (p+q) x=character p x*character q x := by simp [character,dot_left,phase_add]
private theorem char_right {s : ℕ} (p x y : Word s) :
    character p (x+y)=character p x*character p y := by simp [character,dot_right,phase_add]

private noncomputable def characterHom {s : ℕ} (x : Word s) : Multiplicative (Word s) →* K where
  toFun p := character p.toAdd x
  map_one' := by change character 0 x=1; rw [character,dot_zero,phase_zero]
  map_mul' p q := char_left p.toAdd q.toAdd x

private noncomputable def evalAt {s : ℕ} (x : Word s) : Alg s →+* K :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id K) (characterHom x) fun _ _ => Commute.all _ _

private theorem eval_mono {s : ℕ} (x p : Word s) (a : K) :
    evalAt x (mono p a)=a*character p x := by
  exact AddMonoidAlgebra.liftNCRingHom_single _ _ _ _ _
private theorem eval_scalar {s : ℕ} (x : Word s) (a : K) (f : Alg s) :
    evalAt x (a • f)=a*evalAt x f := by
  rw [Algebra.smul_def,map_mul]
  change evalAt x (mono 0 a)*evalAt x f=_
  rw [eval_mono,character,dot_zero,phase_zero,mul_one]
private theorem eval_coeff {s : ℕ} (x : Word s) (f : Alg s) :
    evalAt x f=∑ p : Word s, f.coeff p*character p x := by
  conv_lhs => rw [expansion f]
  simp [map_sum,eval_mono]

private theorem field_not_double : ∀ a : K, -a=a → a=0 := by decide

private theorem ortho {s : ℕ} (p : Word s) :
    (∑ x : Word s, character p x)= if p=0 then (2:K)^(Fintype.card (E s)) else 0 := by
  classical
  by_cases h : p=0
  · subst p
    simp [character,dot_zero,phase_zero,Fintype.card_fun,Nat.cast_pow]
  · rw [if_neg h]
    have hh : ∃ e, p e≠0 := by
      by_contra! he
      exact h (funext he)
    obtain ⟨e,he⟩ := hh
    have he₁ : p e=1 := (bit_cases (p e)).resolve_left he
    let g : Word s ≃ Word s :=
      ⟨fun x => x+unit e,fun x => x+unit e,
        fun x => by change x+unit e+unit e=x; rw [add_assoc,add_self,add_zero],
        fun x => by change x+unit e+unit e=x; rw [add_assoc,add_self,add_zero]⟩
    have eq := Equiv.sum_comp g (fun x => character p x)
    change (∑ x : Word s, character p (x+unit e)) = _ at eq
    simp only [char_right,show character p (unit e)= -1 by
      rw [character,dot_unit_right,he₁,phase_one],mul_neg_one,sum_neg_distrib] at eq
    exact field_not_double _ eq

private theorem dot_detect {s : ℕ} {p q : Word s} (h : p+q=0) : p=q :=
  funext fun e => (bit_sum_zero _ _).mp (congrFun h e)

private theorem eval_detect {s : ℕ} (f : Alg s) (h : ∀ x, evalAt x f=0) : f=0 := by
  classical
  ext p
  have E₀ : (∑ x : Word s, character p x*evalAt x f)=0 := by simp [h]
  have E₁ : (∑ x : Word s, character p x*evalAt x f)
      = ∑ q : Word s, f.coeff q * ∑ x : Word s, character (p+q) x := by
    calc
      _ = ∑ x : Word s, ∑ q : Word s, f.coeff q*character (p+q) x := by
        simp only [eval_coeff,mul_sum,char_left]
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro q _
        ring
      _ = _ := by rw [sum_comm]; simp only [mul_sum]
  rw [E₁] at E₀
  have H : (∑ q : Word s, f.coeff q * ∑ x : Word s, character (p+q) x) =
      f.coeff p*(2:K)^(Fintype.card (E s)) := by
    rw [sum_eq_single p]
    · rw [ortho,add_self,if_pos rfl]
    · intro q _ hq
      rw [ortho,if_neg (fun e => hq (dot_detect e).symm),mul_zero]
    · simp
  rw [H] at E₀
  exact (mul_eq_zero.mp E₀).resolve_right (pow_ne_zero _ (by decide))

private theorem eval_ext {s : ℕ} (f g : Alg s) (h : ∀ x, evalAt x f=evalAt x g) : f=g := by
  apply sub_eq_zero.mp
  exact eval_detect _ (fun x => by rw [map_sub,h,sub_self])

private noncomputable def indicator {s : ℕ} (e : E s) (b : B) : Alg s :=
  (2:K) • (1+mono (unit e) (phase b))
private theorem indicator_small {s : ℕ} (e : E s) (b : B) : Narrow 1 (indicator e b) :=
  narrow_smul (narrow_add (narrow_raise (by decide) narrow_1)
    (narrow_mono (by rw [unit_mass]) _)) _
private theorem indicator_eval {s : ℕ} (e : E s) (b : B) (x : Word s) :
    evalAt x (indicator e b)=if x e=b then 1 else 0 := by
  rw [indicator,eval_scalar,map_add,map_one,eval_mono,character,dot_unit]
  have he : ∀ (a b : B), (2:K)*(1+phase b*phase a)=if a=b then 1 else 0 := by decide
  exact he _ _

private def pad {s : ℕ} (P : Finset (E s)) (a : ↥P → B) (e : E s) : B :=
  if he : e∈P then a ⟨e,he⟩ else 0
private noncomputable def localAlg {s : ℕ} (P : Finset (E s)) (f : Word s → K) : Alg s :=
  ∑ a : ↥P → B, f (pad P a) • ∏ e : ↥P, indicator e.val (a e)

private theorem narrow_prod {s r : ℕ} {α : Type} (P : Finset α) (f : α → Alg s)
    (h : ∀ a∈P, Narrow r (f a)) : Narrow (P.card*r) (∏ a∈P, f a) := by
  classical
  induction P using Finset.induction_on with
  | empty => simpa using (narrow_1 (s:=s))
  | insert a P ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha,Nat.add_mul,one_mul,Nat.add_comm]
    exact narrow_mul (h a (mem_insert_self _ _)) (ih (fun b hb => h b (mem_insert_of_mem hb)))

private theorem local_small {s : ℕ} (P : Finset (E s)) (f : Word s → K) :
    Narrow P.card (localAlg P f) := by
  apply narrow_sum
  intro a _
  apply narrow_smul
  have hh := narrow_prod (r:=1) (univ : Finset ↥P) (fun e => indicator e.val (a e))
    (fun e _ => indicator_small _ _)
  simpa only [card_univ,Fintype.card_coe,Nat.mul_one] using hh

private theorem local_eval {s : ℕ} (P : Finset (E s)) (f : Word s → K)
    (h : ∀ a b, (∀ e∈P, a e=b e) → f a=f b) (x : Word s) :
    evalAt x (localAlg P f)=f x := by
  classical
  let u (e : ↥P) := x e.val
  have eq : f (pad P u)=f x := h _ _ (by intro e he; simp [pad,he,u])
  unfold localAlg
  simp only [map_sum,eval_scalar,map_prod,indicator_eval]
  rw [sum_eq_single u]
  · simp [u,eq]
  · intro a _ ha
    have exc : ∃ e : ↥P, x e.val≠a e := by
      by_contra! he
      exact ha (funext fun e => (he e).symm)
    obtain ⟨e,he⟩ := exc
    have z : (∏ b : ↥P, (if x b.val=a b then (1:K) else 0))=0 :=
      prod_eq_zero (mem_univ e) (if_neg he)
    rw [z,mul_zero]
  · simp

private def mark {s : ℕ} (v : V s) : Lab s := fun u => if u=v then 1 else 0
private theorem mark_mass {s : ℕ} (v : V s) : mass (mark v)=1 := by
  have e : supp (mark v)={v} := by ext u; simp [supp_mem,mark]
  simp [mass,e]
private def nearE {s : ℕ} [NeZero s] (v : V s) : Finset (E s) :=
  {(v,false),(v,true),((v.1-1,v.2),true),((v.1,v.2-1),false)}
private theorem nearE_small {s : ℕ} [NeZero s] (v : V s) : (nearE v).card ≤ 4 := by
  unfold nearE
  exact (card_insert_le _ _).trans ((Nat.add_le_add_right (card_insert_le _ _) _).trans
    (Nat.add_le_add_right (Nat.add_le_add_right card_le_two _) _))

private theorem nearE_iff {s : ℕ} [NeZero s] (v : V s) (e : E s) :
    e∈nearE v ↔ e.1=v ∨ dest e=v := by
  rcases e with ⟨⟨i,j⟩,d⟩
  cases d
  · simp [nearE,dest,Prod.ext_iff,eq_sub_iff_add_eq]
  · simp [nearE,dest,Prod.ext_iff,eq_sub_iff_add_eq]

private theorem mark_boundary {s : ℕ} [NeZero s] (v : V s) :
    mass (boundary (mark v)) ≤ 4 := by
  have hs : supp (boundary (mark v)) ⊆ nearE v := by
    intro e he
    by_contra hh
    have hn : e.1≠v ∧ dest e≠v := by simpa only [nearE_iff,not_or] using hh
    exact (supp_mem.mp he) (by simp [boundary,mark,hn.1,hn.2])
  exact (card_le_card hs).trans (nearE_small v)

private theorem weight_symmetry {s k : ℕ} [NeZero s] (h : room s k) (p q : Word s) :
    weight k p q=weight k q p := by
  by_cases hh : ∃ a, Pairing (k:=k) p q a
  · obtain ⟨a,ha⟩ := hh
    rw [weight_at h ha,weight_at h (pairing_reverse ha)]
  · rw [weight_null hh,weight_null (fun ⟨a,ha⟩ => hh ⟨a,pairing_reverse ha⟩)]

private theorem weight_flip {s k : ℕ} [NeZero s] (h : room s k) (hk : 12 ≤ k)
    (v : V s) (t p : Word s) (ht : mass t ≤ k) (hp : mass p ≤ 8) :
    weight k t (boundary (mark v)+p)=phase (mark v (0,0))*weight k t p := by
  let d := boundary (mark v)
  have pair : Pairing (k:=k) (d+p) p (mark v) := by
    refine ⟨?_,?_⟩
    · rw [mark_mass]
      unfold limb
      have pos : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
      exact Nat.mul_pos (by omega) pos
    · change d=(d+p)+p
      rw [add_assoc,add_self,add_zero]
  have H : weight k (d+p) p=phase (mark v (0,0)) := weight_at h pair
  have h₁ : mass (d+p) ≤ k := (mass_add _ _).trans (by
    have hd : mass d ≤ 4 := mark_boundary v
    omega)
  have h₂ : mass p ≤ k := by omega
  rw [weight_symmetry h t (d+p),weight_chain h h₁ h₂ ht (by rw [H]; exact phase_nz _),H,
    ←weight_symmetry h t p]

private theorem signed_even {s k : ℕ} [NeZero s] (h : room s k) (hk : 12 ≤ k)
    (v : V s) (f : Alg s) (hf : Narrow 8 f)
    (valid : ∀ x : Word s, dot (boundary (mark v)) x=mark v (0,0) → evalAt x f=0) :
    Zeroed k f := by
  let d := boundary (mark v)
  let a := phase (mark v (0,0))
  have inv : f=-(mono d a*f) := by
    apply eval_ext
    intro x
    rw [map_neg,map_mul,eval_mono]
    by_cases hx : dot d x=mark v (0,0)
    · rw [valid x hx,mul_zero,neg_zero]
    · have H : ∀ b c : B, b≠c → phase c*phase b= -1 := by decide
      change evalAt x f= -(phase (mark v (0,0))*phase (dot d x)*evalAt x f)
      rw [H _ _ hx,neg_one_mul,neg_neg]
  intro t ht
  have ee : want k t (mono d a*f)=want k t f := by
    rw [want_mul_mono]
    change _=∑ p : Word s,f.coeff p*weight k t p
    apply sum_congr rfl
    intro p _
    by_cases hp : mass p ≤ 8
    · rw [weight_flip h hk v t p ht hp]
      have eq : a*a=1 := phase_sq _
      calc
        a*f.coeff p*(a*weight k t p)= (a*a)*(f.coeff p*weight k t p) := by ring
        _ = _ := by rw [eq,one_mul]
    · simp [hf p (Nat.lt_of_not_ge hp)]
  have hp := congrArg (want k t) inv
  rw [map_neg,ee] at hp
  exact field_not_double _ hp.symm

private abbrev Poly := MvPolynomial ℕ K
private noncomputable def subEval {s : ℕ} (F : ℕ → Alg s) : Poly →ₐ[K] Alg s := MvPolynomial.aeval F

private theorem narrow_prod_sum {s : ℕ} {α : Type} (U : Finset α) (f : α → Alg s) (w : α → ℕ)
    (h : ∀ i∈U, Narrow (w i) (f i)) : Narrow (∑ i∈U,w i) (∏ i∈U,f i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using (narrow_1 (s:=s))
  | insert i U hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact narrow_mul (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

private theorem narrow_eval {s r : ℕ} (F : ℕ → Alg s) (hF : ∀ v, Narrow r (F v))
    (q : Poly) : Narrow (r*q.totalDegree) (subEval F q) := by
  have e : subEval F q = ∑ m∈q.support, subEval F (MvPolynomial.monomial m (q.coeff m)) := by
    conv_lhs => rw [q.as_sum]
    rw [map_sum]
  rw [e]
  apply narrow_sum
  intro m hm
  have hM : m.sum (fun _ e => e) ≤ q.totalDegree := MvPolynomial.le_totalDegree hm
  apply narrow_raise (Nat.mul_le_mul_left r hM)
  rw [subEval,MvPolynomial.aeval_monomial]
  have hc : Narrow 0 (algebraMap K (Alg s) (q.coeff m)) :=
    narrow_mono (by rw [mass_zero]) _
  have pr := narrow_prod_sum m.support (fun v => F v ^ m v) (fun v => r*m v)
    (fun v _ => narrow_pow (hF v) (m v))
  have prodBound : Narrow (r*m.sum (fun _ e => e)) (m.prod fun v e => F v^e) := by
    simpa only [Finsupp.prod,Finsupp.sum,mul_sum] using pr
  simpa only [zero_add] using narrow_mul hc prodBound

private noncomputable def closure {s : ℕ} [NeZero s] (k : ℕ) (f : ℕ → Alg s) : Submodule K Poly :=
  { carrier := {p | Zeroed k (subEval f p)}, add_mem' := by
      intro x y hx hy
      change Zeroed k (subEval f (x+y))
      rw [map_add]
      exact zeroed_add hx hy
    zero_mem' := by change Zeroed k (subEval f 0); rw [map_zero]; exact zeroed_zero
    smul_mem' := by
      intro a q hq
      change Zeroed k (subEval f (a • q))
      rw [map_smul]
      exact zeroed_smul hq a }

private theorem char3_neq : ∀ a b : K, a≠b → (a-b)^2-1=0 := by decide
private theorem char3_cube : ∀ a : K, a^3-a=0 := by decide

private theorem closure_ok {D s k : ℕ} [NeZero s] (hr : room s k) (hk : 12 ≤ k)
    (hD : 4*D ≤ k) (E : List (ℕ × ℕ)) (f : ℕ → Alg s)
    (hf : ∀ v, Narrow 4 (f v))
    (valid : ∀ e∈E, (∀ x,evalAt x (f e.1)≠evalAt x (f e.2)) ∨
      ∃ v : V s, ∀ x, dot (boundary (mark v)) x=mark v (0,0) →
        evalAt x (f e.1)≠evalAt x (f e.2)) :
    (∀ e∈E,((MvPolynomial.X e.1-MvPolynomial.X e.2)^2-1 : Poly)∈closure k f) ∧
    (∀ v,(MvPolynomial.X v^3-MvPolynomial.X v : Poly)∈closure k f) ∧
    (∀ q v, q∈closure k f → (MvPolynomial.X v*q).totalDegree ≤ D → MvPolynomial.X v*q∈closure k f) ∧
    (1 : Poly)∉closure k f := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e he
    change Zeroed k (subEval f ((MvPolynomial.X e.1-MvPolynomial.X e.2)^2-1))
    simp only [subEval,map_sub,map_pow,MvPolynomial.aeval_X,map_one]
    let a := (f e.1-f e.2)^2-1
    have hn : Narrow 8 a := by
      refine narrow_sub ?_ (narrow_raise (by decide) narrow_1)
      exact narrow_pow (narrow_sub (hf _) (hf _)) 2
    rcases valid e he with h | ⟨v,h⟩
    · have ha : a=0 := eval_detect _ (fun x => by
        simp only [a,map_sub,map_pow,map_one]
        exact char3_neq _ _ (h x))
      change Zeroed k a
      rw [ha]
      exact zeroed_zero
    · exact signed_even hr hk v a hn (fun x hx => by
        simp only [a,map_sub,map_pow,map_one]
        exact char3_neq _ _ (h x hx))
  · intro w
    change Zeroed k (subEval f (MvPolynomial.X w^3-MvPolynomial.X w))
    simp only [subEval,map_sub,map_pow,MvPolynomial.aeval_X]
    have eq : f w^3-f w=0 := eval_detect _ (fun x => by
      rw [map_sub,map_pow]
      exact char3_cube _)
    rw [eq]
    exact zeroed_zero
  · intro q v hq hd
    by_cases hz : q=0
    · subst q
      rw [mul_zero]
      exact (closure k f).zero_mem
    have hsize : q.totalDegree+1 ≤ D := by
      rw [MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero _) hz,
        MvPolynomial.totalDegree_X,add_comm] at hd
      exact hd
    have hc : 4*q.totalDegree+4 ≤ k := (by
      rw [←Nat.mul_succ]
      exact (Nat.mul_le_mul_left _ hsize).trans hD)
    change Zeroed k (subEval f (MvPolynomial.X v*q))
    rw [map_mul,show subEval f (MvPolynomial.X v)=f v from MvPolynomial.aeval_X _ _]
    exact zeroed_mul hr (narrow_eval f hf q) hq (hf v) hc
  · intro h
    change Zeroed k (subEval f 1) at h
    rw [map_one] at h
    exact not_zeroed_one hr h

private def incidence {s : ℕ} [NeZero s] (v : V s) : Fin 4 → E s :=
  ![(v,false),(v,true),((v.1-1,v.2),true),((v.1,v.2-1),false)]
private theorem next_ne {s : ℕ} [NeZero s] (h : 2 ≤ s) (v : Fin s) : v+1≠v := by
  intro e
  have eq : (1 : Fin s)=0 := add_left_cancel (by simpa using e : v+1=v+0)
  have he : (1 : Fin s).val=1 := Nat.mod_eq_of_lt (by omega : 1 < s)
  have hh := congrArg Fin.val eq
  rw [he] at hh
  contradiction

private theorem prev_ne {s : ℕ} [NeZero s] (h : 2 ≤ s) (v : Fin s) : v-1≠v :=
  fun e => next_ne h v ((congrArg (fun u : Fin s => u+1) e.symm).trans (sub_add_cancel _ _))

private theorem dest_ne {s : ℕ} [NeZero s] (h : 2 ≤ s) (e : E s) : dest e≠e.1 := by
  rcases e with ⟨⟨i,j⟩,r⟩
  cases r
  · exact fun e => next_ne h j (congrArg Prod.snd e)
  · exact fun e => next_ne h i (congrArg Prod.fst e)

private theorem near_image {s : ℕ} [NeZero s] (v : V s) :
    (univ : Finset (Fin 4)).image (incidence v)=nearE v := by
  ext e
  constructor
  · rintro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    fin_cases i <;> simp [incidence,nearE]
  · intro h
    simp only [nearE,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact mem_image.mpr ⟨0,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨1,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨2,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨3,mem_univ _,rfl⟩

private theorem incidence_inj {s : ℕ} [NeZero s] (h : 2 ≤ s) (v : V s) :
    Function.Injective (incidence v) := by
  intro i j e
  fin_cases i <;> fin_cases j <;>
    simp [incidence,Prod.ext_iff,prev_ne h v.1,prev_ne h v.2,
      (prev_ne h v.1).symm,(prev_ne h v.2).symm] at e ⊢

private theorem mark_dot {s : ℕ} [NeZero s] (h : 2 ≤ s) (v : V s) (x : Word s) :
    dot (boundary (mark v)) x=∑ i : Fin 4,x (incidence v i) := by
  classical
  have term (e : E s) : boundary (mark v) e*x e=if e∈nearE v then x e else 0 := by
    change (mark v e.1+mark v (dest e))*x e=_
    by_cases a : e.1=v <;> by_cases b : dest e=v
    · exact (dest_ne h e (b.trans a.symm)).elim
    · simp [mark,a,b,(nearE_iff v e).mpr (Or.inl a)]
    · simp [mark,a,b,(nearE_iff v e).mpr (Or.inr b)]
    · have hn : e∉nearE v := fun he => ((nearE_iff v e).mp he).elim a b
      simp [mark,a,b,hn]
  simp only [dot,term,←sum_filter]
  have eq : univ.filter (fun e : E s => e∈nearE v)=nearE v := by ext i; simp
  rw [eq,←near_image v]
  exact sum_image (fun a _ b _ e => incidence_inj h v e)

private theorem no_charges {s : ℕ} [NeZero s] (x : Word s)
    (h : ∀ v : V s,dot (boundary (mark v)) x=mark v (0,0)) : False := by
  classical
  have RHS : (∑ v : V s, mark v (0,0))=1 := by simp [mark,eq_comm]
  have LHS : (∑ v : V s, dot (boundary (mark v)) x)=0 := by
    simp only [dot,sum_comm (s:=(univ : Finset (V s)))]
    apply sum_eq_zero
    intro e _
    simp only [boundary,add_mul,sum_add_distrib,←sum_mul]
    have m (u : V s) : (∑ v : V s,mark v u)=1 := by simp [mark,eq_comm]
    rw [m,m,←add_mul,bit_add_self,zero_mul]
  have he : (0:B)=1 := LHS.symm.trans ((sum_congr rfl (fun v _ => h v)).trans RHS)
  exact zero_ne_one he

private def bitRead (a : B) : Bool := decide (a=1)
private theorem bitRead_inj : Function.Injective bitRead := by
  have h : ∀ a b : B, bitRead a=bitRead b → a=b := by decide
  exact h
private def colorB (a : Bool) : Fin 3 := if a then 1 else 0
private abbrev TriColor (c : Fin 3 → Fin 3) (b : Fin 3 → Bool) :=
  (∀ i j, i≠j → c i≠c j) ∧ (∀ i, c i≠colorB (b i))
private abbrev NotEqual (b : Fin 3 → Bool) := ¬ (b 0=b 1 ∧ b 1=b 2)
private theorem tri_rule : ∀ b : Fin 3 → Bool, (∃ c : Fin 3 → Fin 3,TriColor c b) ↔ NotEqual b := by
  decide +kernel

private def bands (b : Fin 4 → Bool) (u : Fin 2 → Bool) : Fin 3 → Fin 3 → Bool :=
  ![![b 0,b 1,u 0],![!(u 0),b 2,u 1],![!(u 1),b 3,false]]
private theorem or_rule : ∀ b : Fin 4 → Bool, (∃ u : Fin 2 → Bool, ∀ t : Fin 3, NotEqual (bands b u t)) ↔
    ∃ i : Fin 4,b i=true := by decide +kernel

private noncomputable def chooseU (b : Fin 4 → Bool) : Fin 2 → Bool :=
  if h : ∃ i,b i=true then Classical.choose ((or_rule b).mpr h) else fun _ => false
private theorem chooseU_ok (b : Fin 4 → Bool) (h : ∃ i,b i=true) (t : Fin 3) :
    NotEqual (bands b (chooseU b) t) := by
  rw [chooseU,dif_pos h]
  exact Classical.choose_spec ((or_rule b).mpr h) t

private noncomputable def chooseTri (b : Fin 3 → Bool) : Fin 3 → Fin 3 :=
  if h : NotEqual b then Classical.choose ((tri_rule b).mpr h) else fun _ => 0
private theorem chooseTri_ok (b : Fin 3 → Bool) (h : NotEqual b) : TriColor (chooseTri b) b := by
  rw [chooseTri,dif_pos h]
  exact Classical.choose_spec ((tri_rule b).mpr h)

private def charge {s : ℕ} [NeZero s] (v : V s) : B := mark v (0,0)
private def forbidden {s : ℕ} [NeZero s] (v : V s) (b : Fin 4 → B) : Prop := (∑ i,b i)≠charge v
private def inputs {s : ℕ} [NeZero s] (v : V s) (f : Fin 4 → B) (x : Word s) : Fin 4 → Bool :=
  fun i => bitRead (x (incidence v i)) != bitRead (f i)

private theorem inputs_live {s : ℕ} [NeZero s] (hs : 2 ≤ s) (v : V s) (f : Fin 4 → B)
    (hf : forbidden v f) (x : Word s) (hx : dot (boundary (mark v)) x=charge v) :
    ∃ i, inputs v f x i=true := by
  by_contra! h
  have eq (i : Fin 4) : x (incidence v i)=f i := bitRead_inj (by
    have hi := h i
    have he : inputs v f x i=false := Bool.eq_false_of_not_eq_true hi
    simpa only [inputs,bne_eq_false_iff_eq] using he)
  rw [mark_dot hs] at hx
  exact hf ((sum_congr rfl (fun i _ => (eq i).symm)).trans hx)

private abbrev Job (s : ℕ) := V s × (Fin 4 → B)
private abbrev GadgetPart := (Fin 2 × Bool) ⊕ (Fin 3 × Fin 3)
private abbrev Node (s : ℕ) := Fin 3 ⊕ ((E s × Bool) ⊕ (Job s × GadgetPart))

private def anchor {s : ℕ} (i : Fin 3) : Node s := .inl i
private def term {s : ℕ} (e : E s) (neg : Bool) : Node s := .inr (.inl (e,neg))
private def aux {s : ℕ} (b : Job s) (i : Fin 2) (neg : Bool) : Node s :=
  .inr (.inr (b,.inl (i,neg)))
private def triangle {s : ℕ} (b : Job s) (t i : Fin 3) : Node s :=
  .inr (.inr (b,.inr (t,i)))

private def literal {s : ℕ} [NeZero s] (b : Job s) (i : Fin 4) : Node s :=
  term (incidence b.1 i) (bitRead (b.2 i))
private def port {s : ℕ} [NeZero s] (b : Job s) (t : Fin 3) (i : Fin 3) : Node s :=
  ![![literal b 0,literal b 1,aux b 0 false],
    ![aux b 0 true,literal b 2,aux b 1 false],
    ![aux b 1 true,literal b 3,anchor 0]] t i

private noncomputable def cliqueEdges {s : ℕ} (a : Fin 3 → Node s) : Finset (Node s × Node s) := by
  classical
  exact ((univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1≠p.2)).image (fun ij => (a ij.1,a ij.2))
private theorem clique_in {s : ℕ} (f : Fin 3 → Node s) {i j : Fin 3} (h : i≠j) :
    (f i,f j)∈cliqueEdges f := by
  classical
  unfold cliqueEdges
  exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

private noncomputable def bitEdges {s : ℕ} (a : Bool → Node s) : Finset (Node s × Node s) := by
  classical
  exact {(a false,anchor (s:=s) 2),(a true,anchor (s:=s) 2),(a false,a true)}
private noncomputable def clauseEdges {s : ℕ} [NeZero s] (b : Job s) : Finset (Node s × Node s) := by
  classical
  exact (univ : Finset (Fin 2)).biUnion (fun i => bitEdges (aux b i)) ∪
    (univ : Finset (Fin 3)).biUnion (fun t =>
      cliqueEdges (triangle b t) ∪ univ.image (fun i => (triangle b t i,port b t i)))
private noncomputable def frame {s : ℕ} [NeZero s] : Finset (Node s × Node s) := by
  classical
  exact (cliqueEdges anchor ∪ (univ : Finset (E s)).biUnion (fun e => bitEdges (term e))) ∪
    ((univ : Finset (Job s)).filter (fun b => forbidden b.1 b.2)).biUnion clauseEdges

private def proper {s : ℕ} [NeZero s] (c : Node s → Fin 3) :=
  ∀ e∈(frame : Finset (Node s×Node s)), c e.1≠c e.2

private theorem proper_anchor {s : ℕ} [NeZero s] {c : Node s → Fin 3} (h : proper c)
    {i j : Fin 3} (neq : i≠j) : c (anchor i)≠c (anchor j) := by
  classical
  apply h (anchor i,anchor j)
  unfold frame
  exact mem_union_left _ (mem_union_left _ (clique_in _ neq))

private theorem proper_term {s : ℕ} [NeZero s] {c : Node s → Fin 3} (h : proper c)
    (e : E s) (p : Node s × Node s) (hp : p∈bitEdges (term e)) : c p.1≠c p.2 := by
  classical
  apply h p
  unfold frame
  exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨e,mem_univ _,hp⟩))

private theorem proper_clause {s : ℕ} [NeZero s] {c : Node s → Fin 3} (h : proper c)
    (b : Job s) (hb : forbidden b.1 b.2) (p : Node s × Node s)
    (hp : p∈clauseEdges b) : c p.1≠c p.2 := by
  classical
  apply h p
  unfold frame
  exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩,hp⟩)

private theorem color_anchor : ∀ a b c : Fin 3, a≠b → a≠c → b≠c →
    ∃ g : Fin 3 → Fin 3, (∀ x y, x≠y → g x≠g y) ∧ g a=0 ∧ g b=1 ∧ g c=2 := by
  intro a b c hab hac hbc
  let f : Fin 3 ≃ Fin 3 := Equiv.swap a 0
  have ha : f a=0 := Equiv.swap_apply_left _ _
  have hb : f b≠0 := fun h => hab (f.injective (ha.trans h.symm))
  let g := f.trans (Equiv.swap (f b) 1)
  have ga : g a=0 := by
    change Equiv.swap (f b) 1 (f a)=0
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne hb.symm (by decide)
  have gb : g b=1 := Equiv.swap_apply_left _ _
  have gc₀ : g c≠0 := fun h => hac (g.injective (ga.trans h.symm))
  have gc₁ : g c≠1 := fun h => hbc (g.injective (gb.trans h.symm))
  have last : ∀ i : Fin 3, i≠0 → i≠1 → i=2 := by decide
  exact ⟨g,fun i j h e => h (g.injective e),ga,gb,last _ gc₀ gc₁⟩

private def bvalue (x : Fin 3) : Bool := x==1
private theorem bit_color : ∀ a b : Fin 3, a≠2 → b≠2 → a≠b →
    ∀ neg : Bool, (if neg then b else a)=colorB (bvalue a != neg) := by decide
private theorem same_read : ∀ t : Bool, bitRead (if t then (1:B) else 0)=t := by decide

private theorem color_recovers {s : ℕ} [NeZero s] (hs : 2 ≤ s) :
    ¬ ∃ c : Node s → Fin 3, proper c := by
  classical
  rintro ⟨c,hc⟩
  obtain ⟨g,hg,g₀,g₁,g₂⟩ := color_anchor (c (anchor 0)) (c (anchor 1)) (c (anchor 2))
    (proper_anchor hc (by decide)) (proper_anchor hc (by decide)) (proper_anchor hc (by decide))
  let C := g ∘ c
  have H : proper C := fun e he => hg _ _ (hc e he)
  have C₀ : C (anchor 0)=0 := g₀
  have C₂ : C (anchor 2)=2 := g₂
  have read (f : Bool → Node s) (h : ∀ p∈bitEdges f, C p.1≠C p.2) (neg : Bool) :
      C (f neg)=colorB (bvalue (C (f false)) != neg) := by
    have h₀ : C (f false)≠2 := by rw [←C₂]; exact h (f false,anchor 2) (by simp [bitEdges])
    have h₁ : C (f true)≠2 := by rw [←C₂]; exact h (f true,anchor 2) (by simp [bitEdges])
    have h₂ : C (f false)≠C (f true) := h (f false,f true) (by simp [bitEdges])
    cases neg
    · exact bit_color _ _ h₀ h₁ h₂ false
    · exact bit_color _ _ h₀ h₁ h₂ true
  let w : Word s := fun e => if bvalue (C (term e false)) then 1 else 0
  have base (e : E s) (neg : Bool) : C (term e neg)=colorB (bitRead (w e) != neg) := by
    rw [show bitRead (w e)=bvalue (C (term e false)) from same_read _]
    exact read _ (proper_term H e) neg
  apply no_charges w
  intro v
  by_contra h
  let b : Job s := (v,fun i => w (incidence v i))
  have hb : forbidden b.1 b.2 := by
    rw [mark_dot hs] at h
    exact h
  let u (i : Fin 2) := bvalue (C (aux b i false))
  have loc (i : Fin 2) (neg : Bool) : C (aux b i neg)=colorB (u i != neg) := by
    refine read (aux b i) (fun p hp => proper_clause H b hb p ?_) neg
    unfold clauseEdges
    exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,hp⟩)
  have correct (t i : Fin 3) : C (port b t i)=colorB (bands (inputs b.1 b.2 w) u t i) := by
    have lit (i : Fin 4) : C (literal b i)=colorB (inputs b.1 b.2 w i) := base _ _
    fin_cases t <;> fin_cases i <;> simp [port,bands,lit,loc,C₀,colorB,bne]
  have hh : ∀ t : Fin 3, NotEqual (bands (inputs b.1 b.2 w) u t) := by
    intro t
    apply (tri_rule _).mp
    refine ⟨fun i => C (triangle b t i),?_,?_⟩
    · intro i j hne
      apply proper_clause H b hb (triangle b t i,triangle b t j)
      unfold clauseEdges
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨t,mem_univ _,mem_union_left _ (clique_in _ hne)⟩)
    · intro i
      rw [←correct]
      apply proper_clause H b hb (triangle b t i,port b t i)
      unfold clauseEdges
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨t,mem_univ _,mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)⟩)
  obtain ⟨i,hi⟩ := (or_rule _).mp ⟨u,hh⟩
  have hi' : inputs b.1 b.2 w i=false := by simp [inputs,b]
  rw [hi'] at hi
  contradiction

private noncomputable def fake {s : ℕ} [NeZero s] (x : Word s) : Node s → Fin 3
  | .inl i => i
  | .inr (.inl (e,neg)) => colorB (bitRead (x e) != neg)
  | .inr (.inr (b,.inl (i,neg))) => colorB (chooseU (inputs b.1 b.2 x) i != neg)
  | .inr (.inr (b,.inr (t,i))) => chooseTri (bands (inputs b.1 b.2 x) (chooseU (inputs b.1 b.2 x)) t) i

private theorem fake_port {s : ℕ} [NeZero s] (x : Word s) (b : Job s) (t i : Fin 3) :
    fake x (port b t i)=colorB (bands (inputs b.1 b.2 x) (chooseU (inputs b.1 b.2 x)) t i) := by
  fin_cases t <;> fin_cases i <;> first | rfl | simp [port,bands,aux,fake,bne]

private theorem bool_edges {s : ℕ} (f : Bool → Node s) (g : Node s → Fin 3) (b : Bool)
    (hg : g (anchor 2)=2) (hf : ∀ n,g (f n)=colorB (b != n))
    (e : Node s × Node s) (h : e∈bitEdges f) : g e.1≠g e.2 := by
  classical
  simp only [bitEdges,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · rw [hf,hg]
    cases b <;> decide
  · rw [hf,hg]
    cases b <;> decide
  · rw [hf,hf]
    cases b <;> decide

private theorem fake_certain {s : ℕ} [NeZero s] (hs : 2 ≤ s)
    (e : Node s × Node s) (he : e∈(frame : Finset (Node s×Node s))) :
    (∀ x : Word s, fake x e.1≠fake x e.2) ∨
      ∃ v : V s, ∀ x : Word s,dot (boundary (mark v)) x=charge v →
        fake x e.1≠fake x e.2 := by
  classical
  unfold frame at he
  rcases mem_union.mp he with h | h
  · left
    intro x
    rcases mem_union.mp h with a | b
    · unfold cliqueEdges at a
      obtain ⟨ij,hij,rfl⟩ := mem_image.mp a
      exact (mem_filter.mp hij).2
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp b
      exact bool_edges _ (fake x) (bitRead (x j)) rfl (fun _ => rfl) _ hj
  · obtain ⟨b,hb,he⟩ := mem_biUnion.mp h
    have bad : forbidden b.1 b.2 := (mem_filter.mp hb).2
    refine Or.inr ⟨b.1,fun x hx => ?_⟩
    have live := inputs_live hs b.1 b.2 bad x hx
    unfold clauseEdges at he
    rcases mem_union.mp he with h | h
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact bool_edges _ (fake x) (chooseU (inputs b.1 b.2 x) i) rfl (fun _ => rfl) _ hi
    · obtain ⟨t,_,ht⟩ := mem_biUnion.mp h
      have col_ok := chooseTri_ok _ (chooseU_ok _ live t)
      rcases mem_union.mp ht with ht | ht
      · unfold cliqueEdges at ht
        obtain ⟨ij,hij,rfl⟩ := mem_image.mp ht
        exact col_ok.1 _ _ (mem_filter.mp hij).2
      · obtain ⟨i,_,rfl⟩ := mem_image.mp ht
        change _≠fake x (port b t i)
        rw [fake_port]
        exact col_ok.2 i

private def localScope {s : ℕ} [NeZero s] : Node s → Finset (E s)
  | .inl _ => ∅
  | .inr (.inl (e,_)) => {e}
  | .inr (.inr (b,_)) => nearE b.1

private theorem scope_small {s : ℕ} [NeZero s] (a : Node s) : (localScope a).card ≤ 4 := by
  rcases a with _ | ⟨e,n⟩ | ⟨b,p⟩
  · simp [localScope]
  · simp [localScope]
  · exact nearE_small _

private theorem fake_local {s : ℕ} [NeZero s] (a : Node s) (x y : Word s)
    (eq : ∀ e∈localScope a, x e=y e) : fake x a=fake y a := by
  rcases a with _ | ⟨e,n⟩ | ⟨b,p⟩
  · rfl
  · have H := eq e (mem_singleton_self _)
    simp [fake,H]
  · have H : inputs b.1 b.2 x=inputs b.1 b.2 y := by
      funext i
      have h : incidence b.1 i∈nearE b.1 := by
        rw [←near_image]
        exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
      simp only [inputs,eq _ h]
    rcases p with ⟨i,n⟩ | ⟨t,i⟩ <;> simp only [fake,H]

private def toColor (n : Fin 3) : K := n.val
private theorem toColor_inj : Function.Injective toColor := by
  have h : ∀ a b : Fin 3, toColor a=toColor b → a=b := by decide
  exact h

private noncomputable def nodeIndex {s : ℕ} : Node s ≃ Fin (Fintype.card (Node s)) :=
  Fintype.equivFin _

private noncomputable def nodeNumber {s : ℕ} (a : Node s) : ℕ := (nodeIndex a).val

private noncomputable def instanceEdges (s : ℕ) [NeZero s] : List (ℕ × ℕ) :=
  (frame : Finset (Node s × Node s)).toList.map (fun e => (nodeNumber e.1,nodeNumber e.2))

private theorem instance_noColor {s : ℕ} [NeZero s] (hs : 2 ≤ s) :
    ¬ ∃ c : ℕ → Fin 3, ∀ e∈instanceEdges s, c e.1≠c e.2 := by
  rintro ⟨c,hc⟩
  apply color_recovers hs
  refine ⟨fun a : Node s => c (nodeNumber a),fun e he => ?_⟩
  exact hc (nodeNumber e.1,nodeNumber e.2) (List.mem_map.mpr ⟨e,mem_toList.mpr he,rfl⟩)

private noncomputable def nodeAlg {s : ℕ} [NeZero s] (n : ℕ) : Alg s :=
  if h : n < Fintype.card (Node s) then
    let a := nodeIndex.symm ⟨n,h⟩
    localAlg (localScope a) (fun x => toColor (fake x a))
  else 0

private theorem nodeAlg_small {s : ℕ} [NeZero s] (n : ℕ) : Narrow 4 (nodeAlg (s:=s) n) := by
  unfold nodeAlg
  split
  · exact narrow_raise (scope_small _) (local_small _ _)
  · exact narrow_zero

private theorem nodeAlg_eval {s : ℕ} [NeZero s] (x : Word s) (a : Node s) :
    evalAt x (nodeAlg (nodeNumber a))=toColor (fake x a) := by
  unfold nodeNumber nodeAlg
  rw [dif_pos (nodeIndex a).isLt]
  change evalAt x (localAlg (localScope (nodeIndex.symm (nodeIndex a)))
    (fun y => toColor (fake y (nodeIndex.symm (nodeIndex a)))))=_
  rw [Equiv.symm_apply_apply]
  exact local_eval _ _ (fun x y e => congrArg toColor (fake_local _ x y e)) x

theorem witness (D : ℕ) : ∃ E : List (ℕ × ℕ),
    (¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) ∧
    ∃ S : Submodule K Poly,
      (∀ e ∈ E, ((MvPolynomial.X e.1 - MvPolynomial.X e.2) ^ 2 - 1 : Poly) ∈ S) ∧
      (∀ v : ℕ, (MvPolynomial.X v ^ 3 - MvPolynomial.X v : Poly) ∈ S) ∧
      (∀ (q : Poly) (v : ℕ), q ∈ S →
        (MvPolynomial.X v * q).totalDegree ≤ D → MvPolynomial.X v * q ∈ S) ∧
      (1 : Poly) ∉ S := by
  let k := 4*D+12
  let s := 8*k+8
  have hs : 2 ≤ s := by dsimp [s]; omega
  letI : NeZero s := ⟨by omega⟩
  have hk : 12 ≤ k := by dsimp [k]; omega
  have hD : 4*D ≤ k := by dsimp [k]; omega
  refine ⟨instanceEdges s,instance_noColor hs,closure k (nodeAlg (s:=s)),?_⟩
  apply closure_ok (room_size k) hk hD _ _ nodeAlg_small
  intro e he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  have lift (x : Word s) (h : fake x p.1≠fake x p.2) :
      evalAt x (nodeAlg (nodeNumber p.1))≠evalAt x (nodeAlg (nodeNumber p.2)) := by
    rw [nodeAlg_eval,nodeAlg_eval]
    exact fun e => h (toColor_inj e)
  rcases fake_certain hs p (mem_toList.mp hp) with H | ⟨v,H⟩
  · exact Or.inl fun x => lift x (H x)
  · exact Or.inr ⟨v,fun x hx => lift x (H x hx)⟩

end PEqualNP.Outside.L_lib_27730_aux

theorem PEqualNP.Outside.L_lib_27730 :
    ∀ D : ℕ, ∃ E : List (ℕ × ℕ),
    (¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) ∧
    ∃ S : Submodule (ZMod 3) (MvPolynomial ℕ (ZMod 3)),
      (∀ e ∈ E, ((MvPolynomial.X e.1 - MvPolynomial.X e.2) ^ 2 - 1 : MvPolynomial ℕ (ZMod 3)) ∈ S) ∧
      (∀ v : ℕ, (MvPolynomial.X v ^ 3 - MvPolynomial.X v : MvPolynomial ℕ (ZMod 3)) ∈ S) ∧
      (∀ (q : MvPolynomial ℕ (ZMod 3)) (v : ℕ), q ∈ S →
        (MvPolynomial.X v * q).totalDegree ≤ D → MvPolynomial.X v * q ∈ S) ∧
      (1 : MvPolynomial ℕ (ZMod 3)) ∉ S := by
  exact PEqualNP.Outside.L_lib_27730_aux.witness
