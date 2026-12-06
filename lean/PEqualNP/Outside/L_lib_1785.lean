import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1785_aux

open Finset Function

section Cube
variable {m : Nat}

abbrev V (m : Nat) := Fin m → Fin 3
def unit (i : Fin m) : V m := Pi.single i 1
def nxt (x : V m) (i : Fin m) := Function.update x i (x i+1)
def proper (c : V m → Fin 3) := ∀ x i, c x≠c (nxt x i)
def sg (b : Bool) : Fin 3 := if b then 1 else 2
def dot (a : Fin m → Fin 3) (x : V m) := ∑ e, a e*x e
def expr (a : Fin m → Bool) := dot (fun e => sg (a e))

theorem three (a b c d : Fin 3) :
    a≠b → b≠c → c≠a → d≠b → d≠c → d=a := by revert a b c d; decide

theorem six (a b c d e f : Fin 3)
    (ab : a≠b) (ac : a≠c) (bd : b≠d) (cd : c≠d) (ae : a≠e) (be : b≠e)
    (cf : c≠f) (df : d≠f) (ef : e≠f) :
    d-c=b-a := by
  by_cases bc : b=c
  · subst c
    have da : d≠a := by
      intro h
      subst d
      exact ef (three e a b f (Ne.symm ae) ab be (Ne.symm df) (Ne.symm cf)).symm
    have h : ∀ a b d : Fin 3, a≠b → b≠d → d≠a → d-b=b-a := by decide
    exact h _ _ _ ab bd da
  · have eq := three a b c d ab bc (Ne.symm ac) (Ne.symm bd) (Ne.symm cd)
    subst d
    have h : ∀ a b c : Fin 3, a≠b → b≠c → a≠c → a-c=b-a := by decide
    exact h _ _ _ ab bc ac

theorem grid (f : Fin 3 → Fin 3 → Fin 3)
    (h : ∀ a b, f a b≠f (a+1) b) (v : ∀ a b, f a b≠f a (b+1)) :
    f 1 1-f 0 1=f 1 0-f 0 0 :=
  six _ _ _ _ _ _ (h 0 0) (v 0 0) (v 1 0) (h 0 1)
    (h 2 0).symm (h 1 0) (h 2 1).symm (h 1 1) (v 2 0)

theorem step_same (x : V m) (i : Fin m) (z : Fin 3) :
    nxt (update x i z) i=update x i (z+1) := by simp [nxt,update_idem]

theorem step_other (x : V m) (i j : Fin m) (h : i≠j) (z : Fin 3) :
    nxt (update x i z) j=update (nxt x j) i z := by
  unfold nxt
  rw [update_of_ne (Ne.symm h), update_comm h]

def slope (c : V m → Fin 3) (i : Fin m) (x : V m) := c (nxt x i)-c x

theorem slope_const {c : V m → Fin 3} (p : proper c) (x : V m) (i j : Fin m) :
    slope c i (nxt x j)=slope c i x := by
  by_cases ij : i=j
  · subst j
    have eq : nxt (nxt (nxt x i) i) i=x := by
      funext z
      by_cases h : z=i
      · subst z
        have E (a : Fin 3) : a+1+1+1=a := by revert a; decide
        simpa only [nxt,update_self] using E (x i)
      · simp [nxt,update_of_ne h]
    have he := p (nxt (nxt x i) i) i
    rw [eq] at he
    have k : ∀ a b d : Fin 3, a≠b → b≠d → d≠a → d-b=b-a := by decide
    exact k _ _ _ (p x i) (p (nxt x i) i) he
  · let f (a b : Fin 3) := c (update (update x i (x i+a)) j (x j+b))
    have e₁ (a b : Fin 3) :
        nxt (update (update x i (x i+a)) j (x j+b)) i =
          update (update x i (x i+(a+1))) j (x j+b) := by
      rw [step_other _ j i (Ne.symm ij),step_same,add_assoc]
    have e₂ (a b : Fin 3) :
        nxt (update (update x i (x i+a)) j (x j+b)) j =
          update (update x i (x i+a)) j (x j+(b+1)) := by rw [step_same,add_assoc]
    have h₁ : ∀ a b, f a b≠f (a+1) b := fun a b => by
      simpa only [f,e₁] using p (update (update x i (x i+a)) j (x j+b)) i
    have h₂ : ∀ a b, f a b≠f a (b+1) := fun a b => by
      simpa only [f,e₂] using p (update (update x i (x i+a)) j (x j+b)) j
    have same : update (update x j (x j+1)) i (x i)=update x j (x j+1) := by
      have he := update_eq_self i (update x j (x j+1))
      rwa [update_of_ne ij] at he
    simpa [f,slope,nxt,update_of_ne ij,update_idem,update_comm ij,same] using grid f h₁ h₂

theorem walk {x y : V m} (f : V m → Prop) (h : f x)
    (step : ∀ x j, f x → f (nxt x j)) : f y := by
  classical
  have replace (q : V m) (hq : f q) (j : Fin m) (v : Fin 3) : f (update q j v) := by
    have e : ∀ a b : Fin 3, b=a ∨ b=a+1 ∨ b=a+1+1 := by decide
    rcases e (q j) v with rfl|rfl|rfl
    · simpa using hq
    · exact step _ _ hq
    · simpa [step_same,nxt] using step _ j (step _ j hq)
  have k (S : Finset (Fin m)) : f (fun i => if i∈S then y i else x i) := by
    induction S using Finset.induction_on with
    | empty => simpa using h
    | @insert j S hn ih =>
      convert replace _ ih j (y j) using 1
      funext i
      by_cases he : i=j <;> simp [he,update_of_ne]
  simpa using k univ

theorem dot_step (a : Fin m → Fin 3) (x : V m) (i : Fin m) :
    dot a (nxt x i)=dot a x+a i := by
  classical
  have e (j : Fin m) : a j*nxt x i j = a j*x j+(if j=i then a j else 0) := by
    by_cases h : j=i
    · subst j
      simp [nxt,mul_add]
    · simp [nxt,update_of_ne h,h]
  simp only [dot,e,sum_add_distrib]
  simp

theorem dot_unit (a : Fin m → Fin 3) (i : Fin m) : dot a (unit i)=a i := by
  classical simp [dot,unit,Pi.single_apply,mul_ite]

theorem zero_step (i : Fin m) : nxt (0 : V m) i=unit i := by
  funext j
  by_cases h : j=i <;> simp [nxt,unit,Pi.single_apply,h,update_of_ne]

theorem expr_good (a : Fin m → Bool) : expr a 0=0 ∧ proper (expr a) := by
  refine ⟨by simp [expr,dot],?_⟩
  intro x e h
  unfold expr at h
  rw [dot_step] at h
  have he := add_left_cancel (h.symm.trans (add_zero _).symm)
  cases hb : a e <;> simp [sg,hb] at he

theorem eq_expr {c : V m → Fin 3} (zero : c 0=0) (p : proper c) :
    expr (fun i => decide (c (unit i)=1))=c := by
  have eq (i : Fin m) (x : V m) : slope c i x=c (unit i) := by
    apply walk (x := (0 : V m)) (y := x) (f := fun x => slope c i x=c (unit i))
    · simp [slope,zero,zero_step]
    · intro a j h
      rw [slope_const p a i j,h]
  have ce (i : Fin m) : sg (decide (c (unit i)=1))=c (unit i) := by
    have h := p 0 i
    rw [zero,zero_step] at h
    have e : ∀ z : Fin 3, 0≠z → sg (decide (z=1))=z := by
      intro z
      fin_cases z <;> decide
    exact e _ h
  funext x
  symm
  apply walk (x := (0 : V m)) (y := x) (f := fun x => c x=expr (fun i => decide (c (unit i)=1)) x)
  · simp [zero,expr,dot]
  · intro a i ha
    unfold expr at *
    rw [dot_step,←ha,ce]
    exact sub_eq_iff_eq_add'.mp (eq i a)

theorem expr_inj : Injective (expr (m := m)) := by
  intro a b h
  funext i
  have he := congrFun h (unit i)
  simp only [expr,dot_unit] at he
  cases A : a i <;> cases B : b i <;> simp [sg,A,B] at he ⊢

end Cube

noncomputable section

section Field

open Polynomial

def poly : (ZMod 2)[X] := X^2+X+1
abbrev K := AdjoinRoot poly

theorem degree_poly : poly.natDegree=2 := by
  unfold poly
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simp
  · rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp

theorem monic_poly : poly.Monic := by
  have hm : ((X : (ZMod 2)[X])^2+X).Monic :=
    Monic.add_of_left (monic_X_pow _) (by simp)
  apply Monic.add_of_left hm
  rw [degree_eq_natDegree hm.ne_zero, natDegree_add_eq_left_of_natDegree_lt] <;> simp

instance : Nontrivial K :=
  (AdjoinRoot.nontrivial_iff_of_monic monic_poly).mpr (by
    rw [degree_eq_natDegree monic_poly.ne_zero,degree_poly]
    decide)

def w : K := AdjoinRoot.root poly

theorem twice : (2 : K)=0 := by
  have e : (2 : ZMod 2)=0 := by decide
  simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of poly) e

theorem twice_add (x : K) : x+x=0 := by rw [← two_mul,twice,zero_mul]

theorem negate (x : K) : -x=x := (neg_eq_iff_add_eq_zero).mpr (twice_add x)

theorem wRel : w^2+w+1=0 := by
  have h := AdjoinRoot.mk_self (f := poly)
  have eq : AdjoinRoot.mk poly poly=w^2+w+1 := by
    show AdjoinRoot.mk poly (X^2+X+1)=_
    rw [map_add,map_add,map_pow,map_one,AdjoinRoot.mk_X]
    rfl
  exact eq.symm.trans h

theorem wPair : w^2+w=1 := by
  have h := eq_neg_of_add_eq_zero_left wRel
  simpa only [negate] using h

theorem wCube : w^3=1 := by
  have h := congrArg (fun x : K => w*x) wPair
  have k : w^3=w+w^2 := by
    rw [show w^3=w*w^2 by ring]
    calc
      _ = w*1 - w^2 := by linear_combination h
      _ = _ := by simp [sub_eq_add_neg,negate]
  rw [k,add_comm,wPair]

def phase (x : Fin 3) : K := w^x.val

theorem phase_add (x y : Fin 3) : phase (x+y)=phase x*phase y := by
  unfold phase
  rw [← pow_add]
  change w^((x.val+y.val)%3)=w^(x.val+y.val)
  generalize x.val+y.val=k
  nth_rewrite 2 [← Nat.mod_add_div k 3]
  rw [pow_add,pow_mul,wCube,one_pow,mul_one]

theorem phase_zero : phase 0=1 := by simp [phase]
theorem phase_one : phase 1=w := by simp [phase]
theorem phase_two : phase 2=w^2 := rfl

theorem phase_ortho (k : Fin 3) :
    (∑ x : Fin 3, phase (x*k))=(if k=0 then 1 else 0) := by
  have H : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2 := by decide
  rcases H k with rfl|rfl|rfl
  · change (∑ x : Fin 3, phase (x*0))=(1 : K)
    rw [Fin.sum_univ_three]
    simp only [mul_zero,phase_zero]
    rw [twice_add,zero_add]
  · change (∑ x : Fin 3, phase (x*1))=0
    rw [Fin.sum_univ_three]
    simp only [mul_one,phase_zero,phase_one,phase_two]
    linear_combination wRel
  · change (∑ x : Fin 3, phase (x*2))=0
    rw [Fin.sum_univ_three]
    rw [zero_mul,one_mul,show (2 : Fin 3)*2=1 by decide,phase_zero,phase_two,phase_one]
    linear_combination wRel

theorem sign_sum (k : Fin 3) :
    (∑ x : Bool, phase (sg x*k))=(if k=0 then 0 else 1) := by
  rw [Fintype.sum_bool]
  have H : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2 := by decide
  rcases H k with rfl|rfl|rfl
  · change phase (sg true*0)+phase (sg false*0)=0
    simp only [mul_zero,phase_zero,twice_add]
  · rw [mul_one,mul_one,show sg true=1 by decide,show sg false=2 by decide,
      phase_one,phase_two,if_neg (by decide : (1 : Fin 3)≠0),add_comm,wPair]
  · rw [show sg true*2=2 by decide,show sg false*2=1 by decide,
      phase_one,phase_two,if_neg (by decide : (2 : Fin 3)≠0),wPair]

def bit (b : Bool) : K := if b then 1 else 0
def coeff (L : Fin 3 → Bool) (r : Fin 3) : K := ∑ x, bit (L x)*phase (r*x)

theorem invert (L : Fin 3 → Bool) (x : Fin 3) :
    bit (L x)=∑ r : Fin 3, coeff L r * phase (r*(-x)) := by
  unfold coeff
  simp_rw [sum_mul,mul_assoc,← phase_add,← mul_add]
  rw [sum_comm]
  simp_rw [← mul_sum,phase_ortho]
  simp [← sub_eq_add_neg,sub_eq_zero]

theorem prod_bits {ι : Type} (s : Finset ι) (L : ι → Bool) :
    (∏ v∈s, bit (L v))=(if ∀ v∈s, L v=true then 1 else 0) := by
  classical
  by_cases h : ∀ v∈s, L v=true
  · rw [if_pos h]
    exact prod_eq_one (fun a ha => by simp [bit,h a ha])
  · obtain ⟨v,hv,hn⟩ := not_forall₂.mp h
    rw [if_neg h]
    exact prod_eq_zero hv (by simp [bit,hn])

theorem wSquare : w^2=w+1 := by
  have h := congrArg (fun x : K => x+w) wPair
  simpa only [add_assoc,twice_add,add_zero,add_comm (1 : K) w] using h

theorem bit_mul (a b : Bool) : bit (a && b)=bit a*bit b := by cases a <;> cases b <;> simp [bit]
theorem bit_xor (a b : Bool) : bit (Bool.xor a b)=bit a+bit b := by
  cases a <;> cases b <;> simp [bit,twice_add]

theorem bit_inj : Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp [bit] at h ⊢

def enc (s : Bool × Bool) : K := bit s.1+bit s.2*w
def mulBits (a b : Bool × Bool) : Bool × Bool :=
  let p := a.1 && b.1
  let q := a.2 && b.2
  let r := a.1 && b.2
  let s := a.2 && b.1
  (Bool.xor p q,Bool.xor (Bool.xor r s) q)

theorem mul_enc (a b : Bool × Bool) : enc (mulBits a b)=enc a*enc b := by
  simp only [enc,mulBits,bit_xor,bit_mul]
  calc
    _ = bit a.1*bit b.1 + (bit a.1*bit b.2+bit a.2*bit b.1)*w +
        bit a.2*bit b.2*(w+1) := by ring
    _ = _ := by rw [←wSquare]; ring

theorem bit_sq (b : Bool) : bit b^2=bit b := by cases b <;> simp [bit]

theorem enc_sq (a b : Bool) : enc (a,b)^2=enc (Bool.xor a b,b) := by
  simp only [enc,bit_xor]
  rw [add_sq,show (2 : K)*bit a*(bit b*w)=0 by rw [twice,zero_mul,zero_mul],add_zero,
    mul_pow,bit_sq,bit_sq,wSquare]
  ring

theorem enc_trace (s : Bool × Bool) : enc s+(enc s)^2=bit s.2 := by
  obtain ⟨a,b⟩ := s
  rw [enc_sq]
  simp only [enc,bit_xor]
  calc
    _ = (bit a+bit a)+(bit b*w+bit b*w)+bit b := by ring
    _ = _ := by rw [twice_add,twice_add,zero_add,zero_add]

def listBits (L : Fin 3 → Bool) (s : Bool) : Bool × Bool :=
  (Bool.xor (L 0) (L (if s then 1 else 2)), Bool.xor (L 1) (L 2))

theorem coeff_one (L : Fin 3 → Bool) : coeff L 1=enc (listBits L false) := by
  rw [coeff,Fin.sum_univ_three]
  simp only [mul_zero,one_mul,mul_one,phase_zero,phase_one,phase_two,listBits,enc,bit_xor,
    Bool.false_eq_true,if_false,wSquare]
  ring

theorem coeff_two (L : Fin 3 → Bool) : coeff L 2=enc (listBits L true) := by
  rw [coeff,Fin.sum_univ_three,mul_zero,mul_one,show (2 : Fin 3)*2=1 by decide]
  simp only [phase_zero,phase_one,phase_two,listBits,enc,bit_xor,if_true,wSquare,mul_one]
  ring

theorem swap_lists (L : Fin 3 → Bool) (s : Bool) :
    enc (listBits L (!s))=(enc (listBits L s))^2 := by
  cases s <;> cases a : L 0 <;> cases b : L 1 <;> cases c : L 2 <;>
    simp [listBits,enc_sq,a,b,c]

def marked (L : Fin 3 → Bool) (q : Fin 3) :=
  (∀ z, L z=decide (z=q)) ∨ (∀ z, L z=decide (z≠q))

instance (L : Fin 3 → Bool) (q : Fin 3) : Decidable (marked L q) := by unfold marked; infer_instance

theorem list_classify (L : Fin 3 → Bool) :
    (∃ b : Bool, ∀ q, L q=b) ∨ ∃ q, marked L q := by revert L; decide

theorem uniform_zero (L : Fin 3 → Bool) (r : Fin 3) (hr : r≠0)
    (h : ∃ b : Bool, ∀ q, L q=b) : coeff L r=0 := by
  obtain ⟨b,hb⟩ := h
  unfold coeff
  simp_rw [hb,mul_comm r,← mul_sum,phase_ortho,if_neg hr,mul_zero]

theorem marked_coeff (L : Fin 3 → Bool) (q r : Fin 3) (hr : r≠0) (h : marked L q) :
    coeff L r=phase (r*q) := by
  unfold coeff
  have oneAt : (∑ x : Fin 3, (if x=q then 1 else 0)*phase (r*x))=phase (r*q) := by
    simp [ite_mul]
  rcases h with h|h
  · simp_rw [h,bit,decide_eq_true_eq]
    exact oneAt
  · have complement (x : Fin 3) : bit (L x)=1-(if x=q then 1 else 0) := by
      by_cases he : x=q <;> simp [h,bit,he]
    simp_rw [complement,sub_mul,sum_sub_distrib,one_mul,oneAt]
    rw [show (∑ x : Fin 3, phase (r*x))=0 by simpa only [mul_comm r,phase_ortho,if_neg hr],
      zero_sub,negate]

theorem trace_phase (x : Fin 3) : phase x+(phase x)^2=if x=0 then 0 else 1 := by
  have e : ∀ y : Fin 3, y=0 ∨ y=1 ∨ y=2 := by decide
  rcases e x with rfl|rfl|rfl
  · rw [phase_zero,one_pow,twice_add,if_pos rfl]
  · rw [phase_one,add_comm,wPair,if_neg (by decide : (1 : Fin 3)≠0)]
  · have hw : w^4=w := by
      change w^3*w=w
      rw [wCube,one_mul]
    rw [phase_two,show (w^2)^2=w^4 by rw [←pow_mul],hw,wPair,
      if_neg (by decide : (2 : Fin 3)≠0)]

theorem nat_parity (n : Nat) : (n : K)=bit (decide (n%2=1)) := by
  nth_rewrite 1 [← Nat.mod_add_div n 2]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,twice,zero_mul,add_zero]
  have h := Nat.mod_lt n (by decide : 0<2)
  have e : n%2=0 ∨ n%2=1 := by omega
  rcases e with e|e <;> simp [e,bit]

end Field

open scoped Classical

section Graph

structure Graph (n m : Nat) where
  l : Fin m → Fin n
  r : Fin m → Fin n
  P : Finset (Fin n)
  side : Fin n → Bool
  ne : ∀ e, l e≠r e
  bip : ∀ e, l e∈P → r e∈P → side (l e)≠side (r e)
  exits : ∀ v∈P, ∃ e, (l e=v ∧ r e∉P) ∨ (r e=v ∧ l e∉P)

variable {n m : Nat} (G : Graph n m)

abbrev T := {v : Fin n // v∈G.P}

def adj (v t : T G) :=
  ∃ e, (G.l e=v.val ∧ G.r e=t.val) ∨ (G.r e=v.val ∧ G.l e=t.val)

abbrev reach := Relation.ReflTransGen (adj G)

theorem adj_symm : Symmetric (adj G) := by
  rintro a b ⟨e,h|h⟩
  · exact ⟨e,Or.inr ⟨h.2,h.1⟩⟩
  · exact ⟨e,Or.inl ⟨h.2,h.1⟩⟩

theorem reach_symm : Symmetric (reach G) := by
  intro a b h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ ht ih => exact (Relation.ReflTransGen.single (adj_symm G ht)).trans ih

def cmpSetoid : Setoid (T G) :=
  ⟨reach G,fun _ => Relation.ReflTransGen.refl,fun h => reach_symm G h,fun a b => a.trans b⟩

abbrev Cp := Quotient (cmpSetoid G)
def comp (v : T G) : Cp G := Quotient.mk _ v
instance : Fintype (Cp G) := Fintype.ofFinite _

theorem same_comp {v y : T G} : comp G v=comp G y ↔ reach G v y :=
  ⟨fun h => @Quotient.exact _ (cmpSetoid G) v y h,fun h => @Quotient.sound _ (cmpSetoid G) v y h⟩

def block (c : Cp G) : Finset (T G) := univ.filter (fun v => comp G v=c)
def inactive (e : Fin m) := G.l e∉G.P ∧ G.r e∉G.P
abbrev A := {e : Fin m // ¬inactive G e}
abbrev U := {e : Fin m // inactive G e}

def site (v : Fin n) (e : Fin m) : Fin 3 :=
  if G.l e=v then 1 else if G.r e=v then 2 else 0

def colorAt (s : A G → Bool) (v : T G) : Fin 3 :=
  ∑ e : A G, sg (s e)*site G v.val e.val

def cool (L : Fin n → Fin 3 → Bool) (s : A G → Bool) :=
  ∀ v : T G, L v.val (colorAt G s v)=true

def redCount (L : Fin n → Fin 3 → Bool) :=
  Nat.card {s : A G → Bool // cool G L s}

def num (L : Fin n → Fin 3 → Bool) :=
  Nat.card {c : V m → Fin 3 // c 0=0 ∧ proper c ∧ ∀ v : T G, L v.val (c (site G v.val))=true}

theorem site_zero (e : U G) (v : T G) : site G v.val e.val=0 := by
  have l' : G.l e.val≠v.val := fun h => e.property.1 (h.symm ▸ v.property)
  have r' : G.r e.val≠v.val := fun h => e.property.2 (h.symm ▸ v.property)
  simp [site,l',r']

def splitEdges : A G ⊕ U G ≃ Fin m :=
  ((Equiv.refl (A G)).sumCongr (Equiv.subtypeEquiv (Equiv.refl (Fin m)) (fun e => not_not.symm))).trans
    (Equiv.sumCompl (fun e => ¬inactive G e))

theorem split_l (e : A G) : splitEdges G (.inl e)=e.val := rfl
theorem split_r (e : U G) : splitEdges G (.inr e)=e.val := rfl

theorem color_reduce (s : Fin m → Bool) (v : T G) :
    expr s (site G v.val)=colorAt G (fun e => s e.val) v := by
  unfold expr dot colorAt
  rw [← (splitEdges G).sum_comp (fun e => sg (s e)*site G v.val e)]
  simp [Fintype.sum_sum_type,split_l,split_r,site_zero]

theorem num_reduce (L : Fin n → Fin 3 → Bool) :
    num G L = 2^(univ.filter (inactive G)).card * redCount G L := by
  let X := {s : Fin m → Bool // ∀ v : T G, L v.val (expr s (site G v.val))=true}
  let Y := {c : V m → Fin 3 // c 0=0 ∧ proper c ∧ ∀ v : T G, L v.val (c (site G v.val))=true}
  let f (s : X) : Y := ⟨expr s.val,(expr_good s.val).1,(expr_good s.val).2,s.property⟩
  have bij : Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (expr_inj (congrArg Subtype.val h))
    · intro c
      have eq := eq_expr c.property.1 c.property.2.1
      exact ⟨⟨_,fun v => by rw [eq]; exact c.property.2.2 v⟩,Subtype.ext eq⟩
  let E := (Equiv.arrowCongr (splitEdges G).symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow (A G) (U G) Bool)
  have h (s : Fin m → Bool) :
      (∀ v : T G, L v.val (expr s (site G v.val))=true) ↔ cool G L (E s).1 := by
    unfold cool
    simp_rw [color_reduce]
    rfl
  let S := Equiv.subtypeEquiv (p := fun s => ∀ v : T G, L v.val (expr s (site G v.val))=true)
    (q := fun p => cool G L p.1) E h
  let P := {s : A G → Bool // cool G L s} × (U G → Bool)
  let D : {p : (A G → Bool) × (U G → Bool) // cool G L p.1} ≃ P :=
    ⟨fun p => (⟨p.val.1,p.property⟩,p.val.2),fun p => ⟨(p.1.val,p.2),p.1.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [num,Nat.card_congr (Equiv.ofBijective f bij).symm,Nat.card_congr (S.trans D)]
  simp only [P,Nat.card_prod,Nat.card_eq_fintype_card (α := U G → Bool),
    Fintype.card_fun,Fintype.card_bool,redCount]
  rw [Fintype.card_subtype,mul_comm]

def value (s : T G → Fin 3) (v : Fin n) : Fin 3 :=
  if h : v∈G.P then s ⟨v,h⟩ else 0

def grad (s : T G → Fin 3) (e : Fin m) := value G s (G.l e)-value G s (G.r e)

theorem endpoint_sum (s : T G → Fin 3) (u : Fin n) :
    (∑ v : T G, if u=v.val then s v else 0)=value G s u := by
  by_cases h : u∈G.P
  · rw [value,dif_pos h]
    rw [Finset.sum_eq_single ⟨u,h⟩]
    · simp
    · intro v _ hv
      have he : u≠v.val := fun e => hv (Subtype.ext e.symm)
      simp [he]
    · simp
  · rw [value,dif_neg h]
    apply sum_eq_zero
    intro v _
    have he : u≠v.val := fun e => h (e.symm ▸ v.property)
    simp [he]

theorem grad_sum (s : T G → Fin 3) (e : Fin m) :
    (∑ v : T G, s v * site G v.val e)=grad G s e := by
  have eq (v : T G) : s v * site G v.val e =
      (if G.l e=v.val then s v else 0)-(if G.r e=v.val then s v else 0) := by
    by_cases hL : G.l e=v.val <;> by_cases hR : G.r e=v.val
    · exact (G.ne e (hL.trans hR.symm)).elim
    · simp [site,hL,hR]
    · have eq2 : (2 : Fin 3)=-1 := by decide
      simp [site,hL,hR,eq2]
    · simp [site,hL,hR]
  simp_rw [eq,sum_sub_distrib,endpoint_sum]
  rfl

theorem phase_sum {ι : Type} (S : Finset ι) (f : ι → Fin 3) :
    phase (∑ x∈S, f x)=∏ x∈S, phase (f x) := by
  induction S using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,phase_add,ih]

theorem character (s : T G → Fin 3) (a : A G → Bool) :
    (∏ v : T G, phase (s v*(-colorAt G a v))) =
      ∏ e : A G, phase (sg (a e)*(-grad G s e.val)) := by
  rw [← phase_sum,← phase_sum]
  congr 1
  have h (v : T G) :
      s v * -colorAt G a v = ∑ e : A G, sg (a e)*-(s v*site G v.val e.val) := by
    rw [colorAt,mul_neg,mul_sum,← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro e _
    rw [mul_neg]
    congr 1
    ac_rfl
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← grad_sum G s e.val,← Finset.sum_neg_distrib,mul_sum]

def admiss (s : T G → Fin 3) := ∀ e : A G, grad G s e.val≠0

theorem cast_count (L : Fin n → Fin 3 → Bool) :
    (redCount G L : K) = ∑ s : A G → Bool, ∏ v : T G, bit (L v.val (colorAt G s v)) := by
  simp_rw [prod_bits,mem_univ,true_implies]
  rw [redCount,Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_filter]
  simp only [sum_const, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
  have castEq {S T : Finset (A G → Bool)} (h : ∀ x, x∈S ↔ x∈T) :
      (S.card : K)=(T.card : K) := congrArg (fun S : Finset _ => (S.card : K)) (Finset.ext h)
  apply castEq
  intro s
  simp only [mem_filter,mem_univ,true_and,cool]
  have hf (p : (A G → Bool) → Prop) (dd : DecidablePred p) :
      s∈@Finset.filter _ p dd Finset.univ ↔ p s := by
    rw [@Finset.mem_filter _ p dd Finset.univ s]
    exact ⟨And.right,fun h => ⟨mem_univ _,h⟩⟩
  exact hf _ _

theorem filter_character (s : T G → Fin 3) :
    (∏ e : A G, if -grad G s e.val=0 then (0 : K) else 1) = if admiss G s then 1 else 0 := by
  by_cases h : admiss G s
  · rw [if_pos h]
    apply prod_eq_one
    intro e _
    exact if_neg (by simpa using h e)
  · rw [if_neg h]
    obtain ⟨e,he⟩ := not_forall.mp h
    apply prod_eq_zero (mem_univ e)
    simp [show grad G s e.val=0 by tauto]

theorem expansion (L : Fin n → Fin 3 → Bool) :
    (redCount G L : K)=∑ s : {s // admiss G s}, ∏ v : T G, coeff (L v.val) (s.val v) := by
  rw [cast_count]
  have he (a : A G → Bool) :
      (∏ v : T G, bit (L v.val (colorAt G a v))) =
        ∑ s : T G → Fin 3, ∏ v : T G, coeff (L v.val) (s v)*phase (s v*(-colorAt G a v)) := by
    conv_lhs =>
      arg 2
      intro v
      rw [invert (L v.val)]
    exact Fintype.prod_sum _
  simp_rw [he]
  simp_rw [prod_mul_distrib,character]
  rw [sum_comm]
  have combine (s : T G → Fin 3) :
      (∑ a : A G → Bool, ∏ e : A G, phase (sg (a e)*(-grad G s e.val))) =
        ∏ e : A G, ∑ z : Bool, phase (sg z*(-grad G s e.val)) :=
    (Fintype.prod_sum (fun (e : A G) (b : Bool) => phase (sg b*(-grad G s e.val)))).symm
  simp_rw [← mul_sum,combine,sign_sum,filter_character]
  let P := (univ : Finset (T G → Fin 3)).filter (admiss G)
  have equal : (∑ x∈P, ∏ v : T G, coeff (L v.val) (x v)) =
      ∑ x : {x // admiss G x}, ∏ v : T G, coeff (L v.val) (x.val v) :=
    Finset.sum_subtype P (fun x => by simp [P]) _
  rw [← equal]
  unfold P
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro s _
  split_ifs <;> simp_all

def twist (b : Bool) (t : Fin 3) := if b then -t else t
def twistSide (v : T G) (t : Fin 3) := twist (G.side v.val) t

theorem twist_inv (b : Bool) (x : Fin 3) : twist b (twist b x)=x := by cases b <;> simp [twist]
theorem twist_nz (b : Bool) (x : Fin 3) : twist b x≠0 ↔ x≠0 := by cases b <;> simp [twist]
theorem twist_mul (b : Bool) (x y : Fin 3) : twist b x*y=twist b (x*y) := by cases b <;> simp [twist]

theorem nonzero_val {s : T G → Fin 3} (h : admiss G s) (v : T G) : s v≠0 := by
  obtain ⟨e,he|he⟩ := G.exits v.val v.property
  · have ac : ¬inactive G e := fun k => k.1 (he.1.symm ▸ v.property)
    have ge := h ⟨e,ac⟩
    simpa [grad,value,he.1,he.2,v.property] using ge
  · have ac : ¬inactive G e := fun k => k.2 (he.1.symm ▸ v.property)
    have ge := h ⟨e,ac⟩
    simpa [grad,value,he.1,he.2,v.property] using ge

theorem opposite {s : T G → Fin 3} (h : admiss G s) {v y : T G} (hv : adj G v y) :
    s v=-(s y) := by
  have unequal : s v≠s y := by
    obtain ⟨e,he|he⟩ := hv
    · have ac : ¬inactive G e := fun k => k.1 (he.1.symm ▸ v.property)
      have ge := h ⟨e,ac⟩
      simpa [grad,value,he.1,he.2,v.property,y.property,sub_ne_zero] using ge
    · have ac : ¬inactive G e := fun k => k.2 (he.1.symm ▸ v.property)
      have ge := h ⟨e,ac⟩
      simpa [grad,value,he.1,he.2,v.property,y.property,sub_ne_zero,ne_comm] using ge
  have h₀ : ∀ a b : Fin 3, a≠0 → b≠0 → a≠b → a=-b := by decide
  exact h₀ _ _ (nonzero_val G h _) (nonzero_val G h _) unequal

theorem sameTwist {s : T G → Fin 3} (h : admiss G s) {v y : T G} (hv : reach G v y) :
    twistSide G v (s v)=twistSide G y (s y) := by
  induction hv with
  | refl => rfl
  | @tail x y _ he ih =>
    rw [ih,opposite G h he]
    have sb : G.side x.val≠G.side y.val := by
      obtain ⟨e,he|he⟩ := he
      · simpa [he.1,he.2] using G.bip e (he.1.symm ▸ x.property) (he.2.symm ▸ y.property)
      · simpa [he.1,he.2,ne_comm] using G.bip e (he.2.symm ▸ y.property) (he.1.symm ▸ x.property)
    cases hX : G.side x.val <;> cases hY : G.side y.val <;> simp_all [twistSide,twist]

def recover (b : Cp G → Bool) (v : T G) := twistSide G v (sg (b (comp G v)))

theorem recover_adm (b : Cp G → Bool) : admiss G (recover G b) := by
  have nz (v : T G) : recover G b v≠0 := by
    unfold recover twistSide
    rw [twist_nz]
    cases b (comp G v) <;> decide
  intro e
  have h : G.l e.val∈G.P ∨ G.r e.val∈G.P := by
    by_contra! hn
    exact e.property hn
  rcases h with hL|hR
  · by_cases hR : G.r e.val∈G.P
    · let v : T G := ⟨G.l e.val,hL⟩
      let y : T G := ⟨G.r e.val,hR⟩
      have ce : comp G v=comp G y := (same_comp G).mpr
        (Relation.ReflTransGen.single ⟨e.val,Or.inl ⟨rfl,rfl⟩⟩)
      have sd : G.side v.val≠G.side y.val := G.bip e.val hL hR
      simp only [grad,value,dif_pos hL,dif_pos hR,sub_ne_zero]
      change recover G b v≠recover G b y
      unfold recover twistSide
      rw [ce]
      cases hs : G.side v.val <;> cases ht : G.side y.val <;>
        cases hb : b (comp G y) <;> simp_all [twist,sg] <;> decide
    · simpa [grad,value,hL,hR] using nz ⟨G.l e.val,hL⟩
  · by_cases hL : G.l e.val∈G.P
    · have he : ∃ v : T G, v.val=G.l e.val := ⟨⟨_,hL⟩,rfl⟩
      let v : T G := ⟨G.l e.val,hL⟩
      let y : T G := ⟨G.r e.val,hR⟩
      have ce : comp G v=comp G y := (same_comp G).mpr
        (Relation.ReflTransGen.single ⟨e.val,Or.inl ⟨rfl,rfl⟩⟩)
      have sd : G.side v.val≠G.side y.val := G.bip e.val hL hR
      simp only [grad,value,dif_pos hL,dif_pos hR,sub_ne_zero]
      change recover G b v≠recover G b y
      unfold recover twistSide
      rw [ce]
      cases hs : G.side v.val <;> cases ht : G.side y.val <;>
        cases hb : b (comp G y) <;> simp_all [twist,sg] <;> decide
    · simpa [grad,value,hL,hR] using nz ⟨G.r e.val,hR⟩

def coeff_args :
    (Cp G → Bool) ≃ {s : T G → Fin 3 // admiss G s} := by
  let pack (b : Cp G → Bool) : {s : T G → Fin 3 // admiss G s} := ⟨recover G b,recover_adm G b⟩
  apply Equiv.ofBijective pack
  constructor
  · intro b d h
    funext c
    refine Quotient.inductionOn c ?_
    intro v
    have he := congrFun (congrArg Subtype.val h) v
    change twistSide G v (sg (b (comp G v)))=twistSide G v (sg (d (comp G v))) at he
    unfold twistSide at he
    have hf := congrArg (twist (G.side v.val)) he
    simp only [twist_inv] at hf
    cases h₁ : b (comp G v) <;> cases h₂ : d (comp G v) <;> simp_all [sg,comp]
  · intro t
    let f (v : T G) := decide (twistSide G v (t.val v)=1)
    let b : Cp G → Bool := Quotient.lift f (fun u v h => by
      have e := sameTwist G t.property h
      simp [f,e])
    refine ⟨b,Subtype.ext (funext (fun v => ?_))⟩
    change twistSide G v (sg (f v))=t.val v
    have hn : twistSide G v (t.val v)≠0 := (twist_nz _ _).mpr (nonzero_val G t.property v)
    have eq : ∀ t : Fin 3, t≠0 → sg (decide (t=1))=t := by
      intro t
      fin_cases t <;> decide
    change twist (G.side v.val) (sg (decide (twist (G.side v.val) (t.val v)=1))) = _
    have hn' : twist (G.side v.val) (t.val v)≠0 := hn
    rw [eq _ hn',twist_inv]

def prodBits : List (Bool × Bool) → Bool × Bool
  | [] => (true,false)
  | x::xs => mulBits x (prodBits xs)

theorem prodBits_enc (xs : List (Bool × Bool)) : enc (prodBits xs)=(xs.map enc).prod := by
  induction xs with
  | nil => simp [prodBits,enc,bit]
  | cons x xs ih => simp [prodBits,mul_enc,ih]

def groupBits (L : Fin n → Fin 3 → Bool) (c : Cp G) :=
  prodBits ((block G c).toList.map (fun v => listBits (L v.val) (G.side v.val)))

def outcome (L : Fin n → Fin 3 → Bool) :=
  (univ : Finset (Cp G)).toList.all (fun c => (groupBits G L c).2)

def productCoeff (L : Fin n → Fin 3 → Bool) (c : Cp G) (q : Fin 3) :=
  ∏ v∈block G c, coeff (L v.val) (twistSide G v q)

theorem local_bits (L : Fin n → Fin 3 → Bool) (v : T G) :
    coeff (L v.val) (twistSide G v 1)=enc (listBits (L v.val) (G.side v.val)) := by
  cases h : G.side v.val
  · simpa only [twistSide,twist,h,if_neg (by decide : false≠true)] using coeff_one (L v.val)
  · rw [show twistSide G v 1=2 by simp [twistSide,twist,h,show -(1 : Fin 3)=2 by decide]]
    exact coeff_two _

theorem local_other (L : Fin n → Fin 3 → Bool) (v : T G) :
    coeff (L v.val) (twistSide G v 2)=(coeff (L v.val) (twistSide G v 1))^2 := by
  rw [local_bits G L v]
  cases h : G.side v.val
  · simp only [twistSide,twist,h,if_neg (by decide : false≠true),coeff_two]
    exact swap_lists (L v.val) false
  · rw [show twistSide G v 2=1 by simp [twistSide,twist,h,show -(2 : Fin 3)=1 by decide],coeff_one]
    exact swap_lists (L v.val) true

theorem group_enc (L : Fin n → Fin 3 → Bool) (c : Cp G) :
    enc (groupBits G L c)=productCoeff G L c 1 := by
  unfold groupBits productCoeff
  rw [prodBits_enc,List.map_map,Finset.prod_map_toList]
  exact Finset.prod_congr rfl (fun v _ => (local_bits G L v).symm)

theorem group_sq (L : Fin n → Fin 3 → Bool) (c : Cp G) :
    productCoeff G L c 2=(productCoeff G L c 1)^2 := by
  unfold productCoeff
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun v _ => local_other G L v)

theorem group_trace (L : Fin n → Fin 3 → Bool) (c : Cp G) :
    productCoeff G L c 1 + productCoeff G L c 2=bit (groupBits G L c).2 := by
  rw [group_sq,← group_enc,enc_trace]

theorem partition (L : Fin n → Fin 3 → Bool) (b : Cp G → Bool) :
    (∏ v : T G, coeff (L v.val) (recover G b v)) =
      ∏ c : Cp G, productCoeff G L c (sg (b c)) := by
  rw [← Finset.prod_fiberwise (univ : Finset (T G)) (comp G)]
  apply prod_congr rfl
  intro c _
  unfold productCoeff block
  apply prod_congr rfl
  intro v hv
  have e := (mem_filter.mp hv).2
  simp only [recover,e]

theorem outcome_cast (L : Fin n → Fin 3 → Bool) :
    (redCount G L : K)=bit (outcome G L) := by
  rw [expansion,← (coeff_args G).sum_comp _]
  change (∑ b : Cp G → Bool, ∏ v : T G, coeff (L v.val) (recover G b v)) = _
  simp_rw [partition]
  rw [←Fintype.prod_sum (fun (c : Cp G) (z : Bool) => productCoeff G L c (sg z))]
  have hsum (c : Cp G) : (∑ z : Bool, productCoeff G L c (sg z)) = bit (groupBits G L c).2 := by
    rw [Fintype.sum_bool,show sg true=1 by decide,show sg false=2 by decide,group_trace]
  simp_rw [hsum,prod_bits]
  unfold outcome
  by_cases h : ∀ c : Cp G, (groupBits G L c).2=true
  · have he : ((univ : Finset (Cp G)).toList.all (fun c => (groupBits G L c).2)) = true := by
      exact List.all_eq_true.mpr (fun c _ => h c)
    simp [he,h,bit]
  · have he : ((univ : Finset (Cp G)).toList.all (fun c => (groupBits G L c).2)) = false := by
      apply Bool.eq_false_iff.mpr
      intro a
      exact h (fun c => (List.all_eq_true.mp a) c (by simp))
    simp [he,h,bit]

theorem comp_flag (L : Fin n → Fin 3 → Bool) (c : Cp G)
    (q : T G → Fin 3) (h : ∀ v, marked (L v.val) (q v)) :
    (groupBits G L c).2=true ↔ (∑ v∈block G c, twistSide G v (q v))≠0 := by
  let z := ∑ v∈block G c, twistSide G v (q v)
  have hc : productCoeff G L c 1=phase z := by
    unfold productCoeff z
    rw [phase_sum]
    apply prod_congr rfl
    intro v _
    have he : twistSide G v 1≠0 := (twist_nz _ _).mpr (by decide)
    rw [marked_coeff _ _ _ he (h v)]
    unfold twistSide
    simp only [twist_mul,one_mul]
  have ht := group_trace G L c
  rw [group_sq,hc,trace_phase] at ht
  by_cases hz : z=0
  · have e : (groupBits G L c).2=false := bit_inj (ht.symm.trans (by simp [hz,bit]))
    simp [e,hz,z] at *
  · have e : (groupBits G L c).2=true := bit_inj (ht.symm.trans (by simp [hz,bit]))
    exact ⟨fun _ => hz,fun _ => e⟩

theorem zero_flag (L : Fin n → Fin 3 → Bool) (v : T G)
    (h : ∃ b : Bool, ∀ q, L v.val q=b) :
    (groupBits G L (comp G v)).2=false := by
  have hm : v∈block G (comp G v) := by simp [block]
  have zero : productCoeff G L (comp G v) 1=0 :=
    prod_eq_zero hm (uniform_zero _ _ ((twist_nz _ _).mpr (by decide)) h)
  have ht := group_trace G L (comp G v)
  rw [group_sq,zero,zero_pow (by decide),zero_add] at ht
  exact bit_inj (ht.symm.trans (by simp [bit]))

theorem reach_block (v : T G) (D : DecidablePred (reach G v)) :
    @Finset.filter (T G) (reach G v) D univ=block G (comp G v) := by
  ext x
  simp only [block,mem_filter,mem_univ,true_and,same_comp]
  exact ⟨fun h => reach_symm G h,fun h => reach_symm G h⟩

theorem outcome_iff (L : Fin n → Fin 3 → Bool) :
    outcome G L=true ↔ ∃ q : T G → Fin 3, (∀ v, marked (L v.val) (q v)) ∧
      ∀ v : T G, (∑ y∈univ.filter (reach G v), twistSide G y (q y))≠0 := by
  constructor
  · intro h
    have bits (c : Cp G) : (groupBits G L c).2=true := (List.all_eq_true.mp h) c (by simp)
    have each (v : T G) : ∃ q, marked (L v.val) q :=
      (list_classify _).resolve_left (fun he => by
        have b := bits (comp G v)
        rw [zero_flag G L v he] at b
        exact Bool.false_ne_true b)
    choose q hq using each
    exact ⟨q,hq,fun v => by rw [reach_block]; exact (comp_flag G L _ q hq).mp (bits _)⟩
  · rintro ⟨q,hq,hn⟩
    apply List.all_eq_true.mpr
    intro c _
    refine Quotient.inductionOn c (fun v => ?_)
    have h := hn v
    rw [reach_block] at h
    exact (comp_flag G L _ q hq).mpr h

end Graph

section Circuits

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)

variable {n m : Nat}
abbrev Label (n : Nat) := Fin n → Fin 3 → Bool

def packet (L : Label n) := (List.ofFn (fun v => List.ofFn (L v))).flatten ++ [false,true]

theorem block_get (ss : List (List Bool)) (h : ∀ a∈ss, a.length=3)
    (i : Nat) (j : Fin 3) (hi : i<ss.length) :
    ss.flatten.getD (3*i+j.val) false = (ss.getD i []).getD j.val false := by
  induction ss generalizing i with
  | nil => simp at hi
  | cons a ss ih =>
    have ha := h a (by simp)
    have ht := fun b hb => h b (List.mem_cons_of_mem _ hb)
    cases i with
    | zero => simp [List.getD_eq_getElem?_getD,List.getElem?_append_left,ha,j.isLt]
    | succ i =>
      have he : 3*(i+1)+j.val-a.length=3*i+j.val := by omega
      have hl : a.length ≤ 3*(i+1)+j.val := by omega
      have h' : i<ss.length := by simpa using hi
      simpa [List.getD_eq_getElem?_getD,List.getElem?_append_right,hl,he] using ih ht i h'

theorem block_len (ss : List (List Bool)) (h : ∀ a∈ss, a.length=3) :
    ss.flatten.length=3*ss.length := by
  induction ss with
  | nil => simp
  | cons a ss ih =>
    have ha := h a (by simp)
    have ht := fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp [ha,ih ht,Nat.mul_succ,Nat.add_comm]

theorem rawLen (L : Label n) : (List.ofFn (fun v => List.ofFn (L v))).flatten.length=3*n := by
  let ss := List.ofFn (fun v => List.ofFn (L v))
  have hs : ∀ x∈ss, x.length=3 := by
    simp only [ss,List.mem_ofFn]
    rintro x ⟨p,rfl⟩
    simp
  exact (block_len ss hs).trans (by simp only [ss,List.length_ofFn])

theorem packet_len (L : Label n) : (packet L).length=3*n+2 := by
  simp only [packet,List.length_append,rawLen,List.length_cons,List.length_nil]

theorem packet_at (L : Label n) (v : Fin n) (j : Fin 3) :
    (packet L).getD (3*v.val+j.val) false=L v j := by
  let ss := List.ofFn (fun v => List.ofFn (L v))
  have h : ∀ x∈ss, x.length=3 := by
    simp only [ss,List.mem_ofFn]
    rintro x ⟨i,rfl⟩
    simp
  have hl : 3*v.val+j.val<ss.flatten.length := by
    have hv := v.isLt
    have hj := j.isLt
    rw [rawLen L]
    omega
  have hv : v.val<ss.length := by simpa [ss] using v.isLt
  change (ss.flatten++[false,true]).getD _ false=_
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hl,←List.getD_eq_getElem?_getD,block_get ss h _ _ hv]
  simp only [ss,List.getD_eq_getElem?_getD,List.getElem?_ofFn,v.isLt,j.isLt,dif_pos,Option.getD_some]

theorem packet_consts (L : Label n) :
    (packet L).getD (3*n) false=false ∧ (packet L).getD (3*n+1) false=true := by
  let ss := List.ofFn (fun v => List.ofFn (L v))
  have h : ss.flatten.length=3*n := rawLen L
  change (ss.flatten++[false,true]).getD (3*n) false=false ∧
    (ss.flatten++[false,true]).getD (3*n+1) false=true
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right,h]

structure Stage (n : Nat) where
  gs : List Gate
  back : ReadsBack (3*n+2) ⟨gs,0⟩
  fan : FanInTwo ⟨gs,0⟩

def Stage.len (S : Stage n) := S.gs.length
def Stage.cap (S : Stage n) := 3*n+2+S.len
def exec (G : List Gate) (w : List Bool) : List Bool := (Circuit.mk G 0).wires w
def wAt (S : Stage n) (L : Label n) (i : Nat) := (exec S.gs (packet L)).getD i false
def Holds (S : Stage n) (i : Nat) (value : Label n → Bool) :=
  i<S.cap ∧ ∀ L, wAt S L i=value L

structure Grow (S U : Stage n) (g : Nat) : Prop where
  suffix : ∃ R : List Gate, U.gs=S.gs++R
  count : U.len≤S.len+g

theorem grow_refl (S : Stage n) : Grow S S 0 := ⟨⟨[],by simp⟩,by simp⟩
theorem grow_join {S T U : Stage n} {x y : Nat} (h : Grow S T x) (k : Grow T U y) : Grow S U (x+y) := by
  obtain ⟨a,ha⟩ := h.suffix
  obtain ⟨b,hb⟩ := k.suffix
  exact ⟨⟨a++b,by simp [ha,hb,List.append_assoc]⟩,by have h₀ := h.count; have h₁ := k.count; omega⟩

theorem grow_more {S T : Stage n} {x y : Nat} (h : Grow S T x) (k : x≤y) : Grow S T y :=
  ⟨h.suffix, h.count.trans (Nat.add_le_add_left k _)⟩

theorem exec_cat (G R : List Gate) (w : List Bool) : exec (G++R) w=exec R (exec G w) := by
  simp [exec,Circuit.wires,List.foldl_append]

theorem exec_len (G : List Gate) (w : List Bool) :
    (exec G w).length=w.length+G.length := by
  induction G using List.reverseRecOn with
  | nil => simp [exec,Circuit.wires]
  | append_singleton G g ih =>
    rw [exec_cat]
    change (exec G w++[_]).length=w.length+(G++[g]).length
    simp only [List.length_append,List.length_cons,List.length_nil,ih,Nat.add_assoc]

theorem exec_prefix (G : List Gate) (w : List Bool) {i : Nat} (hi : i<w.length) :
    (exec G w).getD i false=w.getD i false := by
  induction G using List.reverseRecOn with
  | nil => rfl
  | append_singleton G g ih =>
    rw [exec_cat]
    change (exec G w ++ [_]).getD i false=_
    rw [List.getD_append _ _ _ _ (by rw [exec_len]; omega),ih]

theorem holds_keep {S U : Stage n} {j g : Nat} {p : Label n → Bool}
    (h : Holds S j p) (m : Grow S U g) : Holds U j p := by
  obtain ⟨R,hr⟩ := m.suffix
  constructor
  · have hh := h.1
    unfold Stage.cap Stage.len at *
    simp [hr]
    omega
  · intro L
    change (exec U.gs (packet L)).getD j false=_
    rw [hr,exec_cat,exec_prefix _ _ (by rw [exec_len,packet_len]; exact h.1)]
    exact h.2 L

theorem hold_input (S : Stage n) (i : Nat) (h : i<3*n+2) :
    Holds S i (fun L => (packet L).getD i false) :=
  ⟨by unfold Stage.cap; omega,fun L => exec_prefix _ _ (by rwa [packet_len])⟩

theorem hold_eq {S : Stage n} {i : Nat} {p q : Label n → Bool}
    (h : Holds S i p) (e : ∀ L, p L=q L) : Holds S i q :=
  ⟨h.1,fun L => (h.2 L).trans (e L)⟩

theorem read_extend (S : Stage n) (g : Gate) (h : ∀ j∈g.inputs, j<S.cap) :
    ReadsBack (3*n+2) ⟨S.gs++[g],0⟩ := by
  intro j hj i hi
  change i∈((S.gs++[g]).getD j ⟨.or,[]⟩).inputs at hi
  by_cases hJ : j<S.len
  · apply S.back j hJ i
    change i∈(S.gs.getD j ⟨.or,[]⟩).inputs
    rwa [List.getD_append _ _ _ _ hJ] at hi
  · have hj' : j<S.len+1 := by simpa only [Stage.len,List.length_append,List.length_cons,List.length_nil] using hj
    have he : j=S.len := by omega
    subst j
    change i∈((S.gs++[g]).getD S.gs.length ⟨.or,[]⟩).inputs at hi
    rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self] at hi
    exact h _ hi

theorem emit (S : Stage n) (g : Gate)
    (fit : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (h : ∀ j∈g.inputs, j<S.cap) :
    ∃ U : Stage n, Grow S U 1 ∧ Holds U S.cap (fun L => g.op.eval (g.inputs.map (wAt S L))) := by
  let U : Stage n := ⟨S.gs++[g],read_extend S g h,by
    intro q hq
    rcases List.mem_append.mp hq with h'|h'
    · exact S.fan q h'
    · simp only [List.mem_singleton] at h'
      subst q
      exact fit⟩
  refine ⟨U,⟨⟨[g],rfl⟩,by simp [U,Stage.len]⟩,?_⟩
  refine ⟨by simp [U,Stage.cap,Stage.len],?_⟩
  intro L
  have lh : (exec S.gs (packet L)).length=S.cap := by simp [exec_len,packet_len,Stage.cap,Stage.len]
  change (exec (S.gs++[g]) (packet L)).getD S.cap false=_
  rw [exec_cat,←lh]
  change (exec S.gs (packet L)++[_]).getD (exec S.gs (packet L)).length false=_
  rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
  rfl

theorem emit2 (S : Stage n) (b : Bool) {x y : Nat} {p q : Label n → Bool}
    (h : Holds S x p) (h' : Holds S y q) :
    ∃ (U : Stage n) (z : Nat), Grow S U 1 ∧
      Holds U z (fun L => if b then p L && q L else p L || q L) := by
  let g : Gate := ⟨if b then .and else .or,[x,y]⟩
  have fit : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2 := by
    cases b <;> simp [g]
  obtain ⟨U,e,hU⟩ := emit S g fit (by
    intro a ha
    simp only [g,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact h.1
    · exact h'.1)
  refine ⟨U,S.cap,e,hold_eq hU (fun L => ?_)⟩
  cases b <;> simp [g,GateOp.eval,h.2 L,h'.2 L]

theorem emitNot (S : Stage n) {x : Nat} {p : Label n → Bool} (h : Holds S x p) :
    ∃ (U : Stage n) (z : Nat), Grow S U 1 ∧ Holds U z (fun L => !(p L)) := by
  let g : Gate := ⟨.not,[x]⟩
  have fit : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2 := by simp [g]
  obtain ⟨U,e,hU⟩ := emit S g fit (fun j hj => by simpa [g,show j=x from List.mem_singleton.mp hj] using h.1)
  exact ⟨U,S.cap,e,hold_eq hU (fun L => by simp [g,GateOp.eval,h.2 L])⟩

theorem emitXor (S : Stage n) {x y : Nat} {p q : Label n → Bool}
    (h : Holds S x p) (k : Holds S y q) :
    ∃ (U : Stage n) (z : Nat), Grow S U 4 ∧ Holds U z (fun L => Bool.xor (p L) (q L)) := by
  obtain ⟨A,a,Ae,Ha⟩ := emit2 S false h k
  obtain ⟨B,b,Be,Hb⟩ := emit2 A true (holds_keep h Ae) (holds_keep k Ae)
  obtain ⟨C,c,Ce,Hc⟩ := emitNot B Hb
  obtain ⟨D,d,De,Hd⟩ := emit2 C true (holds_keep Ha (grow_join Be Ce)) Hc
  refine ⟨D,d,grow_join (grow_join (grow_join Ae Be) Ce) De,hold_eq Hd (fun L => ?_)⟩
  cases p L <;> cases q L <;> decide

def HoldsPair (S : Stage n) (p : Nat × Nat) (f : Label n → Bool × Bool) :=
  Holds S p.1 (fun L => (f L).1) ∧ Holds S p.2 (fun L => (f L).2)

theorem pair_keep {S T : Stage n} {p : Nat × Nat} {f : Label n → Bool × Bool} {g : Nat}
    (h : HoldsPair S p f) (e : Grow S T g) : HoldsPair T p f :=
  ⟨holds_keep h.1 e,holds_keep h.2 e⟩

theorem emitMul (S : Stage n) {x y : Nat × Nat} {p q : Label n → Bool × Bool}
    (hp : HoldsPair S x p) (hq : HoldsPair S y q) :
    ∃ (U : Stage n) (z : Nat × Nat), Grow S U 16 ∧
      HoldsPair U z (fun L => mulBits (p L) (q L)) := by
  obtain ⟨A,a,Ae,ha⟩ := emit2 S true hp.1 hq.1
  obtain ⟨B,b,Be,hb⟩ := emit2 A true (holds_keep hp.2 Ae) (holds_keep hq.2 Ae)
  have SB := grow_join Ae Be
  obtain ⟨C,c,Ce,hc⟩ := emit2 B true (holds_keep hp.1 SB) (holds_keep hq.2 SB)
  have SC := grow_join SB Ce
  obtain ⟨D,d,De,hd⟩ := emit2 C true (holds_keep hp.2 SC) (holds_keep hq.1 SC)
  have BD := grow_join Ce De
  obtain ⟨E,e,Ee,he⟩ := emitXor D (holds_keep ha (grow_join Be BD)) (holds_keep hb BD)
  obtain ⟨F,f,Fe,hf⟩ := emitXor E (holds_keep hc (grow_join De Ee)) (holds_keep hd Ee)
  obtain ⟨U,u,Ue,hu⟩ := emitXor F hf (holds_keep hb (grow_join (grow_join BD Ee) Fe))
  exact ⟨U,(e,u),grow_join (grow_join (grow_join (grow_join SB BD) Ee) Fe) Ue,
    holds_keep he (grow_join Fe Ue),hu⟩

theorem pinBit (S : Stage n) (v : Fin n) (j : Fin 3) :
    Holds S (3*v.val+j.val) (fun L => L v j) := by
  have h : 3*v.val+j.val<3*n+2 := by have hv := v.isLt; have hj := j.isLt; omega
  exact hold_eq (hold_input S _ h) (fun L => packet_at L v j)

theorem emitList (S : Stage n) (v : Fin n) (b : Bool) :
    ∃ (U : Stage n) (z : Nat × Nat), Grow S U 8 ∧
      HoldsPair U z (fun L => listBits (L v) b) := by
  obtain ⟨A,a,Ae,ha⟩ := emitXor S (pinBit S v 0) (pinBit S v (if b then 1 else 2))
  obtain ⟨U,u,Ue,hu⟩ := emitXor A (holds_keep (pinBit S v 1) Ae) (holds_keep (pinBit S v 2) Ae)
  exact ⟨U,(a,u),grow_join Ae Ue,holds_keep ha Ue,hu⟩

theorem emitGroup (G : Graph n m) (xs : List (T G)) (S : Stage n) (hne : xs≠[]) :
    ∃ (U : Stage n) (z : Nat × Nat), Grow S U (24*xs.length-16) ∧
      HoldsPair U z (fun L => prodBits (xs.map fun v => listBits (L v.val) (G.side v.val))) := by
  induction xs generalizing S with
  | nil => contradiction
  | cons v xs ih =>
    by_cases hem : xs=[]
    · subst xs
      obtain ⟨U,z,e,h⟩ := emitList S v.val (G.side v.val)
      have eq (p : Bool × Bool) : mulBits p (true,false)=p := by obtain ⟨a,b⟩ := p; cases a <;> cases b <;> decide
      exact ⟨U,z,e,by simpa only [List.map_cons,List.map_nil,prodBits,eq] using h⟩
    · obtain ⟨A,a,Ae,ha⟩ := ih S hem
      obtain ⟨B,b,Be,hb⟩ := emitList A v.val (G.side v.val)
      obtain ⟨U,u,Ue,hu⟩ := emitMul B hb (pair_keep ha Be)
      refine ⟨U,u,grow_more (grow_join (grow_join Ae Be) Ue) ?_,hu⟩
      have lp : 0<xs.length := List.length_pos_iff.mpr hem
      simp only [List.length_cons]
      omega

theorem block_nonempty (G : Graph n m) (c : Cp G) : (block G c).Nonempty := by
  refine Quotient.inductionOn c (fun v => ?_)
  refine ⟨v,?_⟩
  exact mem_filter.mpr ⟨mem_univ _,rfl⟩

theorem emitAll (G : Graph n m) (cs : List (Cp G)) (S : Stage n) :
    ∃ (U : Stage n) (z : Nat), Grow S U (24*(cs.map fun c => (block G c).card).sum) ∧
      Holds U z (fun L => cs.all fun c => (groupBits G L c).2) := by
  induction cs generalizing S with
  | nil =>
    refine ⟨S,3*n+1,grow_refl _,hold_eq (hold_input S _ (by omega)) ?_⟩
    exact fun L => (packet_consts L).2
  | cons c cs ih =>
    have h : (block G c).toList≠[] := by
      obtain ⟨v,hv⟩ := block_nonempty G c
      intro he
      have hp : v∈(block G c).toList := by simpa
      simp [he] at hp
    obtain ⟨A,a,Ae,ha⟩ := emitGroup G (block G c).toList S h
    obtain ⟨B,b,Be,hb⟩ := ih A
    obtain ⟨U,u,Ue,hu⟩ := emit2 B true (holds_keep ha.2 Be) hb
    refine ⟨U,u,grow_more (grow_join (grow_join Ae Be) Ue) ?_,hu⟩
    have hpos := card_pos.mpr (block_nonempty G c)
    simp only [List.map_cons,List.sum_cons,Finset.length_toList]
    omega

theorem block_sizes (G : Graph n m) :
    ((univ : Finset (Cp G)).toList.map (fun c => (block G c).card)).sum=G.P.card := by
  rw [Finset.sum_map_toList]
  have he := Finset.sum_fiberwise (univ : Finset (T G)) (comp G) (fun _ => (1 : Nat))
  simpa [block,Fintype.card_coe] using he

def initial (n : Nat) : Stage n := ⟨[],by simp [ReadsBack],by simp [FanInTwo]⟩

theorem circuit (G : Graph n m) : ∃ C : Circuit,
    FanInTwo C ∧ ReadsBack (3*n+2) C ∧ C.output<3*n+2+C.size ∧ C.size≤24*G.P.card ∧
    ∀ L, C.eval (packet L)=outcome G L := by
  obtain ⟨U,k,e,h⟩ := emitAll G (univ : Finset (Cp G)).toList (initial n)
  refine ⟨⟨U.gs,k⟩,U.fan,U.back,h.1,?_,h.2⟩
  have hE := e.count
  rw [block_sizes] at hE
  simpa [initial,Stage.len,Circuit.size] using hE

end Circuits

end

theorem update_irrel {α β : Type} (d₁ d₂ : DecidableEq α) (f : α → β) (x : α) (v : β) :
    @Function.update α (fun _ => β) d₁ f x v=@Function.update α (fun _ => β) d₂ f x v := by
  rw [Subsingleton.elim d₁ d₂]

theorem decide_irrel (p : Prop) (d₁ d₂ : Decidable p) : @decide p d₁=@decide p d₂ := by
  rw [Subsingleton.elim d₁ d₂]

end PEqualNP.Outside.L_lib_1785_aux

theorem PEqualNP.Outside.L_lib_1785 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (n m : Nat) (l r : Fin m → Fin n) (P : Finset (Fin n)) (side : Fin n → Bool),
  (∀ e, l e ≠ r e) →
  (∀ e, l e ∈ P → r e ∈ P → side (l e) ≠ side (r e)) →
  (∀ v ∈ P, ∃ e, (l e = v ∧ r e ∉ P) ∨ (r e = v ∧ l e ∉ P)) →
  let T := {v : Fin n // v ∈ P}
  let adj := fun v w : T => ∃ e, (l e = v.val ∧ r e = w.val) ∨ (r e = v.val ∧ l e = w.val)
  let reach := Relation.ReflTransGen adj
  let u := (Finset.univ.filter (fun e => l e ∉ P ∧ r e ∉ P)).card
  let V := Fin m → Fin 3
  let site := fun (v : Fin n) e => if l e = v then (1 : Fin 3) else if r e = v then 2 else 0
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (3*n+2) C ∧
    C.output < 3*n+2+C.size ∧ C.size ≤ 24*P.card ∧
    ∀ L : Fin n → Fin 3 → Bool,
      let num := Nat.card {c : V → Fin 3 // c 0 = 0 ∧
        (∀ x j, c x ≠ c (Function.update x j (x j+1))) ∧
        ∀ v : T, L v.val (c (site v.val)) = true}
      let bits := (List.ofFn (fun v => List.ofFn (L v))).flatten ++ [false, true]
      2^u ∣ num ∧ C.eval bits = decide ((num / 2^u) % 2 = 1) ∧
        (C.eval bits = true ↔ ∃ q : T → Fin 3,
          (∀ v, (∀ z, L v.val z = decide (z = q v)) ∨ (∀ z, L v.val z = decide (z ≠ q v))) ∧
          ∀ v : T, (∑ w ∈ Finset.univ.filter (reach v),
            if side w.val then -(q w) else q w) ≠ 0) := by
  intro n m l r P side ne bip exits T adj reach u V site
  classical
  let G : PEqualNP.Outside.L_lib_1785_aux.Graph n m := ⟨l,r,P,side,ne,bip,exits⟩
  have sEq (v : Fin n) : site v = PEqualNP.Outside.L_lib_1785_aux.site G v := by
    funext e
    unfold site PEqualNP.Outside.L_lib_1785_aux.site
    simp only [G]
    by_cases h : l e=v <;> by_cases hr : r e=v <;> simp [h,hr]
  have uEq : u = (Finset.univ.filter (PEqualNP.Outside.L_lib_1785_aux.inactive G)).card := by
    unfold u
    apply congrArg Finset.card
    ext e
    simp only [Finset.mem_filter,PEqualNP.Outside.L_lib_1785_aux.inactive,G]
  obtain ⟨C,hC,hR,hO,hS,hF⟩ := PEqualNP.Outside.L_lib_1785_aux.circuit G
  refine ⟨C,hC,hR,hO,hS,?_⟩
  intro L num bits
  have numEq : num=PEqualNP.Outside.L_lib_1785_aux.num G L := by
    unfold num PEqualNP.Outside.L_lib_1785_aux.num
    apply Nat.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro c
    change _ ↔ c 0=0 ∧ PEqualNP.Outside.L_lib_1785_aux.proper c ∧ _
    unfold PEqualNP.Outside.L_lib_1785_aux.proper PEqualNP.Outside.L_lib_1785_aux.nxt
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · apply forall_congr'
      intro x
      apply forall_congr'
      intro j
      exact (congrArg (fun y => c x≠c y) (PEqualNP.Outside.L_lib_1785_aux.update_irrel _ _ x j (x j+1))).to_iff
    · simp only [sEq,Equiv.refl_apply]
      rfl
  have factor : num = 2^u * PEqualNP.Outside.L_lib_1785_aux.redCount G L := by
    rw [numEq,PEqualNP.Outside.L_lib_1785_aux.num_reduce,uEq]
  have reduce : num/2^u = PEqualNP.Outside.L_lib_1785_aux.redCount G L := by
    rw [factor,Nat.mul_comm]
    exact Nat.mul_div_cancel _ (pow_pos (by decide) _)
  have run : C.eval bits=PEqualNP.Outside.L_lib_1785_aux.outcome G L := hF L
  have parity := PEqualNP.Outside.L_lib_1785_aux.bit_inj
    ((PEqualNP.Outside.L_lib_1785_aux.outcome_cast G L).symm.trans
      (PEqualNP.Outside.L_lib_1785_aux.nat_parity (PEqualNP.Outside.L_lib_1785_aux.redCount G L)))
  refine ⟨⟨_,factor⟩,by
    rw [run,reduce]
    exact parity.trans (PEqualNP.Outside.L_lib_1785_aux.decide_irrel _ _ _),?_⟩
  rw [run,PEqualNP.Outside.L_lib_1785_aux.outcome_iff]
  apply exists_congr
  intro q
  apply and_congr
  · apply forall_congr'
    intro v
    unfold PEqualNP.Outside.L_lib_1785_aux.marked
    apply or_congr
    all_goals
      apply forall_congr'
      intro z
      exact (congrArg (fun b => L v.val z=b)
        (PEqualNP.Outside.L_lib_1785_aux.decide_irrel _ _ _)).to_iff
  · apply forall_congr'
    intro v
    apply Iff.of_eq
    congr 2
    funext y
    unfold PEqualNP.Outside.L_lib_1785_aux.twistSide PEqualNP.Outside.L_lib_1785_aux.twist
    exact congrArg (fun d : Decidable (side y.val=true) => @ite (Fin 3) _ d (-q y) (q y))
      (Subsingleton.elim _ _)
