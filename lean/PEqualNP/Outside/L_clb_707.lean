import PEqualNP.Defs
namespace PEqualNP.Outside.L_clb_707_aux.Preparata707

structure Carry (F : Type) where
  a : F
  b : F
deriving DecidableEq, Fintype

theorem Carry.ext' {F : Type} {a b : Carry F} (h : a.a=b.a) (k : a.b=b.b) : a=b := by
  cases a; cases b; congr

instance {F : Type} [CommRing F] : Add (Carry F) :=
  ⟨fun x y => ⟨x.a+y.a,x.b+y.b+x.a*y.a⟩⟩
instance {F : Type} [CommRing F] : Zero (Carry F) := ⟨⟨0,0⟩⟩
instance {F : Type} [CommRing F] : Neg (Carry F) :=
  ⟨fun x => ⟨-x.a,-x.b+x.a*x.a⟩⟩

instance {F : Type} [CommRing F] : AddCommGroup (Carry F) :=
  { add := (· + ·)
  , zero := 0
  , neg := Neg.neg
  , add_assoc := fun x y z => by
      apply Carry.ext'
      · change (x.a+y.a)+z.a=x.a+(y.a+z.a)
        ring
      · change x.b+y.b+x.a*y.a+z.b+(x.a+y.a)*z.a=x.b+(y.b+z.b+y.a*z.a)+x.a*(y.a+z.a)
        ring
  , zero_add := fun x => by
      apply Carry.ext'
      · change 0+x.a=x.a
        ring
      · change 0+x.b+0*x.a=x.b
        ring
  , add_zero := fun x => by
      apply Carry.ext'
      · change x.a+0=x.a
        ring
      · change x.b+0+x.a*0=x.b
        ring
  , add_comm := fun x y => by
      apply Carry.ext'
      · change x.a+y.a=y.a+x.a
        ring
      · change x.b+y.b+x.a*y.a=y.b+x.b+y.a*x.a
        ring
  , neg_add_cancel := fun x => by
      apply Carry.ext'
      · change -x.a+x.a=0
        ring
      · change -x.b+x.a*x.a+x.b+(-x.a)*x.a=0
        ring
  , nsmul := nsmulRec
  , zsmul := zsmulRec }

def point {F : Type} [Zero F] (x : F) : Carry F := ⟨x,0⟩

def Aniso (F : Type) [Field F] : Prop :=
  ∀ u v : F, u^2+u*v+v^2=0 → u=0 ∧ v=0

theorem samePair {F : Type} [Field F] (a b c d : F)
    (h : point a + point b = point c + point d) : a=c ∨ a=d := by
  have n := congrArg Carry.a h
  have m := congrArg Carry.b h
  change a+b=c+d at n
  change 0+0+a*b=0+0+c*d at m
  have p : (a-c)*(a-d)=0 := by linear_combination a*n-m
  exact (mul_eq_zero.mp p).imp sub_eq_zero.mp sub_eq_zero.mp

theorem fourEqual {F : Type} [Field F] [CharP F 2] (anis : Aniso F) (a b c d : F)
    (h : point a + point b + point c + point d = 0) : a=b ∧ a=c ∧ a=d := by
  have p := congrArg Carry.a h
  have s := congrArg Carry.b h
  change a+b+c+d=0 at p
  change 0+0+a*b+0+(a+b)*c+0+(a+b+c)*d=0 at s
  have z : (2:F)=0 := CharP.cast_eq_zero F 2
  have pol : (b-a)^2+(b-a)*(c-a)+(c-a)^2=0 := by
    linear_combination (a+b+c)*p-s+(a^2-2*a*b-2*a*c)*z
  obtain ⟨ba,ca⟩ := anis _ _ pol
  have bEq : b=a := sub_eq_zero.mp ba
  have cEq : c=a := sub_eq_zero.mp ca
  subst b
  subst c
  refine ⟨rfl,rfl,?_⟩
  linear_combination -p+(2*a)*z

theorem expShape (t : Nat) : ∃ k : Nat, 2^(2*t+1)=3*k+2 := by
  induction t with
  | zero => exact ⟨0,rfl⟩
  | succ t ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨4*k+2,?_⟩
    rw [show 2*(t+1)+1=(2*t+1)+2 by omega,pow_add,h]
    omega

theorem finiteAniso (F : Type) [Field F] [Fintype F] [CharP F 2] (t : Nat)
    (count : Fintype.card F=2^(2*t+1)) : Aniso F := by
  intro u v equation
  by_cases hu : u=0
  · subst u
    simp at equation
    exact ⟨rfl,by simpa using equation⟩
  let z:=v/u
  have root : z^2+z+1=0 := by
    dsimp [z]
    field_simp [hu]
    linear_combination equation
  have cube : z^3=1 := by linear_combination (z-1)*root
  obtain ⟨k,hk⟩ := expShape t
  have hz := FiniteField.pow_card z
  rw [count,hk,pow_add,pow_mul,cube,one_pow,one_mul] at hz
  have eq : z*(z-1)=0 := by linear_combination hz
  rcases mul_eq_zero.mp eq with zero|one
  · rw [zero] at root
    simp at root
  · have eq1:=sub_eq_zero.mp one
    rw [eq1] at root
    have two : (2:F)=0 := CharP.cast_eq_zero F 2
    have absurd : (1:F)=0 := by linear_combination root-two
    exact (one_ne_zero absurd).elim

end PEqualNP.Outside.L_clb_707_aux.Preparata707

namespace PEqualNP.Outside.L_clb_707_aux.GraySmall707
open Finset
def signed {G : Type} [Neg G] (b : Bool) (z : G) : G := if b then z else -z

variable {F G : Type} [AddCommGroup G]

theorem reject2 (P : F → G) (sign : F → Bool) (a b : F)
    (inj : Function.Injective P)
    (h : signed (sign a) (P a) + signed (sign b) (P b) = 0)
    (parity : signed (sign a) (1 : ZMod 4) + signed (sign b) (1 : ZMod 4) ≠ 2) : False := by
  cases ea : sign a <;> cases eb : sign b
  · apply parity
    rw [ea,eb]
    decide
  · have pay : P b = P a := by
      calc
        _ = (signed (sign a) (P a) + signed (sign b) (P b)) + (P a) := by simp [signed,ea,eb] <;> abel
        _ = _ := by rw [h]; simp
    have eq := congrArg sign (inj pay)
    rw [eb,ea] at eq
    contradiction
  · have pay : P a = P b := by
      calc
        _ = (signed (sign a) (P a) + signed (sign b) (P b)) + (P b) := by simp [signed,ea,eb] <;> abel
        _ = _ := by rw [h]; simp
    have eq := congrArg sign (inj pay)
    rw [ea,eb] at eq
    contradiction
  · apply parity
    rw [ea,eb]
    decide
theorem reject4 (P : F → G) (sign : F → Bool) (a b c d : F)
    (pairs : ∀ a b c d, P a+P b=P c+P d → a=c ∨ a=d)
    (fours : ∀ a b c d, P a+P b+P c+P d=0 → a=b ∧ a=c ∧ a=d)
    (different : ¬ (a=b ∧ a=c ∧ a=d))
    (h : signed (sign a) (P a) + signed (sign b) (P b) + signed (sign c) (P c) + signed (sign d) (P d) = 0)
    (parity : signed (sign a) (1 : ZMod 4) + signed (sign b) (1 : ZMod 4) + signed (sign c) (1 : ZMod 4) + signed (sign d) (1 : ZMod 4) ≠ 2) : False := by
  cases ea : sign a <;> cases eb : sign b <;> cases ec : sign c <;> cases ed : sign d
  · apply different (fours _ _ _ _ ?_)
    calc
      _ = -(signed (sign a) (P a) + signed (sign b) (P b) + signed (sign c) (P c) + signed (sign d) (P d)) := by simp [signed,ea,eb,ec,ed] <;> abel
      _ = _ := by rw [h]; simp
  · apply parity
    rw [ea,eb,ec,ed]
    decide
  · apply parity
    rw [ea,eb,ec,ed]
    decide
  · have pay : P c + P d = P a + P b := by
      calc
        _ = (signed (sign a) (P a) + signed (sign b) (P b) + signed (sign c) (P c) + signed (sign d) (P d)) + (P a + P b) := by simp [signed,ea,eb,ec,ed] <;> abel
        _ = _ := by rw [h]; simp
    rcases pairs _ _ _ _ pay with x | x
    · have eq := congrArg sign x
      rw [ec,ea] at eq
      contradiction
    · have eq := congrArg sign x
      rw [ec,eb] at eq
      contradiction
  · apply parity
    rw [ea,eb,ec,ed]
    decide
  · have pay : P b + P d = P a + P c := by
      calc
        _ = (signed (sign a) (P a) + signed (sign b) (P b) + signed (sign c) (P c) + signed (sign d) (P d)) + (P a + P c) := by simp [signed,ea,eb,ec,ed] <;> abel
        _ = _ := by rw [h]; simp
    rcases pairs _ _ _ _ pay with x | x
    · have eq := congrArg sign x
      rw [eb,ea] at eq
      contradiction
    · have eq := congrArg sign x
      rw [eb,ec] at eq
      contradiction
  · have pay : P b + P c = P a + P d := by
      calc
        _ = (signed (sign a) (P a) + signed (sign b) (P b) + signed (sign c) (P c) + signed (sign d) (P d)) + (P a + P d) := by simp [signed,ea,eb,ec,ed] <;> abel
        _ = _ := by rw [h]; simp
    rcases pairs _ _ _ _ pay with x | x
    · have eq := congrArg sign x
      rw [eb,ea] at eq
      contradiction
    · have eq := congrArg sign x
      rw [eb,ed] at eq
      contradiction
  · apply parity
    rw [ea,eb,ec,ed]
    decide
  · apply parity
    rw [ea,eb,ec,ed]
    decide
  · have pay : P a + P d = P b + P c := by
      calc
        _ = (signed (sign a) (P a) + signed (sign b) (P b) + signed (sign c) (P c) + signed (sign d) (P d)) + (P b + P c) := by simp [signed,ea,eb,ec,ed] <;> abel
        _ = _ := by rw [h]; simp
    rcases pairs _ _ _ _ pay with x | x
    · have eq := congrArg sign x
      rw [ea,eb] at eq
      contradiction
    · have eq := congrArg sign x
      rw [ea,ec] at eq
      contradiction
  · have pay : P a + P c = P b + P d := by
      calc
        _ = (signed (sign a) (P a) + signed (sign b) (P b) + signed (sign c) (P c) + signed (sign d) (P d)) + (P b + P d) := by simp [signed,ea,eb,ec,ed] <;> abel
        _ = _ := by rw [h]; simp
    rcases pairs _ _ _ _ pay with x | x
    · have eq := congrArg sign x
      rw [ea,eb] at eq
      contradiction
    · have eq := congrArg sign x
      rw [ea,ed] at eq
      contradiction
  · apply parity
    rw [ea,eb,ec,ed]
    decide
  · have pay : P a + P b = P c + P d := by
      calc
        _ = (signed (sign a) (P a) + signed (sign b) (P b) + signed (sign c) (P c) + signed (sign d) (P d)) + (P c + P d) := by simp [signed,ea,eb,ec,ed] <;> abel
        _ = _ := by rw [h]; simp
    rcases pairs _ _ _ _ pay with x | x
    · have eq := congrArg sign x
      rw [ea,ec] at eq
      contradiction
    · have eq := congrArg sign x
      rw [ea,ed] at eq
      contradiction
  · apply parity
    rw [ea,eb,ec,ed]
    decide
  · apply parity
    rw [ea,eb,ec,ed]
    decide
  · apply different (fours _ _ _ _ (by simpa [signed,ea,eb,ec,ed] using h))

theorem impossible (P : F→G) (sign : F→Bool)
    (inj : Function.Injective P)
    (pairs : ∀ a b c d, P a+P b=P c+P d → a=c ∨ a=d)
    (fours : ∀ a b c d, P a+P b+P c+P d=0 → a=b ∧ a=c ∧ a=d)
    (X : Finset (F × Bool)) (small : X.card=2 ∨ X.card=4)
    (h : (∑ e∈X,signed (sign e.1) (P e.1))=0)
    (parity : (∑ e∈X,signed (sign e.1) (1 : ZMod 4))≠2) : False := by
  classical
  let L:=X.toList
  have nodup : L.Nodup := X.nodup_toList
  have len : L.length=2 ∨ L.length=4 := by simpa [L] using small
  have sumL : (L.map (fun e => signed (sign e.1) (P e.1))).sum=0 := by
    simpa only [L,Finset.sum_map_toList] using h
  have parL : (L.map (fun e => signed (sign e.1) (1 : ZMod 4))).sum≠2 := by
    simpa only [L,Finset.sum_map_toList] using parity
  revert nodup len sumL parL
  generalize L=l
  intro nd hl hs hp
  rcases l with _|⟨a,l⟩
  · simp at hl
  rcases l with _|⟨b,l⟩
  · simp at hl
  rcases l with _|⟨c,l⟩
  · exact reject2 P sign a.1 b.1 inj (by simpa [add_assoc] using hs) (by simpa [add_assoc] using hp)
  rcases l with _|⟨d,l⟩
  · simp at hl
  rcases l with _|⟨e,l⟩
  · have distinct : ¬ (a.1=b.1 ∧ a.1=c.1 ∧ a.1=d.1) := by
      rintro ⟨ab,ac,_⟩
      have clash : a=b ∨ a=c ∨ b=c := by
        rcases a with ⟨x,i⟩
        rcases b with ⟨y,j⟩
        rcases c with ⟨z,k⟩
        dsimp at ab ac
        subst y
        subst z
        cases i <;> cases j <;> cases k <;> simp
      simp only [List.nodup_cons,List.mem_cons,List.mem_singleton] at nd
      rcases clash with hh|hh|hh
      · exact nd.1 (Or.inl hh)
      · exact nd.1 (Or.inr (Or.inl hh))
      · exact nd.2.1 (Or.inl hh)
    exact reject4 P sign _ _ _ _ pairs fours distinct (by simpa [add_assoc] using hs) (by simpa [add_assoc] using hp)
  · simp at hl

end PEqualNP.Outside.L_clb_707_aux.GraySmall707

namespace PEqualNP.Outside.L_clb_707_aux.Gray707
open Finset

def expo (a b : Bool) : Int := if a then (if b then 2 else 3) else if b then 1 else 0
def positive (a b c d : Bool) : Bool := decide ((expo c d-expo a b)%4 ≠ 3)
def inc (s a c : Bool) : Int := if a=c then 0 else if s then 1 else -1

theorem coefficients (a b c d : Bool) :
  let h:=positive a b c d
  let r:=expo c d-expo a b
  let p:=inc h a c
  let q:=inc h b d
  r = p+q+((r-p-q)/4)*4 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def signed {G : Type} [Neg G] (b : Bool) (z : G) : G := if b then z else -z

theorem localDelta {G : Type} [AddCommGroup G] (g : G) (tors : (4:Int) • g=0)
    (a b c d : Bool) :
    expo c d • g - expo a b • g =
    (if a=c then 0 else signed (positive a b c d) g) +
    (if b=d then 0 else signed (positive a b c d) g) := by
  rw [sub_eq_add_neg,←sub_zsmul]
  have cf:=coefficients a b c d
  dsimp only at cf
  conv_lhs => rw [cf]
  rw [add_zsmul,add_zsmul,mul_zsmul,tors,zsmul_zero,add_zero]
  by_cases ha : a=c <;> by_cases hb : b=d <;> cases hs : positive a b c d <;>
    simp [inc,signed,ha,hb,hs]

section
variable {F G : Type} [Fintype F] [DecidableEq F] [AddCommGroup G]

def bit (S : Finset (F × Bool)) (e : F × Bool) : Bool := decide (e∈S)
def sign (A B : Finset (F × Bool)) (x : F) :=
  positive (bit A (x,false)) (bit A (x,true)) (bit B (x,false)) (bit B (x,true))
def changed (A B : Finset (F × Bool)) : Finset (F × Bool) :=
  univ.filter (fun e=> bit A e ≠bit B e)
def score (P : F→G) (A : Finset (F × Bool)) : G :=
  ∑ x:F,expo (bit A (x,false)) (bit A (x,true)) • P x

theorem total (P : F→G) (tors : ∀ x,(4:Int) • P x=0) (A B : Finset (F × Bool)) :
    score P B-score P A = ∑ e∈changed A B,signed (sign A B e.1) (P e.1) := by
  let H : F×Bool→G := fun e=>if bit A e=bit B e then 0 else signed (sign A B e.1) (P e.1)
  calc
    _ = ∑ x:F,(H (x,false)+H (x,true)) := by
      rw [score,score,←sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      exact localDelta (P x) (tors x) _ _ _ _
    _ = ∑ e : F×Bool,H e := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      have both : (univ : Finset Bool)={false,true} := by decide
      simp [both]
    _ = _ := by simp [changed,Finset.sum_filter,H]

theorem changed_eq (A B : Finset (F × Bool)) : changed A B=(A \ B) ∪ (B \ A) := by
  ext x
  by_cases ha : x∈A <;> by_cases hb : x∈B <;> simp [changed,bit,ha,hb]

theorem changed_card (A B : Finset (F × Bool)) : (changed A B).card=(A \ B).card+(B \ A).card := by
  rw [changed_eq,card_union_of_disjoint]
  exact disjoint_left.mpr (fun _ h k=>(mem_sdiff.mp h).2 (mem_sdiff.mp k).1)

def half (z : ZMod 4) : Bool := decide (z=0 ∨ z=1)
theorem halfNe : ∀ a b : ZMod 4, half a=half b → b-a ≠ 2 := by decide

def color (P : F→G) (A : Finset (F × Bool)) : Bool × G :=
  (half (score (fun _=>(1 : ZMod 4)) A),score P A)

theorem separated (P : F→G) (tors : ∀ x,(4:Int) • P x=0)
    (reject : ∀ s : F→Bool, ∀ X : Finset (F×Bool), X.card=2 ∨ X.card=4 →
      (∑ e∈X,signed (s e.1) (P e.1))=0 →
      (∑ e∈X,signed (s e.1) (1:ZMod 4))≠2 → False)
    (A B : Finset (F×Bool)) (par : A.card %2=B.card %2) (ne : A≠B)
    (hc : color P A=color P B) : 6 ≤ (A \ B).card+(B \ A).card := by
  classical
  let I:=A∩B
  have h1 : (A \ B).card+I.card=A.card := by
    have h:=card_sdiff_add_card_eq_card (inter_subset_left : I⊆A)
    have eq : A \ I=A \ B := by ext i; simp [I] <;> tauto
    rwa [eq] at h
  have h2 : (B \ A).card+I.card=B.card := by
    have h:=card_sdiff_add_card_eq_card (inter_subset_right : I⊆B)
    have eq : B \ I=B \ A := by ext i; simp [I] <;> tauto
    rwa [eq] at h
  have nz : (A \ B).card+(B \ A).card ≠0 := by
    intro z
    have za : (A \ B).card=0 := by omega
    have zb : (B \ A).card=0 := by omega
    exact ne (Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp za))
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp zb)))
  by_contra bad
  have sm : (changed A B).card=2 ∨ (changed A B).card=4 := by rw [changed_card];omega
  apply reject (sign A B) (changed A B) sm
  · rw [←total P tors]
    exact sub_eq_zero.mpr (congrArg Prod.snd hc).symm
  · rw [←total (fun _=>(1:ZMod 4)) (fun _=>by decide)]
    exact halfNe _ _ (congrArg Prod.fst hc)

end
end PEqualNP.Outside.L_clb_707_aux.Gray707


namespace PEqualNP.Outside.L_clb_707_aux.OldSelection

open scoped BigOperators

theorem largestFiber {α K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (U : Finset α) (f : α → K) :
    ∃ c : K, U.card ≤ Fintype.card K * (U.filter (fun x => f x = c)).card := by
  classical
  obtain ⟨c, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset K)
    (fun k => (U.filter (fun x => f x = k)).card) Finset.univ_nonempty
  refine ⟨c, ?_⟩
  calc
    U.card = ∑ k : K, (U.filter (fun x => f x = k)).card :=
      Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _k : K, (U.filter (fun x => f x = c)).card := Finset.sum_le_sum hi
    _ = _ := by simp

theorem binomial_bound (u : ℕ) (hu : 0 < u) :
    (2*u+2).choose u ≤ 4 * (2*u).choose (u-1) := by
  let M := (u-1).factorial * (u+1).factorial
  have a := Nat.choose_mul_factorial_mul_factorial (show u ≤ 2*u+2 by omega)
  have b := Nat.choose_mul_factorial_mul_factorial (show u-1 ≤ 2*u by omega)
  rw [show 2*u+2-u=u+2 by omega] at a
  rw [show 2*u-(u-1)=u+1 by omega] at b
  have uf : u.factorial = u*(u-1).factorial := by
    simpa only [show u-1+1=u by omega] using Nat.factorial_succ (u-1)
  have e : (2*u+2).choose u * (u*(u+2)) * M =
      (2*u).choose (u-1) * ((2*u+2)*(2*u+1)) * M := by
    calc
      _ = (2*u+2).choose u * u.factorial * (u+2).factorial := by
        rw [uf, Nat.factorial_succ (u+1)]
        dsimp [M]
        ring
      _ = (2*u+2).factorial := a
      _ = (2*u+2)*((2*u+1)*(2*u).factorial) := by
        rw [Nat.factorial_succ (2*u+1), Nat.factorial_succ (2*u)]
      _ = _ := by
        rw [← b]
        dsimp [M]
        ring
  have e' := Nat.eq_of_mul_eq_mul_right (show 0 < M by dsimp [M]; positivity) e
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < u*(u+2) by positivity)
  calc
    _ = (2*u).choose (u-1) * ((2*u+2)*(2*u+1)) := e'
    _ ≤ (2*u).choose (u-1) * (4*(u*(u+2))) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = _ := by ring

theorem select_old (u : ℕ) (hu : 0 < u) {K : Type*} [Fintype K] [Nonempty K]
    (color : Finset (Fin (2*u)) → K) (hK : Fintype.card K ≤ 2*u^2) :
    ∃ (c : K) (C : Finset (Finset (Fin (2*u)))),
      (∀ A ∈ C, (A.card = u-1 ∨ A.card = u+1) ∧ color A = c) ∧
      (2*u+2).choose u < 2*u*(2*(u+1)*C.card) := by
  classical
  let ground : Finset (Fin (2*u)) := Finset.univ
  let L := ground.powersetCard (u-1)
  let H := ground.powersetCard (u+1)
  have cap {a : Finset (Fin (2*u))} (ha : a ∈ L ∪ H) :
      a.card = u-1 ∨ a.card = u+1 := by
    rcases Finset.mem_union.mp ha with hlo | hhi
    · exact Or.inl (Finset.mem_powersetCard.mp hlo).2
    · exact Or.inr (Finset.mem_powersetCard.mp hhi).2
  have dis : Disjoint L H := Finset.disjoint_left.mpr (by
    intro a ha hb
    have h₁ := (Finset.mem_powersetCard.mp ha).2
    have h₂ := (Finset.mem_powersetCard.mp hb).2
    omega)
  let B := (2*u).choose (u-1)
  have symm : (2*u).choose (u+1) = B := by
    have hh := Nat.choose_symm (show u-1 ≤ 2*u by omega)
    rwa [show 2*u-(u-1)=u+1 by omega] at hh
  have hU : (L ∪ H).card = 2*B := by
    rw [Finset.card_union_of_disjoint dis]
    simp only [L,H,ground,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,symm]
    change B + B = 2*B
    omega
  obtain ⟨c,hc⟩ := largestFiber (L ∪ H) color
  let C := (L ∪ H).filter (fun a => color a = c)
  have h₁ : 2*B ≤ 2*(u^2*C.card) := by
    calc
      2*B = (L ∪ H).card := hU.symm
      _ ≤ Fintype.card K * C.card := hc
      _ ≤ (2*u^2)*C.card := Nat.mul_le_mul_right C.card hK
      _ = _ := by ring
  have hB : B ≤ u^2*C.card := by omega
  have posB : 0 < B := Nat.choose_pos (by omega)
  have hC : 0 < C.card := by
    by_contra! hz
    have zero : C.card = 0 := by omega
    rw [zero, Nat.mul_zero] at hB
    omega
  refine ⟨c,C,?_,?_⟩
  · intro A ha
    have h := Finset.mem_filter.mp ha
    exact ⟨cap h.1,h.2⟩
  · calc
      (2*u+2).choose u ≤ 4*B := binomial_bound u hu
      _ ≤ 4*(u^2*C.card) := Nat.mul_le_mul_left 4 hB
      _ < 2*u*(2*(u+1)*C.card) := by nlinarith [Nat.mul_pos hu hC]

end PEqualNP.Outside.L_clb_707_aux.OldSelection


namespace PEqualNP.Outside.L_clb_707_aux.Mixed
variable {V : Type} [DecidableEq V]
abbrev F (V : Type) := (Finset V × Finset (Fin 2)) × (Finset V × Finset (Fin 2))

def hiFlag (d : Finset V) (z : V × Fin 2) : F V :=
  ((d.erase z.1, ∅), (d, {z.2}))
def loFlag (c : Finset V) (z : Fin 2 × V) : F V :=
  ((c, {z.1}), (insert z.2 c, Finset.univ))

def hiPool (d : Finset V) := (d ×ˢ (Finset.univ : Finset (Fin 2))).image (hiFlag d)
def loPool [Fintype V] (c : Finset V) :=
  ((Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ \ c)).image (loFlag c)

theorem hi_size (d : Finset V) : (hiPool d).card=d.card*2 := by
  classical
  have inj : Set.InjOn (hiFlag d) (↑(d ×ˢ (Finset.univ : Finset (Fin 2))) : Set (V × Fin 2)) := by
    intro a ha b hb eq
    have h := congrArg (fun f : F V => f.1.1) eq
    have h' := congrArg (fun f : F V => f.2.2) eq
    change d.erase a.1=d.erase b.1 at h
    apply Prod.ext
    · by_contra ne
      have mem : a.1 ∈ d.erase b.1 := Finset.mem_erase.mpr ⟨ne,(Finset.mem_product.mp ha).1⟩
      rw [←h] at mem
      exact (Finset.mem_erase.mp mem).1 rfl
    · simpa [hiFlag] using h'
  simp [hiPool,Finset.card_image_of_injOn inj]

theorem lo_size [Fintype V] (c : Finset V) : (loPool c).card=2*(Fintype.card V-c.card) := by
  classical
  have inj : Set.InjOn (loFlag c) (↑((Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ \ c)) : Set (Fin 2 × V)) := by
    intro a ha b hb eq
    have h := congrArg (fun f : F V => f.2.1) eq
    have h' := congrArg (fun f : F V => f.1.2) eq
    change insert a.2 c=insert b.2 c at h
    apply Prod.ext
    · simpa [loFlag] using h'
    · have mem : a.2∈insert b.2 c := h ▸ Finset.mem_insert_self _ _
      exact (Finset.mem_insert.mp mem).resolve_right (Finset.mem_sdiff.mp (Finset.mem_product.mp ha).2).2
  simp [loPool,Finset.card_image_of_injOn inj,Finset.card_sdiff_of_subset (Finset.subset_univ c)]

def bank [Fintype V] (L H : Finset (Finset V)) := L.biUnion loPool ∪ H.biUnion hiPool

theorem bank_size {k : Nat} (L H : Finset (Finset (Fin (2*k))))
    (lc : ∀ c∈L,c.card+1=k) (hc : ∀ d∈H,d.card=k+1) :
    (bank L H).card = 2*(k+1)*(L.card+H.card) := by
  classical
  have dl : (↑L : Set (Finset (Fin (2*k)))).PairwiseDisjoint loPool := by
    intro c hc d hd ne
    apply Finset.disjoint_left.mpr
    intro f hf hg
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hf
    obtain ⟨w,hw,eq⟩:=Finset.mem_image.mp hg
    exact ne (congrArg (fun f : F (Fin (2*k)) => f.1.1) eq).symm
  have dh : (↑H : Set (Finset (Fin (2*k)))).PairwiseDisjoint hiPool := by
    intro c hc d hd ne
    apply Finset.disjoint_left.mpr
    intro f hf hg
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hf
    obtain ⟨w,hw,eq⟩:=Finset.mem_image.mp hg
    exact ne (congrArg (fun f : F (Fin (2*k)) => f.2.1) eq).symm
  have dis : Disjoint (L.biUnion loPool) (H.biUnion hiPool) := by
    apply Finset.disjoint_left.mpr
    intro f hf hg
    obtain ⟨c,hc,z⟩:=Finset.mem_biUnion.mp hf
    obtain ⟨d,hd,w⟩:=Finset.mem_biUnion.mp hg
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp z
    obtain ⟨j,hj,eq⟩:=Finset.mem_image.mp w
    simpa [hiFlag,loFlag] using congrArg (fun f : F (Fin (2*k)) => f.1.2) eq
  rw [bank,Finset.card_union_of_disjoint dis,Finset.card_biUnion dl,Finset.card_biUnion dh]
  have a (c) (h : c∈L) : (loPool c).card=2*(k+1) := by
    have e:=lc c h
    rw [lo_size,Fintype.card_fin]
    omega
  have b (d) (h : d∈H) : (hiPool d).card=2*(k+1) := by rw [hi_size,hc d h,Nat.mul_comm]
  rw [Finset.sum_congr rfl a,Finset.sum_congr rfl b]
  simp [Nat.mul_add,Nat.mul_comm]

theorem diffBalance (a b : Finset V) :
    (a\b).card+b.card=(b\a).card+a.card := by
  have ca:=Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : a∩b⊆a)
  have cb:=Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right : a∩b⊆b)
  have e1 : a\(a∩b)=a\b := by ext v;simp
  have e2 : b\(a∩b)=b\a := by ext v;simp
  rw [e1] at ca
  rw [e2] at cb
  omega

theorem erase_loss (a b : Finset V) (i : V) : (a\b).card ≤ (a.erase i\b).card+1 := by
  have z : a\b ⊆ insert i (a.erase i\b) := by
    intro v hv
    by_cases e : v=i
    · exact Finset.mem_insert.mpr (Or.inl e)
    · obtain ⟨h,g⟩:=Finset.mem_sdiff.mp hv
      exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨e,h⟩,g⟩)
  exact (Finset.card_le_card z).trans (Finset.card_insert_le _ _)

theorem insert_loss (a b : Finset V) (j : V) : (a\b).card ≤ (a\insert j b).card+1 := by
  have z : a\b ⊆ insert j (a\insert j b) := by
    intro v hv
    by_cases e : v=j
    · exact Finset.mem_insert.mpr (Or.inl e)
    · obtain ⟨h,g⟩:=Finset.mem_sdiff.mp hv
      exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨h,by simp [e,g]⟩)
  exact (Finset.card_le_card z).trans (Finset.card_insert_le _ _)

theorem within (a b : Finset V) (sizes : a.card=b.card)
    (h : 6≤(a\b).card+(b\a).card) : 3≤(a\b).card := by
  have z:=diffBalance a b
  omega

theorem between {k : Nat} (d c : Finset V) (big : d.card=k+1) (small : c.card+1=k)
    (h : 6≤(d\c).card+(c\d).card) : 4≤(d\c).card ∧ 2≤(c\d).card := by
  have z:=diffBalance d c
  omega

def charge (p q : F V) := (p.1.1\q.2.1).card+(p.1.2\q.2.2).card

theorem no_cross {k : Nat} (L H : Finset (Finset (Fin (2*k))))
    (lc : ∀ c∈L,c.card+1=k) (hc : ∀ d∈H,d.card=k+1)
    (sep : ∀ a∈L∪H,∀ b∈L∪H,a≠b → 6≤(a\b).card+(b\a).card) :
    ∀ p∈bank L H,∀ q∈bank L H,charge p q≠1 := by
  intro p hp q hq
  rcases Finset.mem_union.mp hp with pl|ph <;> rcases Finset.mem_union.mp hq with ql|qh
  · obtain ⟨c,cl,cz⟩:=Finset.mem_biUnion.mp pl
    obtain ⟨d,dl,dz⟩:=Finset.mem_biUnion.mp ql
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp cz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp dz
    by_cases eq : c=d
    · subst d
      have extra : ({z.1} : Finset (Fin 2)) \ Finset.univ = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)
      simp [charge,loFlag,extra,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert _ _)]
    · have dif:=within c d (by have a:=lc c cl;have b:=lc d dl;omega)
          (sep c (Finset.mem_union_left _ cl) d (Finset.mem_union_left _ dl) eq)
      have loss:=insert_loss c d w.2
      simp only [charge,loFlag]
      omega
  · obtain ⟨c,cl,cz⟩:=Finset.mem_biUnion.mp pl
    obtain ⟨d,dh,dz⟩:=Finset.mem_biUnion.mp qh
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp cz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp dz
    have ne : d≠c := by intro e;have a:=lc c cl;have b:=hc d dh;rw [e] at b;omega
    have dif:=(between d c (hc d dh) (lc c cl)
      (sep d (Finset.mem_union_right _ dh) c (Finset.mem_union_left _ cl) ne)).2
    simp only [charge,hiFlag,loFlag]
    omega
  · obtain ⟨d,dh,dz⟩:=Finset.mem_biUnion.mp ph
    obtain ⟨c,cl,cz⟩:=Finset.mem_biUnion.mp ql
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp dz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp cz
    have ne : d≠c := by intro e;have a:=lc c cl;have b:=hc d dh;rw [e] at b;omega
    have dif:=(between d c (hc d dh) (lc c cl)
      (sep d (Finset.mem_union_right _ dh) c (Finset.mem_union_left _ cl) ne)).1
    have a:=erase_loss d c z.1
    have b:=insert_loss (d.erase z.1) c w.2
    simp only [charge,hiFlag,loFlag]
    omega
  · obtain ⟨c,ch,cz⟩:=Finset.mem_biUnion.mp ph
    obtain ⟨d,dh,dz⟩:=Finset.mem_biUnion.mp qh
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp cz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp dz
    by_cases eq : c=d
    · subst d
      simp [charge,hiFlag,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset _ _)]
    · have dif:=within c d ((hc c ch).trans (hc d dh).symm)
            (sep c (Finset.mem_union_right _ ch) d (Finset.mem_union_right _ dh) eq)
      have loss:=erase_loss c d z.1
      simp only [charge,hiFlag]
      omega

end PEqualNP.Outside.L_clb_707_aux.Mixed

namespace PEqualNP.Outside.L_clb_707_aux.Mixed

abbrev Layer (n : Nat) := Finset (Fin n) × Finset (Fin 2)
def pack {n : Nat} (a : Layer n) : Finset (Fin (n+2)) :=
  (a.1.disjSum a.2).map finSumFinEquiv.toEmbedding

theorem left_mem {n : Nat} (a : Layer n) (i : Fin n) :
    finSumFinEquiv (Sum.inl i) ∈ pack a ↔ i∈a.1 := by simp [pack]
theorem right_mem {n : Nat} (a : Layer n) (j : Fin 2) :
    finSumFinEquiv (Sum.inr j) ∈ pack a ↔ j∈a.2 := by simp [pack]
theorem pack_size {n : Nat} (a : Layer n) :
    (pack a).card = a.1.card+a.2.card := by simp [pack]
theorem pack_inj {n : Nat} : Function.Injective (@pack n) := by
  intro a b eq
  apply Prod.ext
  · ext i
    rw [←left_mem a i,←left_mem b i,eq]
  · ext j
    rw [←right_mem a j,←right_mem b j,eq]

theorem pack_sub {n : Nat} {a b : Layer n} (l : a.1⊆b.1) (r : a.2⊆b.2) :
    pack a ⊆ pack b := by
  intro x
  obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
  cases s with
  | inl i => simpa only [left_mem] using (@l i)
  | inr j => simpa only [right_mem] using (@r j)

theorem pack_diff {n : Nat} (a b : Layer n) :
    (pack a \ pack b).card=(a.1\b.1).card+(a.2\b.2).card := by
  rw [←pack_size ((a.1\b.1,a.2\b.2) : Layer n)]
  congr 1
  ext x
  obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
  cases s with
  | inl i => simp only [Finset.mem_sdiff,left_mem]
  | inr j => simp only [Finset.mem_sdiff,right_mem]

def encode {n : Nat} (p : F (Fin n)) := (pack p.1,pack p.2)
theorem encode_inj {n : Nat} : Function.Injective (@encode n) := by
  intro a b h
  exact Prod.ext (pack_inj (congrArg Prod.fst h)) (pack_inj (congrArg Prod.snd h))

theorem shape {k : Nat} (L H : Finset (Finset (Fin (2*k))))
    (lc : ∀ c∈L,c.card+1=k) (hc : ∀ d∈H,d.card=k+1)
    {p : F (Fin (2*k))} (mem : p∈bank L H) :
    (pack p.1).card=k ∧ (pack p.2).card=k+2 ∧ pack p.1 ⊆ pack p.2 := by
  rcases Finset.mem_union.mp mem with l|h
  · obtain ⟨c,cl,w⟩:=Finset.mem_biUnion.mp l
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp w
    have fresh := (Finset.mem_sdiff.mp (Finset.mem_product.mp hz).2).2
    have e:=lc c cl
    constructor
    · rw [pack_size]
      simpa [loFlag] using e
    constructor
    · rw [pack_size]
      simp only [loFlag,Finset.card_insert_of_notMem fresh,Finset.card_univ,Fintype.card_fin]
      omega
    · exact pack_sub (Finset.subset_insert _ _) (Finset.subset_univ _)
  · obtain ⟨d,dh,w⟩:=Finset.mem_biUnion.mp h
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp w
    have inside := (Finset.mem_product.mp hz).1
    have e:=hc d dh
    constructor
    · rw [pack_size]
      simp only [hiFlag,Finset.card_erase_of_mem inside,Finset.card_empty,Nat.add_zero]
      omega
    constructor
    · rw [pack_size]
      simp only [hiFlag,Finset.card_singleton]
      omega
    · exact pack_sub (Finset.erase_subset _ _) (Finset.empty_subset _)

theorem mixed_flags {k : Nat} (L H : Finset (Finset (Fin (2*k))))
    (lc : ∀ c∈L,c.card+1=k) (hc : ∀ d∈H,d.card=k+1)
    (sep : ∀ a∈L∪H,∀ b∈L∪H,a≠b → 6≤(a\b).card+(b\a).card) :
    ∃ S : Finset (Finset (Fin (2*k+2)) × Finset (Fin (2*k+2))),
      S.card=2*(k+1)*(L.card+H.card) ∧
      (∀ p∈S,p.1.card=k ∧ p.2.card=k+2 ∧ p.1⊆p.2) ∧
      ∀ p∈S,∀ q∈S,(p.1\q.2).card≠1 := by
  classical
  refine ⟨(bank L H).image encode,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ encode_inj,bank_size L H lc hc]
  · intro p hp
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp hp
    exact shape L H lc hc hf
  · intro p hp q hq
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hq
    change (pack f.1 \ pack g.2).card ≠ 1
    rw [pack_diff]
    exact no_cross L H lc hc sep f hf g hg

end PEqualNP.Outside.L_clb_707_aux.Mixed

namespace PEqualNP.Outside.L_clb_707_aux.Preparata707
open Finset

theorem pointFour {F : Type} [Field F] [CharP F 2] (x : F) : (4:Int) • point x=0 := by
  have z : (2:F)=0 := CharP.cast_eq_zero F 2
  calc
    _ = point x+point x+point x+point x := by abel
    _ = _ := by
      apply Carry.ext'
      · change x+x+x+x=0
        linear_combination (2*x)*z
      · change 0+0+x*x+0+(x+x)*x+0+(x+x+x)*x=0
        linear_combination (3*x^2)*z

theorem cofinal (t : Nat) :
    let k := 2^(2*t+1)
    ∃ S : Finset (Finset (Fin (2*k+2)) × Finset (Fin (2*k+2))),
      (∀ p∈S,p.1.card=k ∧ p.2.card=k+2 ∧ p.1⊆p.2) ∧
      (∀ p∈S,∀ q∈S,(p.1 \ q.2).card≠1) ∧
      (2*k+2).choose k<2*k*S.card := by
  classical
  let k : Nat := 2^(2*t+1)
  let F := GaloisField 2 (2*t+1)
  letI : Fintype F := Fintype.ofFinite _
  have q : Fintype.card F=k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (2*t+1) (by omega)
  have pos : 0<k := by dsimp [k]; positivity
  let e : Fin (2*k) ≃ F×Bool := Fintype.equivOfCardEq (by simp [q,Nat.mul_comm])
  let φ (A : Finset (Fin (2*k))) := A.map e.toEmbedding
  let color (A : Finset (Fin (2*k))) := Gray707.color (fun x:F=>point x) (φ A)
  let bij : Carry F ≃ F×F :=
    ⟨fun p=>(p.a,p.b),fun p=>⟨p.1,p.2⟩,fun p=>by cases p; rfl,fun p=>by cases p; rfl⟩
  have sz : Fintype.card (Bool × Carry F) ≤ 2*k^2 := by
    rw [Fintype.card_prod,Fintype.card_congr bij,Fintype.card_prod,q]
    simp [pow_two]
  obtain ⟨c,C,hC,hb⟩ := L_clb_707_aux.OldSelection.select_old k pos color sz
  let L := C.filter (fun a=>a.card=k-1)
  let H := C.filter (fun a=>a.card=k+1)
  have join : L∪H=C := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro a ha
    rcases (hC a ha).1 with low|high
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,low⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,high⟩)
  have dis : Disjoint L H := by
    apply disjoint_left.mpr
    intro a ha hb
    have low : a.card=k-1 := (mem_filter.mp ha).2
    have high : a.card=k+1 := (mem_filter.mp hb).2
    omega
  have tot := card_union_of_disjoint dis
  rw [join] at tot
  have inj : Function.Injective (fun x:F=>point x) := fun a b eq => congrArg Carry.a eq
  have reject (s : F→Bool) (X : Finset (F×Bool)) := GraySmall707.impossible (fun x:F=>point x) s inj
    (fun a b c d=>samePair a b c d) (fun a b c d=>fourEqual (finiteAniso F t q) a b c d) X
  have diff (A B : Finset (Fin (2*k))) : φ (A \ B)=φ A \ φ B := by
    ext v
    obtain ⟨i,rfl⟩ := e.surjective v
    simp [φ]
  have sep (a) (ha : a∈L∪H) (b) (hb : b∈L∪H) (ne : a≠b) :
      6 ≤ (a \ b).card + (b \ a).card := by
    rw [join] at ha hb
    obtain ⟨wa,ca⟩ := hC a ha
    obtain ⟨wb,cb⟩ := hC b hb
    have par : (φ a).card %2 = (φ b).card %2 := by
      simp only [φ,card_map]
      omega
    have ne' : φ a ≠ φ b := by
      intro eq
      apply ne
      ext i
      have ok := congrArg (fun T : Finset (F×Bool)=>e i ∈ T) eq
      simpa [φ] using Iff.of_eq ok
    have sd := Gray707.separated (fun x:F=>point x) pointFour reject (φ a) (φ b) par ne' (ca.trans cb.symm)
    rw [←diff,←diff] at sd
    simpa [φ] using sd
  obtain ⟨S,sc,sh,safe⟩ := L_clb_707_aux.Mixed.mixed_flags L H
    (fun a ha=> by have hh : a.card=k-1 := (mem_filter.mp ha).2; omega)
    (fun a ha=> (mem_filter.mp ha).2) sep
  refine ⟨S,sh,safe,?_⟩
  change (2*k+2).choose k<2*k*S.card
  rwa [sc,←tot]

end PEqualNP.Outside.L_clb_707_aux.Preparata707

theorem PEqualNP.Outside.L_clb_707 : ¬ (∃ μ₀ : ℕ, ∀ (μ : ℕ) (S : Finset (Finset (Fin (2 * μ + 2)) × Finset (Fin (2 * μ + 2)))), μ₀ ≤ μ →
  (∀ p ∈ S, p.1.card = μ ∧ p.2.card = μ + 2 ∧ p.1 ⊆ p.2) →
  (∀ p ∈ S, ∀ q ∈ S, (p.1 \ q.2).card ≠ 1) →
  2 * μ * S.card ≤ Nat.choose (2 * μ + 2) μ) := by
  rintro ⟨m,upper⟩
  obtain ⟨S,shape,safe,lower⟩ := PEqualNP.Outside.L_clb_707_aux.Preparata707.cofinal m
  have ge : m≤2^(2*m+1) := (show m≤2*m+1 by omega).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  exact (Nat.not_lt_of_ge (upper _ S ge shape safe)) lower
