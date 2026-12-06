import PEqualNP.Defs
namespace PEqualNP.Outside.Preparata707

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

end PEqualNP.Outside.Preparata707
