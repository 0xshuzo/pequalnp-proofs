import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17440.Fabric

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [Fintype K] [DecidableEq K]

def Flags (s : I ↪ K) (l p : I × K) : Prop := p.2 = s l.1 * s p.1 + l.2

def Square {P L : Type} (e : P → L → Prop) : Prop :=
  ∀ a b x y, e a x → e a y → e b x → e b y → a=b ∨ x=y

theorem square (s : I ↪ K) : Square (Flags s) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ ⟨x,h⟩ ⟨y,k⟩ ax ay bx by'
  change h = s a * s x + u at ax
  change h = s b * s x + v at bx
  change k = s a * s y + u at ay
  change k = s b * s y + v at by'
  have prod0 : (s a-s b)*(s x-s y)=0 := by linear_combination bx-ax+ay-by'
  rcases mul_eq_zero.mp prod0 with eq|eq
  · have ab := s.injective (sub_eq_zero.mp eq)
    subst b
    have uv : u=v := add_left_cancel (ax.symm.trans bx)
    subst v
    exact Or.inl rfl
  · have xy := s.injective (sub_eq_zero.mp eq)
    subst y
    have hk : h=k := ax.trans ay.symm
    exact Or.inr (congrArg (Prod.mk x) hk)

def points (s : I ↪ K) (l : I × K) : Finset (I × K) :=
  Finset.univ.image (fun i : I => (i,s l.1 * s i+l.2))
def lines (s : I ↪ K) (p : I × K) : Finset (I × K) :=
  Finset.univ.image (fun i : I => (i,p.2-s i * s p.1))

theorem point_mem (s : I ↪ K) (l p : I × K) : p∈points s l ↔ Flags s l p := by
  constructor
  · rintro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    rfl
  · intro h
    exact Finset.mem_image.mpr ⟨p.1,Finset.mem_univ _,Prod.ext rfl h.symm⟩

theorem line_mem (s : I ↪ K) (l p : I × K) : l∈lines s p ↔ Flags s l p := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    unfold Flags
    dsimp
    ring
  · intro h
    refine Finset.mem_image.mpr ⟨l.1,Finset.mem_univ _,Prod.ext rfl ?_⟩
    change p.2-s l.1*s p.1=l.2
    rw [show p.2=s l.1*s p.1+l.2 from h]
    ring

theorem point_count (s : I ↪ K) (l : I × K) : (points s l).card=Fintype.card I := by
  unfold points
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

theorem line_count (s : I ↪ K) (p : I × K) : (lines s p).card=Fintype.card I := by
  unfold lines
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

def matching (s : I ↪ K) : (I × K) ≃ (I × K) where
  toFun l := (l.1,s l.1 * s l.1 + l.2)
  invFun p := (p.1,p.2 - s p.1 * s p.1)
  left_inv := by rintro ⟨i,b⟩; dsimp; congr 1 <;> ring
  right_inv := by rintro ⟨i,b⟩; dsimp; congr 1 <;> ring

theorem matching_flags (s : I ↪ K) (l : I × K) : Flags s l (matching s l) := rfl

variable {P L V W : Type}

def extend (E : P → L → Prop) (F : V → W → Prop) (v : V) (c : L) : P ⊕ V → L ⊕ W → Prop
  | .inl a,.inl b => E a b
  | .inl _,.inr _ => False
  | .inr a,.inl b => a=v ∧ b=c
  | .inr a,.inr b => F a b

theorem extend_square {E : P → L → Prop} {F : V → W → Prop} (hE : Square E) (hF : Square F)
    (v : V) (c : L) : Square (extend E F v c) := by
  intro a b x y ax ay bx by'
  cases a <;> cases b <;> cases x <;> cases y <;> simp_all [extend,Square] <;> grind

end PEqualNP.Outside.L_meta_17440.Fabric
