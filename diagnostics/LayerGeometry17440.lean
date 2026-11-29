import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17440.Layer
open Finset
variable {P L U V J : Type}

def Square {P L : Type} (E : P → L → Prop) := ∀ a b x y, E a x → E a y → E b x → E b y → a=b ∨ x=y

def relation (E : P → L → Prop) (H : U → V → Prop) (toOld : J → L) (port : U) :
    P ⊕ (J × U) → L ⊕ (J × V) → Prop
  | .inl a,.inl b => E a b
  | .inl _,.inr _ => False
  | .inr (j,u),.inl b => u=port ∧ b=toOld j
  | .inr (j,u),.inr (k,v) => j=k ∧ H u v

theorem square {E : P → L → Prop} {H : U → V → Prop} (toOld : J → L) (port : U)
    (olde : Square E) (newh : Square H) : Square (relation E H toOld port) := by
  rintro (a|⟨i,a⟩) (b|⟨j,b⟩) (x|⟨k,x⟩) (y|⟨t,y⟩) ax ay bx by' <;>
    simp only [relation,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,reduceCtorEq] at * <;>
    first | contradiction | grind [Square]

variable [Fintype P] [Fintype L] [Fintype U] [Fintype V] [Fintype J]
variable [DecidableEq P] [DecidableEq L] [DecidableEq U] [DecidableEq V] [DecidableEq J]

noncomputable def row {A B : Type} [Fintype B] (f : A → B → Prop) (a : A) : Finset B := by
  classical exact univ.filter (f a)
noncomputable def col {A B : Type} [Fintype A] (f : A → B → Prop) (b : B) : Finset A := by
  classical exact univ.filter (fun a => f a b)
@[simp] theorem rowmem {A B : Type} [Fintype B] (f : A → B → Prop) (a : A) (b : B) : b∈row f a ↔ f a b := by classical simp [row]
@[simp] theorem colmem {A B : Type} [Fintype A] (f : A → B → Prop) (a : A) (b : B) : a∈col f b ↔ f a b := by classical simp [col]

theorem old_row (E : P → L → Prop) (H : U → V → Prop) (t : J → L) (p : U) (a : P) :
    (row (relation E H t p) (.inl a)).card=(row E a).card := by
  classical
  have eq : row (relation E H t p) (.inl a) = (row E a).image Sum.inl := by
    ext z; cases z <;> simp [Finset.mem_image,relation]
  rw [eq,card_image_of_injective _ Sum.inl_injective]

theorem fresh_col (E : P → L → Prop) (H : U → V → Prop) (t : J → L) (p : U) (j : J) (v : V) :
    (col (relation E H t p) (.inr (j,v))).card=(col H v).card := by
  classical
  let emb := fun a : U => Sum.inr (α:=P) (j,a)
  have inj : Function.Injective emb := by intro a b h; exact congrArg Prod.snd (Sum.inr.inj h)
  have eq : col (relation E H t p) (.inr (j,v)) = (col H v).image emb := by
    ext z; rcases z with a|⟨k,u⟩ <;> simp [Finset.mem_image,relation,emb,eq_comm,and_comm]
  rw [eq,card_image_of_injective _ inj]

theorem fresh_row (E : P → L → Prop) (H : U → V → Prop) (t : J → L) (p : U) (j : J) (a : U) :
    (row (relation E H t p) (.inr (j,a))).card=(row H a).card+(if a=p then 1 else 0) := by
  classical
  let emb := fun v : V => Sum.inr (α:=L) (j,v)
  have inj : Function.Injective emb := by intro x y h; exact congrArg Prod.snd (Sum.inr.inj h)
  let src := (row H a).image emb
  have nmem : Sum.inl (t j) ∉ src := by simp [src,emb]
  have size : src.card=(row H a).card := card_image_of_injective _ inj
  by_cases h : a=p
  · have eq : row (relation E H t p) (.inr (j,a))=insert (.inl (t j)) src := by
      ext z; rcases z with l|⟨k,v⟩ <;> simp [relation,src,emb,h,Finset.mem_image,eq_comm,and_comm]
    rw [eq,card_insert_of_notMem nmem,size,if_pos h]
  · have eq : row (relation E H t p) (.inr (j,a))=src := by
      ext z; rcases z with l|⟨k,v⟩ <;> simp [relation,src,emb,h,Finset.mem_image,eq_comm,and_comm]
    rw [eq,size,if_neg h,Nat.add_zero]

theorem old_col (E : P → L → Prop) (H : U → V → Prop) (t : J → L) (p : U) (b : L) :
    (col (relation E H t p) (.inl b)).card=(col E b).card+(univ.filter (fun j => t j=b)).card := by
  classical
  let emb := fun j : J => Sum.inr (α:=P) (j,p)
  have inj : Function.Injective emb := by intro x y h; exact congrArg Prod.fst (Sum.inr.inj h)
  let A := (col E b).image (Sum.inl (β:=J × U))
  let B := (univ.filter (fun j => t j=b)).image emb
  have dis : Disjoint A B := by apply Finset.disjoint_left.mpr; simp [A,B,emb]
  have eq : col (relation E H t p) (.inl b)=A∪B := by
    ext z; rcases z with a|⟨k,u⟩ <;> simp [relation,A,B,emb,Finset.mem_image,eq_comm,and_comm]
  rw [eq,card_union_of_disjoint dis,show A.card=(col E b).card from card_image_of_injective _ Sum.inl_injective,
    show B.card=_ from card_image_of_injective _ inj]

end PEqualNP.Outside.L_meta_17440.Layer
