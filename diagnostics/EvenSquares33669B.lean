import Mathlib
import PEqualNP.Defs

namespace EvenSquares33669
/-- A perfect matching of disjoint 4-cycles chooses one adjacent right vertex for
each left vertex, with no repeated right vertex in a component. -/
abbrev Squares (I : Type) := {f : I → Bool → Bool // ∀ i, Function.Injective (f i)}

def swapBit (bit a : Bool) : Bool := if a then !bit else bit

theorem inject_swap (bit : Bool) : Function.Injective (swapBit bit) := by
  intro a b h
  cases a <;> cases b <;> cases bit <;> simp_all [swapBit]

theorem classifies (f : Bool → Bool) (good : Function.Injective f) (a : Bool) :
    swapBit (f false) a = f a := by
  cases a with
  | false => rfl
  | true =>
    have ne : f false ≠ f true := fun h => Bool.false_ne_true (good h)
    cases h0 : f false <;> cases h1 : f true <;> simp_all [swapBit]

def cube (I : Type) : Squares I ≃ (I → Bool) where
  toFun f i := f.1 i false
  invFun x := ⟨fun i => swapBit (x i),fun i => inject_swap (x i)⟩
  left_inv f := by
    apply Subtype.ext
    funext i a
    exact classifies _ (f.2 i) a
  right_inv _ := rfl

def isolated {I J : Type} (P : (I → Bool) → Prop) :
    {f : Squares (I ⊕ J) // P (fun i => (cube _ f) (.inl i))} ≃
      {x : I → Bool // P x} × (J → Bool) where
  toFun f := (⟨fun i => (cube _ f.1) (.inl i),f.2⟩,fun j => (cube _ f.1) (.inr j))
  invFun p := ⟨(cube _).symm (Sum.elim p.1.1 p.2),by simp only [Equiv.apply_symm_apply]; exact p.1.2⟩
  left_inv f := by
    apply Subtype.ext
    apply (cube _).injective
    simp only [Equiv.apply_symm_apply]
    funext i
    cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨x,h⟩,y⟩
    simp only [Equiv.apply_symm_apply] <;> rfl

theorem unseen_components (a b : Nat) (P : (Fin a → Bool) → Prop) :
    Nat.card {f : Squares (Fin a ⊕ Fin b) // P (fun i => (cube _ f) (.inl i))} =
      Nat.card {x : Fin a → Bool // P x} * 2^b := by
  classical
  rw [Nat.card_congr (isolated P),Nat.card_prod]
  simp

theorem modulo_blind (a b p : Nat) (h : p≤b) (P : (Fin a → Bool) → Prop) :
    Nat.card {f : Squares (Fin a ⊕ Fin b) // P (fun i => (cube _ f) (.inl i))} % (2^p)=0 := by
  rw [unseen_components]
  apply Nat.mod_eq_zero_of_dvd
  refine dvd_trans (pow_dvd_pow 2 h) ?_
  exact dvd_mul_left _ _

end EvenSquares33669
