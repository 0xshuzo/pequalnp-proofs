import PEqualNP.Defs

namespace SplitSignal9822

def Factors {A B : Type} (f : A → B → Bool) : Prop :=
  ∃ h : A → Bool, ∃ g : Bool → B → Bool, ∀ a b, f a b = g (h a) b

theorem threeRows {A B : Type} (f : A → B → Bool) (x y z : A) (j k l : B)
    (xy : f x j ≠ f y j) (xz : f x k ≠ f z k) (yz : f y l ≠ f z l) :
    ¬ Factors f := by
  rintro ⟨h,g,rep⟩
  have sep (a a' : A) (b : B) (d : f a b ≠ f a' b) : h a ≠ h a' := by
    intro e
    apply d
    rw [rep a b, rep a' b, e]
  have p := sep x y j xy
  have q := sep x z k xz
  have r := sep y z l yz
  cases hx : h x <;> cases hy : h y <;> cases hz : h z <;> simp_all

theorem oneInversion (L U R V D : Bool)
    (localSeen : L = true → D = true)
    (absorbs : D = true → U = true → V = true → L = true ∨ R = true) :
    (L || R || (U && V)) =
      (R || ((L || (U && !D)) && (D || V))) := by
  cases L <;> cases U <;> cases R <;> cases V <;> cases D <;> simp_all

theorem construct {A B C : Type} (L : A → C → Bool) (U : A → Bool)
    (R : B → C → Bool) (V : B → Bool) (D : C → Bool)
    (localSeen : ∀ a c, L a c = true → D c = true)
    (absorbs : ∀ a b c, D c = true → U a = true → V b = true →
      L a c = true ∨ R b c = true) :
    ∃ h : A → C → Bool, ∃ g : Bool → B → C → Bool, ∀ a b c,
       (L a c || R b c || (U a && V b)) = g (h a c) b c := by
  refine ⟨fun a c => L a c || (U a && !(D c)),
    fun t b c => R b c || (t && (D c || V b)), ?_⟩
  intro a b c
  exact oneInversion _ _ _ _ _ (localSeen a c) (absorbs a b c)

end SplitSignal9822
