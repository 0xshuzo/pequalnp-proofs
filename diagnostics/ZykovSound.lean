import PEqualNP.Defs

namespace CommonGraph
abbrev G := Nat → Nat → Bool
def Proper (g : G) (f : Nat → Fin 5) := ∀ i j, g i j = true → f i ≠ f j
def neqEdge (g : G) (u v : Nat) : G := fun i j =>
  g i j || ((i == u && j == v) || (i == v && j == u))
def eqEdge (g : G) (u v : Nat) : G := fun i j =>
  g i j || ((i == u && g v j) || (j == u && g i v))
inductive Tree where
| leaf (q : Fin 6 → Nat)
| split (u v : Nat) (yes no : Tree)

def confirms : Tree → G → Bool
| .leaf q, g => (List.finRange 6).all fun i => (List.finRange 6).all fun j =>
    decide (j ≤ i) || g (q i) (q j)
| .split u v a b, g => confirms a (eqEdge g u v) && confirms b (neqEdge g u v)

theorem sound (tr : Tree) (g : G) (ok : confirms tr g = true) (f : Nat → Fin 5) :
    ¬ Proper g f := by
  induction tr generalizing g with
  | leaf q =>
    intro good
    have edges : ∀ i j : Fin 6, j ≤ i ∨ g (q i) (q j) = true := by
      simpa [confirms,List.all_eq_true] using ok
    have inj : Function.Injective (fun i => f (q i)) := by
      intro i j same
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim (good _ _ ((edges i j).resolve_left (not_le_of_gt h)) same)
      · exact h
      · exact False.elim (good _ _ ((edges j i).resolve_left (not_le_of_gt h)) same.symm)
    have impossible := Fintype.card_le_of_injective _ inj
    norm_num at impossible
  | split u v a b ia ib =>
    intro p
    have h := Bool.and_eq_true_iff.mp ok
    by_cases eq : f u = f v
    · apply ia _ h.1
      intro i j e
      simp [eqEdge] at e
      rcases e with old | ⟨rfl,old⟩ | ⟨rfl,old⟩
      · exact p _ _ old
      · rw [eq]
        exact p _ _ old
      · rw [eq]
        exact p _ _ old
    · apply ib _ h.2
      intro i j e
      simp [neqEdge] at e
      rcases e with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact p _ _ old
      · exact eq
      · exact Ne.symm eq

end CommonGraph
