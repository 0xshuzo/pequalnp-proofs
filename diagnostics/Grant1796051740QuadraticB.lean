import PEqualNP.Defs

namespace ForcedBlank
open Finset
def flip (a b : Bool) := xor a b

theorem force (x y z w h p q s t : Bool)
    (parallel : flip x y = flip z w)
    (colors : flip p q ≠ flip s t)
    (miss₁ : ¬ (flip x h = p ∧ flip y h = q))
    (miss₂ : ¬ (flip z h = s ∧ flip w h = t)) :
    h = flip (!(flip x p))
      ((flip (flip x y) (flip p q)) && (flip (flip x z) (flip p s))) := by
  revert p q s t
  cases x <;> cases y <;> cases z <;> cases w <;> cases h <;> decide +kernel

def phase {J : Type*} (A B C : J → Bool) (p q s : Bool) (j : J) :=
  flip (!(flip (A j) p)) ((flip (flip (A j) (B j)) (flip p q)) &&
    (flip (flip (A j) (C j)) (flip p s)))

theorem errors {J : Type*} [Fintype J] [DecidableEq J] (A B C D H : J → Bool)
    (p q s t : Bool) (T U : Finset J)
    (par : ∀ j, flip (A j) (B j) = flip (C j) (D j))
    (cl : flip p q ≠ flip s t)
    (m₁ : ∀ j ∉ T, ¬ (flip (A j) (H j) = p ∧ flip (B j) (H j) = q))
    (m₂ : ∀ j ∉ U, ¬ (flip (C j) (H j) = s ∧ flip (D j) (H j) = t)) :
    (univ.filter (fun j => H j ≠ phase A B C p q s j)).card ≤ T.card+U.card := by
  apply le_trans _ (Finset.card_union_le T U)
  apply Finset.card_le_card
  intro j hj
  by_contra h
  have hT : j ∉ T := fun e => h (Finset.mem_union_left _ e)
  have hU : j ∉ U := fun e => h (Finset.mem_union_right _ e)
  exact (Finset.mem_filter.mp hj).2
    (force _ _ _ _ _ _ _ _ _ (par j) cl (m₁ j hT) (m₂ j hU))
end ForcedBlank
