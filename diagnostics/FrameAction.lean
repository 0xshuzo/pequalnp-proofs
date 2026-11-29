import PEqualNP.Defs

namespace PencilAction9341
open Finset
variable {U H : Type} [DecidableEq U] [DecidableEq H]

def HasBank (one zero : U → U → Prop) (label : H → Finset U)
    (budget : Nat) (roots : Finset H) : Prop :=
  ∃ bank : Finset (Finset U), bank.card ≤ budget ∧
    (∀ tile ∈ bank, ∀ u ∈ tile, ∀ v ∈ tile, ¬one u v) ∧
    (∀ u v, zero u v → ∃ tile ∈ bank, u ∈ tile ∧ v ∈ tile) ∧
    ∀ i ∈ roots, label i ∈ bank

theorem move (one zero : U → U → Prop) (label : H → Finset U)
    (perm : U → U) (onto : Function.Surjective perm)
    (acts : H → H)
    (oneBack : ∀ u v, one (perm u) (perm v) → one u v)
    (zeroBack : ∀ u v, zero (perm u) (perm v) → zero u v)
    (labels : ∀ i, label (acts i) = (label i).image perm)
    {n : Nat} {R : Finset H} (ok : HasBank one zero label n R) :
    HasBank one zero label n (R.image acts) := by
  classical
  obtain ⟨bank,card,valid,cover,anchored⟩ := ok
  let act : Finset U → Finset U := fun tile => tile.image perm
  refine ⟨bank.image act, Finset.card_image_le.trans card, ?_, ?_, ?_⟩
  · intro tile mem u hu v hv bad
    obtain ⟨src,hs,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    exact valid _ hs _ ha _ hb (oneBack _ _ bad)
  · intro u v good
    obtain ⟨a,rfl⟩ := onto u
    obtain ⟨b,rfl⟩ := onto v
    obtain ⟨tile,ht,ha,hb⟩ := cover a b (zeroBack a b good)
    exact ⟨act tile, Finset.mem_image_of_mem _ ht,Finset.mem_image_of_mem _ ha,Finset.mem_image_of_mem _ hb⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [labels]
    exact Finset.mem_image_of_mem act (anchored _ hj)

theorem descent (P : Nat → Prop) (next : Nat → Nat) (base : ¬P 0)
    (lower : ∀ i, 0 < i → next i < i)
    (step : ∀ i, 0 < i → P i → P (next i)) : ∀ i, ¬P i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hz : i = 0
    · subst i
      exact base hi
    · exact ih (next i) (lower i (by omega)) (step i (by omega) hi)
end PencilAction9341
