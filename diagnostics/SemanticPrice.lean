import PEqualNP.Defs
namespace PEqualNP.Outside.Lpcx177SemanticPrice

open PEqualNP.ProofComplexity
variable {V X : Type} [DecidableEq V] [DecidableEq X]

theorem extend {J : Type} {α : Nat} {π : List J} (tags : J → Finset X)
    {old parent : Finset X} {R : J} (oldSize : old.card ≤ α * π.length)
    (contains : ∀ C ∈ π, tags C ⊆ old) (paid : parent ⊆ old)
    (fee : ((tags R) \ parent).card ≤ α) :
    ∃ S : Finset X, S.card ≤ α * (R::π).length ∧ ∀ C ∈ R :: π, tags C ⊆ S := by
  classical
  let feeSet := tags R \ parent
  refine ⟨feeSet ∪ old, ?_, ?_⟩
  · have hc := Finset.card_union_le feeSet old
    have hf : feeSet.card ≤ α := fee
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega
  · intro C h x hx
    rcases List.mem_cons.mp h with rfl | inTail
    · by_cases hp : x ∈ parent
      · exact Finset.mem_union_right _ (paid hp)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hp⟩)
    · exact Finset.mem_union_right _ (contains _ inTail hx)

theorem physicalPrice {F : Set (LinClause V)} {π : List (LinClause V)}
    (der : IsLinDerivation F π) (B : LinClause V → Prop)
    (available : ∀ C ∈ π, B C) (tags : LinClause V → Finset X) (α : Nat)
    (base : ∀ C ∈ F, B C → (tags C).card ≤ α)
    (unary : ∀ C D, B C → B D → (∀ a, LinClauseSat a C → LinClauseSat a D) →
      ((tags D) \ (tags C)).card ≤ α)
    (binary : ∀ C D R, B C → B D → B R → IsLinResolvent C D R →
      ((tags R) \ (tags C ∪ tags D)).card ≤ α) :
    ∀ R ∈ π, (tags R).card ≤ α * π.length := by
  classical
  suffices bound : ∃ S : Finset X, S.card ≤ α * π.length ∧ ∀ R ∈ π, tags R ⊆ S by
    obtain ⟨S,h,inc⟩ := bound
    exact fun R hm => (Finset.card_le_card (inc R hm)).trans h
  induction der with
  | nil => exact ⟨∅,by simp,by simp⟩
  | @ax tail C before isRaw ih =>
    obtain ⟨S,h,inc⟩ := ih (fun c hc => available _ (List.mem_cons_of_mem _ hc))
    apply extend tags h inc (Finset.empty_subset S)
    simpa using base C isRaw (available _ (by simp))
  | @weak tail C D before hc step ih =>
    have bt := fun (c : LinClause V) (hm : c ∈ tail) => available c (List.mem_cons_of_mem _ hm)
    obtain ⟨S,h,inc⟩ := ih bt
    exact extend tags h inc (inc C hc) (unary C D (bt C hc) (available _ (by simp)) step)
  | @res tail C D R before hc hd step ih =>
    have bt := fun (c : LinClause V) (hm : c ∈ tail) => available c (List.mem_cons_of_mem _ hm)
    obtain ⟨S,h,inc⟩ := ih bt
    exact extend tags h inc (Finset.union_subset (inc C hc) (inc D hd))
      (binary C D R (bt C hc) (bt D hd) (available _ (by simp)) step)

end PEqualNP.Outside.Lpcx177SemanticPrice

