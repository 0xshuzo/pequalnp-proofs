import PEqualNP.Defs
namespace Eighteen
open Finset
abbrev Sign := Fin 3 → Bool
def flip (a : Sign) : Sign := fun i => !(a i)
lemma injFlip : Function.Injective flip := by
  intro a b h
  funext i
  simpa [flip] using congrArg Bool.not (congrFun h i)
lemma minOverlap (S : Finset Sign) (h : S.card = 5) : 2 ≤ (S ∩ S.image flip).card := by
  have u := card_union_add_card_inter S (S.image flip)
  have v := card_le_univ (S ∪ S.image flip)
  rw [card_image_of_injective _ injFlip, h] at u
  change _ ≤ 8 at v
  omega
theorem bound (S T : Finset Sign) (h : S.card ≤ 5) (k : T.card ≤ 5) :
    ((S ×ˢ T) ∪ (S.image flip ×ˢ T.image flip)).card ≤ 46 := by
  set A := S ×ˢ T
  set B := S.image flip ×ˢ T.image flip
  have a : A.card = S.card * T.card := Finset.card_product _ _
  have b : B.card = S.card * T.card := by
    simp [B,card_image_of_injective _ injFlip]
  have u := card_union_add_card_inter A B
  by_cases hs : S.card ≤ 4
  · have l := Nat.mul_le_mul hs k
    omega
  by_cases ht : T.card ≤ 4
  · have l := Nat.mul_le_mul h ht
    omega
  have sub : ((S ∩ S.image flip) ×ˢ (T ∩ T.image flip)) ⊆ A ∩ B := by
    intro p hp
    obtain ⟨x,y⟩ := mem_product.mp hp
    obtain ⟨sx,fx⟩ := mem_inter.mp x
    obtain ⟨sy,fy⟩ := mem_inter.mp y
    exact mem_inter.mpr ⟨mem_product.mpr ⟨sx,sy⟩,mem_product.mpr ⟨fx,fy⟩⟩
  have low := card_le_card sub
  rw [card_product] at low
  have four := Nat.mul_le_mul (minOverlap S (by omega)) (minOverlap T (by omega))
  have top := Nat.mul_le_mul h k
  omega

theorem loss {J : Type*} [DecidableEq J] (x y : J → Sign) (H : J → Bool)
    (S T : Finset Sign) (hs : S.card ≤ 5) (ht : T.card ≤ 5)
    (P : Finset J) (surj : Function.Surjective (fun j => (x j,y j)))
    (A : ∀ j∉P, (fun i => xor (x j i) (H j)) ∈ S)
    (B : ∀ j∉P, (fun i => xor (y j i) (H j)) ∈ T) : 18 ≤ P.card := by
  classical
  let good := (S ×ˢ T) ∪ (S.image flip ×ˢ T.image flip)
  let out := P.image (fun j => (x j,y j))
  have sub : (univ : Finset (Sign × Sign)) ⊆ good ∪ out := by
    intro p _
    obtain ⟨j,rfl⟩ := surj p
    by_cases hj : j ∈ P
    · exact mem_union_right _ (mem_image.mpr ⟨j,hj,rfl⟩)
    apply mem_union_left
    have l := A j hj
    have r := B j hj
    cases flag : H j with
    | false =>
      apply mem_union_left
      apply mem_product.mpr
      simpa [flag] using And.intro l r
    | true =>
      apply mem_union_right
      apply mem_product.mpr
      refine ⟨mem_image.mpr ⟨_,l,?_⟩, mem_image.mpr ⟨_,r,?_⟩⟩ <;>
        funext i <;> simp [flip,flag]
  have le := card_le_card sub
  change 64 ≤ _ at le
  have cover := card_union_le good out
  have c : good.card ≤ 46 := bound _ _ hs ht
  have q : out.card ≤ P.card := card_image_le
  omega
end Eighteen
