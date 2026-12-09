import Mathlib

namespace MatchingRectangleFloor.PointedLayer
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]

def embed : J ↪ Option J := ⟨some,Option.some_injective J⟩
def choose (a : Finset J) (v : Bool) : Finset (Option J) :=
  if v then insert none (aᶜ.map embed) else a.map embed

theorem member (a : Finset J) (v : Bool) (j : J) :
    some j ∈ choose a v ↔ if v then j∉a else j∈a := by
  cases v <;> simp [choose,embed,mem_map]

theorem root (a : Finset J) (v : Bool) : none ∈ choose a v ↔ v = true := by
  cases v <;> simp [choose,embed,mem_map]

theorem injective (v : Bool) : Function.Injective (fun a : Finset J => choose a v) := by
  intro a b h
  ext j
  have eq : some j∈choose a v ↔ some j∈choose b v := by rw [h]
  rw [member,member] at eq
  cases v <;> simpa using eq

theorem point_forget (Q : Finset (Option J)) :
    ((univ.filter (fun j => some j∈Q)).map embed) = Q.erase none := by
  ext u
  cases u <;> simp [embed,mem_map]

theorem image_layer (l : ℕ) (hj : Fintype.card J+1=2*l) (v : Bool) :
    ((univ : Finset J).powersetCard l).image (fun a => choose a v) =
      ((univ : Finset (Option J)).powersetCard l).filter (fun Q => decide (none∈Q)=v) := by
  classical
  ext Q
  constructor
  · intro hit
    obtain ⟨a,hal,rfl⟩ := mem_image.mp hit
    have ha := (mem_powersetCard.mp hal).2
    have n : none∉aᶜ.map embed := by simp [embed,mem_map]
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
    · cases v <;> simp [choose,n,card_compl,ha] <;> omega
    · cases v <;> simp [root]
  · intro hit
    obtain ⟨ht,hv⟩ := mem_filter.mp hit
    have sz := (mem_powersetCard.mp ht).2
    let a := univ.filter (fun j => some j∈Q)
    have em : a.map embed=Q.erase none := point_forget Q
    have cnt : a.card=(Q.erase none).card := (card_map _).symm.trans (congrArg card em)
    cases v with
    | false =>
      have hn : none∉Q := by simpa using hv
      have eq : a.map embed=Q := em.trans (erase_eq_of_notMem hn)
      exact mem_image.mpr ⟨a,mem_powersetCard.mpr ⟨subset_univ _, by simpa [hn,sz] using cnt⟩,eq⟩
    | true =>
      have hn : none∈Q := by simpa using hv
      have size : (aᶜ).card=l := by
        rw [card_erase_of_mem hn,sz] at cnt
        rw [card_compl]
        omega
      refine mem_image.mpr ⟨aᶜ,mem_powersetCard.mpr ⟨subset_univ _,size⟩,?_⟩
      simp [choose,em,hn]

/-- Every local density numerator is a count of the actual conditional
slice. There is one preimage per choice; no multiplicities are dropped. -/
theorem conditional_count (l : ℕ) (hj : Fintype.card J+1=2*l) (v : Bool)
    (test : Finset (Option J) → Bool) :
    (((univ : Finset J).powersetCard l).filter (fun a => test (choose a v)=true)).card =
    ((((univ : Finset (Option J)).powersetCard l).filter (fun Q => decide (none∈Q)=v)).filter
      (fun Q => test Q=true)).card := by
  rw [← image_layer l hj v]
  let S := (univ : Finset J).powersetCard l
  let L := S.filter (fun a => test (choose a v)=true)
  have eq : L.image (fun a => choose a v) = (S.image (fun a => choose a v)).filter (fun Q => test Q=true) := by
    ext Q
    simp [L,mem_image]
    aesop
  exact (card_image_of_injective L (injective v)).symm.trans (congrArg card eq)

end MatchingRectangleFloor.PointedLayer
