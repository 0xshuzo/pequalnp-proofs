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
  change choose a v=choose b v at h
  ext j
  have eq : some j∈choose a v ↔ some j∈choose b v := by rw [h]
  rw [member,member] at eq
  cases v <;> by_cases k : j∈a <;> by_cases t : j∈b <;> simp_all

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

namespace MatchingRectangleFloor.PoolCoordinates
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]

/-- On one pool, switching the distinguished coordinate sends the conditional
layer bijectively to the layer with the new distinguished bit. -/
theorem move_layer {I : Type} [Fintype I] [DecidableEq I] (e : Equiv.Perm I)
    (l : ℕ) (i : I) (v : Bool) :
    (((univ : Finset I).powersetCard l).filter (fun a => decide (i∈a)=v)).image
      (fun a => a.map e.toEmbedding) =
    ((univ : Finset I).powersetCard l).filter (fun b => decide (e i∈b)=v) := by
  classical
  ext b
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨at₁,ai⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
    · simpa only [card_map] using (mem_powersetCard.mp at₁).2
    · simpa using ai
  · intro h
    obtain ⟨ht,hi⟩ := mem_filter.mp h
    let a := b.map e.symm.toEmbedding
    have restore : a.map e.toEmbedding=b := by ext z; simp [a,mem_map]
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩,restore⟩
    · simpa [a] using (mem_powersetCard.mp ht).2
    · rw [← restore] at hi
      simpa using hi

theorem image_filter_count {A B : Type} [DecidableEq B]
    (s : Finset A) (f : A → B) (hf : Function.Injective f) (test : B → Bool) :
    (s.filter (fun a => test (f a)=true)).card =
    ((s.image f).filter (fun b => test b=true)).card := by
  classical
  let S := s.filter (fun a => test (f a)=true)
  have both : S.image f=(s.image f).filter (fun b => test b=true) := by
    ext b
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨k,t⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_image.mpr ⟨a,k,rfl⟩,t⟩
    · intro h
      obtain ⟨m,t⟩ := mem_filter.mp h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,t⟩,rfl⟩
  exact (card_image_of_injective S hf).symm.trans (congrArg card both)

/-- Combine the pointed-layer parametrization with the actual rotation. For
each distinguished j the numerator is literally the # members of the fixed
physical family whose j-th bit equals v. -/
theorem physical_numerator (l : ℕ) (hj : Fintype.card J+1=2*l)
    (test : Finset (Option J) → Bool) (j : Option J) (v : Bool) :
    let e := Equiv.swap none j
    (((univ : Finset J).powersetCard l).filter (fun a =>
      test ((PointedLayer.choose a v).map e.toEmbedding) = true)).card =
    ((((univ : Finset (Option J)).powersetCard l).filter (fun a => test a=true)).filter
      (fun a => decide (j∈a)=v)).card := by
  classical
  let e := Equiv.swap none j
  let L := ((univ : Finset (Option J)).powersetCard l).filter (fun a => decide (none∈a)=v)
  have first := PointedLayer.conditional_count l hj v (fun a => test (a.map e.toEmbedding))
  have hinj : Function.Injective (fun a : Finset (Option J) => a.map e.toEmbedding) := by
    intro a b h
    ext z
    have iff : e z ∈ a.map e.toEmbedding ↔ e z ∈ b.map e.toEmbedding := by rw [h]
    simpa using iff
  have next := image_filter_count L (fun a => a.map e.toEmbedding) hinj test
  have mov := move_layer e l none v
  rw [Equiv.swap_apply_left] at mov
  calc
    _ = _ := first
    _ = _ := next
    _ = _ := by
      change ((L.image (fun a => a.map e.toEmbedding)).filter _).card = _
      rw [show L.image (fun a => a.map e.toEmbedding) = _ from mov]
      congr 1
      ext a
      simp only [mem_filter]
      tauto

end MatchingRectangleFloor.PoolCoordinates

namespace MatchingRectangleFloor.PoolLift
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]

theorem swap_emb (e : I ↪ V) (a b z : I) :
    Equiv.swap (e a) (e b) (e z) = e (Equiv.swap a b z) := by
  by_cases za : z=a
  · subst z; simp
  by_cases zb : z=b
  · subst z; simp
  have ea : e z ≠ e a := fun h => za (e.injective h)
  have eb : e z ≠ e b := fun h => zb (e.injective h)
  rw [Equiv.swap_apply_of_ne_of_ne ea eb,Equiv.swap_apply_of_ne_of_ne za zb]

theorem lift_mem (e : I ↪ V) (a b : I) (z : V) (Q : Finset I) :
    Equiv.swap (e a) (e b) z ∈ Q.map e ↔
      z ∈ (Q.map (Equiv.swap a b).toEmbedding).map e := by
  constructor
  · intro h
    obtain ⟨i,hi,eq⟩ := mem_map.mp h
    refine mem_map.mpr ⟨Equiv.swap a b i, mem_map.mpr ⟨i,hi,rfl⟩,?_⟩
    rw [← swap_emb,eq]
    simp
  · intro h
    obtain ⟨t,ht,eq⟩ := mem_map.mp h
    obtain ⟨i,hi,et⟩ := mem_map.mp ht
    subst t; subst z
    exact mem_map.mpr ⟨i,hi,by simp [swap_emb]⟩

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Rotate only the local physical pool; after rotation its full-board
predicate is the same predicate on the appropriately permuted local set. -/
theorem predicate (e : Option J ↪ V) (U : (V → Bool) → Bool) (p : Equiv.Perm V)
    (Q : Finset (Option J)) (j : Option J) :
    U (fun z => decide (((p.trans (Equiv.swap (e none) (e j))) z)∈Q.map e)) =
      U (fun z => decide (p z∈(Q.map (Equiv.swap none j).toEmbedding).map e)) := by
  congr 1
  funext z
  exact decide_congr (lift_mem e none j (p z) Q)

/-- The numerator seen by the rotated public seed for a party with a
fixed bit-family U, before any division or averaging. -/
theorem physical_count (l : ℕ) (hj : Fintype.card J+1=2*l) (e : Option J ↪ V)
    (U : (V → Bool) → Bool) (p : Equiv.Perm V) (j : Option J) (v : Bool) :
    let rot := p.trans (Equiv.swap (e none) (e j))
    let S := (univ : Finset J).powersetCard l
    let T := ((univ : Finset (Option J)).powersetCard l).filter (fun Q =>
      U (fun z => decide (p z∈Q.map e))=true)
    (S.filter (fun a => U (fun z => decide (rot z∈(PointedLayer.choose a v).map e))=true)).card =
      (T.filter (fun Q => decide (j∈Q)=v)).card := by
  dsimp only
  simp_rw [predicate]
  exact PoolCoordinates.physical_numerator l hj (fun Q => U (fun z => decide (p z∈Q.map e))) j v

end MatchingRectangleFloor.PoolLift
