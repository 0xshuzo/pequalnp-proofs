import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_695_aux.Endpoint

open Finset
abbrev Pair (n : Nat) := Finset (Fin n) × Finset (Fin n)

theorem liftRows {n k r : Nat} (A : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → Finset (Fin n)) (size : ∀ x∈A, x.card=k)
    (inc : ∀ x∈A, x ⊆ f x) (col : ∀ x∈A, (f x).card=r)
    (no1 : ∀ x∈A,∀ z∈A,(z \\ f x).card≠1) :
    (n-r)*A.card ≤ n.choose (k+1) := by
  classical
  let marks (x : Finset (Fin n)) := ((f x)ᶜ).image (fun i => insert i x)
  have unique {x z : Finset (Fin n)} (hx : x∈A) (hz : z∈A) {i : Fin n}
      (hi : i∉f x) (sub : z⊆insert i x) : z=x := by
    have iz : i∉z := by
      intro hit
      have eq : z \\ f x = {i} := by
        ext a
        constructor
        · intro ha
          obtain ⟨az,na⟩ := mem_sdiff.mp ha
          rcases mem_insert.mp (sub az) with h|h
          · exact mem_singleton.mpr h
          · exact (na (inc x hx h)).elim
        · intro ha
          rw [mem_singleton.mp ha]
          exact mem_sdiff.mpr ⟨hit,hi⟩
      exact no1 x hx z hz (by rw [eq,card_singleton])
    apply eq_of_subset_of_card_le _ (by rw [size x hx,size z hz])
    intro a ha
    rcases mem_insert.mp (sub ha) with e|h
    · exact (iz (e ▸ ha)).elim
    · exact h
  have dis : (A : Set _).PairwiseDisjoint marks := by
    intro x hx z hz ne
    apply Finset.disjoint_left.mpr
    rintro t ht hs
    obtain ⟨i,hi,ei⟩ := mem_image.mp ht
    obtain ⟨j,_,ej⟩ := mem_image.mp hs
    apply ne
    apply Eq.symm
    apply unique hx hz (mem_compl.mp hi)
    rw [ei,←ej]
    exact subset_insert _ _
  have sz (x) (hx : x∈A) : (marks x).card=n-r := by
    have inj : Set.InjOn (fun i : Fin n => insert i x) ((↑((f x)ᶜ)) : Set (Fin n)) := by
      intro i hi j hj he
      have h : i∈insert j x := he ▸ mem_insert_self i x
      exact (mem_insert.mp h).resolve_right (fun ix => mem_compl.mp hi (inc x hx ix))
    change (((f x)ᶜ).image _).card=n-r
    rw [card_image_of_injOn inj,card_compl,Fintype.card_fin,col x hx]
  have bound : A.biUnion marks ⊆ (univ : Finset (Fin n)).powersetCard (k+1) := by
    intro t ht
    obtain ⟨x,hx,ht⟩ := mem_biUnion.mp ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_insert_of_notMem (fun h => mem_compl.mp hi (inc x hx h)),size x hx]⟩
  have cap := card_le_card bound
  rw [card_biUnion dis,card_powersetCard,card_univ,Fintype.card_fin] at cap
  simpa only [sum_congr rfl sz,sum_const,nsmul_eq_mul,Nat.mul_comm A.card] using cap

theorem rowsBound (k g : Nat) (S : Finset (Pair (2*k+g)))
    (ok : ∀ p∈S,p.1.card=k ∧ p.2.card=k+g ∧ p.1⊆p.2)
    (no1 : ∀p∈S,∀q∈S,(p.1 \\ q.2).card≠1) :
    k*(S.image Prod.fst).card ≤ (2*k+g).choose (k+1) := by
  classical
  let A := S.image Prod.fst
  have pick (x : Finset (Fin (2*k+g))) : ∃ y, x∈A → (x,y)∈S := by
    by_cases h : x∈A
    · obtain ⟨⟨a,b⟩,hp,e⟩ := mem_image.mp h
      exact ⟨b,fun _ => e ▸ hp⟩
    · exact ⟨∅,fun hh => (h hh).elim⟩
  choose f hf using pick
  have b := liftRows (k:=k) (r:=k+g) A f (fun x hx => (ok _ (hf x hx)).1)
    (fun x hx => (ok _ (hf x hx)).2.2) (fun x hx => (ok _ (hf x hx)).2.1)
    (fun x hx z hz => no1 _ (hf z hz) _ (hf x hx))
  simpa only [show 2*k+g-(k+g)=k by omega] using b

end PEqualNP.Outside.L_clb_695_aux.Endpoint
