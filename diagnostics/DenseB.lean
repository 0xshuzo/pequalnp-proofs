import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_695_aux.Endpoint

open Finset
abbrev Pair (n : Nat) := Finset (Fin n) × Finset (Fin n)

theorem liftRows {n k r : Nat} (A : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → Finset (Fin n)) (size : ∀ x∈A, x.card=k)
    (inc : ∀ x∈A, x ⊆ f x) (col : ∀ x∈A, (f x).card=r)
    (no1 : ∀ x∈A,∀ z∈A,(z \ f x).card≠1) :
    (n-r)*A.card ≤ n.choose (k+1) := by
  classical
  let marks (x : Finset (Fin n)) := ((f x)ᶜ).image (fun i => insert i x)
  have unique {x z : Finset (Fin n)} (hx : x∈A) (hz : z∈A) {i : Fin n}
      (hi : i∉f x) (sub : z⊆insert i x) : z=x := by
    have iz : i∉z := by
      intro hit
      have eq : z \ f x = {i} := by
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
      have he' : insert i x=insert j x := he
      have h : i∈insert j x := by rw [←he']; exact mem_insert_self i x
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
  rw [sum_congr rfl sz,sum_const,nsmul_eq_mul] at cap
  rw [Nat.mul_comm]
  exact cap

theorem rowsBound (k g : Nat) (S : Finset (Pair (2*k+g)))
    (ok : ∀ p∈S,p.1.card=k ∧ p.2.card=k+g ∧ p.1⊆p.2)
    (no1 : ∀p∈S,∀q∈S,(p.1 \ q.2).card≠1) :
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


theorem chooseCore {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (S : Finset (X × Y)) (d : Nat) :
    ∃ T ⊆ S, (S \ T).card ≤ d*((S.image Prod.fst).card+(S.image Prod.snd).card) ∧
      (∀ p∈T,d ≤ (T.filter (fun q=>q.1=p.1)).card ∧ d ≤ (T.filter (fun q=>q.2=p.2)).card) := by
  classical
  let cost (T : Finset (X × Y)) := (S \ T).card + d*((T.image Prod.fst).card+(T.image Prod.snd).card)
  obtain ⟨T,ht,hmin⟩ := Finset.exists_min_image S.powerset cost ⟨S,mem_powerset.mpr (Subset.rfl)⟩
  have sub := mem_powerset.mp ht
  have Tcost := hmin S (mem_powerset.mpr (Subset.rfl))
  change (S \ T).card + _ ≤ (S \ S).card + _ at Tcost
  have nil : (S \ S).card=0 := by simp
  rw [nil,zero_add] at Tcost
  refine ⟨T,sub,(Nat.le_add_right _ _).trans Tcost,?_⟩
  have remove (U : Finset (X × Y)) (hU : U⊆T)
      (drop : (U.image Prod.fst).card+(U.image Prod.snd).card < (T.image Prod.fst).card+(T.image Prod.snd).card) :
      d ≤ (T \ U).card := by
    have better := hmin U (mem_powerset.mpr (hU.trans sub))
    dsimp [cost] at better
    have b := Nat.mul_le_mul_left d (show (U.image Prod.fst).card+(U.image Prod.snd).card+1 ≤ _ from drop)
    have ca := card_sdiff_add_card_eq_card hU
    have cb := card_sdiff_add_card_eq_card sub
    have cc := card_sdiff_add_card_eq_card (hU.trans sub)
    rw [Nat.mul_add,Nat.mul_one] at b
    omega
  intro p hp
  constructor
  · let U := T.filter (fun q=>q.1≠p.1)
    have hU : U⊆T := filter_subset _ _
    have inc : U.image Prod.fst ⊆ (T.image Prod.fst).erase p.1 := by
      intro z hz
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
      exact mem_erase.mpr ⟨(mem_filter.mp hq).2,mem_image_of_mem _ (hU hq)⟩
    have fall := card_le_card inc
    have weak := card_le_card (Finset.image_subset_image (f:=Prod.snd) hU)
    have loss := card_erase_add_one (mem_image_of_mem Prod.fst hp)
    have out := remove U hU (by omega)
    have eq : T \ U = T.filter (fun q=>q.1=p.1) := by ext q; by_cases h : q∈T <;> simp [U,h]
    rwa [eq] at out
  · let U := T.filter (fun q=>q.2≠p.2)
    have hU : U⊆T := filter_subset _ _
    have inc : U.image Prod.snd ⊆ (T.image Prod.snd).erase p.2 := by
      intro z hz
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
      exact mem_erase.mpr ⟨(mem_filter.mp hq).2,mem_image_of_mem _ (hU hq)⟩
    have fall := card_le_card inc
    have weak := card_le_card (Finset.image_subset_image (f:=Prod.fst) hU)
    have loss := card_erase_add_one (mem_image_of_mem Prod.snd hp)
    have out := remove U hU (by omega)
    have eq : T \ U = T.filter (fun q=>q.2=p.2) := by ext q; by_cases h : q∈T <;> simp [U,h]
    rwa [eq] at out

theorem colsBound (k g : Nat) (S : Finset (Pair (2*k+g)))
    (ok : ∀ p∈S,p.1.card=k ∧ p.2.card=k+g ∧ p.1⊆p.2)
    (no1 : ∀p∈S,∀q∈S,(p.1 \ q.2).card≠1) :
    k*(S.image Prod.snd).card ≤ (2*k+g).choose (k+1) := by
  classical
  let c (x : Finset (Fin (2*k+g))) := xᶜ
  let flip (p : Pair (2*k+g)) : Pair (2*k+g) := (c p.2,c p.1)
  have cinj : Function.Injective c := by
    intro u v h
    simpa only [c,compl_compl] using congrArg c h
  have sz' : ∀ p∈S.image flip,p.1.card=k ∧ p.2.card=k+g ∧ p.1⊆p.2 := by
    intro p hp
    obtain ⟨a,ha,ea⟩ := mem_image.mp hp
    subst p
    obtain ⟨x,y,xy⟩ := ok a ha
    simp only [flip,c,card_compl,Fintype.card_fin,x,y]
    exact ⟨by omega,by omega,fun i h => mem_compl.mpr (fun hi => mem_compl.mp h (xy hi))⟩
  have du (a b : Finset (Fin (2*k+g))) : aᶜ \ bᶜ = b \ a := by ext i; simp [mem_sdiff,and_comm]
  have no' : ∀p∈S.image flip,∀q∈S.image flip,(p.1 \ q.2).card≠1 := by
    intro p hp q hq
    obtain ⟨a,ha,ea⟩ := mem_image.mp hp
    obtain ⟨b,hb,eb⟩ := mem_image.mp hq
    subst p; subst q
    simpa only [flip,c,du] using no1 b hb a ha
  have eq : (S.image flip).image Prod.fst = (S.image Prod.snd).image c := by
    rw [image_image,image_image]; rfl
  have price := rowsBound k g _ sz' no'
  rw [eq,card_image_of_injective _ cinj] at price
  exact price

theorem denseCore (k g d : Nat) (S : Finset (Pair (2*k+g))) (hg : 1 ≤ g) (small : g^2 ≤ k)
    (ok : ∀ p∈S,p.1.card=k ∧ p.2.card=k+g ∧ p.1⊆p.2)
    (no1 : ∀p∈S,∀q∈S,(p.1 \ q.2).card≠1) :
    ∃ T ⊆ S, k*(S \ T).card ≤ 4*d*(2*k+g).choose k ∧
      (∀ p∈T,d ≤ (T.filter (fun q=>q.1=p.1)).card ∧ d ≤ (T.filter (fun q=>q.2=p.2)).card) := by
  classical
  obtain ⟨T,sub,del,core⟩ := chooseCore S d
  refine ⟨T,sub,?_,core⟩
  let n := 2*k+g
  have adj : n.choose (k+1)*(k+1)=n.choose k*(n-k) := by
    simpa using (Nat.choose_mul (n:=n) (k:=k+1) (s:=k) (by omega))
  have bound : n.choose (k+1) ≤ 2*n.choose k := by
    apply (Nat.mul_le_mul_right_iff (by omega : 0 < k+1)).mp
    rw [adj]
    have gk : g ≤ k := by nlinarith [Nat.mul_le_mul_left g hg]
    have coef : n-k ≤ 2*(k+1) := by dsimp [n]; omega
    exact (Nat.mul_le_mul_left _ coef).trans (le_of_eq (by ring))
  have sum := Nat.add_le_add (rowsBound k g S ok no1) (colsBound k g S ok no1)
  rw [←Nat.mul_add] at sum
  calc
    k*(S \ T).card ≤ k*(d*((S.image Prod.fst).card+(S.image Prod.snd).card)) := Nat.mul_le_mul_left _ del
    _ = d*(k*((S.image Prod.fst).card+(S.image Prod.snd).card)) := by ring
    _ ≤ d*(n.choose (k+1)+n.choose (k+1)) := Nat.mul_le_mul_left _ sum
    _ ≤ d*(2*n.choose k+2*n.choose k) := Nat.mul_le_mul_left _ (Nat.add_le_add bound bound)
    _ = _ := by dsimp only [n]; ring


def Eligible (k g : Nat) (S : Finset (Pair (2*k+g))) : Prop :=
    (∀ p∈S,p.1.card=k ∧ p.2.card=k+g ∧ p.1⊆p.2) ∧
    (∀p∈S,∀q∈S,(p.1 \ q.2).card≠1)

def MinDegree (d : Nat) {n : Nat} (T : Finset (Pair n)) : Prop :=
    ∀ p∈T,d ≤ (T.filter (fun q=>q.1=p.1)).card ∧ d ≤ (T.filter (fun q=>q.2=p.2)).card

theorem enough (d : Nat) :
    (∃ C : Nat,∀ k g (S : Finset (Pair (2*k+g))),1 ≤ g → g^2 ≤ k → Eligible k g S →
      k*S.card ≤ C*(2*k+g).choose k) ↔
    (∃ C : Nat,∀ k g (S : Finset (Pair (2*k+g))),1 ≤ g → g^2 ≤ k → Eligible k g S →
      MinDegree d S → k*S.card ≤ C*(2*k+g).choose k) := by
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun k g S hg hs ok _ => h k g S hg hs ok⟩
  · rintro ⟨C,h⟩
    refine ⟨4*d+C,?_⟩
    intro k g S hg hs ok
    obtain ⟨T,sub,price,deg⟩ := denseCore k g d S hg hs ok.1 ok.2
    have okT : Eligible k g T := ⟨fun p hp => ok.1 p (sub hp),fun p hp q hq => ok.2 p (sub hp) q (sub hq)⟩
    have core := h k g T hg hs okT deg
    have pieces := card_sdiff_add_card_eq_card sub
    calc
      k*S.card = k*(S \ T).card+k*T.card := by rw [←Nat.mul_add,pieces]
      _ ≤ 4*d*(2*k+g).choose k+C*(2*k+g).choose k := Nat.add_le_add price core
      _ = _ := (Nat.add_mul ..).symm

end PEqualNP.Outside.L_clb_695_aux.Endpoint
