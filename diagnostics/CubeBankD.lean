import PEqualNP.Defs

namespace Crown18820

variable {I : Type} [DecidableEq I] [Fintype I]

def cube (S V : Finset I) : Finset (Finset I) :=
  ((Finset.univ \ S).powerset).image (fun x=>x ∪ V)

theorem cube_card (S V : Finset I) (valid : V ⊆ S) :
    (cube S V).card = 2 ^ (Fintype.card I - S.card) := by
  classical
  unfold cube
  rw [Finset.card_image_of_injOn]
  · simp [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  · intro x hx y hy eq
    have hX := Finset.mem_powerset.mp hx
    have hY := Finset.mem_powerset.mp hy
    change x ∪ V = y ∪ V at eq
    ext i
    constructor
    · intro hi
      have out := (Finset.mem_sdiff.mp (hX hi)).2
      have h : i ∈ y ∪ V := by rw [←eq]; exact Finset.mem_union_left _ hi
      exact (Finset.mem_union.mp h).resolve_right (fun h=>out (valid h))
    · intro hi
      have out := (Finset.mem_sdiff.mp (hY hi)).2
      have h : i ∈ x ∪ V := by rw [eq]; exact Finset.mem_union_left _ hi
      exact (Finset.mem_union.mp h).resolve_right (fun h=>out (valid h))

theorem fullFour (S V : Fin 16 → Finset I) (enough : 4 ≤ Fintype.card I)
    (valid : ∀i,V i ⊆ S i) (arity : ∀i,(S i).card ≤ 4)
    (sep : ∀i j,i≠j → Disjoint (cube (S i) (V i)) (cube (S j) (V j))) :
    ∀i,(S i).card=4 := by
  classical
  let C := fun i=>cube (S i) (V i)
  let k := Fintype.card I - 4
  have all : (∑i,(C i).card) ≤ 2 ^ Fintype.card I := by
    rw [←Finset.card_biUnion (s:=Finset.univ) (t:=C) (fun i _ j _ ne=>sep i j ne)]
    have h : Finset.univ.biUnion C ⊆ (Finset.univ : Finset I).powerset := by simp
    simpa using Finset.card_le_card h
  have one (i : Fin 16) : 2^k ≤ (C i).card := by
    rw [show (C i).card = _ from cube_card _ _ (valid i)]
    apply Nat.pow_le_pow_right (by decide)
    dsimp [k]; have:=arity i; omega
  have total : 2^Fintype.card I = 16 * 2^k := by
    have h : Fintype.card I=4+k := by dsimp [k];omega
    conv_lhs => rw [h,pow_add]
    rfl
  intro i
  by_contra hw
  have hs : (S i).card < 4 := by have:=arity i;omega
  have strict : 2^k < (C i).card := by
    rw [show (C i).card = _ from cube_card _ _ (valid i)]
    apply Nat.pow_lt_pow_right (by decide)
    dsimp [k];omega
  have sum := Finset.sum_lt_sum (s:=Finset.univ) (fun a _=>one a) ⟨i,Finset.mem_univ _,strict⟩
  have eq : (∑ _j : Fin 16,2^k)=16*2^k := by simp
  rw [eq] at sum
  omega

abbrev H := Fin 7
def pairs := (Finset.univ : Finset (Finset H)).filter (fun e=>e.card=2)
def triples := (Finset.univ : Finset (Finset H)).filter (fun t=>t.card=3)
def over (e : Finset H) := triples.filter (fun t=>e ⊆ t)
theorem shapeData : pairs.card=21 ∧ triples.card=35 ∧ ∀e∈pairs,(over e).card=5 := by decide +kernel

theorem pairLimit (E : Finset (Finset H)) (arity : E⊆pairs)
    (free : ∀t∈triples,∃e∈pairs,e⊆t ∧ e∉E) : E.card≤14 := by
  classical
  let N := pairs \ E
  have sub : triples ⊆ N.biUnion over := by
    intro t ht
    obtain ⟨e,he,et,out⟩:=free t ht
    exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_sdiff.mpr ⟨he,out⟩,Finset.mem_filter.mpr ⟨ht,et⟩⟩
  have bound : (N.biUnion over).card ≤ N.card*5 := by
    calc
      _ ≤ ∑ e∈N,(over e).card := Finset.card_biUnion_le
      _ = ∑ _e∈N,5 := Finset.sum_congr rfl fun e he=>shapeData.2.2 e (Finset.mem_sdiff.mp he).1
      _ = _ := by simp
  have d : N.card=21-E.card := by simp [N,Finset.card_sdiff_of_subset arity,shapeData.1]
  have le:=Finset.card_le_card sub
  rw [shapeData.2.1] at le
  omega

end Crown18820

namespace Crown18820
theorem triangleFacts :
    (∀ t∈triples, ∀ i∈t,∀ j∈t, ∃e∈pairs,e⊆t ∧ i∈e ∧ j∈e) ∧
    (∀ t∈triples, ∃e∈pairs,∃f∈pairs,e≠f ∧ e⊆t ∧ f⊆t) := by
  classical
  constructor
  · intro t ht i hi j hj
    have two (p q : H) (hp : p ∈ t) (hq : q ∈ t) (pq : p ≠ q) :
        ({p,q} : Finset H) ∈ pairs ∧ ({p,q} : Finset H) ⊆ t := by
      constructor
      · simp [pairs,pq]
      · simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hp hq
    by_cases ij : i = j
    · subst j
      obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=Finset.card_eq_three.mp (Finset.mem_filter.mp ht).2
      by_cases ia : i = a
      · subst i
        have h := two a b (by simp) (by simp) ab
        exact ⟨{a,b},h.1,h.2,by simp,by simp⟩
      · have h := two i a hi (by simp) ia
        exact ⟨{i,a},h.1,h.2,by simp,by simp⟩
    · have h := two i j hi hj ij
      exact ⟨{i,j},h.1,h.2,by simp,by simp⟩
  · intro t ht
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=Finset.card_eq_three.mp (Finset.mem_filter.mp ht).2
    refine ⟨{a,b},by simp [pairs,ab],{a,c},by simp [pairs,ac],?_,by simp,by simp⟩
    intro eq
    have hb : b∈({a,c} : Finset H) := eq ▸ (by simp : b∈({a,b} : Finset H))
    simpa [ab.symm,bc] using hb

theorem helperPairLimit {Ω : Type} (A : H→Set Ω) (E : Finset (Finset H)) (arity : E⊆pairs)
    (helly : ∀ t : Finset H,(∀i∈t,∀j∈t,∃x,x∈A i ∧ x∈A j)→∃x,∀i∈t,x∈A i)
    (live : ∀e∈E,∃x,∀i∈e,x∈A i)
    (sep : ∀e∈E,∀f∈E,e≠f → ∀x,(∀i∈e,x∈A i)→(∀i∈f,x∈A i)→False) :
    E.card≤14 := by
  classical
  apply pairLimit E arity
  intro t ht
  by_contra no
  have every (e : Finset H) (he : e∈pairs) (et : e⊆t) : e∈E := by
    by_contra out
    exact no ⟨e,he,et,out⟩
  have findPair : ∀i∈t,∀j∈t,∃x,x∈A i ∧ x∈A j := by
    intro i hi j hj
    obtain ⟨e,he,et,ie,je⟩:=triangleFacts.1 t ht i hi j hj
    obtain ⟨x,hx⟩:=live e (every e he et)
    exact ⟨x,hx i ie,hx j je⟩
  obtain ⟨x,hx⟩:=helly t findPair
  obtain ⟨e,he,f,hf,ne,et,ft⟩:=triangleFacts.2 t ht
  exact sep e (every e he et) f (every f hf ft) ne x (fun i h=>hx i (et h)) (fun i h=>hx i (ft h))

def accepts {I : Type} [DecidableEq I] (pos neg : Finset I) : Set (Finset I) :=
  {x|pos⊆x ∧ Disjoint x neg}

theorem wordHelly {I : Type} [DecidableEq I] (pos neg : H→Finset I) (t : Finset H)
    (h : ∀i∈t,∀j∈t,∃x,x∈accepts (pos i) (neg i) ∧ x∈accepts (pos j) (neg j)) :
    ∃x,∀i∈t,x∈accepts (pos i) (neg i) := by
  classical
  refine ⟨t.biUnion pos,?_⟩
  intro j hj
  refine ⟨fun a ha=>Finset.mem_biUnion.mpr ⟨j,hj,ha⟩,Finset.disjoint_left.mpr ?_⟩
  intro a ha hb
  obtain ⟨i,hi,hai⟩:=Finset.mem_biUnion.mp ha
  obtain ⟨x,hx,hy⟩:=h i hi j hj
  exact Finset.disjoint_left.mp hy.2 (hx.1 hai) hb
end Crown18820
