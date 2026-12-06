import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.CongrExclamation
import Mathlib.Tactic.Convert

namespace PEqualNP.Outside.L_lib_2148_aux

open Finset

variable {n : Nat}

abbrev W (n : Nat) := Finset (Fin n)

def crosses (A : Finset (W n)) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ u v : Bool, ∃ x ∈ A, decide (i ∈ x) = u ∧ decide (j ∈ x) = v

noncomputable def pieces (A : Finset (W n)) : Finset (W n) := by
  classical
  exact univ.image fun i => univ.filter fun j => Relation.ReflTransGen (crosses A) i j

def part (t : Nat) (P : Finset (W n)) : Prop :=
  0 < t ∧ P.biUnion id = univ ∧ (∀ H ∈ P, H.card = t) ∧
    ∀ H ∈ P, ∀ J ∈ P, H ≠ J → Disjoint H J

def fits (t : Nat) (P V : Finset (W n)) : Prop :=
  V.card = 1+P.card*(2^t-1) ∧
  (∀ i : Fin n, 2^(t-1) ≤ (V.filter (fun x => i ∉ x ∧ insert i x ∈ V)).card) ∧
  ∀ i j : Fin n, i ≠ j → (crosses V i j ↔ ∃ H ∈ P, i ∈ H ∧ j ∈ H)

def star (P : Finset (W n)) := P.biUnion fun H => H.powerset

def chunk (H : W n) := H.powerset.erase ∅

theorem inStar {P : Finset (W n)} {S : W n} :
    S ∈ star P ↔ ∃ H ∈ P, S ⊆ H := by simp [star]

theorem inChunk {H S : W n} : S ∈ chunk H ↔ S ≠ ∅ ∧ S ⊆ H := by simp [chunk]

theorem chunkCard (H : W n) : (chunk H).card = 2^H.card - 1 := by
  rw [chunk, card_erase_of_mem (by simp), card_powerset]

theorem chunkDis {H J : W n} (hd : Disjoint H J) : Disjoint (chunk H) (chunk J) := by
  rw [Finset.disjoint_left] at hd ⊢
  intro S hs hj
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (inChunk.mp hs).1
  exact hd ((inChunk.mp hs).2 hi) ((inChunk.mp hj).2 hi)

theorem traceCross {A : Finset (W n)} {S : W n} (hs : A.Shatters S)
    {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) : crosses A i j := by
  refine ⟨ne, fun u v => ?_⟩
  let T := S.filter (fun z => (z = i ∧ u = true) ∨ (z = j ∧ v = true))
  obtain ⟨x,hx,he⟩ := hs (show T ⊆ S from filter_subset _ _)
  have ei : i ∈ x ↔ u = true := by simpa [T,hi,ne] using Finset.ext_iff.mp he i
  have ej : j ∈ x ↔ v = true := by simpa [T,hj,Ne.symm ne] using Finset.ext_iff.mp he j
  refine ⟨x,hx,?_,?_⟩
  · cases u <;> simpa using ei
  · cases v <;> simpa using ej

theorem firstBound (A : Finset (W n)) : A.card ≤ 1+∑ H ∈ pieces A, (2^H.card-1) := by
  classical
  have sub : A.shatterer ⊆ insert ∅ ((pieces A).biUnion chunk) := by
    intro S hS
    by_cases e : S = ∅
    · simp [e]
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr e
    let H := univ.filter (fun j => Relation.ReflTransGen (crosses A) i j)
    have hH : H ∈ pieces A := mem_image.mpr ⟨i, mem_univ _, rfl⟩
    apply mem_insert_of_mem
    apply mem_biUnion.mpr
    refine ⟨H, hH, inChunk.mpr ⟨e,?_⟩⟩
    intro j hj
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_cases hij : i = j
    · subst j; exact .refl
    · exact Relation.ReflTransGen.single (traceCross (mem_shatterer.mp hS) hi hj hij)
  have c := A.card_le_card_shatterer.trans (card_le_card sub)
  have u := card_biUnion_le (s := pieces A) (t := chunk)
  simp only [chunkCard] at u
  have d := card_insert_le ∅ ((pieces A).biUnion chunk)
  omega

theorem containsBlock {P : Finset (W n)} {t : Nat} (hp : part t P) (i : Fin n) :
    ∃ H ∈ P, i ∈ H := by
  have h : i ∈ P.biUnion id := hp.2.1.symm ▸ mem_univ i
  simpa using h

theorem sameBlock {P : Finset (W n)} {t : Nat} (hp : part t P) {H J : W n}
    (hH : H ∈ P) (hJ : J ∈ P) {i : Fin n} (hi : i ∈ H) (hj : i ∈ J) : H = J := by
  by_contra ne
  exact Finset.disjoint_left.mp (hp.2.2.2 H hH J hJ ne) hi hj

theorem insideStar {P V : Finset (W n)} {t : Nat} (hp : part t P) (hV : fits t P V)
    {S : W n} (hne : S.Nonempty) (hs : V.Shatters S) : S ∈ star P := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨H,hH,ih⟩ := containsBlock hp i
  refine inStar.mpr ⟨H,hH,fun j hj => ?_⟩
  by_cases eq : i = j
  · exact eq ▸ ih
  obtain ⟨J,hJ,ij,jj⟩ := (hV.2.2 i j eq).mp (traceCross hs hi hj eq)
  exact sameBlock hp hJ hH ij ih ▸ jj

theorem starChunk (P : Finset (W n)) (hP : P.Nonempty) :
    star P = insert ∅ (P.biUnion chunk) := by
  ext S
  by_cases h : S = ∅
  · subst S
    obtain ⟨H,hH⟩ := hP
    simp [inStar.mpr ⟨H,hH,empty_subset H⟩]
  · simp only [inStar, mem_insert, h, false_or, mem_biUnion, inChunk]
    exact ⟨fun ⟨H,hH,ss⟩ => ⟨H,hH,h,ss⟩,fun ⟨H,hH,_,ss⟩ => ⟨H,hH,ss⟩⟩

theorem starCard {P : Finset (W n)} {t : Nat} (hp : part t P) (hP : P.Nonempty) :
    (star P).card = 1+P.card*(2^t-1) := by
  rw [starChunk P hP, card_insert_of_notMem, card_biUnion]
  · rw [Finset.sum_const_nat (m := 2^t-1) (fun H hH => by rw [chunkCard,hp.2.2.1 H hH])]
    omega
  · intro H hH J hJ ne
    exact chunkDis (hp.2.2.2 H hH J hJ ne)
  · simp [chunk]

theorem starFits {P : Finset (W n)} {t : Nat} (hp : part t P) (hP : P.Nonempty) :
    fits t P (star P) := by
  refine ⟨starCard hp hP, ?_, ?_⟩
  · intro i
    obtain ⟨H,hH,hi⟩ := containsBlock hp i
    have sub : (H.erase i).powerset ⊆ (star P).filter (fun x => i ∉ x ∧ insert i x ∈ star P) := by
      intro x hx
      have he := mem_powerset.mp hx
      have hh : x ⊆ H := he.trans (erase_subset _ _)
      refine mem_filter.mpr ⟨inStar.mpr ⟨H,hH,hh⟩, ?_, inStar.mpr ⟨H,hH,insert_subset hi hh⟩⟩
      exact fun hh' => (notMem_erase _ _) (he hh')
    simpa [card_powerset,card_erase_of_mem hi,hp.2.2.1 H hH] using card_le_card sub
  · intro i j hij
    constructor
    · intro hc
      obtain ⟨x,hx,hi,hj⟩ := hc.2 true true
      obtain ⟨H,hH,sub⟩ := inStar.mp hx
      exact ⟨H,hH,sub (of_decide_eq_true hi),sub (of_decide_eq_true hj)⟩
    · rintro ⟨H,hH,hi,hj⟩
      have hs : (star P).Shatters H :=
        shatters_of_forall_subset fun x hx => inStar.mpr ⟨H,hH,hx⟩
      exact traceCross hs hi hj hij

theorem interCard {P Q : Finset (W n)} {t u : Nat}
    (hp : part t P) (hq : part u Q) (hP : P.Nonempty) (hQ : Q.Nonempty) :
    (star P ∩ star Q).card = 1+∑ H ∈ P, ∑ J ∈ Q, (2^(H ∩ J).card-1) := by
  let U := fun H : W n => Q.biUnion fun J => chunk (H ∩ J)
  have eq : star P ∩ star Q = insert ∅ (P.biUnion U) := by
    ext S
    by_cases h : S = ∅
    · subst S
      obtain ⟨H,hH⟩ := hP
      obtain ⟨J,hJ⟩ := hQ
      simp [inStar.mpr ⟨H,hH,empty_subset H⟩,inStar.mpr ⟨J,hJ,empty_subset J⟩]
    · simp only [mem_inter, inStar, mem_insert, h, false_or, mem_biUnion, U,
        inChunk, subset_inter_iff]
      constructor
      · rintro ⟨⟨H,hH,sH⟩,J,hJ,sJ⟩
        exact ⟨H,hH,J,hJ,h,sH,sJ⟩
      · rintro ⟨H,hH,J,hJ,_,sH,sJ⟩
        exact ⟨⟨H,hH,sH⟩,J,hJ,sJ⟩
  have outer : (P : Set (W n)).PairwiseDisjoint U := by
    intro H hH J hJ ne
    apply Finset.disjoint_left.mpr
    intro S sh sj
    obtain ⟨H',_,hs⟩ := mem_biUnion.mp sh
    obtain ⟨J',_,js⟩ := mem_biUnion.mp sj
    exact Finset.disjoint_left.mp (chunkDis (hp.2.2.2 H hH J hJ ne))
      (inChunk.mpr ⟨(inChunk.mp hs).1, (inChunk.mp hs).2.trans inter_subset_left⟩)
      (inChunk.mpr ⟨(inChunk.mp js).1, (inChunk.mp js).2.trans inter_subset_left⟩)
  have inner (H : W n) : (U H).card = ∑ J ∈ Q, (2^(H ∩ J).card-1) := by
    dsimp [U]
    rw [card_biUnion]
    · simp only [chunkCard]
    · intro J hJ K hK ne
      exact chunkDis ((hq.2.2.2 J hJ K hK ne).mono inter_subset_right inter_subset_right)
  rw [eq,card_insert_of_notMem,card_biUnion outer]
  · simp_rw [inner]
    omega
  · simp [U,chunk]

theorem bank {n : Nat} (hn : 0 < n) {t u : Nat} {P Q : Finset (W n)}
    (hp : part t P) (hq : part u Q) :
    let m := 1+∑ H ∈ P, ∑ J ∈ Q, (2^(H ∩ J).card-1)
    fits t P (star P) ∧ fits u Q (star Q) ∧ (star P ∩ star Q).card = m ∧
    ∀ V U : Finset (W n), fits t P V → fits u Q U → (V ∩ U).card ≤ m := by
  have has {R : Finset (W n)} {v : Nat} (hR : part v R) : R.Nonempty := by
    obtain ⟨H,hH,_⟩ := containsBlock hR (⟨0,hn⟩ : Fin n)
    exact ⟨H,hH⟩
  have card := interCard hp hq (has hp) (has hq)
  refine ⟨starFits hp (has hp),starFits hq (has hq),card,?_⟩
  intro V U hv hu
  rw [← card]
  apply (V ∩ U).card_le_card_shatterer.trans
  apply card_le_card
  intro S hS
  by_cases ne : S.Nonempty
  · have sh := mem_shatterer.mp hS
    exact mem_inter.mpr ⟨insideStar hp hv ne (sh.mono_left inter_subset_left),
      insideStar hq hu ne (sh.mono_left inter_subset_right)⟩
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp ne
    subst S
    obtain ⟨H,hH⟩ := has hp
    obtain ⟨J,hJ⟩ := has hq
    exact mem_inter.mpr ⟨inStar.mpr ⟨H,hH,empty_subset H⟩,inStar.mpr ⟨J,hJ,empty_subset J⟩⟩

end PEqualNP.Outside.L_lib_2148_aux

open PEqualNP.Outside.L_lib_2148_aux

theorem PEqualNP.Outside.L_lib_2148 : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ n : Nat, 0 < n →
    let I := Fin n
    let W := Finset I
    let crosses := fun (A : Finset W) (i j : I) =>
      i ≠ j ∧ ∀ u v : Bool, ∃ x ∈ A, decide (i ∈ x) = u ∧ decide (j ∈ x) = v
    let pieces := fun (A : Finset W) => (Finset.univ : W).image (fun i =>
      (Finset.univ : W).filter (fun j => Relation.ReflTransGen (crosses A) i j))
    let part := fun (t : Nat) (P : Finset W) => 0 < t ∧ P.biUnion id = Finset.univ ∧
      (∀ H ∈ P, H.card = t) ∧ (∀ H ∈ P, ∀ J ∈ P, H ≠ J → Disjoint H J)
    let fits := fun (t : Nat) (P V : Finset W) =>
      V.card = 1+P.card*(2^t-1) ∧
      (∀ i : I, 2^(t-1) ≤ (V.filter (fun x => i ∉ x ∧ insert i x ∈ V)).card) ∧
      ∀ i j : I, i ≠ j → (crosses V i j ↔ ∃ H ∈ P, i ∈ H ∧ j ∈ H)
    let star := fun (P : Finset W) => P.biUnion (fun H => H.powerset)
    (∀ A : Finset W, A.card ≤ 1+∑ H ∈ pieces A, (2^H.card-1)) ∧
    ∀ t u : Nat, ∀ P Q : Finset W, part t P → part u Q →
      let m := 1+∑ H ∈ P, ∑ J ∈ Q, (2^(H ∩ J).card-1)
      fits t P (star P) ∧ fits u Q (star Q) ∧ (star P ∩ star Q).card = m ∧
      ∀ V U : Finset W, fits t P V → fits u Q U → (V ∩ U).card ≤ m
) := by
  classical
  intro n hn
  dsimp only
  constructor
  · intro A
    have bound := firstBound (n := n) A
    dsimp only [pieces,crosses] at bound
    convert! bound using 0 <;> congr!
    unfold crosses
    congr!
  · intro t u P Q hp hq
    have hp' : part t P := by
      unfold part
      convert! hp using 0 <;> congr!
    have hq' : part u Q := by
      unfold part
      convert! hq using 0 <;> congr!
    have result := bank hn hp' hq'
    dsimp only [fits,PEqualNP.Outside.L_lib_2148_aux.star,crosses] at result
    convert! result using 0 <;> congr!
