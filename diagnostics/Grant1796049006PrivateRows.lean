import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17645

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

noncomputable def uniqueRows (U : Finset α) (I : Finset ι) (A : ι → Finset α) (i : ι) : Finset α := by
  classical
  exact (U ∩ A i).filter (fun e => ∀ j ∈ I, j ≠ i → e ∉ A j)

lemma private_iff (U : Finset α) (I : Finset ι) (A : ι → Finset α) (i : ι) (e : α) :
    e ∈ uniqueRows U I A i ↔ (e ∈ U ∧ e ∈ A i) ∧ ∀ j ∈ I, j ≠ i → e ∉ A j := by
  classical
  simp only [uniqueRows,Finset.mem_filter,Finset.mem_inter]

theorem decideSelection (U : Finset α) (I : Finset ι) (A : ι → Finset α) (m : ℕ) :
    (∃ S ⊆ U, S.card = m ∧ S = I.biUnion (fun i => S ∩ A i) ∧
      (∀ i ∈ I, 2 ≤ (S ∩ A i).card) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S ∩ A i) (S ∩ A j))) ↔
    (∀ i ∈ I, 2 ≤ (uniqueRows U I A i).card) ∧
      2 * I.card ≤ m ∧ m ≤ (I.biUnion (uniqueRows U I A)).card := by
  classical
  let F := uniqueRows U I A
  let B := I.biUnion F
  have fib (i : ι) (e : α) : e ∈ F i ↔
      (e ∈ U ∧ e ∈ A i) ∧ ∀ j ∈ I, j ≠ i → e ∉ A j := private_iff U I A i e
  have fd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (F i) (F j) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro e ei ej
    exact ((fib i e).mp ei).2 j hj ne.symm ((fib j e).mp ej).1.2
  constructor
  · rintro ⟨S,su,sz,un,large,dis⟩
    have sub (i : ι) (hi : i ∈ I) : S ∩ A i ⊆ F i := by
      intro e he
      obtain ⟨es,ei⟩ := Finset.mem_inter.mp he
      apply (fib i e).mpr
      refine ⟨⟨su es,ei⟩,?_⟩
      intro j hj ne ej
      exact Finset.disjoint_left.mp (dis i hi j hj ne.symm) he (Finset.mem_inter.mpr ⟨es,ej⟩)
    have count : S.card = ∑ i ∈ I, (S ∩ A i).card := by
      calc
        _ = (I.biUnion (fun i => S ∩ A i)).card := congrArg Finset.card un
        _ = _ := Finset.card_biUnion (fun i hi j hj ne => dis i hi j hj ne)
    refine ⟨fun i hi => (large i hi).trans (Finset.card_le_card (sub i hi)), ?_, ?_⟩
    · have h := Finset.sum_le_sum (s:=I) (f:=fun _ => 2) (g:=fun i => (S ∩ A i).card) large
      simpa [← count, sz,Nat.mul_comm] using h
    · rw [←sz]
      apply Finset.card_le_card
      intro e he
      obtain ⟨i,hi,ei⟩ := Finset.mem_biUnion.mp (un ▸ he)
      exact Finset.mem_biUnion.mpr ⟨i,hi,sub i hi ei⟩
  · rintro ⟨each,lo,hi⟩
    have pick : ∀ i, ∃ T : Finset α, T ⊆ F i ∧ (i ∈ I → T.card = 2) := by
      intro i
      by_cases h : i ∈ I
      · obtain ⟨T,ht,ct⟩ := Finset.exists_subset_card_eq (each i h)
        exact ⟨T,ht,fun _ => ct⟩
      · exact ⟨∅,Finset.empty_subset _,fun h' => (h h').elim⟩
    choose T tf tc using pick
    let K := I.biUnion T
    have kb : K ⊆ B := by
      intro e he
      obtain ⟨i,hi,ei⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_biUnion.mpr ⟨i,hi,tf i ei⟩
    have kc : K.card = 2*I.card := by
      calc
        _ = ∑ i ∈ I, (T i).card := Finset.card_biUnion
          (fun i ii j ij ne => (fd i ii j ij ne).mono (tf i) (tf j))
        _ = ∑ _i ∈ I, 2 := Finset.sum_congr rfl tc
        _ = _ := by simp [Nat.mul_comm]
    have spare : m-K.card ≤ (B \ K).card := by
      have hb : m ≤ B.card := hi
      rw [Finset.card_sdiff_of_subset kb]
      omega
    obtain ⟨D,ds,dc⟩ := Finset.exists_subset_card_eq spare
    let S := K ∪ D
    have kd : Disjoint K D := Finset.disjoint_left.mpr fun e ek ed => (Finset.mem_sdiff.mp (ds ed)).2 ek
    have sb : S ⊆ B := Finset.union_subset kb (fun _ ed => (Finset.mem_sdiff.mp (ds ed)).1)
    have sel (i : ι) (ii : i ∈ I) {e : α} (es : e ∈ S) (ea : e ∈ A i) : e ∈ F i := by
      obtain ⟨j,jj,ej⟩ := Finset.mem_biUnion.mp (sb es)
      by_cases h : i=j
      · simpa [h] using ej
      · exact (((fib j e).mp ej).2 i ii h ea).elim
    refine ⟨S,?_,?_,?_,?_,?_⟩
    · intro e es
      obtain ⟨i,_,ei⟩ := Finset.mem_biUnion.mp (sb es)
      exact ((fib i e).mp ei).1.1
    · change (K ∪ D).card = m
      rw [Finset.card_union_of_disjoint kd,dc]
      omega
    · ext e
      constructor
      · intro es
        obtain ⟨i,ii,ei⟩ := Finset.mem_biUnion.mp (sb es)
        exact Finset.mem_biUnion.mpr ⟨i,ii,Finset.mem_inter.mpr ⟨es,((fib i e).mp ei).1.2⟩⟩
      · intro he
        obtain ⟨i,ii,ei⟩ := Finset.mem_biUnion.mp he
        exact (Finset.mem_inter.mp ei).1
    · intro i ii
      rw [←tc i ii]
      apply Finset.card_le_card
      intro e et
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,ii,et⟩),
        ((fib i e).mp (tf i et)).1.2⟩
    · intro i ii j jj ne
      apply Finset.disjoint_left.mpr
      intro e ei ej
      obtain ⟨es,ea⟩ := Finset.mem_inter.mp ei
      exact Finset.disjoint_left.mp (fd i ii j jj ne) (sel i ii es ea) (sel j jj es (Finset.mem_inter.mp ej).2)

end PEqualNP.Outside.L_meta_17645
