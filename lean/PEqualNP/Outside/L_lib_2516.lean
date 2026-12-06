import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2516_aux

open Finset

private def Q {n : ℕ} (f : Finset (Fin n) → ℤ) (S : Finset (Fin n)) (i j : Fin n) :=
  f (insert i (insert j S)) - f (insert i S) - f (insert j S) + f S

private def Val {n : ℕ} (f : Finset (Fin n) → ℤ) (a : Fin n → ℤ) (S : Finset (Fin n)) :=
  f S + ∑ i ∈ S, a i

private def marked {n : ℕ} (f : Finset (Fin n) → ℤ) (D : Finset (Fin n)) : Prop :=
  ∀ (S : Finset (Fin n)) (i j k : Fin n), i ∉ S → j ∉ S → k ∉ S →
      i ≠ j → j ≠ k → i ≠ k → Q f S i k < min (Q f S i j) (Q f S j k) →
      i ∈ D ∨ j ∈ D ∨ k ∈ D

private def optimal {n : ℕ} (f : Finset (Fin n) → ℤ) (D : Finset (Fin n)) : Prop :=
    ∀ (a : Fin n → ℤ) (P U : Finset (Fin n)) (r : ℕ) (path : ℕ → Finset (Fin n)),
      P ⊆ U → Disjoint (U \ P) D → path 0 = P →
      (∀ l < r, ∃ i ∈ U, i ∉ path l ∧ path (l+1) = insert i (path l) ∧
        ∀ j ∈ U, j ∉ path l → Val f a (insert i (path l)) ≤ Val f a (insert j (path l))) →
      ∀ l ≤ r, ∀ T : Finset (Fin n), P ⊆ T → T ⊆ U → T.card = P.card+l →
        Val f a (path l) ≤ Val f a T

private theorem q_symm {n : ℕ} (f : Finset (Fin n) → ℤ) (S : Finset (Fin n)) (i j : Fin n) :
    Q f S i j = Q f S j i := by
  unfold Q
  rw [insert_comm i j S]
  ring

private theorem marginal {n : ℕ} (f : Finset (Fin n) → ℤ) (a : Fin n → ℤ) (S : Finset (Fin n))
    (i j : Fin n) (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) :
    Val f a (insert i (insert j S)) - Val f a (insert j S) =
      Val f a (insert i S) - Val f a S + Q f S i j := by
  have hs : i ∉ insert j S := by simp [hij,hi]
  simp only [Val,Q,sum_insert hs,sum_insert hi,sum_insert hj]
  ring

private theorem exchange {n : ℕ} (f : Finset (Fin n) → ℤ) (a : Fin n → ℤ)
    {P U D : Finset (Fin n)} (hM : marked f D) (hD : Disjoint (U \ P) D)
    {i : Fin n} (hi : i ∈ U) {T : Finset (Fin n)} (hT : T ⊆ U) (hit : i ∉ T)
    (S : Finset (Fin n)) :
    P ⊆ S → S ⊆ T → (T\S).Nonempty →
    (∀ k ∈ T\S, Val f a (insert i S) ≤ Val f a (insert k S)) →
    ∃ j ∈ T\S, Val f a (insert i (T.erase j)) ≤ Val f a T := by
  classical
  induction hN : (T\S).card using Nat.strong_induction_on generalizing S with
  | ind d ih =>
    intro hPS hST hne hlocal
    obtain ⟨j,hj,hmin⟩ := exists_min_image (T\S) (Q f S i) hne
    obtain ⟨hjT,hjS⟩ := mem_sdiff.mp hj
    let S' := insert j S
    have hSS' : S ⊆ S' := subset_insert _ _
    have hS'T : S' ⊆ T := insert_subset hjT hST
    by_cases h : S' = T
    · refine ⟨j,hj,?_⟩
      have hh : T.erase j = S := by rw [← h]; exact erase_insert hjS
      rw [hh,← h]
      exact hlocal j hj
    · have hlt : (T\S').card < d := by
        rw [← hN]
        apply card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk => ?_,?_⟩
        · exact mem_sdiff.mpr ⟨(mem_sdiff.mp hk).1,fun he => (mem_sdiff.mp hk).2 (hSS' he)⟩
        · intro he
          have hh : j ∈ T\S' := he.symm ▸ hj
          exact (mem_sdiff.mp hh).2 (mem_insert_self _ _)
      have hne' : (T\S').Nonempty := by
        have hh : S'.card < T.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS'T,h⟩)
        obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card hh
        exact ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩⟩
      have hlocal' (k : Fin n) (hk : k ∈ T\S') :
          Val f a (insert i S') ≤ Val f a (insert k S') := by
        obtain ⟨hkT,hkS'⟩ := mem_sdiff.mp hk
        have hkS : k ∉ S := fun e => hkS' (hSS' e)
        have hkj : k ≠ j := fun e => hkS' (e.symm ▸ mem_insert_self j S)
        have hij : i ≠ j := fun e => hit (e.symm ▸ hjT)
        have hki : k ≠ i := fun e => hit (e ▸ hkT)
        have hiS : i ∉ S := fun e => hit (hST e)
        have hmin' := hmin k (mem_sdiff.mpr ⟨hkT,hkS⟩)
        have hQ : Q f S i j ≤ Q f S k j := by
          by_contra! hq
          have hq' : Q f S k j < min (Q f S k i) (Q f S i j) :=
            lt_min ((hq.trans_le hmin').trans_eq (q_symm f S i k)) hq
          have noD (v : Fin n) (hv : v ∈ U) (hn : v ∉ S) : v ∉ D :=
            fun he => disjoint_left.mp hD (mem_sdiff.mpr ⟨hv,fun hh => hn (hPS hh)⟩) he
          exact (hM S k i j hkS hiS hjS hki hij hkj hq').elim
            (noD k (hT hkT) hkS) (fun e => e.elim (noD i hi hiS) (noD j (hT hjT) hjS))
        have di := marginal f a S i j hiS hjS hij
        have dk := marginal f a S k j hkS hjS hkj
        have hl := hlocal k (mem_sdiff.mpr ⟨hkT,hkS⟩)
        change Val f a (insert i (insert j S)) ≤ Val f a (insert k (insert j S))
        linarith
      obtain ⟨k,hk,hkopt⟩ := ih _ hlt S' rfl (hPS.trans hSS') hS'T hne' hlocal'
      exact ⟨k,mem_sdiff.mpr ⟨(mem_sdiff.mp hk).1,fun he => (mem_sdiff.mp hk).2 (hSS' he)⟩,hkopt⟩

private theorem enough {n : ℕ} {f : Finset (Fin n) → ℤ} {D : Finset (Fin n)}
    (hM : marked f D) : optimal f D := by
  intro a P U r path hU hD hzero hp l hl T hPT hTU hc
  have inv (j : ℕ) (hj : j ≤ r) :
      P ⊆ path j ∧ path j ⊆ U ∧ (path j).card = P.card+j := by
    induction j with
    | zero => simp [hzero,hU]
    | succ j ih =>
      obtain ⟨h₁,h₂,h₃⟩ := ih (by omega)
      obtain ⟨i,hi,hne,he,_⟩ := hp j (by omega)
      rw [he]
      exact ⟨h₁.trans (subset_insert _ _),insert_subset hi h₂,by rw [card_insert_of_notMem hne,h₃]; omega⟩
  have completions (j : ℕ) (hj : j ≤ l) :
      ∃ S : Finset (Fin n), path j ⊆ S ∧ S ⊆ U ∧ S.card = T.card ∧ Val f a S ≤ Val f a T := by
    induction j with
    | zero => exact ⟨T,hzero ▸ hPT,hTU,rfl,le_rfl⟩
    | succ j ih =>
      obtain ⟨S,hJS,hSU,hSC,hcost⟩ := ih (by omega)
      obtain ⟨i,hi,hni,he,hmin⟩ := hp j (by omega)
      by_cases hiS : i ∈ S
      · exact ⟨S,he ▸ insert_subset hiS hJS,hSU,hSC,hcost⟩
      have hsize : (path j).card < S.card := by
        rw [(inv j (by omega)).2.2, hSC, hc]
        omega
      obtain ⟨u,hu,hnu⟩ := exists_mem_notMem_of_card_lt_card hsize
      obtain ⟨v,hv,hex⟩ := exchange f a hM hD hi hSU hiS (path j) (inv j (by omega)).1
        hJS ⟨u,mem_sdiff.mpr ⟨hu,hnu⟩⟩
        (fun k hk => hmin k (hSU (mem_sdiff.mp hk).1) (mem_sdiff.mp hk).2)
      obtain ⟨hvS,hvJ⟩ := mem_sdiff.mp hv
      refine ⟨insert i (S.erase v),?_,?_,?_,hex.trans hcost⟩
      · rw [he]
        apply insert_subset_insert
        intro z hz
        exact mem_erase.mpr ⟨fun e : z = v => hvJ (e ▸ hz),hJS hz⟩
      · exact insert_subset hi ((erase_subset _ _).trans hSU)
      · rw [card_insert_of_notMem (fun h => hiS (mem_of_mem_erase h)),
          card_erase_of_mem hvS,hSC]
        have hpos := card_pos.mpr ⟨_,hvS⟩
        omega
  obtain ⟨S,h₁,_,h₃,h₄⟩ := completions l le_rfl
  have h := eq_of_subset_of_card_le h₁ (by rw [h₃,hc,(inv l hl).2.2])
  rw [h]
  exact h₄

private theorem necessary {n : ℕ} {f : Finset (Fin n) → ℤ} {D : Finset (Fin n)}
    (good : optimal f D) : marked f D := by
  classical
  intro S i j k hi hj hk hij hjk hik hlt
  by_contra hn
  have hiD : i ∉ D := fun h => hn (Or.inl h)
  have hjD : j ∉ D := fun h => hn (Or.inr (Or.inl h))
  have hkD : k ∉ D := fun h => hn (Or.inr (Or.inr h))
  let U := insert i (insert j (insert k S))
  let a (u : Fin n) := f S - f (insert u S)
  have single (x : Fin n) (hx : x ∉ S) : Val f a (insert x S) = Val f a S := by
    simp only [Val, sum_insert hx, a]
    ring
  have two (x y : Fin n) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) :
      Val f a (insert x (insert y S)) = Val f a S + Q f S x y := by
    have h := marginal f a S x y hx hy hxy
    rw [single x hx,single y hy] at h
    linarith
  let v := if Q f S i j ≤ Q f S k j then i else k
  have hv : v = i ∨ v = k := by unfold v; split_ifs <;> simp
  have hvS : v ∉ S := by rcases hv with h | h <;> simp_all
  have hvj : v ≠ j := by rcases hv with h | h <;> simp_all [hjk.symm]
  let path (t : ℕ) := if t=0 then S else if t=1 then insert j S else insert v (insert j S)
  have path0 : path 0 = S := by simp [path]
  have path1 : path 1 = insert j S := by simp [path]
  have path2 : path 2 = insert v (insert j S) := by simp [path]
  have opt (x : Fin n) (hx : x ∈ U) (hxS : x ∉ S) : x = i ∨ x = j ∨ x = k := by
    simpa [U,hxS] using hx
  have hdisj : Disjoint (U\S) D := by
    apply disjoint_left.mpr
    intro x hx
    rcases opt x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 with rfl | rfl | rfl
    · exact hiD
    · exact hjD
    · exact hkD
  have greedy : ∀ t < 2, ∃ u ∈ U, u ∉ path t ∧ path (t+1) = insert u (path t) ∧
      ∀ x ∈ U, x ∉ path t → Val f a (insert u (path t)) ≤ Val f a (insert x (path t)) := by
    intro t ht
    interval_cases t
    · rw [path0,path1]
      exact ⟨j,by simp [U],hj,rfl,fun x _ hx => by rw [single j hj,single x hx]⟩
    · rw [path1,path2]
      refine ⟨v,?_,by simp [hvj,hvS],rfl,?_⟩
      · rcases hv with h | h <;> simp [U,h]
      · intro x hx hnx
        have hxs : x ∉ S := fun e => hnx (mem_insert_of_mem e)
        have hxj : x ≠ j := fun e => hnx (e.symm ▸ mem_insert_self _ _)
        rw [two v j hvS hj hvj, two x j hxs hj hxj]
        apply add_le_add_right
        rcases opt x hx hxs with rfl | rfl | rfl
        · unfold v
          split_ifs <;> omega
        · exact (hxj rfl).elim
        · unfold v
          split_ifs <;> omega
  let T := insert i (insert k S)
  have hT : T.card = S.card+2 := by
    rw [card_insert_of_notMem (by simp [hik,hi]),card_insert_of_notMem hk]
  have hSU : S ⊆ U := fun _ hx => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hx))
  have hST : S ⊆ T := fun _ hx => mem_insert_of_mem (mem_insert_of_mem hx)
  have hTU : T ⊆ U := insert_subset (by simp [U]) (insert_subset (by simp [U]) hSU)
  have hh := good a S U 2 path hSU hdisj path0 greedy 2 le_rfl T hST hTU hT
  rw [path2,two v j hvS hj hvj,two i k hi hk hik] at hh
  have h₁ := hlt.trans_le (min_le_left _ _)
  have h₂ := hlt.trans_le (min_le_right _ _)
  rcases hv with h | h
  · rw [h] at hh
    linarith
  · rw [h,q_symm f S k j] at hh
    linarith

end PEqualNP.Outside.L_lib_2516_aux

theorem PEqualNP.Outside.L_lib_2516 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n : Nat, let V := Fin n
  ∀ f : Finset V → Int,
  let q := fun (S : Finset V) (i j : V) =>
    f (insert i (insert j S)) - f (insert i S) - f (insert j S) + f S
  let value := fun (a : V → Int) (S : Finset V) => f S + ∑ i ∈ S, a i
  ∀ D : Finset V,
    (∀ (S : Finset V) (i j k : V), i ∉ S → j ∉ S → k ∉ S →
      i ≠ j → j ≠ k → i ≠ k → q S i k < min (q S i j) (q S j k) →
      i ∈ D ∨ j ∈ D ∨ k ∈ D) ↔
    ∀ (a : V → Int) (P U : Finset V) (r : Nat) (path : Nat → Finset V),
      P ⊆ U → Disjoint (U \ P) D → path 0 = P →
      (∀ l < r, ∃ i ∈ U, i ∉ path l ∧ path (l+1) = insert i (path l) ∧
        ∀ j ∈ U, j ∉ path l → value a (insert i (path l)) ≤ value a (insert j (path l))) →
      ∀ l ≤ r, ∀ T : Finset V, P ⊆ T → T ⊆ U → T.card = P.card+l →
        value a (path l) ≤ value a T := by
  open PEqualNP.Outside.L_lib_2516_aux in
  intro n V f q value D
  have hdec : (fun a b : V => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq V) := Subsingleton.elim _ _
  dsimp [q,value]
  rw [hdec]
  exact ⟨enough,necessary⟩
