import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25465

open Finset

variable {n : ℕ}
abbrev V (n : ℕ) := Fin n

private def Col (E : V n → V n → Prop) (T X : Finset (V n)) (c : V n → Fin 3) : Prop :=
  (∀ i, i ∉ T → c i = 0) ∧
  (∀ i ∈ T, ∀ j ∈ T, E i j → c i ≠ c j) ∧ (∀ i ∈ X, c i ≠ 0)

private def Ori (E : V n → V n → Prop) (T : Finset (V n)) (o : V n → V n → Bool) : Prop :=
  (∀ i j, o i j = true → i ∈ T ∧ j ∈ T ∧ E i j) ∧
  (∀ i ∈ T, ∀ j ∈ T, E i j → o i j ≠ o j i) ∧
  ∃ r : V n → ℕ, ∀ i j, o i j = true → r i < r j

private def Src (o : V n → V n → Bool) (j : V n) := ∀ i, o i j = false

private def AO (E : V n → V n → Prop) (T X : Finset (V n)) (o : V n → V n → Bool) :=
  Ori E T o ∧ ∀ j ∈ T, Src o j → j ∈ X

private noncomputable def cnt {α : Type} [Fintype α] (P : α → Prop) : ℕ := by
  classical exact (univ.filter P).card

private theorem cnt_congr {α : Type} [Fintype α] {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    cnt P = cnt Q := by classical simp [cnt, h]

private theorem cnt_split {α : Type} [Fintype α] (P Q : α → Prop) :
    cnt P = cnt (fun a => P a ∧ Q a) + cnt (fun a => P a ∧ ¬ Q a) := by
  classical
  unfold cnt
  rw [← Finset.card_filter_add_card_filter_not (s := univ.filter P) Q]
  congr 1 <;> apply congrArg Finset.card <;> ext x <;> simp

private noncomputable def nextX (E : V n → V n → Prop) (T X : Finset (V n)) (v : V n) :
    Finset (V n) := by classical exact (X ∪ T.filter (E v)).erase v

private theorem mem_next {E : V n → V n → Prop} {T X : Finset (V n)} {v i} :
    i ∈ nextX E T X v ↔ i ≠ v ∧ (i ∈ X ∨ i ∈ T ∧ E v i) := by
  classical simp [nextX]

private theorem col_del (E : V n → V n → Prop) (symm : ∀ i j, E i j → E j i)
    (irr : ∀ i, ¬ E i i) (T X : Finset (V n)) (v : V n) (hv : v ∈ T) (hx : v ∉ X) :
    cnt (Col E T X) = cnt (Col E T (insert v X)) + cnt (Col E (T.erase v) (nextX E T X v)) := by
  classical
  rw [cnt_split (Col E T X) (fun c => c v ≠ 0)]
  congr 1
  · apply cnt_congr
    simp [Col, and_left_comm, and_comm]
  · apply cnt_congr
    intro c
    simp only [Col, not_not, mem_erase, mem_next]
    grind

private theorem ao_emptyX (E : V n → V n → Prop) {T : Finset (V n)} (hT : T.Nonempty) :
    cnt (AO E T ∅) = 0 := by
  classical
  suffices ∀ o, ¬ AO E T ∅ o by simp [cnt, this]
  rintro o ⟨⟨hs, _, r, hr⟩, h⟩
  obtain ⟨i, hi, hm⟩ := T.exists_min_image r hT
  apply Finset.notMem_empty i (h i hi ?_)
  intro j
  cases hh : o j i with
  | false => rfl
  | true => exact False.elim ((hr j i hh).not_ge (hm j (hs j i hh).1))

private noncomputable def putRow (E : V n → V n → Prop) (T : Finset (V n)) (v : V n)
    (o : V n → V n → Bool) (i j : V n) : Bool := by
  classical exact if i = v then decide (j ∈ T ∧ E v j) else o i j

private def dropRow (v : V n) (o : V n → V n → Bool) (i j : V n) : Bool :=
  if i = v then false else o i j

private theorem forced (E : V n → V n → Prop) {T : Finset (V n)} {v : V n} {o : V n → V n → Bool}
    (h : Ori E T o) (hs : Src o v) (hv : v ∈ T) (j : V n) :
    o v j = true ↔ j ∈ T ∧ E v j := by
  constructor
  · intro ht
    exact (h.1 _ _ ht).2
  · rintro ⟨hj, he⟩
    have hh := h.2.1 v hv j hj he
    rw [hs j] at hh
    simpa using hh

private theorem ao_drop (E : V n → V n → Prop) (T X : Finset (V n)) (v : V n)
    (hv : v ∈ T) {o : V n → V n → Bool}
    (h : AO E T (insert v X) o) (hs : Src o v) :
    AO E (T.erase v) (nextX E T X v) (dropRow v o) := by
  classical
  obtain ⟨ho, hx⟩ := h
  obtain ⟨ha, hb, r, hr⟩ := ho
  refine ⟨⟨?_, ?_, r, ?_⟩, ?_⟩
  · intro i j ht
    by_cases hi : i = v
    · simp [hi,dropRow] at ht
    · have he : o i j = true := by simpa [dropRow,hi] using ht
      have hh := ha i j he
      have hj : j ≠ v := by rintro rfl; simp [hs i] at he
      simp [hi,hj,hh]
  · intro i hi j hj he
    simpa [dropRow,(mem_erase.mp hi).1,(mem_erase.mp hj).1] using
      hb i (mem_erase.mp hi).2 j (mem_erase.mp hj).2 he
  · intro i j ht
    by_cases hi : i = v
    · simp [dropRow,hi] at ht
    · exact hr i j (by simpa [dropRow,hi] using ht)
  · intro j hj hsrc
    obtain ⟨hjv,hjt⟩ := mem_erase.mp hj
    apply mem_next.mpr
    refine ⟨hjv, ?_⟩
    by_cases he : E v j
    · exact Or.inr ⟨hjt,he⟩
    · left
      have hsj : Src o j := by
        intro i
        by_cases hi : i = v
        · subst i
          cases hh : o v j with
          | false => rfl
          | true => exact False.elim (he (ha _ _ hh).2.2)
        · simpa [dropRow,hi] using hsrc i
      exact (mem_insert.mp (hx j hjt hsj)).resolve_left hjv

private theorem ao_put (E : V n → V n → Prop) (symm : ∀ i j, E i j → E j i)
    (irr : ∀ i, ¬ E i i) (T X : Finset (V n)) (v : V n) (hv : v ∈ T)
    {o : V n → V n → Bool} (h : AO E (T.erase v) (nextX E T X v) o) :
    AO E T (insert v X) (putRow E T v o) ∧ Src (putRow E T v o) v := by
  classical
  obtain ⟨⟨ha, hb, r, hr⟩, hx⟩ := h
  have hin (i) : o i v = false := by
    cases hh : o i v with
    | false => rfl
    | true => exact False.elim ((mem_erase.mp (ha _ _ hh).2.1).1 rfl)
  have hout (i) : o v i = false := by
    cases hh : o v i with
    | false => rfl
    | true => exact False.elim ((mem_erase.mp (ha _ _ hh).1).1 rfl)
  refine ⟨⟨⟨?_, ?_, fun i => if i = v then 0 else r i + 1, ?_⟩, ?_⟩, ?_⟩
  · intro i j ht
    by_cases hi : i = v
    · subst i
      simpa [putRow,hv] using ht
    · have ht' : o i j = true := by simpa [putRow,hi] using ht
      obtain ⟨hiT,hjT,he⟩ := ha i j ht'
      exact ⟨(mem_erase.mp hiT).2,(mem_erase.mp hjT).2,he⟩
  · intro i hi j hj he
    by_cases hiv : i = v
    · subst i
      have hjv : j ≠ v := by rintro rfl; exact irr _ he
      simp [putRow,hj,hjv,he,hin]
    · by_cases hjv : j = v
      · subst j
        simp [putRow,hiv,hi,symm _ _ he,hin]
      · simpa [putRow,hiv,hjv] using hb i (mem_erase.mpr ⟨hiv,hi⟩) j (mem_erase.mpr ⟨hjv,hj⟩) he
  · intro i j ht
    by_cases hiv : i = v
    · subst i
      have hjv : j ≠ v := by rintro rfl; simp [putRow,irr] at ht
      simp [hjv]
    · have ht' : o i j = true := by simpa [putRow,hiv] using ht
      have hjv := (mem_erase.mp (ha i j ht').2.1).1
      simpa [hiv,hjv] using hr i j ht'
  · intro j hj hsj
    by_cases hjv : j = v
    · simp [hjv]
    · have hold : Src o j := by
        intro i
        by_cases hi : i = v
        · simpa [hi] using hout j
        · simpa [putRow,hi] using hsj i
      have hm := (mem_next.mp (hx j (mem_erase.mpr ⟨hjv,hj⟩) hold)).2
      have hne : ¬ E v j := by
        intro he
        have hh := hsj v
        simp [putRow,hj,he] at hh
      exact mem_insert_of_mem (hm.resolve_right fun z => hne z.2)
  · intro i
    by_cases hi : i = v <;> simp [putRow,hi,irr,hin]

private theorem ao_del (E : V n → V n → Prop) (symm : ∀ i j, E i j → E j i)
    (irr : ∀ i, ¬ E i i) (T X : Finset (V n)) (v : V n) (hv : v ∈ T) (hx : v ∉ X) :
    cnt (AO E T (insert v X)) = cnt (AO E T X) + cnt (AO E (T.erase v) (nextX E T X v)) := by
  classical
  rw [cnt_split (AO E T (insert v X)) (fun o => ¬ Src o v)]
  congr 1
  · apply cnt_congr
    intro o
    simp only [AO, mem_insert]
    grind
  · unfold cnt
    apply Finset.card_bij' (fun o _ => dropRow v o) (fun o _ => putRow E T v o)
    · intro o ho
      simp only [mem_filter,mem_univ,true_and,not_not] at ho ⊢
      exact ao_drop E T X v hv ho.1 ho.2
    · intro o ho
      simp only [mem_filter,mem_univ,true_and,not_not] at ho ⊢
      exact ao_put E symm irr T X v hv ho
    · intro o ho
      simp only [mem_filter,mem_univ,true_and,not_not] at ho
      funext i j
      by_cases hi : i = v
      · subst i
        have hiff := forced E ho.1.1 ho.2 hv j
        simpa [putRow] using (Bool.eq_iff_iff.mpr (by simpa using hiff.symm) :
          decide (j ∈ T ∧ E v j) = o v j)
      · simp [putRow,dropRow,hi]
    · intro o ho
      simp only [mem_filter,mem_univ,true_and] at ho
      funext i j
      by_cases hi : i = v
      · subst i
        have hh : o v j = false := by
          cases he : o v j with
          | false => rfl
          | true => exact False.elim ((mem_erase.mp (ho.1.1 _ _ he).1).1 rfl)
        simp [dropRow,hh]
      · simp [dropRow,putRow,hi]

private theorem col_classes (E : V n → V n → Prop) (T : Finset (V n)) (s : V n) (hs : s ∈ T) :
    ∃ k, cnt (Col E T ∅) = 3*k ∧ cnt (Col E T {s}) = 2*k := by
  classical
  let F (a : Fin 3) := cnt (fun c => Col E T ∅ c ∧ c s = a)
  have eqF (a : Fin 3) : F a = F 0 := by
    let e := Equiv.swap a 0
    let f := fun (c : V n → Fin 3) (i : V n) => if i ∈ T then e (c i) else c i
    have good {c : V n → Fin 3} (hc : Col E T ∅ c) : Col E T ∅ (f c) := by
      refine ⟨?_,?_,by simp⟩
      · intro i hi
        simpa [f,hi] using hc.1 i hi
      · intro i hi j hj he
        simpa [f,hi,hj] using e.injective.ne (hc.2.1 _ hi _ hj he)
    have inv (c : V n → Fin 3) : f (f c) = c := by
      funext i
      by_cases hi : i ∈ T <;> simp [f,hi,e]
    unfold F cnt
    apply Finset.card_bij' (fun c _ => f c) (fun c _ => f c)
    · intro c hc
      simp only [mem_filter,mem_univ,true_and] at hc ⊢
      exact ⟨good hc.1, by simp [f,hs,e,hc.2]⟩
    · intro c hc
      simp only [mem_filter,mem_univ,true_and] at hc ⊢
      exact ⟨good hc.1, by simp [f,hs,e,hc.2]⟩
    · exact fun c _ => inv c
    · exact fun c _ => inv c
  have sumF : cnt (Col E T ∅) = ∑ a : Fin 3, F a := by
    unfold cnt F
    rw [Finset.card_eq_sum_card_fiberwise (f := fun c : V n → Fin 3 => c s) (t := univ) (by simp)]
    apply Finset.sum_congr rfl
    intro a _
    apply congrArg Finset.card
    ext c
    simp
  have hsplit := cnt_split (Col E T ∅) (fun c => c s = 0)
  have hother : cnt (fun c => Col E T ∅ c ∧ ¬ c s = 0) = cnt (Col E T {s}) := by
    apply cnt_congr
    simp [Col,and_assoc]
  rw [hother] at hsplit
  change cnt (Col E T ∅) = F 0 + _ at hsplit
  rw [Fin.sum_univ_three,eqF 1,eqF 2] at sumF
  exact ⟨F 0,by omega,by omega⟩

private theorem cnt_single {α : Type} [Fintype α] (P : α → Prop) (x : α)
    (h : ∀ y, P y ↔ y = x) : cnt P = 1 := by
  classical
  rw [show cnt P = ({x} : Finset α).card by
    unfold cnt
    apply congrArg Finset.card
    ext y
    simp [h]]
  simp

private theorem rec_count (E : V n → V n → Prop) (symm : ∀ i j, E i j → E j i)
    (irr : ∀ i, ¬ E i i) (T : Finset (V n)) : ∀ X ⊆ T, ∃ k : ℤ,
    (cnt (Col E T X) : ℤ) = (-1 : ℤ)^T.card * cnt (AO E T X) + 3*k := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro X
    induction X using Finset.induction_on with
    | empty =>
      intro _
      by_cases hT : T.Nonempty
      · obtain ⟨s,hs⟩ := hT
        obtain ⟨k,hk,_⟩ := col_classes E T s hs
        refine ⟨k, ?_⟩
        rw [ao_emptyX E ⟨s,hs⟩, hk]
        push_cast
        ring
      · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hT
        have hc : cnt (Col E (∅ : Finset (V n)) ∅) = 1 := by
          apply cnt_single _ (fun _ => 0)
          intro c
          simp [Col,funext_iff]
        have ha : cnt (AO E (∅ : Finset (V n)) ∅) = 1 := by
          apply cnt_single _ (fun _ _ => false)
          intro o
          constructor
          · intro h
            funext i j
            cases hh : o i j with
            | false => rfl
            | true => exact False.elim (Finset.notMem_empty i (h.1.1 i j hh).1)
          · rintro rfl
            exact ⟨⟨by simp,by simp,fun _ => 0,by simp⟩,by simp⟩
        exact ⟨0,by simp [hc,ha]⟩
    | insert v X hx ix =>
      intro hsub
      obtain ⟨hv,hX⟩ := Finset.insert_subset_iff.mp hsub
      obtain ⟨k,hk⟩ := ix hX
      obtain ⟨l,hl⟩ := ih (T.erase v) (erase_ssubset hv) (nextX E T X v) (by
        intro j hj
        obtain ⟨hjv,h⟩ := mem_next.mp hj
        exact mem_erase.mpr ⟨hjv,h.elim (fun a => hX a) And.left⟩)
      have hc := col_del E symm irr T X v hv hx
      have ha := ao_del E symm irr T X v hv hx
      have he : (-1 : ℤ)^T.card = -((-1 : ℤ)^(T.erase v).card) := by
        rw [← card_erase_add_one hv, pow_succ]
        ring
      rw [hc,he] at hk
      rw [ha,he]
      push_cast at hk ⊢
      exact ⟨k-l, by linear_combination hk - hl⟩

private theorem compress (r : V n → ℕ) :
    ∃ t : V n → Fin n, ∀ i j, r i < r j → t i < t j := by
  classical
  let B (i : V n) := univ.filter fun j => r j < r i
  have lt (i : V n) : (B i).card < n := by
    simpa using card_lt_card ((filter_ssubset).mpr ⟨i,mem_univ _, lt_irrefl (r i)⟩ :
      B i ⊂ univ)
  refine ⟨fun i => ⟨_,lt i⟩, ?_⟩
  intro i j hij
  change (B i).card < (B j).card
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.trans hij⟩
  · intro he
    have hi : i ∈ B j := mem_filter.mpr ⟨mem_univ _, hij⟩
    rw [← he] at hi
    exact lt_irrefl _ (mem_filter.mp hi).2

private theorem main : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (s : Fin n),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  let cols : ℕ :=
    (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v).card
  let ao : ℕ :=
    (Finset.univ.filter fun o : Fin n → Fin n → Bool =>
      (∀ u v, o u v = true → adj u v = true) ∧
      (∀ u v, adj u v = true → o u v ≠ o v u) ∧
      (∃ r : Fin n → Fin n, ∀ u v, o u v = true → r u < r v) ∧
      (∀ u, o u s = false) ∧
      (∀ v, v ≠ s → ∃ u, o u v = true)).card
  (9 : ℤ) ∣ (cols : ℤ) - 3 * (-1 : ℤ) ^ (n + 1) * (ao : ℤ) := by
  intro n adj s hsym hirr
  classical
  let E := fun i j => adj i j = true
  have sy (i j) : E i j → E j i := by simp [E,hsym i j]
  have ir (i) : ¬ E i i := by simp [E,hirr]
  obtain ⟨k,hall,hfix⟩ := col_classes E univ s (mem_univ _)
  obtain ⟨l,hl⟩ := rec_count E sy ir univ {s} (subset_univ _)
  have hc : (univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v).card =
      cnt (Col E univ ∅) := by
    unfold cnt
    apply congrArg Finset.card
    ext c
    simp [Col,E]
  have ha : (univ.filter fun o : Fin n → Fin n → Bool =>
      (∀ u v, o u v = true → adj u v = true) ∧
      (∀ u v, adj u v = true → o u v ≠ o v u) ∧
      (∃ r : Fin n → Fin n, ∀ u v, o u v = true → r u < r v) ∧
      (∀ u, o u s = false) ∧ (∀ v, v ≠ s → ∃ u, o u v = true)).card =
      cnt (AO E univ {s}) := by
    unfold cnt
    apply congrArg Finset.card
    ext o
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨h₁,h₂,⟨r,hr⟩,_,h₃⟩
      refine ⟨⟨by simpa [E] using h₁,by simpa [E] using h₂,fun i => (r i).val,hr⟩,?_⟩
      intro j _ hsrc
      apply mem_singleton.mpr
      by_contra hne
      obtain ⟨i,hi⟩ := h₃ j hne
      simp [hsrc i] at hi
    · rintro ⟨⟨h₁,h₂,⟨r,hr⟩⟩,hx⟩
      obtain ⟨r',hr'⟩ := compress r
      have hns (j) (hj : j ≠ s) : ∃ i, o i j = true := by
        by_contra! hh
        exact hj (mem_singleton.mp (hx j (mem_univ _) (by simpa [Src] using hh)))
      have hs : Src o s := by
        obtain ⟨j,_,hj⟩ := (univ : Finset (V n)).exists_min_image r ⟨s,mem_univ _⟩
        have hsj : Src o j := by
          intro i
          cases he : o i j with
          | false => rfl
          | true => exact False.elim ((hr i j he).not_ge (hj i (mem_univ _)))
        have hjs := mem_singleton.mp (hx j (mem_univ _) hsj)
        simpa [← hjs] using hsj
      exact ⟨fun i j he => (h₁ i j he).2.2,fun i j => h₂ i (mem_univ _) j (mem_univ _),
        ⟨r',fun i j he => hr' i j (hr _ _ he)⟩,hs,hns⟩
  dsimp only
  rw [hc,ha,hall]
  rw [hfix] at hl
  simp only [card_univ,Fintype.card_fin] at hl
  push_cast at hl ⊢
  refine ⟨(k:ℤ) - l, ?_⟩
  rw [pow_succ]
  linear_combination -3 * hl

end PEqualNP.Outside.L_lib_25465

theorem PEqualNP.Outside.L_lib_25465 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (s : Fin n),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  let cols : ℕ :=
    (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v).card
  let ao : ℕ :=
    (Finset.univ.filter fun o : Fin n → Fin n → Bool =>
      (∀ u v, o u v = true → adj u v = true) ∧
      (∀ u v, adj u v = true → o u v ≠ o v u) ∧
      (∃ r : Fin n → Fin n, ∀ u v, o u v = true → r u < r v) ∧
      (∀ u, o u s = false) ∧
      (∀ v, v ≠ s → ∃ u, o u v = true)).card
  (9 : ℤ) ∣ (cols : ℤ) - 3 * (-1 : ℤ) ^ (n + 1) * (ao : ℤ) := by
  exact PEqualNP.Outside.L_lib_25465.main
