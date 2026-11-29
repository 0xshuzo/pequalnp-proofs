import PEqualNP.Defs

namespace SparsePort
open Finset
abbrev Exit (w t : Nat) := Fin w ⊕ Fin t
def collect {w t : Nat} (f : Fin w → Finset (Fin t)) : List (Exit w t) → Finset (Fin t)
  | [] => ∅
  | e :: es => (e.elim f (fun v => {v})) ∪ collect f es

lemma branch {w t : Nat} (out : Fin w → List (Exit w t)) (f : Fin w → Finset (Fin t))
    (later : ∀ i j, Sum.inl j ∈ out i → i.val < j.val)
    (sem : ∀ i, f i = collect f (out i)) (i : Fin w) (big : 2 ≤ (f i).card) :
    ∃ j, 2 ≤ (out j).length ∧ f i = f j := by
  classical
  induction score : w-i.val using Nat.strong_induction_on generalizing i with
  | ind v ih =>
    by_cases paid : 2 ≤ (out i).length
    · exact ⟨i,paid,rfl⟩
    cases eq : out i with
    | nil =>
      have z := sem i
      rw [eq] at z
      simp [z,collect] at big
    | cons a tail =>
      cases tail with
      | cons b bs => simp [eq] at paid
      | nil =>
        have z := sem i
        rw [eq] at z
        cases a with
        | inr c => simp [z,collect] at big
        | inl j =>
          have e : f i = f j := by simpa [collect] using z
          have lt := later i j (by simp [eq])
          have small : w-j.val < v := by have := j.isLt; omega
          obtain ⟨l,hl,he⟩ := ih (w-j.val) small j (by simpa [← e] using big) rfl
          exact ⟨l,hl,e.trans he⟩

theorem price {w t L s : Nat} (out : Fin w → List (Exit w t)) (f : Fin w → Finset (Fin t))
    (later : ∀ i j, Sum.inl j ∈ out i → i.val < j.val)
    (sem : ∀ i, f i = collect f (out i)) (live : ∀ i, 1 ≤ (out i).length)
    (wireCount : w=L+s) (p : Nat) (edgeCount : ∑i,(out i).length ≤ 2*s+p)
    (raw : Finset (Fin w)) :
    L+((raw.filter (fun i => 2 ≤ (f i).card)).image f).card ≤ s+p := by
  classical
  let paid := (univ : Finset (Fin w)).filter (fun j => 2 ≤ (out j).length)
  have sub : (raw.filter (fun i => 2 ≤ (f i).card)).image f ⊆ paid.image f := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,on,e⟩ := branch out f later sem i (mem_filter.mp hi).2
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,on⟩,e.symm⟩
  have mc := (card_le_card sub).trans Finset.card_image_le
  have localFee (i : Fin w) : 1+(if 2 ≤ (out i).length then 1 else 0) ≤ (out i).length := by
    have _ := live i
    split <;> omega
  have sumFee := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => localFee i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.mul_one] at sumFee
  change w + paid.card ≤ _ at sumFee
  omega

/-- At most t nonempty singleton signatures can occur, even when the two
    banks are jointly encoded in a single mixed OR network. -/
theorem signs {t : Nat} (D : Finset (Finset (Fin t))) :
    D.card ≤ (D.filter (fun s => 2 ≤ s.card)).card + t + 1 := by
  classical
  let rich := D.filter (fun s => 2 ≤ s.card)
  let units := (univ : Finset (Fin t)).image (fun j => ({j} : Finset (Fin t)))
  have sub : D ⊆ insert ∅ (rich ∪ units) := by
    intro s hs
    by_cases big : 2 ≤ s.card
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hs,big⟩))
    by_cases emp : s = ∅
    · exact mem_insert.mpr (Or.inl emp)
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr emp)
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show s.card=1 by omega)
    exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,hj.symm⟩))
  have h := card_le_card sub
  have h1 := card_insert_le (∅ : Finset (Fin t)) (rich ∪ units)
  have h2 := card_union_le rich units
  have h3 : units.card ≤ t := by
    simpa [units] using (card_image_le (s:=univ) (f:=fun j : Fin t => ({j} : Finset (Fin t))))
  change D.card ≤ rich.card + t + 1
  omega

theorem dictionary {w t L s p N : Nat}
    (out : Fin w → List (Exit w t)) (f : Fin w → Finset (Fin t))
    (later : ∀ i j, Sum.inl j ∈ out i → i.val < j.val)
    (sem : ∀ i, f i = collect f (out i)) (live : ∀ i, 1 ≤ (out i).length)
    (wc : w=L+s) (ec : ∑ i,(out i).length ≤ 2*s+p)
    (raw : Finset (Fin w)) (names : 2*N ≤ L+2)
    (injectiveBank : N ≤ (raw.image f).card + 1) :
    3*N ≤ s+p+t+4 := by
  classical
  have order : (raw.image f).filter (fun z => 2 ≤ z.card) ⊆ (raw.filter (fun i => 2 ≤ (f i).card)).image f := by
    intro z hz
    obtain ⟨iname,big⟩ := mem_filter.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp iname
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,big⟩,rfl⟩
  have apart := signs (raw.image f)
  have bound := price out f later sem live wc p ec raw
  have sub := card_le_card order
  omega

-- Even an omitted zero signature does not consume a compound profile.
theorem dictionaryBlank {w t L s p N : Nat}
    (out : Fin w → List (Exit w t)) (f : Fin w → Finset (Fin t))
    (later : ∀ i j, Sum.inl j ∈ out i → i.val < j.val)
    (sem : ∀ i, f i = collect f (out i)) (live : ∀ i, 1 ≤ (out i).length)
    (wc : w=L+s) (ec : ∑ i,(out i).length ≤ 2*s+p)
    (raw : Finset (Fin w)) (names : 2*N ≤ L+2)
    (oneShore : N ≤ (insert ∅ (raw.image f)).card) :
    3*N ≤ s+p+t+3 := by
  classical
  have ord : ((insert ∅ (raw.image f)).filter (fun z => 2 ≤ z.card)) ⊆
       (raw.filter (fun i => 2 ≤ (f i).card)).image f := by
    intro z hz
    obtain ⟨mem,big⟩:=mem_filter.mp hz
    rcases mem_insert.mp mem with emp | img
    · subst z
      simp at big
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp img
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,big⟩,rfl⟩
  have apart := signs (insert ∅ (raw.image f))
  have bound := price out f later sem live wc p ec raw
  have sub := card_le_card ord
  omega
end SparsePort
