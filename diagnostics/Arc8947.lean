import Mathlib

namespace Arc8947
open Finset
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem anchor (I : α → β → Prop) [DecidableRel I] (A : Finset α) (b : ℕ)
    (degree : ∀ p : α, (univ.filter (I p)).card ≤ b)
    (meet : ∀ p r : α, p ≠ r → ∃ l, I p l ∧ I r l) :
    A.card ≤ b+1+∑ l : β, ((A.filter (fun p => I p l)).card-2) := by
  classical
  by_cases he : A.Nonempty
  · obtain ⟨p,hp⟩ := he
    let B := univ.filter (I p)
    let R := fun l : β => (A.filter (fun r => I r l)).erase p
    have hs : A.erase p ⊆ B.biUnion R := by
      intro r hr
      obtain ⟨l,hpl,hrl⟩ := meet p r (Finset.ne_of_mem_erase hr).symm
      exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hpl⟩,
        mem_erase.mpr ⟨ne_of_mem_erase hr,mem_filter.mpr ⟨mem_of_mem_erase hr,hrl⟩⟩⟩
    have hone (l : β) (hl : l∈B) : (R l).card ≤ 1+((A.filter (fun r => I r l)).card-2) := by
      have hl' : I p l := (mem_filter.mp hl).2
      dsimp [R]
      rw [card_erase_of_mem (mem_filter.mpr ⟨hp,hl'⟩)]
      omega
    have hcard := (card_le_card hs).trans (card_biUnion_le (s:=B) (t:=R))
    have hsum := hcard.trans (sum_le_sum hone)
    rw [sum_add_distrib] at hsum
    simp only [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem hp] at hsum
    have hB : B.card ≤ b := degree p
    have hu : ∑ l ∈ B, ((A.filter (fun r => I r l)).card-2) ≤
        ∑ l : β, ((A.filter (fun r => I r l)).card-2) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ B) (by intros; omega)
    omega
  · rw [not_nonempty_iff_eq_empty.mp he]
    simp

theorem dual_meet {q : ℕ} (I : α → β → Prop) [DecidableRel I]
    (rows : ∀ p : α, (univ.filter (I p)).card = q+1)
    (cols : ∀ l : β, (univ.filter (fun p => I p l)).card = q+1)
    (uniq : ∀ p r : α, p≠r → ∃! l, I p l ∧ I r l) (l m : β) (lm : l≠m) :
    ∃ p, I p l ∧ I p m := by
  classical
  by_contra! hn
  let L := univ.filter (fun p => I p l)
  let M := univ.filter (fun p => I p m)
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<L.card by rw [show L.card=q+1 from cols l]; omega)
  have pl : I p l := (mem_filter.mp hp).2
  have pn : ¬ I p m := hn p pl
  have nz (r : α) (mr : r∈M) : p ≠ r := fun e => pn (e ▸ (mem_filter.mp mr).2)
  have nb : Nonempty β := ⟨l⟩
  choose! f hf using fun r (hr : r∈M) => (uniq p r (nz r hr)).exists
  have inj : Set.InjOn f (M : Set α) := by
    intro r hr s hs eq
    by_contra ne
    have same := (uniq r s ne).unique
      (show I r (f r) ∧ I s (f r) from ⟨(hf r hr).2,eq ▸ (hf s hs).2⟩)
      (show I r m ∧ I s m from ⟨(mem_filter.mp hr).2,(mem_filter.mp hs).2⟩)
    exact pn (same ▸ (hf r hr).1)
  have sub : M.image f ⊆ (univ.filter (I p)).erase l := by
    intro t ht
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
    apply mem_erase.mpr
    refine ⟨?_,mem_filter.mpr ⟨mem_univ _,(hf r hr).1⟩⟩
    intro e
    exact hn r (e ▸ (hf r hr).2) (mem_filter.mp hr).2
  have hbound := card_le_card sub
  rw [card_image_of_injOn inj, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,pl⟩),rows p,
    show M.card=q+1 from cols m] at hbound
  omega

end Arc8947
