import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2227_aux

private theorem remaining_le (d f g : Nat) (h : d ≤ 2 * f + g) :
    d - min g d - min f (d - min g d) ≤ f := by omega

private theorem union_le {c d a b t : Nat}
    (hmod : c + d = a + b) (ha : a ≤ t) (hb : b ≤ t) (hc : ¬ c ≤ t) :
    d ≤ t := by omega

private theorem ambiguous {b : Nat} (x y : Fin b → Bool) (f g : Nat) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (Finset.univ.filter fun i => x i ≠ y i).card ≤ 2 * f + g →
    ∃ z : Fin b → Option Bool,
      (Finset.univ.filter fun i => z i = none).card ≤ g ∧
      (Finset.univ.filter fun i => z i ≠ none ∧ z i ≠ some (x i)).card ≤ f ∧
      (Finset.univ.filter fun i => z i ≠ none ∧ z i ≠ some (y i)).card ≤ f := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro h
  let D : Finset (Fin b) := Finset.univ.filter fun i => x i ≠ y i
  have hD : D.card ≤ 2 * f + g := h
  obtain ⟨E, hED, hE⟩ := Finset.exists_subset_card_eq (s := D) (min_le_right g D.card)
  let R := D \ E
  have hR : R.card = D.card - E.card := Finset.card_sdiff_of_subset hED
  obtain ⟨S, hSR, hS⟩ := Finset.exists_subset_card_eq (s := R) (min_le_right f R.card)
  let z (i : Fin b) : Option Bool :=
    if i ∈ E then none else if i ∈ S then some (y i) else some (x i)
  refine ⟨z, ?_, ?_, ?_⟩
  · refine le_trans (Finset.card_le_card (t := E) ?_) (hE ▸ min_le_left _ _)
    intro i hi
    by_contra hn
    by_cases hs : i ∈ S <;> simp [Finset.mem_filter, z, hn, hs] at hi
  · refine le_trans (Finset.card_le_card (t := S) ?_) (hS ▸ min_le_left _ _)
    intro i hi
    by_contra hn
    by_cases he : i ∈ E <;> simp [Finset.mem_filter, z, he, hn] at hi
  · refine le_trans (Finset.card_le_card (t := R \ S) ?_) ?_
    · intro i hi
      by_cases he : i ∈ E
      · simp [Finset.mem_filter, z, he] at hi
      by_cases hs : i ∈ S
      · simp [Finset.mem_filter, z, he, hs] at hi
      simp [Finset.mem_filter, z, he, hs] at hi
      simpa [R, D, he, hs] using hi
    · rw [Finset.card_sdiff_of_subset hSR, hS, hR, hE]
      exact remaining_le _ _ _ hD

private theorem close {b : Nat} (x y : Fin b → Bool) (z : Fin b → Option Bool) (f g : Nat) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (Finset.univ.filter fun i => z i = none).card ≤ g →
    (Finset.univ.filter fun i => z i ≠ none ∧ z i ≠ some (x i)).card ≤ f →
    (Finset.univ.filter fun i => z i ≠ none ∧ z i ≠ some (y i)).card ≤ f →
    (Finset.univ.filter fun i => x i ≠ y i).card ≤ 2 * f + g := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro h0 hx hy
  let E : Finset (Fin b) := Finset.univ.filter fun i => z i = none
  let X : Finset (Fin b) := Finset.univ.filter fun i => z i ≠ none ∧ z i ≠ some (x i)
  let Y : Finset (Fin b) := Finset.univ.filter fun i => z i ≠ none ∧ z i ≠ some (y i)
  have hsub : (Finset.univ.filter fun i => x i ≠ y i) ⊆ E ∪ X ∪ Y := by
    intro i hi
    have hne : x i ≠ y i := (Finset.mem_filter.mp hi).2
    by_cases he : z i = none
    · simp [E, he]
    by_cases hxi : z i = some (x i)
    · have hyi : z i ≠ some (y i) := by simp [hxi, hne]
      simp [Y, he, hyi]
    · simp [X, he, hxi]
  have h := Finset.card_le_card hsub
  have hxy := Finset.card_union_le (E ∪ X) Y
  have hex := Finset.card_union_le E X
  change E.card ≤ g at h0
  change X.card ≤ f at hx
  change Y.card ≤ f at hy
  calc
    _ ≤ (E ∪ X ∪ Y).card := h
    _ ≤ (E ∪ X).card + Y.card := hxy
    _ ≤ E.card + X.card + Y.card := Nat.add_le_add_right hex _
    _ ≤ g + f + f := Nat.add_le_add (Nat.add_le_add h0 hx) hy
    _ = 2 * f + g := by
      rw [two_mul]
      ac_rfl

end PEqualNP.Outside.L_lib_2227_aux

theorem PEqualNP.Outside.L_lib_2227 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (le : Fin n → Fin n → Prop),
  (∀ x, le x x) → (∀ x y z, le x y → le y z → le x z) →
  (∀ x y, le x y → le y x → x = y) →
  let U := Finset (Fin n)
  let ideal := fun (I : U) => ∀ x y, le x y → y ∈ I → x ∈ I
  ∀ (a : Nat) (p : Fin a → Fin n) (y : Fin a → Option Bool),
    let bit := fun (I : U) (x : Fin n) => decide (x ∈ I)
    let err := fun (I : U) => (Finset.univ.filter (fun i : Fin a =>
      y i ≠ none ∧ y i ≠ some (bit I (p i)))).card
    ∀ t : Nat,
      let ok := fun (I : U) => ideal I ∧ err I ≤ t
      let reports := fun (b : Nat) (q : Fin b → Fin n) (f g : Nat)
          (z : Fin b → Option Bool) (I : U) =>
        (Finset.univ.filter (fun i : Fin b => z i = none)).card ≤ g ∧
        (Finset.univ.filter (fun i : Fin b => z i ≠ none ∧ z i ≠ some (bit I (q i)))).card ≤ f
      let cover := fun (I K : U) => ok I ∧ ok K ∧ I ⊂ K ∧
        ¬ ∃ H : U, ok H ∧ I ⊂ H ∧ H ⊂ K
      ∀ (b f g : Nat) (q : Fin b → Fin n),
        (∀ (z : Fin b → Option Bool) (I K : U), ok I → ok K →
          reports b q f g z I → reports b q f g z K → I = K) ↔
        ∀ I K : U, cover I K →
          2*f+g+1 ≤ (Finset.univ.filter (fun i : Fin b => q i ∈ K \ I)).card := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n le hre htr han U ideal a p y bit err t ok reports cover b f g q
  let D (I K : U) : Finset (Fin b) := Finset.univ.filter fun i => bit I (q i) ≠ bit K (q i)
  have hdiff (I K : U) (hIK : I ⊆ K) :
      D I K = Finset.univ.filter fun i => q i ∈ K \ I := by
    ext i
    have hs : q i ∈ K \ I ↔ q i ∈ K ∧ q i ∉ I := Finset.mem_sdiff
    by_cases hi : q i ∈ I
    · have hk := hIK hi
      simp [D, bit, hs, hi, hk]
    · by_cases hk : q i ∈ K <;> simp [D, bit, hs, hi, hk]
  constructor
  · intro hu I K hcov
    obtain ⟨hi, hk, hlt, _⟩ := hcov
    rw [← hdiff I K (Finset.ssubset_iff_subset_ne.mp hlt).1]
    by_contra! hn
    have hh : (D I K).card ≤ 2 * f + g := Nat.le_of_lt_succ hn
    obtain ⟨z, he, hx, hy⟩ := L_lib_2227_aux.ambiguous
      (fun i => bit I (q i)) (fun i => bit K (q i)) f g hh
    have heq := hu z I K hi hk ⟨he, hx⟩ ⟨he, hy⟩
    exact (Finset.ssubset_iff_subset_ne.mp hlt).2 heq
  · intro hc z I K hi hk hzi hzk
    by_contra hne
    have hd : (D I K).card ≤ 2 * f + g := L_lib_2227_aux.close
      (fun i => bit I (q i)) (fun i => bit K (q i)) z f g hzi.1 hzi.2 hzk.2
    have hmeet : ideal (I ∩ K) := by
      intro x y hxy hy
      obtain ⟨hyI, hyK⟩ := Finset.mem_inter.mp hy
      exact Finset.mem_inter.mpr ⟨hi.1 x y hxy hyI, hk.1 x y hxy hyK⟩
    have hjoin : ideal (I ∪ K) := by
      intro x y hxy hy
      exact Finset.mem_union.mpr ((Finset.mem_union.mp hy).imp (hi.1 x y hxy) (hk.1 x y hxy))
    have hmod : err (I ∩ K) + err (I ∪ K) = err I + err K := by
      dsimp [err]
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hm : p i ∈ I ∩ K ↔ p i ∈ I ∧ p i ∈ K := Finset.mem_inter
      have hj : p i ∈ I ∪ K ↔ p i ∈ I ∨ p i ∈ K := Finset.mem_union
      by_cases hi' : p i ∈ I <;> by_cases hk' : p i ∈ K <;>
        cases y i with
        | none => simp
        | some v => cases v <;> simp [bit, hm, hj, hi', hk']
    have hI := hi.2
    have hK := hk.2
    have hpair : ∃ A B : U, ok A ∧ ok B ∧ A ⊂ B ∧ I ∩ K ⊆ A ∧ B ⊆ I ∪ K := by
      by_cases hm : err (I ∩ K) ≤ t
      · by_cases hEq : I ∩ K = I
        · refine ⟨I ∩ K, K, ⟨hmeet, hm⟩, hk, ?_, Finset.Subset.rfl, Finset.subset_union_right⟩
          exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hEq.trans_ne hne⟩
        · exact ⟨I ∩ K, I, ⟨hmeet, hm⟩, hi,
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hEq⟩,
            Finset.Subset.rfl, Finset.subset_union_left⟩
      · have hj : ok (I ∪ K) := ⟨hjoin, L_lib_2227_aux.union_le hmod hI hK hm⟩
        by_cases hEq : I = I ∪ K
        · exact ⟨K, I ∪ K, hk, hj,
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, fun h => hne (hEq.trans h.symm)⟩,
            Finset.inter_subset_right, Finset.Subset.rfl⟩
        · exact ⟨I, I ∪ K, hi, hj,
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, hEq⟩,
            Finset.inter_subset_left, Finset.Subset.rfl⟩
    obtain ⟨A, B, ha, hb, hab, hA, hB⟩ := hpair
    let s : Finset U := Finset.univ.filter fun C => ok C ∧ A ⊂ C ∧ C ⊆ B
    have hb' : B ∈ s := by simp [s, hb, hab]
    obtain ⟨C, hCs, hmin⟩ := Finset.exists_min_image s Finset.card ⟨B, hb'⟩
    obtain ⟨hC, hAC, hCB⟩ := (Finset.mem_filter.mp hCs).2
    have hcov : cover A C := ⟨ha, hC, hAC, by
      rintro ⟨H, hH, hAH, hHC⟩
      have hHB := (Finset.ssubset_iff_subset_ne.mp hHC).1.trans hCB
      have hm : H ∈ s := by simp [s, hH, hAH, hHB]
      exact (not_lt_of_ge (hmin H hm)) (Finset.card_lt_card hHC)⟩
    have hbig := hc A C hcov
    have hsub : (Finset.univ.filter fun i : Fin b => q i ∈ C \ A) ⊆ D I K := by
      intro i h
      obtain ⟨hc', ha'⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp h).2
      have hu := Finset.mem_union.mp (hB (hCB hc'))
      have hn : q i ∉ I ∩ K := fun hm => ha' (hA hm)
      rcases hu with hu | hu
      · have hv : q i ∉ K := fun hv => hn (Finset.mem_inter.mpr ⟨hu, hv⟩)
        simp [D, bit, hu, hv]
      · have hv : q i ∉ I := fun hv => hn (Finset.mem_inter.mpr ⟨hv, hu⟩)
        simp [D, bit, hu, hv]
    have hh := Finset.card_le_card hsub
    exact (Nat.not_succ_le_self (2 * f + g)) (hbig.trans (hh.trans hd))
