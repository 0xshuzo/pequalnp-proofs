import Mathlib

namespace Sunflower92770dcc

private def IsSunflower {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (K : Finset α) : Prop :=
  (∀ A ∈ F, K ⊆ A) ∧ ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∩ B = K

private lemma exists_sunflower {α : Type*} [DecidableEq α] :
    ∀ (l p : ℕ) (M : Finset (Finset α)),
      2 ≤ p →
      (∀ A ∈ M, A.card ≤ l) →
      l.factorial * (p - 1) ^ l < M.card →
      ∃ F ⊆ M, ∃ K : Finset α, F.card = p ∧ IsSunflower F K := by
  intro l
  induction l with
  | zero =>
    intro p M _ hcard hlt
    have hsub : M ⊆ {∅} := by
      intro A hA
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard A hA))
    have hle : M.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    simp at hlt
    omega
  | succ r ih =>
    intro p M hp hcard hlt
    let disjFams := M.powerset.filter (fun D => ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B)
    have hne : disjFams.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset M), ?_⟩⟩
      intro A hA; exact (Finset.notMem_empty A hA).elim
    obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image disjFams Finset.card hne
    have hDsub : D ⊆ M := Finset.mem_powerset.mp (Finset.mem_filter.mp hDmem).1
    have hDdisj : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B := (Finset.mem_filter.mp hDmem).2
    by_cases hDp : p ≤ D.card
    · obtain ⟨F, hFD, hFcard⟩ := Finset.exists_subset_card_eq hDp
      refine ⟨F, hFD.trans hDsub, ∅, hFcard, fun _ _ => Finset.empty_subset _, ?_⟩
      intro A hA B hB hneAB
      exact Finset.disjoint_iff_inter_eq_empty.mp (hDdisj A (hFD hA) B (hFD hB) hneAB)
    · have hDlt : D.card ≤ p - 1 := by omega
      let U := D.biUnion id
      have hcov : ∀ B ∈ M, B.Nonempty → ∃ v ∈ U, v ∈ B := by
        intro B hBM hBne
        by_contra hno
        push Not at hno
        have hBnotD : B ∉ D := by
          intro hBD
          obtain ⟨v, hvB⟩ := hBne
          exact hno v (Finset.mem_biUnion.mpr ⟨B, hBD, hvB⟩) hvB
        have hdisjB : ∀ A ∈ D, Disjoint A B := by
          intro A hAD
          rw [Finset.disjoint_left]
          intro v hvA hvB
          exact hno v (Finset.mem_biUnion.mpr ⟨A, hAD, hvA⟩) hvB
        have hins : insert B D ∈ disjFams := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hBM hDsub), ?_⟩
          intro X hX Y hY hXY
          rcases Finset.mem_insert.mp hX with rfl | hXD <;> rcases Finset.mem_insert.mp hY with rfl | hYD
          · exact (hXY rfl).elim
          · exact (hdisjB Y hYD).symm
          · exact hdisjB X hXD
          · exact hDdisj X hXD Y hYD hXY
        have hge := hDmax (insert B D) hins
        rw [Finset.card_insert_of_notMem hBnotD] at hge
        omega
      let Mv (v : α) := (M.filter (fun B => v ∈ B)).image (fun B => B.erase v)
      have hMv_card : ∀ v : α, (Mv v).card = (M.filter (fun B => v ∈ B)).card := by
        intro v
        refine Finset.card_image_of_injOn ?_
        intro A hA B hB hEq
        have hvA : v ∈ A := (Finset.mem_filter.mp hA).2
        have hvB : v ∈ B := (Finset.mem_filter.mp hB).2
        have := congrArg (insert v) hEq
        rwa [Finset.insert_erase hvA, Finset.insert_erase hvB] at this
      have hsum_ge : (M.erase ∅).card ≤ ∑ v ∈ U, (Mv v).card := by
        have hsubU : M.erase ∅ ⊆ U.biUnion (fun v => M.filter (fun B => v ∈ B)) := by
          intro B hB
          have hBM : B ∈ M := Finset.mem_of_mem_erase hB
          have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hB)
          obtain ⟨v, hvU, hvB⟩ := hcov B hBM hBne
          exact Finset.mem_biUnion.mpr ⟨v, hvU, Finset.mem_filter.mpr ⟨hBM, hvB⟩⟩
        calc (M.erase ∅).card
          _ ≤ (U.biUnion (fun v => M.filter (fun B => v ∈ B))).card := Finset.card_le_card hsubU
          _ ≤ ∑ v ∈ U, (M.filter (fun B => v ∈ B)).card := Finset.card_biUnion_le
          _ = ∑ v ∈ U, (Mv v).card := Finset.sum_congr rfl (fun v _ => (hMv_card v).symm)
      have hexV : ∃ v ∈ U, r.factorial * (p - 1) ^ r < (Mv v).card := by
        by_contra hall
        push Not at hall
        have hsum_le : ∑ v ∈ U, (Mv v).card ≤ U.card * (r.factorial * (p - 1) ^ r) := by
          calc ∑ v ∈ U, (Mv v).card
            _ ≤ ∑ _v ∈ U, (r.factorial * (p - 1) ^ r) := Finset.sum_le_sum hall
            _ = U.card * (r.factorial * (p - 1) ^ r) := by simp
        have hfact : (r + 1).factorial * (p - 1) ^ (r + 1) =
            ((p - 1) * (r + 1)) * (r.factorial * (p - 1) ^ r) := by
          rw [Nat.factorial_succ, pow_succ']; ring
        by_cases hem : ∅ ∈ M
        · have hemD : ∅ ∈ D := by
            by_contra hnot
            have hins : insert ∅ D ∈ disjFams := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hem hDsub), ?_⟩
              intro X hX Y hY hXY
              rcases Finset.mem_insert.mp hX with rfl | hXD <;> rcases Finset.mem_insert.mp hY with rfl | hYD
              · exact (hXY rfl).elim
              · exact Finset.disjoint_empty_left Y
              · exact Finset.disjoint_empty_right X
              · exact hDdisj X hXD Y hYD hXY
            have hge := hDmax (insert ∅ D) hins
            rw [Finset.card_insert_of_notMem hnot] at hge
            omega
          have hUeq : U = (D.erase ∅).biUnion id := by
            ext x
            simp only [U, Finset.mem_biUnion, id_eq, Finset.mem_erase]
            constructor
            · rintro ⟨A, hAD, hxA⟩
              exact ⟨A, ⟨fun h => by subst h; exact Finset.notMem_empty x hxA, hAD⟩, hxA⟩
            · rintro ⟨A, ⟨_, hAD⟩, hxA⟩
              exact ⟨A, hAD, hxA⟩
          have hUcard : U.card ≤ (p - 2) * (r + 1) := by
            rw [hUeq]
            calc ((D.erase ∅).biUnion id).card
              _ ≤ ∑ A ∈ D.erase ∅, A.card := Finset.card_biUnion_le
              _ ≤ ∑ _A ∈ D.erase ∅, (r + 1) := Finset.sum_le_sum (fun A hA => hcard A (hDsub (Finset.mem_of_mem_erase hA)))
              _ = (D.erase ∅).card * (r + 1) := by simp
              _ ≤ (p - 2) * (r + 1) := by
                have hcD : (D.erase ∅).card = D.card - 1 := Finset.card_erase_of_mem hemD
                exact Nat.mul_le_mul_right _ (by omega)
          have hMcard : M.card = (M.erase ∅).card + 1 := (Finset.card_erase_add_one hem).symm
          have hpos : 1 ≤ (r + 1) * (r.factorial * (p - 1) ^ r) := by
            have h1 : 1 ≤ r.factorial := Nat.factorial_pos r
            have h2 : 1 ≤ (p - 1) ^ r := Nat.one_le_pow r (p - 1) (by omega)
            have h3 : 1 ≤ r + 1 := by omega
            have h12 : 1 ≤ r.factorial * (p - 1) ^ r := (by omega : 1 ≤ 1 * 1).trans (Nat.mul_le_mul h1 h2)
            exact (by omega : 1 ≤ 1 * 1).trans (Nat.mul_le_mul h3 h12)
          have hbound : M.card ≤ (r + 1).factorial * (p - 1) ^ (r + 1) := by
            rw [hMcard, hfact]
            have hstep1 : (M.erase ∅).card ≤ (p - 2) * (r + 1) * (r.factorial * (p - 1) ^ r) :=
              hsum_ge.trans (hsum_le.trans (Nat.mul_le_mul_right _ hUcard))
            have hpm : p - 1 = (p - 2) + 1 := by omega
            rw [hpm]
            nlinarith
          omega
        · have hUcard : U.card ≤ (p - 1) * (r + 1) := by
            calc U.card
              _ ≤ ∑ A ∈ D, A.card := Finset.card_biUnion_le
              _ ≤ ∑ _A ∈ D, (r + 1) := Finset.sum_le_sum (fun A hA => hcard A (hDsub hA))
              _ = D.card * (r + 1) := by simp
              _ ≤ (p - 1) * (r + 1) := Nat.mul_le_mul_right _ hDlt
          have hMeq : M.erase ∅ = M := Finset.erase_eq_of_notMem hem
          rw [hMeq] at hsum_ge
          have hbound : M.card ≤ (r + 1).factorial * (p - 1) ^ (r + 1) := by
            rw [hfact]
            exact hsum_ge.trans (hsum_le.trans (Nat.mul_le_mul_right _ hUcard))
          omega
      obtain ⟨v, _, hvgt⟩ := hexV
      have hMv_sz : ∀ C ∈ Mv v, C.card ≤ r := by
        intro C hC
        obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp hC
        have hBM : B ∈ M := (Finset.mem_filter.mp hBf).1
        have hvB : v ∈ B := (Finset.mem_filter.mp hBf).2
        have hBc := hcard B hBM
        have her := Finset.card_erase_of_mem hvB
        omega
      obtain ⟨F', hF'sub, K', hF'card, hF'sf⟩ := ih p (Mv v) hp hMv_sz hvgt
      have hvNotF' : ∀ C ∈ F', v ∉ C := by
        intro C hC
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp (hF'sub hC)
        exact Finset.notMem_erase v B
      let F := F'.image (insert v)
      have hFsub : F ⊆ M := by
        intro A hA
        obtain ⟨C, hCF', rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp (hF'sub hCF')
        rw [Finset.insert_erase (Finset.mem_filter.mp hBf).2]
        exact (Finset.mem_filter.mp hBf).1
      have hFcard : F.card = p := by
        rw [← hF'card]
        refine Finset.card_image_of_injOn ?_
        intro C1 hC1 C2 hC2 hEq
        have := congrArg (fun S => S.erase v) hEq
        simpa [Finset.erase_insert (hvNotF' C1 hC1), Finset.erase_insert (hvNotF' C2 hC2)] using this
      refine ⟨F, hFsub, insert v K', hFcard, ?_, ?_⟩
      · intro A hA
        obtain ⟨C, hCF', rfl⟩ := Finset.mem_image.mp hA
        exact Finset.insert_subset_insert v (hF'sf.1 C hCF')
      · intro A hA B hB hAB
        obtain ⟨C1, hC1, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨C2, hC2, rfl⟩ := Finset.mem_image.mp hB
        have hneC : C1 ≠ C2 := fun h => hAB (by rw [h])
        have hinter_ins : insert v C1 ∩ insert v C2 = insert v (C1 ∩ C2) := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
        rw [hinter_ins, hF'sf.2 C1 hC1 C2 hC2 hneC]

/-- The uniform Erdős–Rado sunflower bound, including the zero- and one-petal cases. -/
theorem erdos_rado {α : Type*} [DecidableEq α] (l p : Nat) (F : Finset (Finset α))
    (uniform : ∀ S ∈ F, S.card = l)
    (big : l.factorial * (p - 1) ^ l < F.card) :
    ∃ (G : Finset (Finset α)) (K : Finset α),
      G ⊆ F ∧ G.card = p ∧ ∀ S ∈ G, ∀ T ∈ G, S ≠ T → S ∩ T = K := by
  by_cases zero : p = 0
  · subst p
    exact ⟨∅, ∅, Finset.empty_subset _, rfl, by simp⟩
  by_cases one : p = 1
  · subst p
    obtain ⟨S,hS⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt big)
    refine ⟨{S}, ∅, Finset.singleton_subset_iff.mpr hS, by simp, ?_⟩
    intro A hA B hB different
    exact (different ((Finset.mem_singleton.mp hA).trans (Finset.mem_singleton.mp hB).symm)).elim
  obtain ⟨G,sub,K,num,petals⟩ := exists_sunflower l p F (by omega)
    (fun S hS => (uniform S hS).le) big
  exact ⟨G,K,sub,num,petals.2⟩

end Sunflower92770dcc
