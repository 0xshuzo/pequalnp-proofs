import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_237_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private lemma factorial_le_pow (l : ℕ) : l.factorial ≤ l ^ l := by
  induction l with
  | zero => simp
  | succ r ih =>
    rw [Nat.factorial_succ, pow_succ']
    calc (r + 1) * r.factorial
      _ ≤ (r + 1) * r ^ r := Nat.mul_le_mul_left _ ih
      _ ≤ (r + 1) * (r + 1) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ r) r)

private lemma two_le_mul_pred {l : ℕ} (hl2 : 2 ≤ l) : 2 ≤ l * (l - 1) := by
  have h1 : 1 ≤ l - 1 := by omega
  exact (by omega : 2 ≤ 2 * 1).trans (Nat.mul_le_mul hl2 h1)

private lemma le_mul_pred_of_two_le {l : ℕ} (hl2 : 2 ≤ l) : l ≤ l * (l - 1) := by
  have h1 : 1 ≤ l - 1 := by omega
  calc l = l * 1 := (Nat.mul_one l).symm
    _ ≤ l * (l - 1) := Nat.mul_le_mul_left l h1

private lemma choose_mul_step : ∀ (a b : ℕ), (a + 1) * Nat.choose a b = Nat.choose (a + 1) (b + 1) * (b + 1) := by
  intro a
  induction a with
  | zero =>
    intro b
    cases b with
    | zero => simp
    | succ b =>
      simp only [Nat.choose_zero_succ, Nat.mul_zero]
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.zero_mul]
  | succ r ih =>
    intro b
    cases b with
    | zero =>
      simp [Nat.choose_one_right]
    | succ b =>
      have h1 := ih b
      have h2 := ih (b + 1)
      have hc1 : Nat.choose (r + 1) (b + 1) = Nat.choose r b + Nat.choose r (b + 1) :=
        Nat.choose_succ_succ r b
      have hc2 : Nat.choose (r + 1 + 1) (b + 1 + 1) = Nat.choose (r + 1) (b + 1) + Nat.choose (r + 1) (b + 1 + 1) :=
        Nat.choose_succ_succ (r + 1) (b + 1)
      calc (r + 1 + 1) * Nat.choose (r + 1) (b + 1)
        _ = (r + 1) * (Nat.choose r b + Nat.choose r (b + 1)) + Nat.choose (r + 1) (b + 1) := by
          rw [hc1]; ring
        _ = (r + 1) * Nat.choose r b + (r + 1) * Nat.choose r (b + 1) + Nat.choose (r + 1) (b + 1) := by ring
        _ = Nat.choose (r + 1) (b + 1) * (b + 1) + Nat.choose (r + 1) (b + 1 + 1) * (b + 1 + 1) + Nat.choose (r + 1) (b + 1) := by
          rw [h1, h2]
        _ = (Nat.choose (r + 1) (b + 1) + Nat.choose (r + 1) (b + 1 + 1)) * (b + 1 + 1) := by ring
        _ = Nat.choose (r + 1 + 1) (b + 1 + 1) * (b + 1 + 1) := by rw [hc2]

private lemma choose_drop_one_le {a b : ℕ} (hba : b ≤ a) (hb : 1 ≤ b) :
    Nat.choose (a - 1) (b - 1) ≤ Nat.choose a b := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.choose_succ_succ]
  exact Nat.le_add_right _ _

private lemma choose_drop_le {n k r s : ℕ} (hkn : k ≤ n) (hrs : r ≤ s) (hsk : s ≤ k) :
    Nat.choose (n - s) (k - s) ≤ Nat.choose (n - r) (k - r) := by
  induction hrs with
  | refl => exact le_rfl
  | @step m hrm ih =>
    have h1 : Nat.choose (n - (m + 1)) (k - (m + 1)) ≤ Nat.choose (n - m) (k - m) := by
      have hm1 : n - (m + 1) = (n - m) - 1 := by omega
      have hm2 : k - (m + 1) = (k - m) - 1 := by omega
      rw [hm1, hm2]
      exact choose_drop_one_le (by omega) (by omega)
    exact h1.trans (ih (by omega))

private lemma choose_drop_mul_le (n k r : ℕ) (hkn : k ≤ n) (hrk : r ≤ k) :
    Nat.choose (n - r) (k - r) * n ^ r ≤ Nat.choose n k * k ^ r := by
  induction r with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ k := by omega
    have hstep : Nat.choose (n - (m + 1)) (k - (m + 1)) * n ≤ Nat.choose (n - m) (k - m) * k := by
      have ha : n - m = (n - (m + 1)) + 1 := by omega
      have hb : k - m = (k - (m + 1)) + 1 := by omega
      have hsucc : (n - m) * Nat.choose (n - (m + 1)) (k - (m + 1)) =
          Nat.choose (n - m) (k - m) * (k - m) := by
        conv_lhs => rw [ha]
        conv_rhs => rw [ha, hb]
        exact choose_mul_step (n - (m + 1)) (k - (m + 1))
      have hlin : (k - m) * n ≤ k * (n - m) := by
        have h1 : (k - m) * n + m * n = k * n := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have h2 : k * (n - m) + k * m = k * n := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have h3 : k * m ≤ m * n := by
          rw [Nat.mul_comm k m]
          exact Nat.mul_le_mul_left m hkn
        omega
      have hmul : (n - m) * (Nat.choose (n - (m + 1)) (k - (m + 1)) * n) ≤
          (n - m) * (Nat.choose (n - m) (k - m) * k) := by
        calc (n - m) * (Nat.choose (n - (m + 1)) (k - (m + 1)) * n)
          _ = ((n - m) * Nat.choose (n - (m + 1)) (k - (m + 1))) * n := by ring
          _ = (Nat.choose (n - m) (k - m) * (k - m)) * n := by rw [hsucc]
          _ = Nat.choose (n - m) (k - m) * ((k - m) * n) := by ring
          _ ≤ Nat.choose (n - m) (k - m) * (k * (n - m)) := Nat.mul_le_mul_left _ hlin
          _ = (n - m) * (Nat.choose (n - m) (k - m) * k) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    calc Nat.choose (n - (m + 1)) (k - (m + 1)) * n ^ (m + 1)
      _ = (Nat.choose (n - (m + 1)) (k - (m + 1)) * n) * n ^ m := by rw [pow_succ']; ring
      _ ≤ (Nat.choose (n - m) (k - m) * k) * n ^ m := Nat.mul_le_mul_right _ hstep
      _ = (Nat.choose (n - m) (k - m) * n ^ m) * k := by ring
      _ ≤ (Nat.choose n k * k ^ m) * k := Nat.mul_le_mul_right _ (ih hm)
      _ = Nat.choose n k * k ^ (m + 1) := by rw [pow_succ]; ring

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

private def IsRainbow {n c : ℕ} (f : Fin n → Fin c) (A : Finset (Fin n)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v → f u ≠ f v

private instance {n c : ℕ} (f : Fin n → Fin c) (A : Finset (Fin n)) : Decidable (IsRainbow f A) := by
  unfold IsRainbow; infer_instance

private def patch {n c : ℕ} (P : Finset (Fin n)) (g : Fin n → Fin c) (h : P → Fin c) (x : Fin n) : Fin c :=
  if hx : x ∈ P then h ⟨x, hx⟩ else g x

private lemma patch_of_mem {n c : ℕ} {P : Finset (Fin n)} {g : Fin n → Fin c} {h : P → Fin c}
    {x : Fin n} (hx : x ∈ P) : patch P g h x = h ⟨x, hx⟩ := by
  simp [patch, hx]

private lemma patch_of_notMem {n c : ℕ} {P : Finset (Fin n)} {g : Fin n → Fin c} {h : P → Fin c}
    {x : Fin n} (hx : x ∉ P) : patch P g h x = g x := by
  simp [patch, hx]

private lemma card_pair_collide {n c : ℕ} (P : Finset (Fin n)) (g : Fin n → Fin c)
    (w z : Fin n) (hw : w ∈ P) (hwz : w ≠ z) :
    c * (Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).card ≤ c ^ P.card := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  · have hpos : 0 < c := Nat.pos_of_ne_zero hc0
    let Q := P.erase w
    let phi : (P → Fin c) → (Q → Fin c) := fun h q => h ⟨q.1, Finset.mem_of_mem_erase q.2⟩
    have hinj : Set.InjOn phi ↑(Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)) := by
      intro h1 hh1 h2 hh2 hEq
      have he1 : patch P g h1 w = patch P g h1 z := (Finset.mem_filter.mp hh1).2
      have he2 : patch P g h2 w = patch P g h2 z := (Finset.mem_filter.mp hh2).2
      funext ⟨x, hxP⟩
      by_cases hxw : x = w
      · subst hxw
        rw [← patch_of_mem (g := g) (h := h1) hw, ← patch_of_mem (g := g) (h := h2) hw, he1, he2]
        by_cases hzP : z ∈ P
        · have hzQ : z ∈ Q := Finset.mem_erase.mpr ⟨hwz.symm, hzP⟩
          rw [patch_of_mem hzP, patch_of_mem hzP]
          exact congrFun hEq ⟨z, hzQ⟩
        · rw [patch_of_notMem hzP, patch_of_notMem hzP]
      · have hxQ : x ∈ Q := Finset.mem_erase.mpr ⟨hxw, hxP⟩
        exact congrFun hEq ⟨x, hxQ⟩
    have hle : (Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).card ≤
        Fintype.card (Q → Fin c) := by
      calc (Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).card
        _ = ((Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).image phi).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ Finset.univ.card := Finset.card_le_univ _
        _ = Fintype.card (Q → Fin c) := rfl
    have hcardQ : Fintype.card (Q → Fin c) = c ^ (P.card - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem hw]
    rw [hcardQ] at hle
    have hPpos : 1 ≤ P.card := Finset.one_le_card.mpr ⟨w, hw⟩
    calc c * (Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).card
      _ ≤ c * c ^ (P.card - 1) := Nat.mul_le_mul_left c hle
      _ = c ^ (P.card - 1 + 1) := by rw [pow_succ']
      _ = c ^ P.card := by rw [Nat.sub_add_cancel hPpos]

private lemma card_lt_pairs {n : ℕ} (A : Finset (Fin n)) :
    2 * ((A ×ˢ A).filter (fun p => (p.1 : ℕ) < (p.2 : ℕ))).card = A.card * (A.card - 1) := by
  let S1 := (A ×ˢ A).filter (fun p => (p.1 : ℕ) < (p.2 : ℕ))
  let S2 := (A ×ˢ A).filter (fun p => (p.2 : ℕ) < (p.1 : ℕ))
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  have hunion : S1 ∪ S2 = A.offDiag := by
    ext ⟨u, v⟩
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨hu, hv⟩, hlt⟩ | ⟨⟨hu, hv⟩, hlt⟩)
      · exact ⟨hu, hv, fun h => by subst h; omega⟩
      · exact ⟨hu, hv, fun h => by subst h; omega⟩
    · rintro ⟨hu, hv, hne⟩
      have hne' : (u : ℕ) ≠ (v : ℕ) := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
      · exact Or.inl ⟨⟨hu, hv⟩, hlt⟩
      · exact Or.inr ⟨⟨hu, hv⟩, hgt⟩
  have hswap : S2.card = S1.card := by
    have hbij : S2 = S1.image Prod.swap := by
      ext ⟨u, v⟩
      simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu, hv⟩, hlt⟩; exact ⟨v, u, ⟨⟨hv, hu⟩, hlt⟩, rfl, rfl⟩
      · rintro ⟨a, b, ⟨⟨ha, hb⟩, hlt⟩, rfl, rfl⟩; exact ⟨⟨hb, ha⟩, hlt⟩
    rw [hbij]
    exact Finset.card_image_of_injective _ Prod.swap_injective
  have htot : S1.card + S2.card = A.offDiag.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hoff : A.offDiag.card = A.card * (A.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  change 2 * S1.card = A.card * (A.card - 1)
  omega

private lemma bad_ext_bound {n c l : ℕ} (hl2 : 2 ≤ l) (hlc : l * (l - 1) ≤ c)
    (A K : Finset (Fin n)) (_hKA : K ⊆ A) (hAl : A.card ≤ l)
    (g : Fin n → Fin c) (hgK : IsRainbow g K) :
    2 * (Finset.univ.filter (fun h : ↑(A \ K) → Fin c => ¬ IsRainbow (patch (A \ K) g h) A)).card ≤
      c ^ (A \ K).card := by
  let P := A \ K
  let bad := Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P g h) A)
  let pairs := (A ×ˢ A).filter (fun p => (p.1 : ℕ) < (p.2 : ℕ))
  have hsub : bad ⊆ pairs.biUnion (fun p => Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2)) := by
    intro h hh
    have hnr := (Finset.mem_filter.mp hh).2
    unfold IsRainbow at hnr
    push Not at hnr
    obtain ⟨u, huA, v, hvA, huv, heq⟩ := hnr
    have hne' : (u : ℕ) ≠ (v : ℕ) := fun he => huv (Fin.ext he)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · exact Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huA, hvA⟩, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ h, heq⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvA, huA⟩, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ h, heq.symm⟩⟩
  have hpair_le : ∀ p ∈ pairs,
      c * (Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2)).card ≤ c ^ P.card := by
    rintro ⟨u, v⟩ hp
    have huA : u ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hvA : v ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have hlt : (u : ℕ) < (v : ℕ) := (Finset.mem_filter.mp hp).2
    have huv : u ≠ v := fun h => by subst h; omega
    by_cases huP : u ∈ P
    · exact card_pair_collide P g u v huP huv
    · by_cases hvP : v ∈ P
      · have hcomm : Finset.univ.filter (fun h : P → Fin c => patch P g h u = patch P g h v) =
            Finset.univ.filter (fun h : P → Fin c => patch P g h v = patch P g h u) := by
          ext h; simp [eq_comm]
        rw [hcomm]
        exact card_pair_collide P g v u hvP huv.symm
      · have huK : u ∈ K := by
          by_contra h; exact huP (Finset.mem_sdiff.mpr ⟨huA, h⟩)
        have hvK : v ∈ K := by
          by_contra h; exact hvP (Finset.mem_sdiff.mpr ⟨hvA, h⟩)
        have hne : g u ≠ g v := hgK u huK v hvK huv
        have hempty : Finset.univ.filter (fun h : P → Fin c => patch P g h u = patch P g h v) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro h _
          rw [patch_of_notMem huP, patch_of_notMem hvP]
          exact hne
        rw [hempty, Finset.card_empty, Nat.mul_zero]
        exact Nat.zero_le _
  have hsum : c * bad.card ≤ pairs.card * c ^ P.card := by
    calc c * bad.card
      _ ≤ c * (pairs.biUnion (fun p => Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2))).card :=
        Nat.mul_le_mul_left c (Finset.card_le_card hsub)
      _ ≤ c * ∑ p ∈ pairs, (Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2)).card :=
        Nat.mul_le_mul_left c Finset.card_biUnion_le
      _ = ∑ p ∈ pairs, c * (Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2)).card :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ pairs, c ^ P.card := Finset.sum_le_sum hpair_le
      _ = pairs.card * c ^ P.card := by simp
  have h2pairs : 2 * pairs.card ≤ c := by
    rw [card_lt_pairs A]
    have hmul : A.card * (A.card - 1) ≤ l * (l - 1) :=
      Nat.mul_le_mul hAl (Nat.sub_le_sub_right hAl 1)
    exact hmul.trans hlc
  have hcpos : 0 < c := by
    have := two_le_mul_pred hl2
    omega
  have h2c : c * (2 * bad.card) ≤ c * c ^ P.card := by
    calc c * (2 * bad.card)
      _ = 2 * (c * bad.card) := by ring
      _ ≤ 2 * (pairs.card * c ^ P.card) := Nat.mul_le_mul_left 2 hsum
      _ = (2 * pairs.card) * c ^ P.card := by ring
      _ ≤ c * c ^ P.card := Nat.mul_le_mul_right _ h2pairs
  exact Nat.le_of_mul_le_mul_left h2c hcpos

private lemma sunflower_bad_colorings_aux {n c l : ℕ} (hl2 : 2 ≤ l) (hlc : l * (l - 1) ≤ c)
    (K : Finset (Fin n)) (F : Finset (Finset (Fin n))) :
    ∀ (S : Finset (Fin n)),
      K ⊆ S →
      (∀ A ∈ F, A ⊆ S ∧ A.card ≤ l) →
      IsSunflower F K →
      2 ^ F.card *
        (Finset.univ.filter (fun f : S → Fin c =>
          let ext : Fin n → Fin c := fun x => if hx : x ∈ S then f ⟨x, hx⟩ else ⟨0, by
            have := two_le_mul_pred hl2
            omega⟩
          IsRainbow ext K ∧ ∀ A ∈ F, ¬ IsRainbow ext A)).card ≤
        c ^ S.card := by
  have hcpos : 0 < c := by
    have := two_le_mul_pred hl2
    omega
  let dflt : Fin c := ⟨0, hcpos⟩
  induction F using Finset.induction with
  | empty =>
    intro S _ _ _
    simp only [Finset.card_empty, pow_zero, one_mul]
    calc (Finset.univ.filter _).card
      _ ≤ (Finset.univ : Finset (S → Fin c)).card := Finset.card_le_univ _
      _ = c ^ S.card := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  | @insert A F' hAF' ih =>
    intro S hKS hsub hsf
    let P := A \ K
    let S' := S \ P
    have hKA : K ⊆ A := hsf.1 A (Finset.mem_insert_self A F')
    have hAS : A ⊆ S := (hsub A (Finset.mem_insert_self A F')).1
    have hAl : A.card ≤ l := (hsub A (Finset.mem_insert_self A F')).2
    have hPS : P ⊆ S := Finset.sdiff_subset.trans hAS
    have hKS' : K ⊆ S' := by
      intro x hxK
      exact Finset.mem_sdiff.mpr ⟨hKS hxK, fun hxP => (Finset.mem_sdiff.mp hxP).2 hxK⟩
    have hF'sub : ∀ B ∈ F', B ⊆ S' ∧ B.card ≤ l := by
      intro B hBF'
      have hBinfo := hsub B (Finset.mem_insert_of_mem hBF')
      refine ⟨?_, hBinfo.2⟩
      intro x hxB
      refine Finset.mem_sdiff.mpr ⟨hBinfo.1 hxB, fun hxP => ?_⟩
      have hxA : x ∈ A := (Finset.mem_sdiff.mp hxP).1
      have hxNotK : x ∉ K := (Finset.mem_sdiff.mp hxP).2
      have hBA : B ≠ A := fun h => hAF' (h ▸ hBF')
      have hinter := hsf.2 B (Finset.mem_insert_of_mem hBF') A (Finset.mem_insert_self A F') hBA
      have hxBA : x ∈ B ∩ A := Finset.mem_inter.mpr ⟨hxB, hxA⟩
      rw [hinter] at hxBA
      exact hxNotK hxBA
    have hsf' : IsSunflower F' K := by
      refine ⟨fun B hB => hsf.1 B (Finset.mem_insert_of_mem hB),
        fun B1 hB1 B2 hB2 hne => hsf.2 B1 (Finset.mem_insert_of_mem hB1) B2 (Finset.mem_insert_of_mem hB2) hne⟩
    let extS (f : S → Fin c) : Fin n → Fin c := fun x => if hx : x ∈ S then f ⟨x, hx⟩ else dflt
    let extS' (f' : S' → Fin c) : Fin n → Fin c := fun x => if hx : x ∈ S' then f' ⟨x, hx⟩ else dflt
    let GoodS' := Finset.univ.filter (fun f' : S' → Fin c => IsRainbow (extS' f') K ∧ ∀ B ∈ F', ¬ IsRainbow (extS' f') B)
    let BadS := Finset.univ.filter (fun f : S → Fin c => IsRainbow (extS f) K ∧ ∀ B ∈ insert A F', ¬ IsRainbow (extS f) B)
    let split : (S → Fin c) → (S' → Fin c) × (P → Fin c) :=
      fun f => (fun x => f ⟨x.1, Finset.sdiff_subset x.2⟩, fun y => f ⟨y.1, hPS y.2⟩)
    have hsplit_inj : Function.Injective split := by
      intro f1 f2 hEq
      have h1 : (split f1).1 = (split f2).1 := congrArg Prod.fst hEq
      have h2 : (split f1).2 = (split f2).2 := congrArg Prod.snd hEq
      funext ⟨x, hxS⟩
      by_cases hxP : x ∈ P
      · exact congrFun h2 ⟨x, hxP⟩
      · exact congrFun h1 ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxP⟩⟩
    have hpatch_eq : ∀ (f : S → Fin c) (x : Fin n), x ∈ S →
        patch P (extS' (split f).1) (split f).2 x = extS f x := by
      intro f x hxS
      by_cases hxP : x ∈ P
      · simp [patch, hxP, split, extS, hxS]
      · have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hxS, hxP⟩
        simp [patch, hxP, split, extS, extS', hxS, hxS']
    have himg_sub : BadS.image split ⊆
        (GoodS'.sigma (fun f' => Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P (extS' f') h) A))).map
          ⟨fun p => (p.1, p.2), fun p1 p2 h => by cases p1; cases p2; cases h; rfl⟩ := by
      intro pair hpair
      obtain ⟨f, hfBad, rfl⟩ := Finset.mem_image.mp hpair
      have hfK : IsRainbow (extS f) K := (Finset.mem_filter.mp hfBad).2.1
      have hfAll : ∀ B ∈ insert A F', ¬ IsRainbow (extS f) B := (Finset.mem_filter.mp hfBad).2.2
      have hagreeS' : ∀ x ∈ S', extS' (split f).1 x = extS f x := by
        intro x hxS'
        have hxS : x ∈ S := Finset.sdiff_subset hxS'
        simp [extS', extS, split, hxS', hxS]
      have hf'K : IsRainbow (extS' (split f).1) K := by
        intro u hu v hv huv
        rw [hagreeS' u (hKS' hu), hagreeS' v (hKS' hv)]
        exact hfK u hu v hv huv
      have hf'F' : ∀ B ∈ F', ¬ IsRainbow (extS' (split f).1) B := by
        intro B hBF' hrb
        apply hfAll B (Finset.mem_insert_of_mem hBF')
        intro u hu v hv huv
        rw [← hagreeS' u ((hF'sub B hBF').1 hu), ← hagreeS' v ((hF'sub B hBF').1 hv)]
        exact hrb u hu v hv huv
      have hbadA : ¬ IsRainbow (patch P (extS' (split f).1) (split f).2) A := by
        intro hrb
        apply hfAll A (Finset.mem_insert_self A F')
        intro u hu v hv huv
        rw [← hpatch_eq f u (hAS hu), ← hpatch_eq f v (hAS hv)]
        exact hrb u hu v hv huv
      rw [Finset.mem_map]
      refine ⟨⟨(split f).1, (split f).2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'K, hf'F'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadA⟩⟩, rfl⟩
    have h2bad : 2 * BadS.card ≤ GoodS'.card * c ^ P.card := by
      calc 2 * BadS.card
        _ = 2 * (BadS.image split).card := by rw [Finset.card_image_of_injective _ hsplit_inj]
        _ ≤ 2 * (GoodS'.sigma (fun f' => Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P (extS' f') h) A))).card := by
          have := Finset.card_le_card himg_sub
          rw [Finset.card_map] at this
          exact Nat.mul_le_mul_left 2 this
        _ = 2 * ∑ f' ∈ GoodS', (Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P (extS' f') h) A)).card := by
          rw [Finset.card_sigma]
        _ = ∑ f' ∈ GoodS', 2 * (Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P (extS' f') h) A)).card :=
          Finset.mul_sum _ _ _
        _ ≤ ∑ _f' ∈ GoodS', c ^ P.card := by
          refine Finset.sum_le_sum (fun f' hf' => ?_)
          exact bad_ext_bound hl2 hlc A K hKA hAl (extS' f') (Finset.mem_filter.mp hf').2.1
        _ = GoodS'.card * c ^ P.card := by simp
    have hih := ih S' hKS' hF'sub hsf'
    have hcardS : S'.card + P.card = S.card := Finset.card_sdiff_add_card_eq_card hPS
    rw [Finset.card_insert_of_notMem hAF', pow_succ]
    calc 2 ^ F'.card * 2 * BadS.card
      _ = 2 ^ F'.card * (2 * BadS.card) := by ring
      _ ≤ 2 ^ F'.card * (GoodS'.card * c ^ P.card) := Nat.mul_le_mul_left _ h2bad
      _ = (2 ^ F'.card * GoodS'.card) * c ^ P.card := by ring
      _ ≤ c ^ S'.card * c ^ P.card := Nat.mul_le_mul_right _ hih
      _ = c ^ (S'.card + P.card) := (pow_add c S'.card P.card).symm
      _ = c ^ S.card := by rw [hcardS]

private lemma sunflower_bad_colorings {n c l : ℕ} (hl2 : 2 ≤ l) (hlc : l * (l - 1) ≤ c)
    (K : Finset (Fin n)) (F : Finset (Finset (Fin n)))
    (hcard : ∀ A ∈ F, A.card ≤ l) (hsf : IsSunflower F K) :
    2 ^ F.card *
      (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f K ∧ ∀ A ∈ F, ¬ IsRainbow f A)).card ≤
      c ^ n := by
  have haux := sunflower_bad_colorings_aux hl2 hlc K F Finset.univ (Finset.subset_univ K)
    (fun A hA => ⟨Finset.subset_univ A, hcard A hA⟩) hsf
  let U : Finset (Fin n) := Finset.univ
  let e : (Fin n → Fin c) → (U → Fin c) := fun f x => f x.1
  have he_inj : Function.Injective e := by
    intro f1 f2 hEq
    funext x
    exact congrFun hEq ⟨x, Finset.mem_univ x⟩
  have hsub : (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f K ∧ ∀ A ∈ F, ¬ IsRainbow f A)).image e ⊆
      Finset.univ.filter (fun f : U → Fin c =>
        let ext : Fin n → Fin c := fun x => if hx : x ∈ U then f ⟨x, hx⟩ else ⟨0, by
          have := two_le_mul_pred hl2
          omega⟩
        IsRainbow ext K ∧ ∀ A ∈ F, ¬ IsRainbow ext A) := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [e, U] using (Finset.mem_filter.mp hf).2
  have hle : (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f K ∧ ∀ A ∈ F, ¬ IsRainbow f A)).card ≤
      (Finset.univ.filter (fun f : U → Fin c =>
        let ext : Fin n → Fin c := fun x => if hx : x ∈ U then f ⟨x, hx⟩ else ⟨0, by
          have := two_le_mul_pred hl2
          omega⟩
        IsRainbow ext K ∧ ∀ A ∈ F, ¬ IsRainbow ext A)).card := by
    rw [← Finset.card_image_of_injective _ he_inj]
    exact Finset.card_le_card hsub
  have hcardU : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  rw [hcardU] at haux
  exact (Nat.mul_le_mul_left _ hle).trans haux

private lemma single_set_rainbow_ge {n c l : ℕ} (hl2 : 2 ≤ l) (hlc : l * (l - 1) ≤ c)
    (A : Finset (Fin n)) (hAl : A.card ≤ l) :
    c ^ n ≤ 2 * (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A)).card := by
  have hsf : IsSunflower ({A} : Finset (Finset (Fin n))) ∅ := by
    refine ⟨fun _ _ => Finset.empty_subset _, ?_⟩
    intro X hX Y hY hne
    rw [Finset.mem_singleton.mp hX, Finset.mem_singleton.mp hY] at hne
    exact (hne rfl).elim
  have hbad := sunflower_bad_colorings hl2 hlc ∅ {A} (fun X hX => by rw [Finset.mem_singleton.mp hX]; exact hAl) hsf
  simp only [Finset.card_singleton, pow_one, Finset.mem_singleton, forall_eq] at hbad
  have htriv : ∀ f : Fin n → Fin c, IsRainbow f ∅ := by
    intro f u hu; exact (Finset.notMem_empty u hu).elim
  have hfilt : (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f ∅ ∧ ¬ IsRainbow f A)) =
      Finset.univ.filter (fun f : Fin n → Fin c => ¬ IsRainbow f A) := by
    ext f; simp [htriv f]
  rw [hfilt] at hbad
  have hdisj : Disjoint (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A))
      (Finset.univ.filter (fun f : Fin n → Fin c => ¬ IsRainbow f A)) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    exact (Finset.mem_filter.mp hf2).2 (Finset.mem_filter.mp hf1).2
  have hun : Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A) ∪
      Finset.univ.filter (fun f : Fin n → Fin c => ¬ IsRainbow f A) = Finset.univ := by
    ext f; simp [em]
  have hpart : (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A)).card +
      (Finset.univ.filter (fun f : Fin n → Fin c => ¬ IsRainbow f A)).card = c ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  omega

private def posEval {n : ℕ} (M : Finset (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
  ∃ A ∈ M, A ⊆ S

private def negEval {n c : ℕ} (M : Finset (Finset (Fin n))) (f : Fin n → Fin c) : Prop :=
  ∃ A ∈ M, IsRainbow f A

private instance {n c : ℕ} (M : Finset (Finset (Fin n))) (f : Fin n → Fin c) : Decidable (negEval M f) := by
  unfold negEval; infer_instance

private lemma exists_plucked {n c l p : ℕ} (hl2 : 2 ≤ l) (hp : 2 ≤ p) (hlc : l * (l - 1) ≤ c) :
    ∀ (sz : ℕ) (M : Finset (Finset (Fin n))),
      M.card ≤ sz →
      (∀ A ∈ M, A.card ≤ l) →
      ∃ M' : Finset (Finset (Fin n)),
        M'.card ≤ l.factorial * (p - 1) ^ l ∧
        (∀ A ∈ M', A.card ≤ l) ∧
        (∀ S : Finset (Fin n), posEval M S → posEval M' S) ∧
        2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M f)).card ≤
          M.card * c ^ n := by
  intro sz
  induction sz with
  | zero =>
    intro M hMsz hcard
    have hM0 : M.card = 0 := Nat.eq_zero_of_le_zero hMsz
    refine ⟨M, by omega, hcard, fun _ h => h, ?_⟩
    have hem : Finset.univ.filter (fun f : Fin n → Fin c => negEval M f ∧ ¬ negEval M f) = ∅ := by
      ext f; simp
    rw [hem, Finset.card_empty, Nat.mul_zero]
    exact Nat.zero_le _
  | succ s ih =>
    intro M hMsz hcard
    by_cases hle : M.card ≤ l.factorial * (p - 1) ^ l
    · refine ⟨M, hle, hcard, fun _ h => h, ?_⟩
      have hem : Finset.univ.filter (fun f : Fin n → Fin c => negEval M f ∧ ¬ negEval M f) = ∅ := by
        ext f; simp
      rw [hem, Finset.card_empty, Nat.mul_zero]
      exact Nat.zero_le _
    · have hgt : l.factorial * (p - 1) ^ l < M.card := Nat.lt_of_not_ge hle
      obtain ⟨F, hFM, K, hFcard, hFsf⟩ := exists_sunflower l p M hp hcard hgt
      let M1 := insert K (M \ F)
      have hM1card : M1.card ≤ M.card - 1 := by
        have h1 : M1.card ≤ (M \ F).card + 1 := Finset.card_insert_le K (M \ F)
        have h2 : (M \ F).card = M.card - F.card := Finset.card_sdiff_of_subset hFM
        have h3 : p ≤ M.card := hFcard ▸ Finset.card_le_card hFM
        omega
      have hM1sz : M1.card ≤ s := by omega
      have hM1el : ∀ A ∈ M1, A.card ≤ l := by
        intro A hA
        rcases Finset.mem_insert.mp hA with rfl | hAsd
        · have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨B, hBF⟩ := hFne
          exact (Finset.card_le_card (hFsf.1 B hBF)).trans (hcard B (hFM hBF))
        · exact hcard A (Finset.mem_sdiff.mp hAsd).1
      obtain ⟨M', hM'card, hM'el, hM'pos, hM'neg⟩ := ih M1 hM1sz hM1el
      have hpos1 : ∀ S : Finset (Fin n), posEval M S → posEval M1 S := by
        intro S ⟨A, hAM, hAS⟩
        by_cases hAF : A ∈ F
        · exact ⟨K, Finset.mem_insert_self K _, (hFsf.1 A hAF).trans hAS⟩
        · exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hAM, hAF⟩), hAS⟩
      have hneg1_sub : Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f) ⊆
          Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f K ∧ ∀ A ∈ F, ¬ IsRainbow f A) := by
        intro f hf
        have ⟨⟨B, hBM1, hrbB⟩, hnotM⟩ := (Finset.mem_filter.mp hf).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_, ?_⟩
        · rcases Finset.mem_insert.mp hBM1 with rfl | hBsd
          · exact hrbB
          · exact (hnotM ⟨B, (Finset.mem_sdiff.mp hBsd).1, hrbB⟩).elim
        · intro A hAF hrbA
          exact hnotM ⟨A, hFM hAF, hrbA⟩
      have hneg1 : 2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f)).card ≤ c ^ n := by
        have hb := sunflower_bad_colorings hl2 hlc K F (fun A hA => hcard A (hFM hA)) hFsf
        rw [hFcard] at hb
        exact (Nat.mul_le_mul_left _ (Finset.card_le_card hneg1_sub)).trans hb
      have hneg_tri : Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M f) ⊆
          Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M1 f) ∪
          Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f) := by
        intro f hf
        have ⟨hM'f, hnotMf⟩ := (Finset.mem_filter.mp hf).2
        by_cases hM1f : negEval M1 f
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hM1f, hnotMf⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hM'f, hM1f⟩)
      refine ⟨M', hM'card, hM'el, fun S hS => hM'pos S (hpos1 S hS), ?_⟩
      have hMpos : 1 ≤ M.card := by
        have h3 : p ≤ M.card := hFcard ▸ Finset.card_le_card hFM
        omega
      calc 2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M f)).card
        _ ≤ 2 ^ p * ((Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M1 f)).card +
            (Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f)).card) :=
          Nat.mul_le_mul_left _ ((Finset.card_le_card hneg_tri).trans (Finset.card_union_le _ _))
        _ = 2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M1 f)).card +
            2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f)).card :=
          Nat.mul_add _ _ _
        _ ≤ M1.card * c ^ n + c ^ n := Nat.add_le_add hM'neg hneg1
        _ = (M1.card + 1) * c ^ n := by ring
        _ ≤ M.card * c ^ n := Nat.mul_le_mul_right _ (by omega)

private def edgeIdx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

private lemma tri_succ (j : ℕ) : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
  cases j with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]
    have h : (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
    rw [h, Nat.add_mul_div_left _ _ (by omega)]

private lemma tri_mono {a b : ℕ} (hab : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))

private lemma edgeIdx_lt {n i j : ℕ} (hij : i < j) (hjn : j < n) :
    edgeIdx i j < n * (n - 1) / 2 := by
  unfold edgeIdx
  have h1 : j * (j - 1) / 2 + i < (j + 1) * j / 2 := by
    rw [tri_succ]; omega
  have h2 : (j + 1) * j / 2 ≤ n * (n - 1) / 2 := by
    have := tri_mono (a := j + 1) (b := n) (by omega)
    simpa using this
  omega

private lemma edgeIdx_inj {i1 j1 i2 j2 : ℕ} (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : edgeIdx i1 j1 = edgeIdx i2 j2) : i1 = i2 ∧ j1 = j2 := by
  unfold edgeIdx at heq
  by_cases hj : j1 = j2
  · subst hj; exact ⟨by omega, rfl⟩
  · rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
    · have hle : (j1 + 1) * j1 / 2 ≤ j2 * (j2 - 1) / 2 := by
        have := tri_mono (a := j1 + 1) (b := j2) (by omega)
        simpa using this
      rw [tri_succ] at hle
      omega
    · have hle : (j2 + 1) * j2 / 2 ≤ j1 * (j1 - 1) / 2 := by
        have := tri_mono (a := j2 + 1) (b := j1) (by omega)
        simpa using this
      rw [tri_succ] at hle
      omega

private lemma exists_edge_of_lt : ∀ (n w : ℕ), w < n * (n - 1) / 2 →
    ∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ edgeIdx i j = w := by
  intro n
  induction n with
  | zero => intro w hw; simp at hw
  | succ r ih =>
    intro w hw
    have hr : (r + 1) * r / 2 = r * (r - 1) / 2 + r := tri_succ r
    simp only [Nat.add_sub_cancel] at hw
    rw [hr] at hw
    by_cases hlt : w < r * (r - 1) / 2
    · obtain ⟨i, j, hij, heq⟩ := ih w hlt
      exact ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hij, heq⟩
    · refine ⟨⟨w - r * (r - 1) / 2, by omega⟩, ⟨r, by omega⟩, by dsimp; omega, ?_⟩
      unfold edgeIdx
      dsimp
      omega

private noncomputable def wirePair (n : ℕ) (w : Fin (n * (n - 1) / 2)) : Finset (Fin n) :=
  let h := exists_edge_of_lt n w.val w.isLt
  {Classical.choose h, Classical.choose (Classical.choose_spec h)}

private lemma wirePair_spec (n : ℕ) (w : Fin (n * (n - 1) / 2)) :
    ∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ edgeIdx i j = w.val ∧ wirePair n w = {i, j} := by
  let h := exists_edge_of_lt n w.val w.isLt
  refine ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
    (Classical.choose_spec (Classical.choose_spec h)).1,
    (Classical.choose_spec (Classical.choose_spec h)).2, rfl⟩

private def xClique {n : ℕ} (S : Finset (Fin n)) : Fin (n * (n - 1) / 2) → Bool :=
  fun w => decide (∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ edgeIdx i j = w.val ∧ i ∈ S ∧ j ∈ S)

private def xColor {n c : ℕ} (f : Fin n → Fin c) : Fin (n * (n - 1) / 2) → Bool :=
  fun w => decide (∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ edgeIdx i j = w.val ∧ f i ≠ f j)

private lemma xClique_edge {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) (hij : (i : ℕ) < (j : ℕ)) :
    (List.ofFn (xClique S)).getD (edgeIdx i j) false = true ↔ i ∈ S ∧ j ∈ S := by
  have hlt : edgeIdx i j < n * (n - 1) / 2 := edgeIdx_lt hij j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hlt, ↓reduceDIte, Option.getD_some, xClique, decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hij', heq, hi', hj'⟩
    obtain ⟨h1, h2⟩ := edgeIdx_inj hij' hij heq
    have hi : i' = i := Fin.ext h1
    have hj : j' = j := Fin.ext h2
    subst hi; subst hj; exact ⟨hi', hj'⟩
  · rintro ⟨hi, hj⟩
    exact ⟨i, j, hij, rfl, hi, hj⟩

private lemma xColor_edge {n c : ℕ} (f : Fin n → Fin c) (i j : Fin n) (hij : (i : ℕ) < (j : ℕ)) :
    (List.ofFn (xColor f)).getD (edgeIdx i j) false = true ↔ f i ≠ f j := by
  have hlt : edgeIdx i j < n * (n - 1) / 2 := edgeIdx_lt hij j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hlt, ↓reduceDIte, Option.getD_some, xColor, decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hij', heq, hne⟩
    obtain ⟨h1, h2⟩ := edgeIdx_inj hij' hij heq
    have hi : i' = i := Fin.ext h1
    have hj : j' = j := Fin.ext h2
    subst hi; subst hj; exact hne
  · intro hne
    exact ⟨i, j, hij, rfl, hne⟩

private def wiresFrom (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

private lemma wiresFrom_len (gs : List Gate) : ∀ x : List Bool, (wiresFrom gs x).length = x.length + gs.length := by
  induction gs with
  | nil => intro x; simp [wiresFrom]
  | cons g gs ih =>
    intro x
    change (wiresFrom gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])).length = x.length + (gs.length + 1)
    rw [ih]
    simp; omega

private lemma wiresFrom_append (gs1 gs2 : List Gate) (x : List Bool) :
    wiresFrom (gs1 ++ gs2) x = wiresFrom gs2 (wiresFrom gs1 x) := by
  simp [wiresFrom, List.foldl_append]

private lemma getD_append_singleton {α : Type*} (l : List α) (a d : α) (w : ℕ) :
    (l ++ [a]).getD w d = if w < l.length then l.getD w d else if w = l.length then a else d := by
  by_cases hlt : w < l.length
  · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  · simp only [hlt, ↓reduceIte]
    by_cases heq : w = l.length
    · subst heq
      simp [List.getD_eq_getElem?_getD]
    · simp only [heq, ↓reduceIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl

private lemma card_superset_ksets {n k : ℕ} (T : Finset (Fin n)) (hTk : T.card ≤ k) :
    ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun S => T ⊆ S)).card =
      Nat.choose (n - T.card) (k - T.card) := by
  let lhs := (Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun S => T ⊆ S)
  let rhs := ((Finset.univ : Finset (Fin n)) \ T).powersetCard (k - T.card)
  have hcard : lhs.card = rhs.card := by
    refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
    · intro S hS
      have hSp := (Finset.mem_filter.mp hS).1
      have hTS := (Finset.mem_filter.mp hS).2
      have hSc : S.card = k := (Finset.mem_powersetCard.mp hSp).2
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) (by rfl), ?_⟩
      rw [Finset.card_sdiff_of_subset hTS, hSc]
    · intro S1 hS1 S2 hS2 hEq
      have h1 := (Finset.mem_filter.mp hS1).2
      have h2 := (Finset.mem_filter.mp hS2).2
      have := congrArg (· ∪ T) hEq
      rwa [Finset.sdiff_union_of_subset h1, Finset.sdiff_union_of_subset h2] at this
    · intro R hR
      have hRsub : R ⊆ Finset.univ \ T := (Finset.mem_powersetCard.mp hR).1
      have hRc : R.card = k - T.card := (Finset.mem_powersetCard.mp hR).2
      have hdisj : Disjoint R T := by
        rw [Finset.disjoint_left]
        intro x hxR hxT
        exact (Finset.mem_sdiff.mp (hRsub hxR)).2 hxT
      refine ⟨R ∪ T, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hRc]
      omega
  rw [hcard, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]

private lemma approx_gates {n c k l p : ℕ}
    (hl2 : 2 ≤ l) (hp : 2 ≤ p) (hlc : l * (l - 1) ≤ c) (_hck : c < k) (hkn : k ≤ n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    let m := l.factorial * (p - 1) ^ l
    ∃ (approx : List (Finset (Finset (Fin n))))
      (errPos : Finset (Finset (Fin n)))
      (errNeg : Finset (Fin n → Fin c)),
      approx.length = n * (n - 1) / 2 + gs.length ∧
      (∀ M ∈ approx, M.card ≤ m ∧ ∀ A ∈ M, A.card ≤ l) ∧
      errPos.card ≤ gs.length * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) ∧
      2 ^ p * errNeg.card ≤ gs.length * (m ^ 2 * c ^ n) ∧
      (∀ S : Finset (Fin n), S.card = k → S ∉ errPos → ∀ w : ℕ,
        (wiresFrom gs (List.ofFn (xClique S))).getD w false = true → posEval (approx.getD w ∅) S) ∧
      (∀ f : Fin n → Fin c, f ∉ errNeg → ∀ w : ℕ,
        negEval (approx.getD w ∅) f → (wiresFrom gs (List.ofFn (xColor f))).getD w false = true) := by
  intro m
  have hm2 : 2 ≤ m := by
    have h1 : 2 ≤ l.factorial := by
      obtain ⟨r, rfl⟩ : ∃ r, l = r + 2 := ⟨l - 2, by omega⟩
      have hrp : 1 ≤ r.factorial := Nat.factorial_pos r
      simp only [Nat.factorial_succ]
      have hmid : 1 ≤ (r + 1) * r.factorial := (by omega : 1 ≤ 1 * 1).trans (Nat.mul_le_mul (by omega) hrp)
      exact (by omega : 2 ≤ 2 * 1).trans (Nat.mul_le_mul (by omega) hmid)
    have h2 : 1 ≤ (p - 1) ^ l := Nat.one_le_pow l (p - 1) (by omega)
    exact (by omega : 2 ≤ 2 * 1).trans (Nat.mul_le_mul h1 h2)
  induction gs using List.reverseRecOn with
  | nil =>
    let initA : List (Finset (Finset (Fin n))) := List.ofFn (fun w : Fin (n * (n - 1) / 2) => {wirePair n w})
    refine ⟨initA, ∅, ∅, by simp [initA], ?_, by simp, by simp, ?_, ?_⟩
    · intro M hM
      rw [List.mem_ofFn] at hM
      obtain ⟨w, rfl⟩ := hM
      refine ⟨by simp; omega, ?_⟩
      intro A hA
      rw [Finset.mem_singleton.mp hA]
      obtain ⟨i, j, _, _, hwp⟩ := wirePair_spec n w
      rw [hwp]
      exact (Finset.card_le_two).trans hl2
    · intro S _ _ w hw
      simp only [wiresFrom, List.foldl_nil] at hw
      by_cases hlt : w < n * (n - 1) / 2
      · obtain ⟨i, j, hij, heq, hwp⟩ := wirePair_spec n ⟨w, hlt⟩
        have hgetA : initA.getD w ∅ = {{i, j}} := by
          simp only [initA, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hwp]
        rw [hgetA]
        dsimp at heq; rw [← heq, xClique_edge S i j hij] at hw
        refine ⟨{i, j}, Finset.mem_singleton_self _, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz2
        · exact hw.1
        · rw [Finset.mem_singleton.mp hz2]; exact hw.2
      · rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hw
        simp [hlt] at hw
    · intro f _ w hw
      simp only [wiresFrom, List.foldl_nil]
      by_cases hlt : w < n * (n - 1) / 2
      · obtain ⟨i, j, hij, heq, hwp⟩ := wirePair_spec n ⟨w, hlt⟩
        have hgetA : initA.getD w ∅ = {{i, j}} := by
          simp only [initA, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hwp]
        rw [hgetA] at hw
        obtain ⟨A, hA, hrb⟩ := hw
        rw [Finset.mem_singleton.mp hA] at hrb
        have hneij : i ≠ j := fun h => by subst h; omega
        have hfi : f i ≠ f j := hrb i (Finset.mem_insert_self i _) j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) hneij
        dsimp at heq; rw [← heq, xColor_edge f i j hij]
        exact hfi
      · have hgetA : initA.getD w ∅ = ∅ := by
          simp only [initA, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
        rw [hgetA] at hw
        obtain ⟨A, hA, _⟩ := hw
        exact (Finset.notMem_empty A hA).elim
  | append_singleton gs g ih =>
    have hgs' : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hgs g' (List.mem_append_left [g] hg')
    have hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 :=
      hgs g (List.mem_append_right gs (List.mem_singleton_self g))
    obtain ⟨approx, errPos, errNeg, hAlen, hAok, hPosc, hNegc, hPosInv, hNegInv⟩ := ih hgs'
    have hget_ok : ∀ u : ℕ, (approx.getD u ∅).card ≤ m ∧ ∀ A ∈ approx.getD u ∅, A.card ≤ l := by
      intro u
      by_cases hu : u < approx.length
      · have hmem : approx.getD u ∅ ∈ approx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
          exact List.getElem_mem hu
        exact hAok _ hmem
      · have hnil : approx.getD u ∅ = ∅ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hu)]; rfl
        rw [hnil]; simp
    have hstep_exists : ∃ (Mnew : Finset (Finset (Fin n)))
        (dPos : Finset (Finset (Fin n)))
        (dNeg : Finset (Fin n → Fin c)),
        (Mnew.card ≤ m ∧ ∀ A ∈ Mnew, A.card ≤ l) ∧
        dPos.card ≤ m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) ∧
        2 ^ p * dNeg.card ≤ m ^ 2 * c ^ n ∧
        (∀ S : Finset (Fin n), S.card = k → S ∉ errPos → S ∉ dPos →
          g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn (xClique S))).getD i false) = true →
          posEval Mnew S) ∧
        (∀ f : Fin n → Fin c, f ∉ errNeg → f ∉ dNeg →
          negEval Mnew f →
          g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn (xColor f))).getD i false) = true) := by
      have hlen2 : g.inputs.length ≤ 2 := hg.2
      have hop : g.op = GateOp.and ∨ g.op = GateOp.or := by
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hg.1
      match hin : g.inputs with
      | [] =>
        rcases hop with h1 | h2
        · refine ⟨{∅}, ∅, ∅, ⟨by simp; omega, fun A hA => by rw [Finset.mem_singleton.mp hA]; simp⟩,
            by simp, by simp, ?_, ?_⟩
          · intro S _ _ _ _; exact ⟨∅, Finset.mem_singleton_self ∅, Finset.empty_subset S⟩
          · intro f _ _ _; simp [h1, GateOp.eval]
        · refine ⟨∅, ∅, ∅, ⟨by simp, fun A hA => (Finset.notMem_empty A hA).elim⟩,
            by simp, by simp, ?_, ?_⟩
          · intro S _ _ _ hval; simp [h2, GateOp.eval] at hval
          · intro f _ _ ⟨A, hA, _⟩; exact (Finset.notMem_empty A hA).elim
      | [u] =>
        refine ⟨approx.getD u ∅, ∅, ∅, hget_ok u, by simp, by simp, ?_, ?_⟩
        · intro S hSk hS _ hval
          have hu : (wiresFrom gs (List.ofFn (xClique S))).getD u false = true := by
            rcases hop with h1 | h1 <;> simpa [h1, GateOp.eval] using hval
          exact hPosInv S hSk hS u hu
        · intro f hf _ hne
          have hu := hNegInv f hf u hne
          rcases hop with h1 | h1 <;> simpa [h1, GateOp.eval] using hu
      | [u, v] =>
        let Mu := approx.getD u ∅
        let Mv := approx.getD v ∅
        have hMu := hget_ok u
        have hMv := hget_ok v
        rcases hop with h1 | h2
        · let ProdU := (Mu ×ˢ Mv).image (fun ab => ab.1 ∪ ab.2)
          let Keep := ProdU.filter (fun T => T.card ≤ l)
          let Drop := ProdU.filter (fun T => l < T.card)
          have hProd_card : ProdU.card ≤ m ^ 2 := by
            calc ProdU.card
              _ ≤ (Mu ×ˢ Mv).card := Finset.card_image_le
              _ = Mu.card * Mv.card := Finset.card_product Mu Mv
              _ ≤ m * m := Nat.mul_le_mul hMu.1 hMv.1
              _ = m ^ 2 := by ring
          have hKeep_card : Keep.card ≤ m ^ 2 := (Finset.card_filter_le _ _).trans hProd_card
          have hDrop_card : Drop.card ≤ m ^ 2 := (Finset.card_filter_le _ _).trans hProd_card
          obtain ⟨Mnew, hMnew_c, hMnew_el, hMnew_pos, hMnew_neg⟩ :=
            exists_plucked (c := c) hl2 hp hlc Keep.card Keep le_rfl (fun T hT => (Finset.mem_filter.mp hT).2)
          let dPos := ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => ∃ T ∈ Drop, T ⊆ S)
          let dNeg := Finset.univ.filter (fun f : Fin n → Fin c => negEval Mnew f ∧ ¬ negEval Keep f)
          have hdPos_card : dPos.card ≤ m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) := by
            have hsub : dPos ⊆ Drop.biUnion (fun T => ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S)) := by
              intro S hS
              have ⟨hSp, T, hTD, hTS⟩ := Finset.mem_filter.mp hS
              exact Finset.mem_biUnion.mpr ⟨T, hTD, Finset.mem_filter.mpr ⟨hSp, hTS⟩⟩
            have hTle : ∀ T ∈ Drop,
                (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S)).card ≤
                  Nat.choose (n - (l + 1)) (k - (l + 1)) := by
              intro T hTD
              have hTl : l + 1 ≤ T.card := (Finset.mem_filter.mp hTD).2
              by_cases hTk : T.card ≤ k
              · rw [card_superset_ksets T hTk]
                exact choose_drop_le hkn hTl hTk
              · have hem : ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro S hSp hTS
                  have hSc : S.card = k := (Finset.mem_powersetCard.mp hSp).2
                  have := Finset.card_le_card hTS
                  omega
                rw [hem, Finset.card_empty]
                exact Nat.zero_le _
            calc dPos.card
              _ ≤ (Drop.biUnion (fun T => ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S))).card :=
                Finset.card_le_card hsub
              _ ≤ ∑ T ∈ Drop, (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S)).card :=
                Finset.card_biUnion_le
              _ ≤ ∑ _T ∈ Drop, Nat.choose (n - (l + 1)) (k - (l + 1)) := Finset.sum_le_sum hTle
              _ = Drop.card * Nat.choose (n - (l + 1)) (k - (l + 1)) := by simp
              _ ≤ m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) := Nat.mul_le_mul_right _ hDrop_card
          refine ⟨Mnew, dPos, dNeg, ⟨hMnew_c, hMnew_el⟩, hdPos_card,
            hMnew_neg.trans (Nat.mul_le_mul_right _ hKeep_card), ?_, ?_⟩
          · intro S hSk hS hSd hval
            simp only [h1, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true, Bool.and_eq_true] at hval
            obtain ⟨A, hAMu, hAS⟩ := hPosInv S hSk hS u hval.1
            obtain ⟨B, hBMv, hBS⟩ := hPosInv S hSk hS v hval.2
            have hUmem : A ∪ B ∈ ProdU :=
              Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr ⟨hAMu, hBMv⟩, rfl⟩
            have hUsub : A ∪ B ⊆ S := Finset.union_subset hAS hBS
            have hUle : (A ∪ B).card ≤ l := by
              by_contra hgt
              have hlt : l < (A ∪ B).card := Nat.lt_of_not_ge hgt
              apply hSd
              exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSk⟩,
                A ∪ B, Finset.mem_filter.mpr ⟨hUmem, hlt⟩, hUsub⟩
            exact hMnew_pos S ⟨A ∪ B, Finset.mem_filter.mpr ⟨hUmem, hUle⟩, hUsub⟩
          · intro f hf hfd hne
            have hKeepf : negEval Keep f := by
              by_contra hnot
              exact hfd (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hne, hnot⟩)
            obtain ⟨T, hTKeep, hrbT⟩ := hKeepf
            obtain ⟨⟨A, B⟩, hAB, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hTKeep).1
            have hAMu : A ∈ Mu := (Finset.mem_product.mp hAB).1
            have hBMv : B ∈ Mv := (Finset.mem_product.mp hAB).2
            have hrbA : IsRainbow f A := fun x hx y hy hxy =>
              hrbT x (Finset.mem_union_left B hx) y (Finset.mem_union_left B hy) hxy
            have hrbB : IsRainbow f B := fun x hx y hy hxy =>
              hrbT x (Finset.mem_union_right A hx) y (Finset.mem_union_right A hy) hxy
            have hu := hNegInv f hf u ⟨A, hAMu, hrbA⟩
            have hv := hNegInv f hf v ⟨B, hBMv, hrbB⟩
            simp only [h1, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true, hu, hv]
        · let U := Mu ∪ Mv
          have hUcard : U.card ≤ m ^ 2 := by
            calc U.card
              _ ≤ Mu.card + Mv.card := Finset.card_union_le Mu Mv
              _ ≤ m + m := Nat.add_le_add hMu.1 hMv.1
              _ = 2 * m := by ring
              _ ≤ m * m := Nat.mul_le_mul_right m hm2
              _ = m ^ 2 := by ring
          have hUel : ∀ A ∈ U, A.card ≤ l := by
            intro A hA
            rcases Finset.mem_union.mp hA with h1 | h2
            · exact hMu.2 A h1
            · exact hMv.2 A h2
          obtain ⟨Mnew, hMnew_c, hMnew_el, hMnew_pos, hMnew_neg⟩ :=
            exists_plucked (c := c) hl2 hp hlc U.card U le_rfl hUel
          let dNeg := Finset.univ.filter (fun f : Fin n → Fin c => negEval Mnew f ∧ ¬ negEval U f)
          refine ⟨Mnew, ∅, dNeg, ⟨hMnew_c, hMnew_el⟩, by simp,
            hMnew_neg.trans (Nat.mul_le_mul_right _ hUcard), ?_, ?_⟩
          · intro S hSk hS _ hval
            simp only [h2, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true] at hval
            rcases hval with hu | hv
            · obtain ⟨A, hAMu, hAS⟩ := hPosInv S hSk hS u hu
              exact hMnew_pos S ⟨A, Finset.mem_union_left Mv hAMu, hAS⟩
            · obtain ⟨B, hBMv, hBS⟩ := hPosInv S hSk hS v hv
              exact hMnew_pos S ⟨B, Finset.mem_union_right Mu hBMv, hBS⟩
          · intro f hf hfd hne
            have hUf : negEval U f := by
              by_contra hnot
              exact hfd (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hne, hnot⟩)
            obtain ⟨A, hAU, hrbA⟩ := hUf
            rcases Finset.mem_union.mp hAU with hAMu | hAMv
            · have hu := hNegInv f hf u ⟨A, hAMu, hrbA⟩
              simp only [h2, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, hu, Bool.true_or]
            · have hv := hNegInv f hf v ⟨A, hAMv, hrbA⟩
              simp only [h2, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, hv, Bool.or_true]
      | _ :: _ :: _ :: _ =>
        simp [hin] at hlen2
    obtain ⟨Mnew, dPos, dNeg, hMnewOk, hdPos_c, hdNeg_c, hStepPos, hStepNeg⟩ := hstep_exists
    refine ⟨approx ++ [Mnew], errPos ∪ dPos, errNeg ∪ dNeg, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hAlen]; omega
    · intro M hM
      rcases List.mem_append.mp hM with h1 | h2
      · exact hAok M h1
      · rw [List.mem_singleton.mp h2]; exact hMnewOk
    · calc (errPos ∪ dPos).card
        _ ≤ errPos.card + dPos.card := Finset.card_union_le _ _
        _ ≤ gs.length * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) +
            m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) := Nat.add_le_add hPosc hdPos_c
        _ = (gs.length + 1) * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) := by ring
        _ = (gs ++ [g]).length * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) := by simp
    · calc 2 ^ p * (errNeg ∪ dNeg).card
        _ ≤ 2 ^ p * (errNeg.card + dNeg.card) := Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
        _ = 2 ^ p * errNeg.card + 2 ^ p * dNeg.card := Nat.mul_add _ _ _
        _ ≤ gs.length * (m ^ 2 * c ^ n) + m ^ 2 * c ^ n := Nat.add_le_add hNegc hdNeg_c
        _ = (gs.length + 1) * (m ^ 2 * c ^ n) := by ring
        _ = (gs ++ [g]).length * (m ^ 2 * c ^ n) := by simp
    · intro S hSk hS w hw
      have hS1 : S ∉ errPos := fun h => hS (Finset.mem_union_left dPos h)
      have hS2 : S ∉ dPos := fun h => hS (Finset.mem_union_right errPos h)
      rw [wiresFrom_append] at hw
      change (wiresFrom gs (List.ofFn (xClique S)) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn (xClique S))).getD i false)]).getD w false = true at hw
      have hWlen : (wiresFrom gs (List.ofFn (xClique S))).length = approx.length := by
        rw [wiresFrom_len, List.length_ofFn, hAlen]
      rw [getD_append_singleton, hWlen] at hw
      rw [getD_append_singleton]
      by_cases hlt : w < approx.length
      · simp only [hlt, ↓reduceIte] at hw ⊢
        exact hPosInv S hSk hS1 w hw
      · simp only [hlt, ↓reduceIte] at hw ⊢
        by_cases heq : w = approx.length
        · simp only [heq, ↓reduceIte] at hw ⊢
          exact hStepPos S hSk hS1 hS2 hw
        · simp only [heq, ↓reduceIte] at hw
          exact (Bool.false_ne_true hw).elim
    · intro f hf w hw
      have hf1 : f ∉ errNeg := fun h => hf (Finset.mem_union_left dNeg h)
      have hf2 : f ∉ dNeg := fun h => hf (Finset.mem_union_right errNeg h)
      rw [wiresFrom_append]
      change (wiresFrom gs (List.ofFn (xColor f)) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn (xColor f))).getD i false)]).getD w false = true
      have hWlen : (wiresFrom gs (List.ofFn (xColor f))).length = approx.length := by
        rw [wiresFrom_len, List.length_ofFn, hAlen]
      rw [getD_append_singleton, hWlen]
      rw [getD_append_singleton] at hw
      by_cases hlt : w < approx.length
      · simp only [hlt, ↓reduceIte] at hw ⊢
        exact hNegInv f hf1 w hw
      · simp only [hlt, ↓reduceIte] at hw ⊢
        by_cases heq : w = approx.length
        · simp only [heq, ↓reduceIte] at hw ⊢
          exact hStepNeg f hf1 hf2 hw
        · simp only [heq, ↓reduceIte] at hw
          obtain ⟨A, hA, _⟩ := hw
          exact (Finset.notMem_empty A hA).elim

theorem solve : ∀ (n c k l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ l → l * (l - 1) ≤ c → c < k → PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin (n * (n - 1) / 2) → Bool, (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → C.eval (List.ofFn x) = true) → (∀ x : Fin (n * (n - 1) / 2) → Bool, (∃ f : Fin n → Fin c, ∀ i j : Fin n, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → f i ≠ f j) → C.eval (List.ofFn x) = false) → (n / (16 * k * l ^ 4 * (Nat.log 2 n + 1) ^ 2)) ^ l ≤ C.size := by
  intro n c k l C hl2 hlc hck hmono hPos hNeg
  let L := Nat.log 2 n + 1
  let Q := n / (16 * k * l ^ 4 * L ^ 2)
  change Q ^ l ≤ C.size
  by_cases hQ0 : Q = 0
  · rw [hQ0, zero_pow (by omega)]
    exact Nat.zero_le _
  · have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero hQ0
    have hQn : Q * (16 * k * l ^ 4 * L ^ 2) ≤ n := by
      have := Nat.div_mul_le_self n (16 * k * l ^ 4 * L ^ 2)
      exact this
    have hc2 : 2 ≤ c := by
      have := two_le_mul_pred hl2
      omega
    have hk3 : 3 ≤ k := by omega
    have hL1 : 1 ≤ L := by omega
    have hl4 : 16 ≤ l ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ l ^ 4 := Nat.pow_le_pow_left hl2 4
    have hkn_lt : k < n := by
      have h1 : 16 * k * l ^ 4 * L ^ 2 ≤ n := by
        calc 16 * k * l ^ 4 * L ^ 2 = 1 * (16 * k * l ^ 4 * L ^ 2) := by ring
          _ ≤ Q * (16 * k * l ^ 4 * L ^ 2) := Nat.mul_le_mul_right _ hQ1
          _ ≤ n := hQn
      have hL2 : 1 ≤ L ^ 2 := (by omega : 1 ≤ 1 * 1).trans (by rw [sq]; exact Nat.mul_le_mul hL1 hL1)
      have h16k : 16 * k * 16 * 1 ≤ 16 * k * l ^ 4 * L ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left (16 * k) hl4) hL2
      omega
    have hkn : k ≤ n := Nat.le_of_lt hkn_lt
    have hl1k : l + 1 ≤ k := by
      have := le_mul_pred_of_two_le hl2
      omega
    let p := 1 + 3 * l * L
    have hp2 : 2 ≤ p := by
      have : 6 ≤ 3 * l * L := by nlinarith
      omega
    let m := l.factorial * (p - 1) ^ l
    by_contra hlt_size
    have hsz : C.size ≤ Q ^ l := by omega
    obtain ⟨approx, errPos, errNeg, hAlen, hAok, hPosc, hNegc, hPosInv, hNegInv⟩ :=
      approx_gates (c := c) hl2 hp2 hlc hck hkn C.gates hmono
    have hpm : p - 1 = 3 * l * L := by omega
    have hm_le : m ≤ (3 * l ^ 2 * L) ^ l := by
      calc m = l.factorial * (3 * l * L) ^ l := by simp [m, hpm]
        _ ≤ l ^ l * (3 * l * L) ^ l := Nat.mul_le_mul_right _ (factorial_le_pow l)
        _ = (l * (3 * l * L)) ^ l := (Nat.mul_pow _ _ _).symm
        _ = (3 * l ^ 2 * L) ^ l := by congr 1; ring
    have hm2_le : m ^ 2 ≤ (9 * l ^ 4 * L ^ 2) ^ l := by
      calc m ^ 2 = m * m := by ring
        _ ≤ (3 * l ^ 2 * L) ^ l * (3 * l ^ 2 * L) ^ l := Nat.mul_le_mul hm_le hm_le
        _ = ((3 * l ^ 2 * L) * (3 * l ^ 2 * L)) ^ l := (Nat.mul_pow _ _ _).symm
        _ = (9 * l ^ 4 * L ^ 2) ^ l := by congr 1; ring
    let Mout := approx.getD C.output ∅
    have hMout_ok : Mout.card ≤ m ∧ ∀ A ∈ Mout, A.card ≤ l := by
      by_cases ho : C.output < approx.length
      · have hmem : Mout ∈ approx := by
          dsimp only [Mout]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho]
          exact List.getElem_mem ho
        exact hAok _ hmem
      · have hnil : Mout = ∅ := by
          dsimp only [Mout]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt ho)]; rfl
        rw [hnil]; simp
    by_cases hMout_em : Mout = ∅
    · have hchoose_pos : 0 < Nat.choose n k := Nat.choose_pos hkn
      have hn_pos : 0 < n := by omega
      have hbase_le : Q * (9 * k * l ^ 4 * L ^ 2) ≤ n := by
        have h916 : 9 * k * l ^ 4 * L ^ 2 ≤ 16 * k * l ^ 4 * L ^ 2 := by
          calc 9 * k * l ^ 4 * L ^ 2 = 9 * (k * l ^ 4 * L ^ 2) := by ring
            _ ≤ 16 * (k * l ^ 4 * L ^ 2) := Nat.mul_le_mul_right _ (by omega)
            _ = 16 * k * l ^ 4 * L ^ 2 := by ring
        exact (Nat.mul_le_mul_left Q h916).trans hQn
      have hnum_lt : C.size * m ^ 2 * k ^ (l + 1) < n ^ (l + 1) := by
        calc C.size * m ^ 2 * k ^ (l + 1)
          _ ≤ Q ^ l * (9 * l ^ 4 * L ^ 2) ^ l * k ^ (l + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hsz hm2_le)
          _ = (Q ^ l * (9 * l ^ 4 * L ^ 2) ^ l * k ^ l) * k := by rw [pow_succ]; ring
          _ = (Q * (9 * l ^ 4 * L ^ 2) * k) ^ l * k := by rw [← Nat.mul_pow, ← Nat.mul_pow]
          _ = (Q * (9 * k * l ^ 4 * L ^ 2)) ^ l * k := by congr 2; ring
          _ ≤ n ^ l * k := Nat.mul_le_mul_right k (Nat.pow_le_pow_left hbase_le l)
          _ < n ^ l * n := Nat.mul_lt_mul_of_pos_left hkn_lt (Nat.pow_pos hn_pos)
          _ = n ^ (l + 1) := (pow_succ n l).symm
      have herr_lt : errPos.card < Nat.choose n k := by
        have hmul : errPos.card * n ^ (l + 1) < Nat.choose n k * n ^ (l + 1) := by
          calc errPos.card * n ^ (l + 1)
            _ ≤ (C.gates.length * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)))) * n ^ (l + 1) :=
              Nat.mul_le_mul_right _ hPosc
            _ = (C.size * m ^ 2) * (Nat.choose (n - (l + 1)) (k - (l + 1)) * n ^ (l + 1)) := by
              change (C.size * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)))) * n ^ (l + 1) = _; ring
            _ ≤ (C.size * m ^ 2) * (Nat.choose n k * k ^ (l + 1)) :=
              Nat.mul_le_mul_left _ (choose_drop_mul_le n k (l + 1) hkn hl1k)
            _ = Nat.choose n k * (C.size * m ^ 2 * k ^ (l + 1)) := by ring
            _ < Nat.choose n k * n ^ (l + 1) := Nat.mul_lt_mul_of_pos_left hnum_lt hchoose_pos
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hcard_k : ((Finset.univ : Finset (Fin n)).powersetCard k).card = Nat.choose n k := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hnot_sub : ¬ ((Finset.univ : Finset (Fin n)).powersetCard k ⊆ errPos) := by
        intro hsub
        have := Finset.card_le_card hsub
        omega
      obtain ⟨S, hSk_mem, hSnot⟩ := Finset.not_subset.mp hnot_sub
      have hSk : S.card = k := (Finset.mem_powersetCard.mp hSk_mem).2
      have hCtrue : C.eval (List.ofFn (xClique S)) = true := by
        apply hPos (xClique S)
        refine ⟨S, hSk, ?_⟩
        intro i hi j hj hij
        exact (xClique_edge S i j hij).mpr ⟨hi, hj⟩
      have hposOut := hPosInv S hSk hSnot C.output hCtrue
      change posEval Mout S at hposOut
      rw [hMout_em] at hposOut
      obtain ⟨A, hA, _⟩ := hposOut
      exact Finset.notMem_empty A hA
    · have hMout_ne : Mout.Nonempty := Finset.nonempty_iff_ne_empty.mpr hMout_em
      obtain ⟨A0, hA0⟩ := hMout_ne
      have hhalf : c ^ n ≤ 2 * (Finset.univ.filter (fun f : Fin n → Fin c => negEval Mout f)).card := by
        have h1 := single_set_rainbow_ge hl2 hlc A0 (hMout_ok.2 A0 hA0)
        have hsub : Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A0) ⊆
            Finset.univ.filter (fun f : Fin n → Fin c => negEval Mout f) := by
          intro f hf
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, A0, hA0, (Finset.mem_filter.mp hf).2⟩
        exact h1.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
      have hQbase : Q * (9 * l ^ 4 * L ^ 2) ≤ n := by
        have h916 : 9 * l ^ 4 * L ^ 2 ≤ 16 * k * l ^ 4 * L ^ 2 := by
          have h9k : 9 ≤ 16 * k := by omega
          calc 9 * l ^ 4 * L ^ 2 = 9 * (l ^ 4 * L ^ 2) := by ring
            _ ≤ (16 * k) * (l ^ 4 * L ^ 2) := Nat.mul_le_mul_right _ h9k
            _ = 16 * k * l ^ 4 * L ^ 2 := by ring
        exact (Nat.mul_le_mul_left Q h916).trans hQn
      have hn_lt_2L : n < 2 ^ L := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
      have h2p_gt : 2 * (C.size * m ^ 2) < 2 ^ p := by
        have h1 : C.size * m ^ 2 ≤ n ^ l := by
          calc C.size * m ^ 2
            _ ≤ Q ^ l * (9 * l ^ 4 * L ^ 2) ^ l := Nat.mul_le_mul hsz hm2_le
            _ = (Q * (9 * l ^ 4 * L ^ 2)) ^ l := (Nat.mul_pow _ _ _).symm
            _ ≤ n ^ l := Nat.pow_le_pow_left hQbase l
        have h2 : n ^ l < (2 ^ L) ^ l := Nat.pow_lt_pow_left hn_lt_2L (by omega)
        have h3 : (2 ^ L) ^ l ≤ 2 ^ (3 * l * L) := by
          rw [← pow_mul]
          have hle_exp : L * l ≤ 3 * l * L := by
            calc L * l = 1 * (l * L) := by ring
              _ ≤ 3 * (l * L) := Nat.mul_le_mul_right (l * L) (by omega)
              _ = 3 * l * L := by ring
          exact Nat.pow_le_pow_right (by omega) hle_exp
        have hlt1 : C.size * m ^ 2 < 2 ^ (3 * l * L) := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
        have hp_eq : 2 ^ p = 2 * 2 ^ (3 * l * L) := by
          dsimp only [p]; rw [pow_add, pow_one]
        rw [hp_eq]
        exact Nat.mul_lt_mul_of_pos_left hlt1 (by omega)
      have hc_pow_pos : 0 < c ^ n := Nat.pow_pos (by omega)
      have herr_lt : 2 * errNeg.card < c ^ n := by
        have hmul : 2 ^ p * (2 * errNeg.card) < 2 ^ p * c ^ n := by
          calc 2 ^ p * (2 * errNeg.card)
            _ = 2 * (2 ^ p * errNeg.card) := by ring
            _ ≤ 2 * (C.gates.length * (m ^ 2 * c ^ n)) := Nat.mul_le_mul_left 2 hNegc
            _ = (2 * (C.size * m ^ 2)) * c ^ n := by
              change 2 * (C.size * (m ^ 2 * c ^ n)) = _; ring
            _ < 2 ^ p * c ^ n := Nat.mul_lt_mul_of_pos_right h2p_gt hc_pow_pos
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hcard_lt : errNeg.card < (Finset.univ.filter (fun f : Fin n → Fin c => negEval Mout f)).card := by
        omega
      have hnot_sub : ¬ (Finset.univ.filter (fun f : Fin n → Fin c => negEval Mout f) ⊆ errNeg) := by
        intro hsub
        have := Finset.card_le_card hsub
        omega
      obtain ⟨f, hfMem, hfNot⟩ := Finset.not_subset.mp hnot_sub
      have hneOut : negEval Mout f := (Finset.mem_filter.mp hfMem).2
      have hCtrue : C.eval (List.ofFn (xColor f)) = true := hNegInv f hfNot C.output hneOut
      have hCfalse : C.eval (List.ofFn (xColor f)) = false := by
        apply hNeg (xColor f)
        refine ⟨f, ?_⟩
        intro i j hij hedge
        exact (xColor_edge f i j hij).mp hedge
      rw [hCtrue] at hCfalse
      cases hCfalse

end PEqualNP.Outside.L_clb_237_aux

theorem PEqualNP.Outside.L_clb_237 : ∀ (n c k l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ l → l * (l - 1) ≤ c → c < k → PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin (n * (n - 1) / 2) → Bool, (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → C.eval (List.ofFn x) = true) → (∀ x : Fin (n * (n - 1) / 2) → Bool, (∃ f : Fin n → Fin c, ∀ i j : Fin n, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → f i ≠ f j) → C.eval (List.ofFn x) = false) → (n / (16 * k * l ^ 4 * (Nat.log 2 n + 1) ^ 2)) ^ l ≤ C.size :=
  PEqualNP.Outside.L_clb_237_aux.solve

namespace PEqualNP.Outside.Restrict171443
open CircuitLowerBounds

def wire (n p r : Nat) := if r<n then r else if r<n+p then n else n+1+(r-(n+p))
def gate (n p : Nat) (g : Gate) : Gate := ⟨g.op,g.inputs.map (wire n p)⟩
def reduce (n p : Nat) (C : Circuit) : Circuit :=
  ⟨⟨.or,[]⟩ :: C.gates.map (gate n p),wire n p C.output⟩

private theorem lookup (x tail : List Bool) (p r : Nat) :
    ((x++[false])++tail).getD (wire x.length p r) false =
      ((x++List.replicate p false)++tail).getD r false := by
  by_cases h : r<x.length
  · rw [wire,if_pos h]
    rw [List.getD_append _ _ _ _ (by simp; omega),List.getD_append _ _ _ _ h]
    rw [List.getD_append _ _ _ _ (by simp; omega),List.getD_append _ _ _ _ h]
  by_cases j : r<x.length+p
  · rw [wire,if_neg h,if_pos j]
    rw [List.getD_append _ _ _ _ (by simp),List.getD_append_right _ _ _ _ (by omega)]
    rw [List.getD_append _ _ _ _ (by simp; omega),List.getD_append_right _ _ _ _ (by omega)]
    simp [List.getD_eq_getElem?_getD]
  · rw [wire,if_neg h,if_neg j]
    rw [List.getD_append_right _ _ _ _ (by simp),List.getD_append_right _ _ _ _ (by simp; omega)]
    simp

private def step (w : List Bool) (g : Gate) := w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
private theorem same (x : List Bool) (p : Nat) (gs : List Gate) (t : List Bool) :
    ∃ u, (gs.map (gate x.length p)).foldl step ((x++[false])++t)=(x++[false])++u ∧
      gs.foldl step ((x++List.replicate p false)++t)=(x++List.replicate p false)++u := by
  induction gs generalizing t with
  | nil => exact ⟨t,rfl,rfl⟩
  | cons g gs ih =>
    let v := g.op.eval (g.inputs.map fun r=>((x++List.replicate p false)++t).getD r false)
    have eq : (((gate x.length p g).inputs).map fun r => ((x++[false])++t).getD r false) =
        g.inputs.map fun r => ((x++List.replicate p false)++t).getD r false := by
      simp only [gate,List.map_map,Function.comp_def,lookup]
    have small : step ((x++[false])++t) (gate x.length p g)=(x++[false])++(t++[v]) := by
      unfold step; rw [eq]; exact List.append_assoc _ _ _
    have large : step ((x++List.replicate p false)++t) g=(x++List.replicate p false)++(t++[v]) :=
      List.append_assoc _ _ _
    simpa only [List.map_cons,List.foldl_cons,small,large] using ih (t++[v])

theorem eval (C : Circuit) (x : List Bool) (p : Nat) :
    (reduce x.length p C).eval x=C.eval (x++List.replicate p false) := by
  obtain ⟨u,a,b⟩ := same x p C.gates []
  simp only [List.append_nil] at a b
  change (((C.gates.map (gate x.length p)).foldl step (x++[false])).getD _ false)=
    (C.gates.foldl step (x++List.replicate p false)).getD _ false
  rw [a,b]
  exact lookup x u p C.output

theorem size (C : Circuit) (n p : Nat) : (reduce n p C).size=C.size+1 := by simp [reduce,Circuit.size]
theorem mono (n p : Nat) {C : Circuit} (h : MetaComplexity.Monotone2 C) :
    MetaComplexity.Monotone2 (reduce n p C) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl|hg
  · simp
  · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hg
    simpa only [gate,List.length_map] using h o ho
end PEqualNP.Outside.Restrict171443

namespace PEqualNP.Outside.Scales171443

private theorem huge (d : Nat) : 24*(d+10)+1≤2^(d+10) := by
  induction d with
  | zero => decide
  | succ d ih =>
    change 24*((d+10)+1)+1 ≤ 2^((d+10)+1)
    rw [pow_succ]; omega

private theorem withSizes (d j a n N : Nat) (big : 24*j+1≤a) (ad : d+3≤a) (ja : j≤a) (ha : 2^j=a) (hn : 2^(24*j)=n) (hN : 2^a=N) : ∃ N n c k l : Nat, d≤N ∧ n≤N ∧ 0<c ∧ 2≤l ∧
    l*(l-1)≤c ∧ c<k ∧ n*(n-1)/2≤(Nat.log 2 N)^48 ∧
    (N+2)^d+1 < (n/(16*k*l^4*(Nat.log 2 n+1)^2))^l := by
  let l := a^2
  let c := a^4
  let k := c+1
  have aa : 2≤a := by omega
  have an : n=a^24 := by rw [←ha,←hn,←pow_mul,Nat.mul_comm 24 j]
  have na : n≤N := by rw [←hn,←hN]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have lnN : Nat.log 2 N=a := by rw [←hN,Nat.log_pow (by decide)]
  have ln : Nat.log 2 n=24*j := by rw [←hn,Nat.log_pow (by decide)]
  have nlarge : 2≤N := by rw [←hN]; exact (show 2^1≤2^a from Nat.pow_le_pow_right (by decide) (by omega))
  have dN : d≤N := by
    have z : a≤N := calc
      a = 2^j := ha.symm
      _ ≤ 2^a := Nat.pow_le_pow_right (by decide) ja
      _ = N := hN
    omega
  have lpos : 2≤l := by dsimp [l]; nlinarith
  have cpos : 0<c := by change 0<a^4; positivity
  have cc : l*(l-1)≤c := calc
    _ ≤ l*l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = _ := by dsimp [l,c]; ring
  refine ⟨N,n,c,k,l,dN,na,cpos,lpos,cc,by simp [k],?_,?_⟩
  · rw [lnN,an]
    calc
      a^24*(a^24-1)/2 ≤ a^24*(a^24-1) := Nat.div_le_self _ _
      _ ≤ a^24*a^24 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = _ := by ring
  have pk : k≤2*a^4 := by change a^4+1≤2*a^4; change 0<a^4 at cpos; omega
  have logcap : Nat.log 2 n+1≤a := by simpa only [ln] using big
  have denom : 16*k*l^4*(Nat.log 2 n+1)^2≤32*a^14 := calc
    _ ≤ 16*(2*a^4)*(a^2)^4*a^2 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pk)) (Nat.pow_le_pow_left logcap _)
    _ = _ := by ring
  have high : 64≤a^10 := (show 64≤2^10 by decide).trans (Nat.pow_le_pow_left aa _)
  have tw : 2≤n/(16*k*l^4*(Nat.log 2 n+1)^2) := by
    apply (Nat.le_div_iff_mul_le (by dsimp [k,c,l]; positivity)).mpr
    calc
      _ ≤ 2*(32*a^14) := Nat.mul_le_mul_left _ denom
      _ = a^14*64 := by ring
      _ ≤ a^14*a^10 := Nat.mul_le_mul_left _ high
      _ = n := by rw [an]; ring
  have small : (N+2)^d ≤ 2^((a+1)*d) := by
    rw [pow_mul,pow_succ]
    rw [hN]; exact Nat.pow_le_pow_left (by omega) d
  have widen : (a+1)*d+2≤l := by
    dsimp [l]; nlinarith [Nat.mul_le_mul_left a ad]
  calc
    _ ≤ 2^((a+1)*d)+1 := Nat.add_le_add_right small _
    _ < 2^((a+1)*d+2) := by
      rw [pow_add]
      have hp : 0<2^((a+1)*d) := by positivity
      change 2^((a+1)*d)+1 < 2^((a+1)*d)*4
      omega
    _ ≤ 2^l := Nat.pow_le_pow_right (by decide) widen
    _ ≤ _ := Nat.pow_le_pow_left tw l
theorem scales (d : Nat) : ∃ N n c k l : Nat, d≤N ∧ n≤N ∧ 0<c ∧ 2≤l ∧
    l*(l-1)≤c ∧ c<k ∧ n*(n-1)/2≤(Nat.log 2 N)^48 ∧
    (N+2)^d+1 < (n/(16*k*l^4*(Nat.log 2 n+1)^2))^l := by
  let j := d+10
  let a := 2^j
  have big : 24*j+1≤a := huge d
  exact withSizes d j a (2^(24*j)) (2^a) big (by dsimp [j] at big; omega) (by omega) rfl rfl rfl
end PEqualNP.Outside.Scales171443

namespace PEqualNP.Outside.GraphPad171443
open CircuitLowerBounds
private def num (n : Nat) := n*(n-1)/2
private theorem numMono {i j} (h : i≤j) : num i≤num j := by
  simpa only [num,←Nat.choose_two_right] using Nat.choose_le_choose 2 h
private def allEdge (x : List Bool) (i j : Nat) := x.getD (UniformTemplate.pairIdx i j) false
private def edge (x : List Bool) (i j : Nat) := x.getD (num j+i) false
private theorem asc (x : List Bool) {i j : Nat} (h : i<j) : allEdge x i j = edge x i j := by
  simp [allEdge,edge,UniformTemplate.pairIdx,num,min_eq_left h.le,max_eq_right h.le]
private theorem symmEdge (x : List Bool) (i j : Nat) : allEdge x i j=allEdge x j i := by
  simp only [allEdge,UniformTemplate.pairIdx,min_comm i j,max_comm i j]
private def pos {n : Nat} (x : List Bool) (k : Nat) := ∃ K : Finset (Fin n), K.card=k ∧
  ∀ i∈K, ∀ j∈K, i.val<j.val → edge x i.val j.val=true
private def neg {n : Nat} (x : List Bool) (c : Nat) := ∃ col : Fin n → Fin c,
  ∀ i j : Fin n, i.val<j.val → edge x i.val j.val=true → col i≠col j

private def padded {m} (x : List Bool) : Fin m → Bool := fun i=>x.getD i.val false
private theorem extendList {m} (x : List Bool) (hm : x.length≤m) :
    List.ofFn (padded (m:=m) x)=x++List.replicate (m-x.length) false := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    by_cases h : i<x.length
    · simp [padded,List.getD_eq_getElem?_getD,List.getElem_append_left h,h]
    · simp [padded,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : x.length ≤ i),
        List.getElem_append_right (by omega : x.length ≤ i)]
private theorem sameRead (x : List Bool) (p i : Nat) :
    (x++List.replicate p false).getD i false=x.getD i false := by
  by_cases h : i<x.length
  · exact List.getD_append _ _ _ _ h
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : x.length ≤ i)]
private theorem embPos {n N k} (h : n≤N) {x : List Bool} (a : pos (n:=n) x k) :
    pos (n:=N) x k := by
  obtain ⟨K,hc,he⟩ := a
  let up (i : Fin n) : Fin N := ⟨i.val,lt_of_lt_of_le i.isLt h⟩
  have inj : Function.Injective up := fun i j e => Fin.ext (congrArg (fun x : Fin N=>x.val) e)
  refine ⟨K.image up,by simpa [Finset.card_image_of_injective _ inj] using hc,?_⟩
  intro i hi j hj
  obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp hi
  obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp hj
  subst i; subst j
  exact he a ha b hb
private theorem embNeg {n N c} (hc : 0<c) {x : List Bool} (hx : x.length=num n) (a : neg (n:=n) x c) :
    neg (n:=N) x c := by
  obtain ⟨col,proper⟩ := a
  let extend (v : Fin N) := if h : v.val<n then col ⟨v.val,h⟩ else ⟨0,hc⟩
  refine ⟨extend,?_⟩
  intro i j ij e
  have h : j.val<n := by
    by_contra! off
    have b := numMono off
    unfold edge at e
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : x.length≤num j.val+i.val)] at e
  have hi := ij.trans h
  simpa only [extend,dif_pos hi,dif_pos h] using proper ⟨i.val,hi⟩ ⟨j.val,h⟩ ij e

def Sandwich (μ : (n : Nat) → (Fin (num n) → Bool) → Nat) :=
  ∀ n x, (∀ K : Finset (Fin n), (∀ i∈K, ∀ j∈K, i≠j → allEdge (List.ofFn x) i.val j.val=true) →
    K.card≤μ n x) ∧ (∀ q (col : Fin n → Fin q),
    (∀ i j : Fin n, i≠j → allEdge (List.ofFn x) i.val j.val=true → col i≠col j) → μ n x≤q)
private theorem pr {μ} (s : Sandwich μ) {n x k} (p : pos (n:=n) (List.ofFn x) k) : k≤μ n x := by
  obtain ⟨K,card,he⟩ := p
  rw [←card]
  apply (s n x).1 K
  intro i hi j hj ne
  rcases lt_or_gt_of_ne ne with l|l
  · exact (asc _ l).trans (he i hi j hj l)
  · rw [symmEdge]; exact (asc _ l).trans (he j hj i hi l)
private theorem nr {μ} (s : Sandwich μ) {n x c} (p : neg (n:=n) (List.ofFn x) c) : μ n x≤c := by
  obtain ⟨col,he⟩ := p
  apply (s n x).2 _ col
  intro i j ne e
  rcases lt_or_gt_of_ne ne with l|l
  · exact he i j l ((asc _ l).symm.trans e)
  · rw [symmEdge] at e; exact (he j i l ((asc _ l).symm.trans e)).symm

theorem bandFromFloor (μ : (n : Nat) → (Fin (num n) → Bool) → Nat) (sem : Sandwich μ)
    (lower : ∀ (n c k l : Nat) (C : Circuit), 2≤l → l*(l-1)≤c → c<k → MetaComplexity.Monotone2 C →
      (∀ x : Fin (num n) → Bool, pos (n:=n) (List.ofFn x) k → C.eval (List.ofFn x)=true) →
      (∀ x : Fin (num n) → Bool, neg (n:=n) (List.ofFn x) c → C.eval (List.ofFn x)=false) →
      (n/(16*k*l^4*(Nat.log 2 n+1)^2))^l ≤ C.size) :
    ∀ d : Nat, ∃ N : Nat, d≤N ∧ ∃ t e : Nat, ¬∃ C : Circuit, MetaComplexity.Monotone2 C ∧ C.size≤(N+2)^d ∧
      ∀ x : Fin (num N) → Bool, e≤(List.ofFn x).count true → (List.ofFn x).count true≤e+(Nat.log 2 N)^48 →
        C.eval (List.ofFn x)=decide (t≤μ N x) := by
  intro d
  obtain ⟨N,n,c,k,l,dN,nN,cp,lp,lc,ck,bwidth,budget⟩ := Scales171443.scales d
  refine ⟨N,dN,k,0,?_⟩
  rintro ⟨C,mono,sz,correct⟩
  let p := num N-num n
  let D := Restrict171443.reduce (num n) p C
  have dom := numMono nN
  have pass (x : Fin (num n) → Bool) :
      let z := padded (m:=num N) (List.ofFn x)
      D.eval (List.ofFn x)=decide (k≤μ N z) := by
    let z := padded (m:=num N) (List.ofFn x)
    have list : List.ofFn z=List.ofFn x++List.replicate p false := by
      simpa [z,p] using extendList (m:=num N) (List.ofFn x) (by simpa using dom)
    have bd : (List.ofFn z).count true≤0+(Nat.log 2 N)^48 := by
      rw [list,List.count_append]
      have f (r : Nat) : (List.replicate r false).count true=0 := by
        induction r with
        | zero => rfl
        | succ r ih => rw [List.replicate_succ]; exact ih
      rw [f,Nat.add_zero,Nat.zero_add]
      have cards : (List.ofFn x).count true≤num n := by simpa using (List.count_le_length (l:=List.ofFn x) (a:=true))
      exact cards.trans bwidth
    have compute := correct z (Nat.zero_le _) bd
    rw [list] at compute
    calc
      D.eval (List.ofFn x) = C.eval (List.ofFn x++List.replicate p false) := by simpa only [D,List.length_ofFn] using Restrict171443.eval C (List.ofFn x) p
      _ = _ := compute
  have poslift (x : Fin (num n) → Bool) (h : pos (n:=n) (List.ofFn x) k) :
      k≤μ N (padded (m:=num N) (List.ofFn x)) := by
    apply pr sem
    rw [extendList _ (by simpa using dom)]
    simpa only [pos,edge,sameRead] using embPos nN h
  have neglift (x : Fin (num n) → Bool) (h : neg (n:=n) (List.ofFn x) c) :
      μ N (padded (m:=num N) (List.ofFn x))≤c := by
    apply nr sem
    rw [extendList _ (by simpa using dom)]
    simpa only [neg,edge,sameRead] using embNeg (N:=N) cp List.length_ofFn h
  have cost := lower n c k l D lp lc ck (Restrict171443.mono _ _ mono)
    (fun x h=>by rw [pass x]; exact decide_eq_true (poslift x h))
    (fun x h=>by rw [pass x]; simp only [decide_eq_false_iff_not]; have := neglift x h; omega)
  rw [Restrict171443.size] at cost
  omega
theorem sandwichHard (μ : (n : Nat) → (Fin (num n) → Bool) → Nat) (s : Sandwich μ) :
    ∀ d : Nat, ∃ N : Nat, d≤N ∧ ∃ t e : Nat, ¬∃ C : Circuit, MetaComplexity.Monotone2 C ∧ C.size≤(N+2)^d ∧
      ∀ x : Fin (num N) → Bool, e≤(List.ofFn x).count true → (List.ofFn x).count true≤e+(Nat.log 2 N)^48 →
        C.eval (List.ofFn x)=decide (t≤μ N x) :=
  bandFromFloor μ s PEqualNP.Outside.L_clb_237
end PEqualNP.Outside.GraphPad171443


namespace PEqualNP.Outside.Advice171443
noncomputable section
private theorem finiteGap (s : Finset ℝ) (l u : ℝ) (h : l<u) :
    ∃ a b : ℝ, l≤a ∧ a<b ∧ b≤u ∧ b-a=(u-l)/(4*(s.card+1)) ∧
      ∀ y∈s, ∀ x∈Set.Icc a b, (b-a)/2 ≤ |x-y| := by
  classical
  let m := s.card
  let δ := (u-l)/(8*((m:ℝ)+1))
  have dm : 0<((m:ℝ)+1) := by positivity
  have pos : 0<δ := div_pos (sub_pos.mpr h) (by positivity)
  have mass : δ*(8*((m:ℝ)+1))=u-l := by
    unfold δ; field_simp
  let center (j : Fin (m+1)) : ℝ := l + (8*(j.val:ℝ)+4)*δ
  have separated {i j : Fin (m+1)} (w : i<j) : center i + 8*δ ≤ center j := by
    have w' : ((i.val:ℝ)+1) ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1≤j.val from w)
    dsimp [center]; nlinarith [mul_nonneg (sub_nonneg.mpr w') pos.le]
  let close (y : ℝ) (j : Fin (m+1)) := |center j-y| < 3*δ
  have unique {y i j} (a : close y i) (b : close y j) : i=j := by
    unfold close at a b
    obtain ⟨a₁,a₂⟩ := abs_lt.mp a
    obtain ⟨b₁,b₂⟩ := abs_lt.mp b
    rcases lt_trichotomy i j with w|w|w
    · linarith [separated w]
    · exact w
    · linarith [separated w]
  let owner (y : ℝ) : Fin (m+1) := if h : ∃ j, close y j then h.choose else 0
  have own {y j} (q : close y j) : owner y=j := by
    have ex := Exists.intro j q
    simpa only [owner,dif_pos ex] using unique ex.choose_spec q
  obtain ⟨j,hj⟩ : ∃ j : Fin (m+1), j∉s.image owner := by
    by_contra! all
    have univ : s.image owner=Finset.univ := Finset.eq_univ_iff_forall.mpr all
    have c := Finset.card_image_le (s:=s) (f:=owner)
    rw [univ,Finset.card_univ,Fintype.card_fin] at c
    dsimp [m] at c; omega
  have far {y} (hy : y∈s) : 3*δ ≤ |center j-y| := by
    by_contra! q; exact hj (Finset.mem_image.mpr ⟨y,hy,own q⟩)
  have jbound : (j.val:ℝ)≤m := by exact_mod_cast (show j.val≤m by omega)
  have m₁ := mul_nonneg (sub_nonneg.mpr jbound) pos.le
  refine ⟨center j-δ,center j+δ,?_,by linarith,?_,?_,?_⟩
  · dsimp [center]; nlinarith [mul_nonneg (show (0:ℝ)≤j.val by positivity) pos.le]
  · dsimp [center]; nlinarith
  · dsimp [δ,m]; field_simp <;> ring
  · intro y hy x hx
    obtain ⟨lo,hi⟩ := hx
    rcases le_or_gt y (center j) with w|w
    · have b := far hy; rw [abs_of_nonneg (sub_nonneg.mpr w)] at b
      linarith [le_abs_self (x-y)]
    · have b := far hy; rw [abs_of_nonpos (sub_nonpos.mpr w.le)] at b
      linarith [neg_le_abs (x-y)]

private structure Interval where
  lo : ℝ
  hi : ℝ
  proper : lo<hi

private noncomputable def next (s : Finset ℝ) (I : Interval) : Interval :=
  let q := finiteGap s I.lo I.hi I.proper
  ⟨q.choose,q.choose_spec.choose,q.choose_spec.choose_spec.2.1⟩

private theorem nextSpec (s : Finset ℝ) (I : Interval) :
    I.lo≤(next s I).lo ∧ (next s I).hi≤I.hi ∧
    (next s I).hi-(next s I).lo=(I.hi-I.lo)/(4*(s.card+1)) ∧
    ∀ y∈s, ∀ x∈Set.Icc (next s I).lo (next s I).hi, ((next s I).hi-(next s I).lo)/2≤|x-y| := by
  have h := (finiteGap s I.lo I.hi I.proper).choose_spec.choose_spec
  exact ⟨h.1,h.2.2.1,h.2.2.2⟩

private noncomputable def stage (s : Nat → Finset ℝ) : Nat → Interval
  | 0 => ⟨1/4,3/4,by norm_num⟩
  | n+1 => next (s n) (stage s n)

theorem simultaneous (s : Nat → Finset ℝ) :
    ∃ a : ℝ, a∈Set.Icc (1/4:ℝ) (3/4) ∧ ∀ n, ∀ y∈s n,
      1/(4*∏ i∈Finset.range (n+1), (4*((s i).card+1):ℝ)) ≤ |a-y| := by
  let a := sSup (Set.range (fun i => (stage s i).lo))
  have up : Monotone (fun i => (stage s i).lo) := monotone_nat_of_le_succ fun i => (nextSpec (s i) (stage s i)).1
  have down : Antitone (fun i => (stage s i).hi) := antitone_nat_of_succ_le fun i => (nextSpec (s i) (stage s i)).2.1
  have cross (i j : Nat) : (stage s i).lo≤(stage s j).hi := by
    rcases le_total i j with h|h
    · exact (up h).trans (stage s j).proper.le
    · exact (stage s i).proper.le.trans (down h)
  have bounded : BddAbove (Set.range (fun i => (stage s i).lo)) := ⟨(stage s 0).hi,by rintro _ ⟨i,rfl⟩; exact cross i 0⟩
  have inside (j : Nat) : a∈Set.Icc (stage s j).lo (stage s j).hi :=
    ⟨le_csSup bounded ⟨j,rfl⟩,csSup_le (Set.range_nonempty _) (by rintro _ ⟨i,rfl⟩; exact cross i j)⟩
  have width (n : Nat) : (stage s n).hi-(stage s n).lo=1/(2*∏ i∈Finset.range n,(4*((s i).card+1):ℝ)) := by
    induction n with
    | zero => norm_num [stage]
    | succ n ih =>
      rw [show stage s (n+1)=next (s n) (stage s n) by rfl,Finset.prod_range_succ,(nextSpec (s n) (stage s n)).2.2.1,ih]
      simp only [div_eq_mul_inv,mul_inv_rev]; ring
  refine ⟨a,inside 0,?_⟩
  intro n y hy
  have bound := (nextSpec (s n) (stage s n)).2.2.2 y hy a (inside (n+1))
  change ((stage s (n+1)).hi-(stage s (n+1)).lo)/2 ≤ |a-y| at bound
  rw [width] at bound
  convert bound using 1 <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring
end
end PEqualNP.Outside.Advice171443
namespace PEqualNP.Outside.Precision171443
noncomputable section
private def ar (n : Nat) := n*(n-1)/2
private def bad (A : (n : Nat) → (Fin (ar n) → Bool) → ℝ) (n : Nat) : Finset ℝ := by
  classical
  exact Finset.univ.image fun p : (Fin (ar n) → Bool) × Fin (n+2) => (p.2.val:ℝ)-A n p.1
private theorem sizeBad (A : (n : Nat) → (Fin (ar n) → Bool) → ℝ) (n : Nat) :
    (bad A n).card≤2^(ar n)*(n+2) := by
  classical
  unfold bad
  exact Finset.card_image_le.trans_eq (by simp)
private theorem selfPow (x : Nat) : x≤2^x := by
  induction x with
  | zero => decide
  | succ x ih =>
    rw [pow_succ]
    have : 0<2^x := by positivity
    omega
private theorem cost (A : (n : Nat) → (Fin (ar n) → Bool) → ℝ) (n : Nat) :
    4*(∏ i∈Finset.range (n+1),4*((bad A i).card+1))≤2^((n+5)^3) := by
  have cell {i : Nat} (hi : i≤n) : 4*((bad A i).card+1)≤2^((n+4)^2) := by
    have lim := sizeBad A i
    have own : 0<2^(ar i)*(i+2) := by positivity
    have exp : ar i≤n*n := (Nat.div_le_self _ _).trans (Nat.mul_le_mul hi ((Nat.sub_le i 1).trans hi))
    calc
      _ ≤ 8*(2^(ar i)*(i+2)) := by omega
      _ ≤ 8*(2^(ar i)*2^(i+2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (selfPow _))
      _ = 2^(3+ar i+(i+2)) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have prod : (∏ i∈Finset.range (n+1),4*((bad A i).card+1)) ≤ (2^((n+4)^2))^(n+1) := by
    calc
      _ ≤ ∏ _i∈Finset.range (n+1), 2^((n+4)^2) :=
        Finset.prod_le_prod' fun i hi => cell (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = _ := by simp
  calc
    _ ≤ 4*(2^((n+4)^2))^(n+1) := Nat.mul_le_mul_left _ prod
    _ = 2^2*((2:Nat)^((n+4)^2))^(n+1) := rfl
    _ = 2^2*(2:Nat)^((n+4)^2*(n+1)) :=
      congrArg (fun z : Nat => 2^2*z) (pow_mul (2:Nat) ((n+4)^2) (n+1)).symm
    _ = 2^(2+(n+4)^2*(n+1)) := (pow_add (2:Nat) 2 ((n+4)^2*(n+1))).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith [sq_nonneg n])
theorem stableGraphShift (A : (n : Nat) → (Fin (ar n) → Bool) → ℝ) (upper : ∀ n x, A n x≤n) :
    ∃ s : ℝ, s∈Set.Icc (1/4:ℝ) (3/4) ∧ ∀ n x (t : Nat), 1/(2:ℝ)^((n+5)^3) ≤ |s-(t-A n x)| := by
  classical
  obtain ⟨s,range,avoid⟩ := Advice171443.simultaneous (bad A)
  refine ⟨s,range,?_⟩
  intro n x t
  by_cases h : t<n+2
  · have m : ((t:ℝ)-A n x)∈bad A n := Finset.mem_image.mpr ⟨(x,⟨t,h⟩),Finset.mem_univ _,rfl⟩
    apply le_trans _ (avoid n _ m)
    apply one_div_le_one_div_of_le
    · positivity
    · exact_mod_cast cost A n
  · have u := upper n x
    have t' : (n:ℝ)+2≤t := by exact_mod_cast (Nat.le_of_not_lt h)
    have den : (4:ℝ)≤2^((n+5)^3) := by
      exact_mod_cast (show 2^2≤2^((n+5)^3) from Nat.pow_le_pow_right (by decide) (by exact (show 2≤5^3 by decide).trans (Nat.pow_le_pow_left (by omega : 5≤n+5) 3)))
    have e := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) den
    have sr := range.2
    linarith [neg_le_abs (s-((t:ℝ)-A n x))]
end
end PEqualNP.Outside.Precision171443

namespace PEqualNP.Outside.Rounded171443
open CircuitLowerBounds
noncomputable section
def rank (s x : ℝ) := ⌊x+s⌋₊
theorem threshold (s x : ℝ) (h : 0≤x+s) (k : Nat) : k≤rank s x ↔ (k:ℝ)≤x+s := by
  constructor
  · intro hk
    have q : (k:ℝ)≤(rank s x:ℝ) := by exact_mod_cast hk
    exact q.trans (Nat.floor_le h)
  · exact Nat.le_floor
theorem sandwich {p q : Nat} {x s : ℝ} (hs : 0≤s) (st : s<1) (l : (p:ℝ)≤x) (u : x≤q) :
    p≤rank s x ∧ rank s x≤q := by
  have hx : 0≤x+s := add_nonneg ((show (0:ℝ)≤p by positivity).trans l) hs
  refine ⟨(threshold _ _ hx _).mpr (by linarith),?_⟩
  have h : rank s x < q+1 := (Nat.floor_lt hx).mpr (by push_cast; linarith)
  omega
theorem increasing {s x y : ℝ} (hx : 0≤x+s) (e : x≤y) : rank s x≤rank s y :=
  (threshold _ _ (by linarith) _).mpr ((Nat.floor_le hx).trans (by linarith))
theorem apex {s x : ℝ} (hx : 0≤x+s) : rank s (x+1)=rank s x+1 := by
  have hy : 0≤(x+1)+s := by linarith
  have lower : ((rank s x):ℝ)≤x+s := Nat.floor_le hx
  have upper : x+s < ((rank s x):ℝ)+1 := by
    have h := (Nat.floor_lt hx).mp (Nat.lt_succ_self (rank s x))
    simpa only [Nat.cast_succ] using h
  have lo : rank s x+1≤rank s (x+1) := (threshold _ _ hy _).mpr (by push_cast; linarith)
  have hi : rank s (x+1) < (rank s x+1)+1 := (Nat.floor_lt hy).mpr (by push_cast; linarith)
  omega
theorem union {s x y : ℝ} (hx : 0≤x+s) (hy : 0≤y+s) : rank s (max x y)=max (rank s x) (rank s y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (increasing hx h)]
  · rw [max_eq_left h,max_eq_left (increasing hy h)]

theorem exactCircuits (arity : Nat → Nat) (A : (n : Nat) → (Fin (arity n) → Bool) → ℝ)
    (s : ℝ) (δ : Nat → ℝ) (nonneg : ∀ n x, 0≤A n x+s) (pos : ∀ n, 0<δ n)
    (avoid : ∀ n x (t : Nat), δ n ≤ |s-(t-A n x)|)
    (weak : ∃ d : Nat, ∀ n (b : ℝ), ∃ C : Circuit, (∀ g∈C.gates,
       g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length≤2) ∧
       C.size≤(n+2)^d ∧ ∀ x : Fin (arity n) → Bool,
         (b+δ n≤A n x → C.eval (List.ofFn x)=true) ∧
         (A n x≤b-δ n → C.eval (List.ofFn x)=false)) :
    ∃ d : Nat, ∀ n t : Nat, MetaComplexity.HasCircuitSize (arity n)
      (fun x=>decide (t≤rank s (A n x))) ((n+2)^d) := by
  obtain ⟨d,model⟩ := weak
  refine ⟨d,?_⟩
  intro n t
  obtain ⟨C,hC,size,correct⟩ := model n ((t:ℝ)-s)
  refine ⟨C,hC,size,?_⟩
  intro x
  have gap := avoid n x t
  by_cases a : t≤rank s (A n x)
  · have cert := (threshold _ _ (nonneg n x) _).mp a
    rw [abs_of_nonneg (by linarith)] at gap
    simpa [a] using (correct x).1 (by linarith)
  · have cert : ¬(t:ℝ)≤A n x+s := fun h=>a ((threshold _ _ (nonneg n x) _).mpr h)
    rw [abs_of_nonpos (by linarith)] at gap
    simpa [a] using (correct x).2 (by linarith)
end
end PEqualNP.Outside.Rounded171443

namespace PEqualNP.Outside.Assemble171443
open CircuitLowerBounds
noncomputable section
def RealLaws (A : (N : ℕ) → (Fin (N * (N - 1) / 2) → Bool) → ℝ) : Prop :=
  let edge : List Bool → ℕ → ℕ → Bool := fun l i j => l.getD (PEqualNP.UniformTemplate.pairIdx i j) false;
  (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool),
    (∀ K : Finset (Fin N), (∀ i ∈ K, ∀ j ∈ K, i ≠ j → edge (List.ofFn x) i j = true) →
      (K.card:ℝ) ≤ A N x) ∧
    (∀ (q : ℕ) (col : Fin N → Fin q), (∀ i j : Fin N, i ≠ j → edge (List.ofFn x) i j = true →
      col i ≠ col j) → A N x ≤ (q:ℝ))) ∧
  (∀ (N : ℕ) (x z : Fin (N * (N - 1) / 2) → Bool) (π : Equiv.Perm (Fin N)),
    (∀ i j : Fin N, i ≠ j → edge (List.ofFn z) (π i) (π j) = edge (List.ofFn x) i j) →
      A N z = A N x) ∧
  (∀ (N : ℕ) (x z : Fin (N * (N - 1) / 2) → Bool),
    (∀ b, x b = true → z b = true) → A N x ≤ A N z) ∧
  (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool) (z : Fin ((N + 1) * (N + 1 - 1) / 2) → Bool), 1 ≤ N →
    (∀ i j : ℕ, i < j → j < N → edge (List.ofFn z) i j = edge (List.ofFn x) i j) →
    (∀ i : ℕ, i < N → edge (List.ofFn z) i N = true) → A (N + 1) z = A N x + 1) ∧
  (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool) (z : Fin ((N + 1) * (N + 1 - 1) / 2) → Bool), 1 ≤ N →
    (∀ i j : ℕ, i < j → j < N → edge (List.ofFn z) i j = edge (List.ofFn x) i j) →
    (∀ i : ℕ, i < N → edge (List.ofFn z) i N = false) → A (N + 1) z = A N x) ∧
  (∀ (N₁ N₂ : ℕ) (x : Fin (N₁ * (N₁ - 1) / 2) → Bool) (y : Fin (N₂ * (N₂ - 1) / 2) → Bool)
      (z : Fin ((N₁ + N₂) * (N₁ + N₂ - 1) / 2) → Bool),
    (∀ i j : ℕ, i < j → j < N₁ + N₂ → edge (List.ofFn z) i j =
      (if j < N₁ then edge (List.ofFn x) i j
        else if i < N₁ then false else edge (List.ofFn y) (i - N₁) (j - N₁))) →
    A (N₁ + N₂) z = max (A N₁ x) (A N₂ y))
private def ar (N : Nat) := N*(N-1)/2
private def δ (N : Nat) := 1/(2:ℝ)^((N+5)^3)

def WeakThresholds (A : (n : Nat) → (Fin (ar n) → Bool) → ℝ) := ∃ d : Nat, ∀ n (b : ℝ), ∃ C : Circuit,
  (∀ g∈C.gates, g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length≤2) ∧
  C.size≤(n+2)^d ∧ ∀ x : Fin (ar n) → Bool,
    (b+δ n≤A n x → C.eval (List.ofFn x)=true) ∧
    (A n x≤b-δ n → C.eval (List.ofFn x)=false)

theorem fromWeakThresholds (A : (n : Nat) → (Fin (ar n) → Bool) → ℝ)
    (laws : RealLaws A) (weak : WeakThresholds A) : ∃ μ : (N : ℕ) → (Fin (N * (N - 1) / 2) → Bool) → ℕ,
  let edge : List Bool → ℕ → ℕ → Bool := fun l i j => l.getD (PEqualNP.UniformTemplate.pairIdx i j) false;
  (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool),
    (∀ K : Finset (Fin N), (∀ i ∈ K, ∀ j ∈ K, i ≠ j → edge (List.ofFn x) i j = true) →
      K.card ≤ μ N x) ∧
    (∀ (q : ℕ) (col : Fin N → Fin q), (∀ i j : Fin N, i ≠ j → edge (List.ofFn x) i j = true →
      col i ≠ col j) → μ N x ≤ q)) ∧
  (∀ (N : ℕ) (x z : Fin (N * (N - 1) / 2) → Bool) (π : Equiv.Perm (Fin N)),
    (∀ i j : Fin N, i ≠ j → edge (List.ofFn z) (π i) (π j) = edge (List.ofFn x) i j) →
      μ N z = μ N x) ∧
  (∀ (N : ℕ) (x z : Fin (N * (N - 1) / 2) → Bool),
    (∀ b, x b = true → z b = true) → μ N x ≤ μ N z) ∧
  (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool) (z : Fin ((N + 1) * (N + 1 - 1) / 2) → Bool), 1 ≤ N →
    (∀ i j : ℕ, i < j → j < N → edge (List.ofFn z) i j = edge (List.ofFn x) i j) →
    (∀ i : ℕ, i < N → edge (List.ofFn z) i N = true) → μ (N + 1) z = μ N x + 1) ∧
  (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool) (z : Fin ((N + 1) * (N + 1 - 1) / 2) → Bool), 1 ≤ N →
    (∀ i j : ℕ, i < j → j < N → edge (List.ofFn z) i j = edge (List.ofFn x) i j) →
    (∀ i : ℕ, i < N → edge (List.ofFn z) i N = false) → μ (N + 1) z = μ N x) ∧
  (∀ (N₁ N₂ : ℕ) (x : Fin (N₁ * (N₁ - 1) / 2) → Bool) (y : Fin (N₂ * (N₂ - 1) / 2) → Bool)
      (z : Fin ((N₁ + N₂) * (N₁ + N₂ - 1) / 2) → Bool),
    (∀ i j : ℕ, i < j → j < N₁ + N₂ → edge (List.ofFn z) i j =
      (if j < N₁ then edge (List.ofFn x) i j
        else if i < N₁ then false else edge (List.ofFn y) (i - N₁) (j - N₁))) →
    μ (N₁ + N₂) z = max (μ N₁ x) (μ N₂ y)) ∧
  (∃ d : ℕ, ∀ N t : ℕ,
    PEqualNP.MetaComplexity.HasCircuitSize (N * (N - 1) / 2) (fun x => decide (t ≤ μ N x))
      ((N + 2) ^ d)) ∧
  (∃ c : ℕ, ∀ d : ℕ, ∃ N : ℕ, d ≤ N ∧ ∃ t e : ℕ,
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ (N + 2) ^ d ∧
      ∀ x : Fin (N * (N - 1) / 2) → Bool, e ≤ (List.ofFn x).count true →
        (List.ofFn x).count true ≤ e + (Nat.log 2 N) ^ c →
        C.eval (List.ofFn x) = decide (t ≤ μ N x)) := by
  classical
  obtain ⟨ss,inv,mon,cone,isol,un⟩ := laws
  have nonneg (n : Nat) (x : Fin (ar n) → Bool) : 0≤A n x := by
    simpa using (ss n x).1 ∅ (by simp)
  have upper (n : Nat) (x : Fin (ar n) → Bool) : A n x≤(n:ℝ) :=
    (ss n x).2 n (fun i => i) (fun _ _ h _ => h)
  obtain ⟨s,hs,avoid⟩ := Precision171443.stableGraphShift A upper
  have hs0 : 0≤s := by linarith [hs.1]
  have hs1 : s<1 := by linarith [hs.2]
  let μ (n : Nat) (x : Fin (ar n) → Bool) := Rounded171443.rank s (A n x)
  have positive (n : Nat) (x : Fin (ar n) → Bool) : 0≤A n x+s := add_nonneg (nonneg n x) hs0
  have transform (n : Nat) (x : Fin (ar n) → Bool) (p q : Nat) (hp : (p:ℝ)≤A n x) (hq : A n x≤q) :
      p≤μ n x ∧ μ n x≤q := Rounded171443.sandwich hs0 hs1 hp hq
  have sw : GraphPad171443.Sandwich μ := by
    intro n x
    constructor
    · intro K h
      exact (transform n x K.card n ((ss n x).1 K h) (upper n x)).1
    · intro q col h
      exact (transform n x 0 q (by simpa using nonneg n x) ((ss n x).2 q col h)).2
  refine ⟨μ,sw,?_,?_,?_,?_,?_,?_,48,GraphPad171443.sandwichHard μ sw⟩
  · intro n x z π h
    exact congrArg (Rounded171443.rank s) (inv n x z π h)
  · intro n x z h
    exact Rounded171443.increasing (positive n x) (mon n x z h)
  · intro n x z hn h h₁
    change Rounded171443.rank s (A (n+1) z)=Rounded171443.rank s (A n x)+1
    rw [cone n x z hn h h₁]; exact Rounded171443.apex (positive n x)
  · intro n x z hn h h₁
    exact congrArg (Rounded171443.rank s) (isol n x z hn h h₁)
  · intro n m x y z h
    change Rounded171443.rank s (A (n+m) z)=max (Rounded171443.rank s (A n x)) (Rounded171443.rank s (A m y))
    rw [un n m x y z h]; exact Rounded171443.union (positive n x) (positive m y)
  · exact Rounded171443.exactCircuits ar A s δ positive (by intro n; dsimp [δ]; positivity) avoid weak
end
end PEqualNP.Outside.Assemble171443

namespace PEqualNP.Outside.L_meta_171444_aux.Encoding
open PEqualNP
abbrev count (n : Nat) := n*(n-1)/2
abbrev Bits (n : Nat) := Fin (count n)→Bool
def read (x : List Bool) (i j : Nat) := x.getD (UniformTemplate.pairIdx i j) false
def adj {n} (x : Bits n) (i j : Fin n) := i≠j ∧ read (List.ofFn x) i j=true

theorem symm (x : List Bool) (i j : Nat) : read x i j=read x j i := by
  simp only [read,UniformTemplate.pairIdx,min_comm i j,max_comm i j]

theorem agree {n : Nat} (x z : List Bool) (sub : ∀i j : Nat,i<j→j<n → read z i j=read x i j)
    {i j : Nat} (a : i<n) (b : j<n) (ne : i≠j) : read z i j=read x i j := by
  rcases lt_or_gt_of_ne ne with l|r
  · exact sub i j l b
  · rw [symm z i j,symm x i j,sub j i r a]

theorem mono {n} {x z : Bits n} (h : ∀b,x b=true → z b=true) {i j : Fin n} (hx : adj x i j) : adj z i j := by
  refine ⟨hx.1,?_⟩
  let p:=UniformTemplate.pairIdx i j
  change (List.ofFn z).getD p false=true
  have q:=hx.2
  change (List.ofFn x).getD p false=true at q
  by_cases good : p<count n
  · simpa [List.getD_eq_getElem?_getD,good] using h ⟨p,good⟩ (by simpa [List.getD_eq_getElem?_getD,good] using q)
  · simp [List.getD_eq_getElem?_getD,good] at q

def joinV {n m} : Fin n ⊕ Fin m → Fin (n+m)
| .inl i=>⟨i,by omega⟩
| .inr j=>⟨n+j,by omega⟩
def splitV {n m} (j : Fin (n+m)) : Fin n⊕Fin m :=
  if h:j.val<n then .inl ⟨j,h⟩ else .inr ⟨j-n,by omega⟩

theorem join_split {n m} (i : Fin (n+m)) : joinV (splitV i)=i := by
  unfold splitV;split <;> apply Fin.ext <;> simp [joinV] <;> omega

theorem join_inj {n m} : Function.Injective (@joinV n m) := by
  rintro (i|i) (j|j) h <;> have eq:=congrArg Fin.val h <;> simp [joinV] at eq ⊢ <;> first | exact Fin.ext eq | omega

def plusV {n} : Option (Fin n)→Fin (n+1)
| none=>⟨n,by omega⟩
| some i=>⟨i,by omega⟩
def minusV {n} (j : Fin (n+1)) : Option (Fin n) :=
  if h:j.val<n then some ⟨j,h⟩ else none
theorem plus_minus {n} (i : Fin (n+1)) : plusV (minusV i)=i := by
  unfold minusV;split <;> apply Fin.ext <;> simp [plusV] <;> omega
theorem plus_inj {n} : Function.Injective (@plusV n) := by
  rintro (_|i) (_|j) h <;> have eq:=congrArg Fin.val h <;> simp [plusV] at eq ⊢ <;> first | exact Fin.ext eq | omega

def separate {V U : Type} (E : V→V→Prop) (F : U→U→Prop) : V⊕U→V⊕U→Prop
| .inl i,.inl j=>E i j
| .inr i,.inr j=>F i j
| _,_=> False
def apex {V : Type} (E : V→V→Prop) (yes : Bool) : Option V→Option V→Prop
| some i,some j=>E i j
| none,none=>False
| _,_=>yes=true

theorem cone_rel {n} (x : Bits n) (z : Bits (n+1)) (yes : Bool)
    (sub : ∀i j : Nat,i<j→j<n → read (List.ofFn z) i j=read (List.ofFn x) i j)
    (new : ∀i : Nat,i<n → read (List.ofFn z) i n=yes)
    (i j : Option (Fin n)) : apex (adj x) yes i j ↔ adj z (plusV i) (plusV j) := by
  cases i with
  | none =>
    cases j with
    | none=>simp [apex,adj]
    | some j=>
      have ne : n≠j.val := by omega
      simp [apex,adj,plusV,Fin.ext_iff,ne,symm (List.ofFn z) n j,new j j.isLt]
  | some i =>
    cases j with
    | none=>
      have ne : i.val≠n := by omega
      simp [apex,adj,plusV,Fin.ext_iff,ne,new i i.isLt]
    | some j=>
      by_cases e:i=j
      · subst j;simp [apex,adj]
      have ne : i.val≠j.val := fun eq=>e (Fin.ext eq)
      simp [apex,adj,plusV,Fin.ext_iff,ne,agree _ _ sub i.isLt j.isLt ne]

theorem union_rel {n m} (x : Bits n) (y : Bits m) (z : Bits (n+m))
    (mix : ∀i j : Nat,i<j→j<n+m → read (List.ofFn z) i j=
      (if j<n then read (List.ofFn x) i j else if i<n then false else read (List.ofFn y) (i-n) (j-n)))
    (i j : Fin n ⊕ Fin m) : separate (adj x) (adj y) i j ↔ adj z (joinV i) (joinV j) := by
  have old (i j : Nat) (hi : i<j) (hj : j<n) : read (List.ofFn z) i j=read (List.ofFn x) i j := by
    simpa [hj] using mix i j hi (by omega)
  have right (i j : Nat) (hi : i<j) (hj : j<m) :
      read (List.ofFn z) (n+i) (n+j)=read (List.ofFn y) i j := by
    simpa using mix (n+i) (n+j) (by omega) (by omega)
  have rpair (i j : Fin m) (ne : i.val≠j.val) :
      read (List.ofFn z) (n+i) (n+j)=read (List.ofFn y) i j := by
    rcases lt_or_gt_of_ne ne with l|r
    · exact right i j l j.isLt
    · rw [symm (List.ofFn z) (n+i) (n+j), symm (List.ofFn y) i j,right j i r i.isLt]
  have cross (i : Fin n) (j : Fin m) : read (List.ofFn z) i (n+j)=false := by
    simpa [i.isLt] using mix i (n+j) (by omega) (by omega)
  cases i with
  | inl i=>
    cases j with
    | inl j=>
      by_cases eq:i=j
      · subst j;simp [separate,adj]
      have ne : i.val≠j.val := fun h=>eq (Fin.ext h)
      simp [separate,adj,joinV,Fin.ext_iff,ne,agree _ _ old i.isLt j.isLt ne]
    | inr j=>simp [separate,adj,joinV,cross]
  | inr i=>
    cases j with
    | inl j=>simp [separate,adj,joinV,symm (List.ofFn z) (n+i) j,cross]
    | inr j=>
      by_cases eq:i=j
      · subst j;simp [separate,adj]
      have ne : i.val≠j.val := fun h=>eq (Fin.ext h)
      simp [separate,adj,joinV,Fin.ext_iff,ne,rpair i j ne]
end PEqualNP.Outside.L_meta_171444_aux.Encoding


namespace PEqualNP.Outside.L_meta_171444_aux.CenterGram
noncomputable section
open Finset
variable {V U I : Type} [Fintype I]

def form (A : V→V→ℝ) (v : I→V) (w : I→ℝ) : ℝ :=
  ∑ i, ∑ j, w i*w j*A (v i) (v j)

def psd (A : V→V→ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (v : I→V) (w : I→ℝ),0≤form A v w

structure Model (E : V→V→Prop) (t : ℝ) where
  entry : V→V→ℝ
  nonneg : 0≤t
  symm : ∀i j,entry i j=entry j i
  diag : ∀i,entry i i≤t-1
  edge : ∀i j,E i j → entry i j = -1
  pos : psd entry

def feasible (E : V→V→Prop) (t : ℝ) := Nonempty (Model E t)
def rank (E : V→V→Prop) := sInf {t : ℝ | feasible E t}

def pull {E : V→V→Prop} {F : U→U→Prop} {t : ℝ} (m : Model F t) (g : V→U)
    (h : ∀i j,E i j → F (g i) (g j)) : Model E t where
  entry i j := m.entry (g i) (g j)
  nonneg := m.nonneg
  symm i j := m.symm _ _
  diag i := m.diag _
  edge i j e := m.edge _ _ (h i j e)
  pos I _ v w := m.pos I (g ∘ v) w

def grow {E : V→V→Prop} {s t : ℝ} (m : Model E s) (h : s≤t) : Model E t :=
  { m with nonneg := m.nonneg.trans h, diag := fun i=>(m.diag i).trans (by linarith) }

theorem form_const (c : ℝ) (v : I→V) (w : I→ℝ) :
    form (fun _ _=>c) v w=c*(∑i,w i)^2 := by
  simp only [form, pow_two, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem form_linear {A : V→V→ℝ} (a b : ℝ) (v : I→V) (w : I→ℝ) :
    form (fun i j=>a*A i j+b) v w=a*form A v w+b*(∑i,w i)^2 := by
  rw [←form_const b v w]
  simp only [form,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem square_sum (w : I→ℝ) : (∑i,w i)^2 ≤ (Fintype.card I:ℝ)*∑i,(w i)^2 := by
  have h:=Finset.sum_mul_sq_le_sq_mul_sq (s:=(Finset.univ : Finset I)) (f:=fun _=> (1:ℝ)) (g:=w)
  simpa using h

def unitColor {Z : Type} [Fintype Z] [DecidableEq Z] (f : V→Z) (i j : V) : ℝ :=
  (if f i=f j then (Fintype.card Z:ℝ) else 0) - 1

theorem unitColor_pos {Z : Type} [Fintype Z] [DecidableEq Z] (f : V→Z) : psd (unitColor f) := by
  classical
  intro I _ v w
  let u (z : Z) (i : I) := if f (v i)=z then w i else 0
  have sum (i : I) : ∑z,u z i=w i := by simp [u]
  have total : ∑z,∑i,u z i=∑i,w i := by rw [Finset.sum_comm]; simp [sum]
  have sq (i j : I) : ∑z,u z i*u z j = if f (v i)=f (v j) then w i*w j else 0 := by
    simp [u,ite_mul,Finset.sum_ite_eq',eq_comm]
  have expand : (∑z,(∑i,u z i)^2)=form (fun i j : V=>if f i=f j then 1 else 0) v w := by
    simp only [pow_two,Finset.mul_sum,Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]; enter [2,i]; rw [Finset.sum_comm]
    simp only [sq,form]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : f (v i)=f (v j)
    · simp [eq,mul_comm]
    · simp [eq,Ne.symm eq]
  have h:=square_sum (fun z=>∑i,u z i)
  rw [total,expand] at h
  have same : unitColor f = (fun i j=> (Fintype.card Z:ℝ)*(if f i=f j then 1 else 0)+(-1)) := by
    funext i j; unfold unitColor; split <;> simp [sub_eq_add_neg]
  rw [same,form_linear]
  linarith

theorem coloring {E : V→V→Prop} {Z : Type} [Fintype Z] [DecidableEq Z] (f : V→Z)
    (sep : ∀i j,E i j → f i≠f j) : feasible E (Fintype.card Z:ℝ) :=
  ⟨{entry:=unitColor f, nonneg:=by positivity, symm:=fun i j=>by simp [unitColor,eq_comm],
    diag:=fun i=>by simp [unitColor], edge:=fun i j h=>by simp [unitColor,sep i j h], pos:=unitColor_pos f}⟩

theorem clique {E : V→V→Prop} {t : ℝ} (m : Model E t) (v : I→V)
    (complete : ∀i j,i≠j → E (v i) (v j)) : (Fintype.card I:ℝ)≤t := by
  classical
  have h:=m.pos I v (fun _=>1)
  have sum (i : I) : (∑j,m.entry (v i) (v j)) ≤ t-Fintype.card I := by
    calc _ ≤ ∑j : I, ((if i=j then t else 0)-1) := by
              apply Finset.sum_le_sum
              intro j _
              by_cases eq : i=j
              · subst j;simpa using m.diag (v i)
              · simp [eq,m.edge _ _ (complete i j eq)]
         _ = _ := by simp [Finset.sum_sub_distrib]
  have z:=Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset I)) =>sum i)
  simp only [form,one_mul] at h
  simp at z
  by_cases non : Fintype.card I=0
  · simpa [non] using m.nonneg
  · have p : (0:ℝ)<Fintype.card I := by exact_mod_cast Nat.pos_of_ne_zero non
    nlinarith


def pad (A : V→V→ℝ) : Option V→Option V→ℝ
| some i,some j=>A i j
| _,_=>0

theorem pad_pos {A : V→V→ℝ} (h : psd A) : psd (pad A) := by
  classical
  intro I _ v w
  by_cases hv : Nonempty V
  · let d:=Classical.choice hv
    let p i := (v i).getD d
    let a i := if (v i).isSome then w i else 0
    have z:=h I p a
    convert z using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    cases hi : v i <;> cases hj : v j <;> simp [pad,p,a,hi,hj]
  · have nv (i : I) : v i=none := by
      cases e : v i with
      | none => rfl
      | some a => exact (hv ⟨a⟩).elim
    simp [form,nv,pad]

theorem form_mix (A B : V→V→ℝ) (a b : ℝ) (v : I→V) (w : I→ℝ) :
    form (fun i j=>a*A i j+b*B i j) v w=a*form A v w+b*form B v w := by
  simp only [form,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem form_rankOne (b : V→ℝ) (v : I→V) (w : I→ℝ) :
    form (fun i j=>b i*b j) v w=(∑i,w i*b (v i))^2 := by
  simp only [form,pow_two,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def disj (E : V→V→Prop) (F : U→U→Prop) : V⊕U → V⊕U → Prop
| .inl i,.inl j=> E i j
| .inr i,.inr j=> F i j
| _,_=> False

def lp : V⊕U→Option V
| .inl i=>some i
| .inr _=>none
def rp : V⊕U→Option U
| .inr i=>some i
| .inl _=>none

def combine {E : V→V→Prop} {F : U→U→Prop} {t : ℝ} (m : Model E t) (n : Model F t) : Model (disj E F) t where
  entry x y:=pad m.entry (lp x) (lp y)+pad n.entry (rp x) (rp y)
  nonneg:=m.nonneg
  symm x y:=by cases x <;> cases y <;> simp [lp,rp,pad,m.symm,n.symm]
  diag x:=by cases x with
             | inl i=>simpa [lp,rp,pad] using m.diag i
             | inr i=>simpa [lp,rp,pad] using n.diag i
  edge x y e:=by cases x <;> cases y <;> simp_all [lp,rp,pad,disj,m.edge,n.edge]
  pos I _ v w:=by
    have h:=form_mix (fun i j=>pad m.entry (lp i) (lp j)) (fun i j=>pad n.entry (rp i) (rp j)) 1 1 v w
    simpa using (show 0≤form (fun i j=>1*pad m.entry (lp i) (lp j)+1*pad n.entry (rp i) (rp j)) v w from by
      rw [h]; simpa [form,Function.comp_def] using add_nonneg (pad_pos m.pos I (lp ∘ v) w) (pad_pos n.pos I (rp ∘ v) w))

def con (E : V→V→Prop) : Option V→Option V→Prop
| some i,some j=>E i j
| none,none=>False
| _,_=>True

def sign (t : ℝ) : Option V→ℝ
| none=>-t
| some _=>1

def extend {E : V→V→Prop} {t : ℝ} (m : Model E t) (ht : 0<t) : Model (con E) (t+1) where
  entry x y := (1+1/t)*pad m.entry x y +(1/t)*(sign t x*sign t y)
  nonneg := by linarith
  symm x y:=by cases x <;> cases y <;> simp [pad,sign,m.symm,mul_comm]
  diag x:=by
    cases x with
    | none => simp [pad,sign]; field_simp; nlinarith
    | some a =>
      simp only [pad,sign,mul_one,add_sub_cancel_right]
      calc _ ≤ (1+1/t)*(t-1)+1/t := by gcongr;exact m.diag a
           _ = t := by field_simp;ring
  edge x y h:=by
    cases x <;> cases y <;> simp_all [con,pad,sign,m.edge] <;> field_simp <;> ring
  pos I _ v w:=by
    rw [form_mix,form_rankOne]
    exact add_nonneg (mul_nonneg (by positivity) (pad_pos m.pos I v w)) (mul_nonneg (by positivity) (sq_nonneg _))

def push (v : I→V) (z : V) : Option I→V
| none=>z
| some i=>v i

theorem con_test {E : V→V→Prop} {t : ℝ} (m : Model (con E) t) (v : I→V) (w : I→ℝ) (b : ℝ) :
    0≤form (fun i j=>m.entry (some i) (some j)) v w - 2*b*(∑i,w i)+b^2*m.entry none none := by
  have z:=m.pos (Option I) (push (some ∘ v) none) (push w b)
  have a (u : V) : m.entry (some u) none= -1 := m.edge _ _ trivial
  have c (u : V) : m.entry none (some u)= -1 := m.edge _ _ trivial
  simp only [form,Fintype.sum_option,push,Function.comp_apply,a,c,Finset.sum_add_distrib] at z ⊢
  simp only [mul_neg_one,Finset.sum_neg_distrib,← Finset.mul_sum,← Finset.sum_mul] at z
  linarith only [z]

theorem con_one {E : V→V→Prop} {t : ℝ} (m : Model (con E) t) (v : V) : 2≤t := by
  have h:=con_test m (fun _ : Unit=>v) (fun _=>1) 1
  simp [form] at h
  linarith [m.diag (some v), m.diag none]

def restrictCon {E : V→V→Prop} {t : ℝ} (m : Model (con E) t) (v₀ : V) : Model E (t-1) where
  entry i j:=((t-1)/t)*m.entry (some i) (some j) + (-1/t)
  nonneg:=by linarith [con_one m v₀]
  symm i j:=by rw [m.symm (some i) (some j)]
  diag i:=by
    have tt:=con_one m v₀
    calc _ ≤ ((t-1)/t)*(t-1)+(-1/t) := by
        have h:=mul_le_mul_of_nonneg_left (m.diag (some i)) (show 0≤(t-1)/t from div_nonneg (by linarith) (by linarith))
        linarith only [h]
         _ = t-1-1 := by field_simp;ring
  edge i j h:=by
    rw [m.edge _ _ (show con E (some i) (some j) from h)]
    have tt:=con_one m v₀
    field_simp
    ring
  pos I _ v w:=by
    let S:=∑i,w i
    let Q:=form (fun i j=>m.entry (some i) (some j)) v w
    have tt:=con_one m v₀
    have r : 0<t-1 := by linarith
    have h:=con_test m v w (S/(t-1))
    change 0≤Q-2*(S/(t-1))*S+(S/(t-1))^2*m.entry none none at h
    have m₂:=mul_le_mul_of_nonneg_left (m.diag none) (sq_nonneg (S/(t-1)))
    have z : S^2 ≤ (t-1)*Q := by
      have z' : 0≤Q-2*(S/(t-1))*S+(S/(t-1))^2*(t-1) := by linarith
      have simpl : Q-2*(S/(t-1))*S+(S/(t-1))^2*(t-1)=((t-1)*Q-S^2)/(t-1) := by
        field_simp [ne_of_gt r];ring
      rw [simpl] at z'
      exact sub_nonneg.mp (by simpa using (le_div_iff₀ r).mp z')
    rw [form_linear]
    change 0≤(t-1)/t*Q+(-1/t)*S^2
    rw [show (t-1)/t*Q+(-1/t)*S^2=((t-1)*Q-S^2)/t from by ring]
    exact div_nonneg (sub_nonneg.mpr z) (by linarith)



def Ready (E : V→V→Prop) := ∃ t,feasible E t

theorem rank_le_model {E : V→V→Prop} {t : ℝ} (m : feasible E t) : rank E≤t :=
  csInf_le ⟨0,fun _ ht=>ht.some.nonneg⟩ m

theorem rank_lower {E : V→V→Prop} (r : Ready E) {b : ℝ}
    (h : ∀t,feasible E t→b≤t) : b≤rank E :=
  le_csInf r h

theorem above {E : V→V→Prop} (r : Ready E) {t : ℝ} (h : rank E<t) : feasible E t := by
  by_contra no
  have low : t≤rank E := rank_lower r (fun u m=>by
    by_contra! less
    exact no ⟨grow m.some less.le⟩)
  linarith

theorem rank_map {E : V→V→Prop} {F : U→U→Prop} (r : Ready F)
    (f : V→U) (map : ∀i j,E i j→F (f i) (f j)) : rank E≤rank F :=
  rank_lower r (fun _ h=>rank_le_model ⟨pull h.some f map⟩)

theorem rank_disj {E : V→V→Prop} {F : U→U→Prop} (a : Ready E) (b : Ready F) :
    rank (disj E F)=max (rank E) (rank F) := by
  have build (t : ℝ) (h : max (rank E) (rank F)<t) : feasible (disj E F) t :=
    ⟨combine (above a ((le_max_left _ _).trans_lt h)).some (above b ((le_max_right _ _).trans_lt h)).some⟩
  have r : Ready (disj E F) := ⟨_,build _ (show max (rank E) (rank F)<max (rank E) (rank F)+1 by linarith)⟩
  apply le_antisymm
  · by_contra! no
    let t:=(rank (disj E F)+max (rank E) (rank F))/2
    have c : max (rank E) (rank F)<t := by dsimp [t]; linarith
    have l:=rank_le_model (build t c)
    dsimp [t] at l
    linarith
  · exact max_le (rank_map r Sum.inl (fun _ _ h=>h)) (rank_map r Sum.inr (fun _ _ h=>h))

theorem rank_con {E : V→V→Prop} (a : Ready E) (v : V)
    (positive : ∀t,feasible E t→0<t) : rank (con E)=rank E+1 := by
  have build (t) (h : feasible E t) : feasible (con E) (t+1) := ⟨extend h.some (positive t h)⟩
  have r : Ready (con E) := by obtain ⟨t,h⟩:=a; exact ⟨_,build t h⟩
  apply le_antisymm
  · apply sub_le_iff_le_add.mp
    exact rank_lower a (fun t h=>sub_le_iff_le_add.mpr (rank_le_model (build t h)))
  · apply rank_lower r
    intro t h
    have l:=rank_le_model (show feasible E (t-1) from ⟨restrictCon h.some v⟩)
    linarith

def RealLaws (A : (N : ℕ) → (Fin (N * (N - 1) / 2) → Bool) → ℝ) : Prop :=
  let edge : List Bool → ℕ → ℕ → Bool := fun l i j => l.getD (PEqualNP.UniformTemplate.pairIdx i j) false;
  (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool),
    (∀ K : Finset (Fin N), (∀ i ∈ K, ∀ j ∈ K, i ≠ j → edge (List.ofFn x) i j = true) →
      (K.card:ℝ) ≤ A N x) ∧
    (∀ (q : ℕ) (col : Fin N → Fin q), (∀ i j : Fin N, i ≠ j → edge (List.ofFn x) i j = true →
      col i ≠ col j) → A N x ≤ (q:ℝ))) ∧
  (∀ (N : ℕ) (x z : Fin (N * (N - 1) / 2) → Bool) (π : Equiv.Perm (Fin N)),
    (∀ i j : Fin N, i ≠ j → edge (List.ofFn z) (π i) (π j) = edge (List.ofFn x) i j) →
      A N z = A N x) ∧
  (∀ (N : ℕ) (x z : Fin (N * (N - 1) / 2) → Bool),
    (∀ b, x b = true → z b = true) → A N x ≤ A N z) ∧
  (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool) (z : Fin ((N + 1) * (N + 1 - 1) / 2) → Bool), 1 ≤ N →
    (∀ i j : ℕ, i < j → j < N → edge (List.ofFn z) i j = edge (List.ofFn x) i j) →
    (∀ i : ℕ, i < N → edge (List.ofFn z) i N = true) → A (N + 1) z = A N x + 1) ∧
  (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool) (z : Fin ((N + 1) * (N + 1 - 1) / 2) → Bool), 1 ≤ N →
    (∀ i j : ℕ, i < j → j < N → edge (List.ofFn z) i j = edge (List.ofFn x) i j) →
    (∀ i : ℕ, i < N → edge (List.ofFn z) i N = false) → A (N + 1) z = A N x) ∧
  (∀ (N₁ N₂ : ℕ) (x : Fin (N₁ * (N₁ - 1) / 2) → Bool) (y : Fin (N₂ * (N₂ - 1) / 2) → Bool)
      (z : Fin ((N₁ + N₂) * (N₁ + N₂ - 1) / 2) → Bool),
    (∀ i j : ℕ, i < j → j < N₁ + N₂ → edge (List.ofFn z) i j =
      (if j < N₁ then edge (List.ofFn x) i j
        else if i < N₁ then false else edge (List.ofFn y) (i - N₁) (j - N₁))) →
    A (N₁ + N₂) z = max (A N₁ x) (A N₂ y))


theorem ready_congr {E : V→V→Prop} {F : U→U→Prop} (r : Ready F) (f : V→U)
    (h : ∀i j,E i j→F (f i) (f j)) : Ready E := by
  obtain ⟨t,m⟩:=r
  exact ⟨t,⟨pull m.some f h⟩⟩

theorem rank_iso {E : V→V→Prop} {F : U→U→Prop} (r : Ready F) (f : V→U) (g : U→V)
    (fg : ∀x,f (g x)=x) (h : ∀i j,E i j↔F (f i) (f j)) : rank E=rank F := by
  have go : ∀i j,E i j→F (f i) (f j) := fun i j=>(h i j).1
  apply le_antisymm (rank_map r f go)
  apply rank_map (ready_congr r f go) g
  intro i j hi
  exact (h _ _).2 (by simpa [fg] using hi)

open PEqualNP.Outside.L_meta_171444_aux.Encoding
def value (n : Nat) (x : Bits n) := rank (adj x)

theorem ready_board {n} (x : Bits n) : Ready (adj x) :=
  ⟨_,coloring (fun i=>i) (fun _ _ h=>h.1)⟩

theorem vertex_pos {E : V→V→Prop} (i : V) {t : ℝ} (m : feasible E t) : 0<t := by
  have h:=clique m.some (fun _ : Unit=>i) (by intro x y ne;exact (ne (Subsingleton.elim _ _)).elim)
  simp at h
  linarith

theorem real_laws : RealLaws value := by
  dsimp only [RealLaws]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro n x
    constructor
    · intro K hk
      apply rank_lower (ready_board x)
      intro t ht
      have h:=clique ht.some (fun i : K=>i.val) (by
        intro i j ij
        have neq : i.val≠j.val := fun h=>ij (Subtype.ext h)
        exact ⟨neq,hk i.val i.property j.val j.property neq⟩)
      simpa using h
    · intro q c proper
      apply rank_le_model
      simpa using coloring c (fun i j (h : adj x i j)=>proper i j h.1 h.2)
  · intro n x z p h
    apply Eq.symm
    apply rank_iso (ready_board z) p p.symm p.apply_symm_apply
    intro i j
    by_cases ne : i=j
    · subst j;simp [adj]
    · have nz : p i≠p j := fun e=>ne (p.injective e)
      have e : Encoding.read (List.ofFn z) (p i) (p j)=Encoding.read (List.ofFn x) i j := h i j ne
      constructor
      · intro a;exact ⟨nz,e.trans a.2⟩
      · intro a;exact ⟨ne,e.symm.trans a.2⟩
  · intro n x z sub
    exact rank_map (ready_board z) id (fun _ _ h=>Encoding.mono sub h)
  · intro n x z non old fresh
    let v : Fin n:=⟨0,by omega⟩
    have eq : rank (con (adj x))=value (n+1) z := by
      apply rank_iso (ready_board z) plusV minusV plus_minus
      intro i j
      have h:=cone_rel x z true old fresh i j
      cases i <;> cases j <;> simpa [con,apex] using h
    rw [←eq]
    exact rank_con (ready_board x) v (fun _=>vertex_pos v)
  · intro n x z non old fresh
    let v : Fin n:=⟨0,by omega⟩
    let E:=apex (adj x) false
    have eq : rank E=value (n+1) z := rank_iso (ready_board z) plusV minusV plus_minus (cone_rel x z false old fresh)
    have em : ∀i j,adj x i j → E (some i) (some j) := fun _ _ h=>h
    have down : ∀i j,E i j → adj x (i.getD v) (j.getD v) := by
      rintro (_|i) (_|j) e <;> simp_all [E,apex]
    rw [←eq]
    exact le_antisymm (rank_map (ready_board x) (fun i=>i.getD v) down)
      (rank_map (ready_congr (ready_board x) (fun i=>i.getD v) down) some em)
  · intro n m x y z mix
    have eq : rank (disj (adj x) (adj y))=value (n+m) z := by
      apply rank_iso (ready_board z) joinV splitV join_split
      intro i j
      have h:=union_rel x y z mix i j
      cases i <;> cases j <;> exact h
    rw [←eq]
    exact rank_disj (ready_board x) (ready_board y)

end
end PEqualNP.Outside.L_meta_171444_aux.CenterGram

namespace PEqualNP.Outside.L_meta_171444_aux
theorem concrete_comparator_refutes (weak : Assemble171443.WeakThresholds CenterGram.value) :
    ¬ (¬ (∃ μ : (N : ℕ) → (Fin (N * (N - 1) / 2) → Bool) → ℕ,
    let edge : List Bool → ℕ → ℕ → Bool := fun l i j => l.getD (PEqualNP.UniformTemplate.pairIdx i j) false;
    (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool),
      (∀ K : Finset (Fin N), (∀ i ∈ K, ∀ j ∈ K, i ≠ j → edge (List.ofFn x) i j = true) →
        K.card ≤ μ N x) ∧
      (∀ (q : ℕ) (col : Fin N → Fin q), (∀ i j : Fin N, i ≠ j → edge (List.ofFn x) i j = true →
        col i ≠ col j) → μ N x ≤ q)) ∧
    (∀ (N : ℕ) (x z : Fin (N * (N - 1) / 2) → Bool) (π : Equiv.Perm (Fin N)),
      (∀ i j : Fin N, i ≠ j → edge (List.ofFn z) (π i) (π j) = edge (List.ofFn x) i j) →
        μ N z = μ N x) ∧
    (∀ (N : ℕ) (x z : Fin (N * (N - 1) / 2) → Bool),
      (∀ b, x b = true → z b = true) → μ N x ≤ μ N z) ∧
    (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool) (z : Fin ((N + 1) * (N + 1 - 1) / 2) → Bool), 1 ≤ N →
      (∀ i j : ℕ, i < j → j < N → edge (List.ofFn z) i j = edge (List.ofFn x) i j) →
      (∀ i : ℕ, i < N → edge (List.ofFn z) i N = true) → μ (N + 1) z = μ N x + 1) ∧
    (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool) (z : Fin ((N + 1) * (N + 1 - 1) / 2) → Bool), 1 ≤ N →
      (∀ i j : ℕ, i < j → j < N → edge (List.ofFn z) i j = edge (List.ofFn x) i j) →
      (∀ i : ℕ, i < N → edge (List.ofFn z) i N = false) → μ (N + 1) z = μ N x) ∧
    (∀ (N₁ N₂ : ℕ) (x : Fin (N₁ * (N₁ - 1) / 2) → Bool) (y : Fin (N₂ * (N₂ - 1) / 2) → Bool)
        (z : Fin ((N₁ + N₂) * (N₁ + N₂ - 1) / 2) → Bool),
      (∀ i j : ℕ, i < j → j < N₁ + N₂ → edge (List.ofFn z) i j =
        (if j < N₁ then edge (List.ofFn x) i j
          else if i < N₁ then false else edge (List.ofFn y) (i - N₁) (j - N₁))) →
      μ (N₁ + N₂) z = max (μ N₁ x) (μ N₂ y)) ∧
    (∃ d : ℕ, ∀ N t : ℕ,
      PEqualNP.MetaComplexity.HasCircuitSize (N * (N - 1) / 2) (fun x => decide (t ≤ μ N x))
        ((N + 2) ^ d)) ∧
    (∃ c : ℕ, ∀ d : ℕ, ∃ N : ℕ, d ≤ N ∧ ∃ t e : ℕ,
      ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ (N + 2) ^ d ∧
        ∀ x : Fin (N * (N - 1) / 2) → Bool, e ≤ (List.ofFn x).count true →
          (List.ofFn x).count true ≤ e + (Nat.log 2 N) ^ c →
          C.eval (List.ofFn x) = decide (t ≤ μ N x)))) := by
  intro denied
  exact denied (Assemble171443.fromWeakThresholds CenterGram.value CenterGram.real_laws weak)
end PEqualNP.Outside.L_meta_171444_aux
