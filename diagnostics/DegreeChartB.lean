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


namespace PEqualNP.Outside.L_clb_465_aux.Split

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stp x := rfl

theorem len_foldl : ∀ (gs : List Gate) (w : List Bool), (gs.foldl stp w).length = w.length + gs.length
  | [], w => by simp
  | g :: gs, w => by
    rw [List.foldl_cons, len_foldl gs]; simp [stp]; omega

theorem getD_snoc_lt (w : List Bool) (v : Bool) (i : ℕ) (h : i < w.length) :
    (w ++ [v]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (w : List Bool) (v : Bool) :
    (w ++ [v]).getD w.length false = v := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ge (w : List Bool) (i : ℕ) (h : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_foldl_lt : ∀ (gs : List Gate) (w : List Bool) (i : ℕ), i < w.length →
    (gs.foldl stp w).getD i false = w.getD i false
  | [], w, i, _ => rfl
  | g :: gs, w, i, h => by
    rw [List.foldl_cons, getD_foldl_lt gs (stp w g) i (by simp [stp]; omega)]
    exact getD_snoc_lt _ _ _ h

def MonoGate (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

def LeW (w1 w2 : List Bool) : Prop := ∀ i, w1.getD i false = true → w2.getD i false = true

theorem eval_mono (g : Gate) (hg : MonoGate g) (w1 w2 : List Bool) (h : LeW w1 w2) :
    g.op.eval (g.inputs.map fun i => w1.getD i false) = true →
    g.op.eval (g.inputs.map fun i => w2.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] <;> simp only [GateOp.eval]
  · simp only [List.all_eq_true, List.mem_map]
    rintro H b ⟨i, hi, rfl⟩
    have := H _ ⟨i, hi, rfl⟩
    simpa using h i (by simpa using this)
  · simp only [List.any_eq_true, List.mem_map]
    rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by simpa using h i (by simpa using hb)⟩

theorem foldl_mono : ∀ (gs : List Gate), (∀ g ∈ gs, MonoGate g) → ∀ (w1 w2 : List Bool),
    w1.length = w2.length → LeW w1 w2 → LeW (gs.foldl stp w1) (gs.foldl stp w2)
  | [], _, w1, w2, _, h => h
  | g :: gs, hm, w1, w2, hl, h => by
    simp only [List.foldl_cons]
    apply foldl_mono gs (fun g' hg' => hm g' (List.mem_cons_of_mem _ hg')) _ _ (by simp [stp, hl])
    intro i hi
    simp only [stp] at hi ⊢
    rcases lt_trichotomy i w1.length with h1 | h1 | h1
    · rw [getD_snoc_lt _ _ _ h1] at hi; rw [getD_snoc_lt _ _ _ (hl ▸ h1)]; exact h i hi
    · subst h1; rw [getD_snoc_eq] at hi; rw [hl, getD_snoc_eq]
      exact eval_mono g (hm g (List.mem_cons_self ..)) w1 w2 h hi
    · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem leW_ofFn (n : ℕ) (x y : Fin n → Bool) (h : ∀ i : Fin n, x i = true → y i = true) :
    LeW (List.ofFn x) (List.ofFn y) := by
  intro i hi
  by_cases hin : i < n
  · simp [List.getD_eq_getElem?_getD, hin] at hi ⊢
    exact h ⟨i, hin⟩ hi
  · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem foldl_replace (pre post : List Gate) (g g' : Gate) (w : List Bool)
    (h : g'.op.eval (g'.inputs.map fun i => (pre.foldl stp w).getD i false) =
      g.op.eval (g.inputs.map fun i => (pre.foldl stp w).getD i false)) :
    (pre ++ g' :: post).foldl stp w = (pre ++ g :: post).foldl stp w := by
  simp only [List.foldl_append, List.foldl_cons, stp, h]

theorem exists_first {α : Type*} (p : α → Prop) [DecidablePred p] : ∀ (l : List α), (∃ a ∈ l, p a) →
    ∃ pre a post, l = pre ++ a :: post ∧ p a ∧ ∀ b ∈ pre, ¬ p b
  | [], ⟨a, ha, _⟩ => by simp at ha
  | c :: l, ⟨a, ha, hpa⟩ => by
    by_cases hc : p c
    · exact ⟨[], c, l, rfl, hc, by simp⟩
    · have : ∃ a ∈ l, p a := by
        rcases List.mem_cons.1 ha with rfl | h
        · exact absurd hpa hc
        · exact ⟨a, h, hpa⟩
      obtain ⟨pre, b, post, rfl, hb, hpre⟩ := exists_first p l this
      refine ⟨c :: pre, b, post, rfl, hb, ?_⟩
      intro d hd
      rcases List.mem_cons.1 hd with rfl | h
      · exact hc
      · exact hpre d h

def notCount (C : Circuit) : ℕ := (C.gates.filter (fun g => g.op.eval [true] = false)).length

def LeF {n : ℕ} (x y : Fin n → Bool) : Prop := ∀ i : Fin n, x i = true → y i = true

theorem not_val (g : Gate) (hg : g.op = GateOp.not) (W : List Bool) :
    g.op.eval (g.inputs.map fun i => W.getD i false) = !(W.getD (g.inputs.headD W.length) false) := by
  rw [hg]; simp only [GateOp.eval]
  cases g.inputs with
  | nil => simp
  | cons i l => simp

theorem split (n : ℕ) (C : Circuit) (hC : FanInTwo C) (hc : 0 < notCount C) :
    ∃ (Bv : (Fin n → Bool) → Bool) (C0 D : Circuit),
      (∀ x y : Fin n → Bool, LeF x y → Bv x = true → Bv y = true) ∧
      FanInTwo C0 ∧ C0.size = C.size ∧ notCount C0 + 1 = notCount C ∧
      (∀ x, Bv x = true → C0.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧
      FanInTwo D ∧ D.size = C.size + 1 ∧ notCount D + 1 = notCount C ∧
      (∀ x, Bv x = false → D.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧
      (∀ x, Bv x = true → D.eval (List.ofFn x) = true) := by
  classical
  have hex : ∃ g ∈ C.gates, g.op = GateOp.not := by
    unfold notCount at hc
    obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos hc
    rw [List.mem_filter] at hg
    refine ⟨g, hg.1, ?_⟩
    rcases hC g hg.1 with ⟨hop, -⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with h | h | h <;> simp [h, GateOp.eval] at hg ⊢
  obtain ⟨pre, g, post, hgs, hgn, hpre⟩ := exists_first (fun g : Gate => g.op = GateOp.not) _ hex
  have hpreM : ∀ b ∈ pre, MonoGate b := by
    intro b hb
    rcases hC b (by rw [hgs]; simp [hb]) with ⟨hop, -⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have := hpre b hb
    unfold MonoGate; tauto
  let m := n + pre.length
  let k := g.inputs.headD m
  let W : (Fin n → Bool) → List Bool := fun x => pre.foldl stp (List.ofFn x)
  have hWl : ∀ x, (W x).length = m := by intro x; simp [W, m, len_foldl]
  let Bv : (Fin n → Bool) → Bool := fun x => (W x).getD k false
  let g0 : Gate := ⟨GateOp.or, []⟩
  let g1 : Gate := ⟨GateOp.and, []⟩
  let C0 : Circuit := ⟨pre ++ g0 :: post, C.output⟩
  let C1 : Circuit := ⟨pre ++ g1 :: post, C.output⟩
  let gor : Gate := ⟨GateOp.or, (if k < m then [k] else []) ++ [C.output]⟩
  let D : Circuit := ⟨C1.gates ++ [gor], n + C.size⟩
  have hnv : ∀ x, g.op.eval (g.inputs.map fun i => (W x).getD i false) = !(Bv x) := by
    intro x; rw [not_val g hgn, hWl]
  have hcount : notCount C = notCount C0 + 1 := by
    simp [notCount, C0, g0, hgs, List.filter_append, List.filter_cons, hgn, GateOp.eval]; omega
  have hcount1 : notCount D = notCount C0 := by
    simp [notCount, C0, g0, D, C1, g1, gor, List.filter_append, List.filter_cons, GateOp.eval]
  have hC0w : ∀ x, Bv x = true → C0.wires (List.ofFn x) = C.wires (List.ofFn x) := by
    intro x hx
    rw [wires_eq, wires_eq, hgs]
    apply foldl_replace
    rw [hnv x, hx]; simp [g0, GateOp.eval]
  have hC1w : ∀ x, Bv x = false → C1.wires (List.ofFn x) = C.wires (List.ofFn x) := by
    intro x hx
    rw [wires_eq, wires_eq, hgs]
    apply foldl_replace
    rw [hnv x, hx]; simp [g1, GateOp.eval]
  have hC1l : ∀ x : Fin n → Bool, (C1.wires (List.ofFn x)).length = n + C.size := by
    intro x; rw [wires_eq, len_foldl]; simp [C1, Circuit.size, hgs]
  have hDe : ∀ x : Fin n → Bool, D.eval (List.ofFn x) = (Bv x || C1.eval (List.ofFn x)) := by
    intro x
    have hpref : k < m → (C1.wires (List.ofFn x)).getD k false = Bv x := by
      intro hk
      rw [wires_eq]
      simp only [C1, List.foldl_append]
      exact getD_foldl_lt _ _ _ (by rw [hWl]; exact hk)
    have hB : ¬ k < m → Bv x = false := fun hk => getD_ge _ _ (by rw [hWl]; omega)
    unfold Circuit.eval
    rw [wires_eq]
    simp only [D, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← wires_eq]
    have := getD_snoc_eq (C1.wires (List.ofFn x))
      (gor.op.eval (gor.inputs.map fun i => (C1.wires (List.ofFn x)).getD i false))
    rw [hC1l] at this
    simp only [stp]
    rw [this]
    simp only [gor, GateOp.eval]
    by_cases hk : k < m
    · simp only [hk, ite_true, List.singleton_append, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, id, Bool.or_false]
      rw [hpref hk]
    · simp only [hk, ite_false, List.nil_append, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, id, Bool.or_false]
      rw [hB hk]; rfl
  refine ⟨Bv, C0, D, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy hx
    exact foldl_mono pre hpreM _ _ (by simp) (leW_ofFn n x y hxy) k hx
  · intro b hb
    simp only [C0, List.mem_append, List.mem_cons] at hb
    rcases hb with hb | rfl | hb
    · exact hC b (by rw [hgs]; simp [hb])
    · simp [g0]
    · exact hC b (by rw [hgs]; simp [hb])
  · simp [C0, Circuit.size, hgs]
  · omega
  · intro x hx; unfold Circuit.eval; rw [hC0w x hx]
  · intro b hb
    simp only [D, C1, List.mem_append, List.mem_cons, List.mem_singleton] at hb
    rcases hb with (hb | rfl | hb) | hb
    · exact hC b (by rw [hgs]; simp [hb])
    · simp [g1]
    · exact hC b (by rw [hgs]; simp [hb])
    · simp at hb; subst hb
      refine ⟨by simp [gor], ?_⟩
      simp only [gor, List.length_append]; split_ifs <;> simp
  · simp [D, C1, Circuit.size, hgs]; omega
  · omega
  · intro x hx; rw [hDe, hx]; unfold Circuit.eval; rw [hC1w x hx]; rfl
  · intro x hx; rw [hDe, hx]; rfl

theorem mono2_of (C : Circuit) (hC : FanInTwo C) (h0 : notCount C = 0) : Monotone2 C := by
  intro g hg
  refine ⟨?_, (hC g hg).2⟩
  have hop := (hC g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
  rcases hop with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    unfold notCount at h0
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
    exact h0 g hg (by simp [h, GateOp.eval])

theorem main (n : ℕ) (P N : (Fin n → Bool) → Prop) (F : ℕ → Fin n → Bool)
    (hF : ∀ k k', k ≤ k' → LeF (F k) (F k')) :
    ∀ (T s a b : ℕ) (h0 : Fin n → Bool) (C : Circuit), a + 2 ^ T ≤ b → LeF h0 (F a) → N h0 →
      FanInTwo C → C.size ≤ s → notCount C ≤ T →
      (∀ x, LeF h0 x → P x → C.eval (List.ofFn x) = true) →
      (∀ x, LeF h0 x → LeF x (F b) → N x → C.eval (List.ofFn x) = false) →
      ∃ (t : ℕ) (h : Fin n → Bool) (M : Circuit), a ≤ t ∧ t < b ∧ LeF h (F t) ∧ N h ∧
        Monotone2 M ∧ M.size ≤ s + T ∧
        (∀ x, LeF h x → P x → M.eval (List.ofFn x) = true) ∧
        (∀ x, LeF h x → LeF x (F (t + 1)) → N x → M.eval (List.ofFn x) = false) := by
  intro T
  induction T with
  | zero =>
    intro s a b h0 C hab hh0 hP0 hC hs hc hyes hno
    refine ⟨a, h0, C, le_rfl, by simp at hab; omega, hh0, hP0, mono2_of C hC (by omega),
      by omega, hyes, ?_⟩
    intro x hx hxF hPx
    exact hno x hx (fun i hi => hF (a + 1) b (by simp at hab; omega) i (hxF i hi)) hPx
  | succ T ih =>
    intro s a b h0 C hab hh0 hP0 hC hs hc hyes hno
    have hpow : 2 ^ (T + 1) = 2 ^ T + 2 ^ T := by rw [pow_succ]; ring
    rw [hpow] at hab
    have hp1 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
    generalize 2 ^ T = p at *
    by_cases hcT : notCount C ≤ T
    · obtain ⟨t, h, M, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        ih s a (a + p) h0 C le_rfl hh0 hP0 hC hs hcT hyes
          (fun x hx hxF hPx => hno x hx (fun i hi => hF (a + p) b (by omega) i (hxF i hi)) hPx)
      exact ⟨t, h, M, h1, by omega, h3, h4, h5, by omega, h7, h8⟩
    · obtain ⟨Bv, C0, D, hBm, hC0, hC0s, hC0c, hC0e, hD, hDs, hDc, hDe, hDt⟩ :=
        split n C hC (by omega)
      classical
      by_cases hz : ∃ z, LeF h0 z ∧ LeF z (F (a + p)) ∧ N z ∧ Bv z = true
      · obtain ⟨z, hz1, hz2, hz3, hz4⟩ := hz
        obtain ⟨t, h, M, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
          ih s (a + p) b z C0 (by omega) hz2 hz3 hC0 (by omega) (by omega)
            (fun x hx hPx => by
              rw [hC0e x (hBm z x hx hz4)]
              exact hyes x (fun i hi => hx i (hz1 i hi)) hPx)
            (fun x hx hxF hPx => by
              rw [hC0e x (hBm z x hx hz4)]
              exact hno x (fun i hi => hx i (hz1 i hi)) hxF hPx)
        exact ⟨t, h, M, by omega, h2, h3, h4, h5, by omega, h7, h8⟩
      · obtain ⟨t, h, M, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
          ih (s + 1) a (a + p) h0 D le_rfl hh0 hP0 hD (by omega) (by omega)
            (fun x hx hPx => by
              cases hb : Bv x
              · rw [hDe x hb]; exact hyes x hx hPx
              · exact hDt x hb)
            (fun x hx hxF hPx => by
              have hb : Bv x = false := by
                cases hb : Bv x
                · rfl
                · exact absurd ⟨x, hx, hxF, hPx, hb⟩ hz
              rw [hDe x hb]
              exact hno x hx (fun i hi => hF _ _ (by omega) i (hxF i hi)) hPx)
        exact ⟨t, h, M, h1, by omega, h3, h4, h5, by omega, h7, h8⟩


def valAt (g : Gate) (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)

private instance notDecidable (a : GateOp) : Decidable (a=GateOp.not) := by
  cases a <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

def record : List Gate → List Bool → List Bool
  | [], _ => []
  | g::gs, w =>
    let tail := record gs (stp w g)
    if g.op = .not then valAt g w :: tail else tail

def lockGate (g : Gate) (w : List Bool) : Gate :=
  if g.op = .not then ⟨if valAt g w then GateOp.and else GateOp.or, []⟩ else g

def lock : List Gate → List Bool → List Gate
  | [], _ => []
  | g::gs, w => lockGate g w :: lock gs (stp w g)

theorem lock_length (gs : List Gate) (w : List Bool) : (lock gs w).length=gs.length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => simp [lock, ih]

theorem lock_basis (gs : List Gate) (w : List Bool)
    (H : ∀ g ∈ gs, (MonoGate g ∨ g.op = .not) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ lock gs w, MonoGate g ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing w with
  | nil => simp [lock]
  | cons g gs ih =>
    intro a ha
    rcases List.mem_cons.mp (show a ∈ lockGate g w :: lock gs (stp w g) from ha) with eq | mem
    · subst a
      obtain ⟨h,h2⟩ := H g (List.mem_cons_self ..)
      by_cases hn : g.op=.not
      · cases e : valAt g w <;> simp [lockGate, hn, e, MonoGate]
      · exact (by simpa [lockGate, hn] using And.intro (h.resolve_right hn) h2)
    · exact ih (stp w g) (fun a ab=>H a (List.mem_cons_of_mem _ ab)) a mem

theorem valAnti (g : Gate) (hn : g.op=.not) (u v : List Bool)
    (len : u.length=v.length) (le : LeW u v) :
    valAt g v=true → valAt g u=true := by
  unfold valAt
  rw [not_val g hn,not_val g hn,len]
  intro h
  cases eu : u.getD (g.inputs.headD v.length) false with
  | false => rfl
  | true =>
    have ev:=le _ eu
    rw [ev] at h
    contradiction

theorem snocLe (u v : List Bool) (len : u.length=v.length) (le : LeW u v)
    (a b : Bool) (ab : a=true → b=true) : LeW (u++[a]) (v++[b]) := by
  intro i hi
  rcases lt_trichotomy i u.length with h | h | h
  · rw [getD_snoc_lt _ _ _ h] at hi
    rw [getD_snoc_lt _ _ _ (len ▸ h)]
    exact le i hi
  · subst i; rw [getD_snoc_eq] at hi; rw [len,getD_snoc_eq]; exact ab hi
  · rw [getD_ge _ _ (by simp; omega)] at hi; contradiction

theorem lock_sound (gs : List Gate) (lo x hi : List Bool)
    (legal : ∀ g ∈ gs, MonoGate g ∨ g.op=.not)
    (lenL : lo.length=x.length) (lenH : x.length=hi.length)
    (low : LeW lo x) (high : LeW x hi)
    (same : record gs lo=record gs hi) :
    (lock gs lo).foldl stp x=gs.foldl stp x := by
  induction gs generalizing lo x hi with
  | nil => rfl
  | cons g gs ih =>
    have rest : ∀ a∈gs, MonoGate a ∨ a.op=.not := fun a ha=>legal a (List.mem_cons_of_mem _ ha)
    have next (a b : List Bool) (len : a.length=b.length) (le : LeW a b)
        (bit : valAt g a=true → valAt g b=true) : LeW (stp a g) (stp b g) :=
      snocLe a b len le _ _ bit
    have step (xx : stp x (lockGate g lo)=stp x g)
        (le1 : valAt g lo=true → valAt g x=true)
        (le2 : valAt g x=true → valAt g hi=true)
        (tail : record gs (stp lo g)=record gs (stp hi g)) :
        (lock (g::gs) lo).foldl stp x=(g::gs).foldl stp x := by
      simp only [lock,List.foldl_cons,xx]
      exact ih _ _ _ rest (by simp [stp,lenL]) (by simp [stp,lenH])
        (next lo x lenL low le1) (next x hi lenH high le2) tail
    by_cases hn : g.op=.not
    · simp only [record,hn,if_true,List.cons.injEq] at same
      have antiL := valAnti g hn lo x lenL low
      have antiH := valAnti g hn x hi lenH high
      have forward : valAt g lo=true → valAt g x=true := fun e=>antiH (same.1.symm.trans e)
      have eqx : valAt g x=valAt g lo := by
        cases ex : valAt g x <;> cases el : valAt g lo <;> try rfl
        · exact False.elim (Bool.noConfusion (ex.symm.trans (forward el)))
        · exact False.elim (Bool.noConfusion (el.symm.trans (antiL ex)))
      refine step ?_ forward (fun e=>same.1.symm.trans (eqx.symm.trans e)) same.2
      change x++[valAt (lockGate g lo) x]=x++[valAt g x]
      rw [eqx]
      cases e : valAt g lo <;> simp only [lockGate,hn,ite_true,e,Bool.false_eq_true,ite_false] <;> rfl
    · have mon := (legal g (List.mem_cons_self ..)).resolve_right hn
      exact step (by simp [lockGate,hn]) (eval_mono g mon _ _ low) (eval_mono g mon _ _ high)
        (by simpa [record,hn] using same)

def locked (C : Circuit) (lo : List Bool) : Circuit := ⟨lock C.gates lo,C.output⟩

theorem locked_mono (C : Circuit) (lo : List Bool) (legal : FanInTwo C) :
    Monotone2 (locked C lo) := by
  intro g hg
  obtain ⟨hm,h2⟩ := lock_basis C.gates lo (fun a ha=>by
    obtain ⟨op,sz⟩ := legal a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op
    exact ⟨by unfold MonoGate; tauto,sz⟩) g hg
  exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,MonoGate] using hm,h2⟩

theorem locked_eval (C : Circuit) (legal : FanInTwo C) (lo x hi : List Bool)
    (h1 : lo.length=x.length) (h2 : x.length=hi.length) (h3 : LeW lo x) (h4 : LeW x hi)
    (same : record C.gates lo=record C.gates hi) :
    (locked C lo).eval x=C.eval x := by
  have eqw:=lock_sound C.gates lo x hi (fun a ha=>by
    obtain ⟨op,_⟩ := legal a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op
    unfold MonoGate; tauto) h1 h2 h3 h4 same
  unfold Circuit.eval
  rw [wires_eq,wires_eq]
  exact congrArg (fun (v : List Bool)=>v.getD C.output false) eqw

end PEqualNP.Outside.L_clb_465_aux.Split
namespace PEqualNP.Outside.L_clb_465_aux.Block

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def row (n : ℕ) : ℕ := n * (n - 1) / 2

theorem row_mono : Monotone row := by
  intro a b h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem row_succ (n : ℕ) : row (n + 1) = row n + n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold row
    rw [show n.succ + 1 - 1 = n.succ by omega, Nat.succ_sub_one]
    change ((n + 1 + 1) * (n + 1)) / 2 = ((n + 1) * n) / 2 + (n + 1)
    rw [show (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring]
    omega

def edge {n : ℕ} (a b : Fin n) (hab : a < b) : Fin (row n) :=
  ⟨row b.val + a.val, by
    have h₁ : b.val + 1 ≤ n := b.isLt
    have h₂ := row_mono h₁
    rw [row_succ] at h₂
    exact lt_of_lt_of_le (Nat.add_lt_add_left hab _) h₂⟩

theorem edge_inj {n : ℕ} {a b c d : Fin n} {hab : a < b} {hcd : c < d}
    (h : edge a b hab = edge c d hcd) : a = c ∧ b = d := by
  have e : row b.val + a.val = row d.val + c.val := congrArg Fin.val h
  have sep : ∀ {i j k : Fin n}, i < j → j < k → row j.val + i.val < row k.val := by
    intro i j k hij hjk
    have h₁ : j.val + 1 ≤ k.val := hjk
    have h₂ := row_mono h₁
    rw [row_succ] at h₂
    exact lt_of_lt_of_le (Nat.add_lt_add_left hij _) h₂
  have hbd : b = d := by
    rcases lt_trichotomy b d with hb | hb | hb
    · have := sep hab hb
      omega
    · exact hb
    · have := sep hcd hb
      omega
  subst d
  exact ⟨Fin.ext (by omega), rfl⟩

def Clique (n k : ℕ) (x : Fin (row n) → Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ hab : a < b, x (edge a b hab) = true

theorem clique_iff {n k : ℕ} (x : Fin (row n) → Bool) :
    Clique n k x ↔ (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S,
      (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  constructor <;> rintro ⟨S, hS, h⟩ <;> refine ⟨S, hS, ?_⟩ <;> intro a ha b hb hab
  · change (List.ofFn x).getD (edge a b hab).val false = true
    simpa using h a ha b hb hab
  · have h' := h a ha b hb hab
    change (List.ofFn x).getD (edge a b hab).val false = true at h'
    simpa using h'

theorem clique_mono {n k : ℕ} {x y : Fin (row n) → Bool} (h : ∀ i, x i = true → y i = true) :
    Clique n k x → Clique n k y := by
  rintro ⟨S, hS, hed⟩
  exact ⟨S, hS, fun a ha b hb hab => h _ (hed a ha b hb hab)⟩

theorem clique_empty {n k : ℕ} (hk : 2 ≤ k) : ¬ Clique n k (fun _ => false) := by
  rintro ⟨S, hS, hed⟩
  have hcard : 1 < S.card := by omega
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hcard
  rcases lt_or_gt_of_ne hne with h | h
  · exact Bool.noConfusion (hed a ha b hb h)
  · exact Bool.noConfusion (hed b hb a ha h)

open PEqualNP.Outside.L_clb_465_aux.Split in
theorem restrictCircuit {n m : ℕ} (C : Circuit) (hC : Monotone2 C)
    (f : Fin n → Sum Bool (Fin m)) :
    ∃ Q : Circuit, Monotone2 Q ∧ Q.size ≤ C.size + 2 ∧
      ∀ y : Fin m → Bool,
        Q.eval (List.ofFn y) = C.eval (List.ofFn (fun i => (f i).elim id y)) := by
  let ren (i : ℕ) : ℕ :=
    if h : i < n then
      (f ⟨i, h⟩).elim (fun b => if b then m else m + 1) Fin.val
    else m + 2 + (i - n)
  let gate (g : Gate) : Gate := ⟨g.op, g.inputs.map ren⟩
  let gt : Gate := ⟨GateOp.and, []⟩
  let gf : Gate := ⟨GateOp.or, []⟩
  refine ⟨⟨gt :: gf :: C.gates.map gate, ren C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    change g ∈ gt :: gf :: C.gates.map gate at hg
    simp only [List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | rfl | ⟨a, ha, rfl⟩
    · simp [gt]
    · simp [gf]
    · simpa [gate] using hC a ha
  · change (gt :: gf :: C.gates.map gate).length ≤ C.gates.length + 2
    simp
  · intro y
    have replay : ∀ (gs : List Gate) (u w : List Bool),
        n ≤ w.length → u.length + n = w.length + (m + 2) →
        (∀ i, u.getD (ren i) false = w.getD i false) →
        ∀ i, ((gs.map gate).foldl stp u).getD (ren i) false =
          (gs.foldl stp w).getD i false := by
      intro gs
      induction gs with
      | nil => intro u w _ _ h i; exact h i
      | cons g gs ih =>
        intro u w hw hlen h i
        let b := g.op.eval (g.inputs.map fun j => w.getD j false)
        have hmap : (gate g).inputs.map (fun j => u.getD j false) =
            g.inputs.map (fun j => w.getD j false) := by
          change (g.inputs.map ren).map (fun j => u.getD j false) = _
          rw [List.map_map]
          exact congrArg (fun k : ℕ → Bool => g.inputs.map k) (funext h)
        have hstep : stp u (gate g) = u ++ [b] := by
          change u ++ [g.op.eval ((gate g).inputs.map fun j => u.getD j false)] = _
          rw [hmap]
        simp only [List.map_cons, List.foldl_cons, hstep]
        change ((gs.map gate).foldl stp (u ++ [b])).getD (ren i) false =
          (gs.foldl stp (w ++ [b])).getD i false
        apply ih (u ++ [b]) (w ++ [b])
        · simp only [List.length_append, List.length_singleton]; omega
        · simp only [List.length_append, List.length_singleton]; omega
        · intro j
          have hren : j < n → ren j < m + 2 := by
            intro hj
            simp only [ren, dif_pos hj]
            cases f ⟨j, hj⟩ with
            | inl a => cases a <;> simp <;> omega
            | inr a => exact Nat.lt_trans a.isLt (by omega)
          have hshift : n ≤ j → ren j + n = m + 2 + j := by
            intro hj
            simp only [ren, dif_neg (Nat.not_lt_of_ge hj)]
            omega
          by_cases hj : j < w.length
          · have hu : ren j < u.length := by
              by_cases hn : j < n
              · have := hren hn
                omega
              · have := hshift (by omega)
                omega
            rw [getD_snoc_lt _ _ _ hu, getD_snoc_lt _ _ _ hj, h]
          · have hs := hshift (by omega)
            by_cases he : j = w.length
            · have hu : ren j = u.length := by omega
              rw [hu, he, getD_snoc_eq, getD_snoc_eq]
            · have hu : (u ++ [b]).length ≤ ren j := by
                simp only [List.length_append, List.length_singleton]; omega
              have hw' : (w ++ [b]).length ≤ j := by
                simp only [List.length_append, List.length_singleton]; omega
              rw [getD_ge _ _ hu, getD_ge _ _ hw']
    have base : ∀ i,
        (((List.ofFn y) ++ [true]) ++ [false]).getD (ren i) false =
          (List.ofFn (fun j => (f j).elim id y)).getD i false := by
      intro i
      let u := List.ofFn y
      let w := List.ofFn (fun j => (f j).elim id y)
      have hu : u.length = m := List.length_ofFn
      have hw : w.length = n := List.length_ofFn
      change ((u ++ [true]) ++ [false]).getD (ren i) false = w.getD i false
      by_cases hi : i < n
      · have hi' : i < w.length := by omega
        rw [List.getD_eq_getElem _ _ hi']
        change ((u ++ [true]) ++ [false]).getD (ren i) false =
          (List.ofFn (fun j => (f j).elim id y))[i]'hi'
        rw [List.getElem_ofFn]
        simp only [ren, dif_pos hi]
        cases hf : f ⟨i, hi⟩ with
        | inl a =>
          cases a with
          | false =>
            change ((u ++ [true]) ++ [false]).getD (m + 1) false = false
            have hl : (u ++ [true]).length = m + 1 := by simp [hu]
            rw [← hl, getD_snoc_eq]
          | true =>
            change ((u ++ [true]) ++ [false]).getD m false = true
            have hl : m < (u ++ [true]).length := by simp [hu]
            rw [getD_snoc_lt _ _ _ hl, ← hu, getD_snoc_eq]
        | inr a =>
          change ((u ++ [true]) ++ [false]).getD a.val false = y a
          have ha : a.val < u.length := by rw [hu]; exact a.isLt
          have ha' : a.val < (u ++ [true]).length := by
            simp only [List.length_append, List.length_singleton]; omega
          rw [getD_snoc_lt _ _ _ ha', getD_snoc_lt _ _ _ ha, List.getD_eq_getElem _ _ ha]
          change (List.ofFn y)[a.val]'ha = y a
          rw [List.getElem_ofFn]
      · simp only [ren, dif_neg hi]
        rw [getD_ge w i (by omega), getD_ge _ _ (by simp [hu] <;> omega)]
    change (((gt :: gf :: C.gates.map gate).foldl stp (List.ofFn y))).getD
      (ren C.output) false =
      (C.gates.foldl stp (List.ofFn (fun i => (f i).elim id y))).getD C.output false
    change ((C.gates.map gate).foldl stp ((List.ofFn y ++ [true]) ++ [false])).getD
      (ren C.output) false = _
    exact replay C.gates _ _ (by simp) (by simp <;> omega) base C.output

abbrev OrderedFamily {v w L : ℕ} (blk : Fin L → Fin w → Fin v) :=
  ∀ t a b, a < b → blk t a < blk t b

abbrev DisjointFamily {v w L : ℕ} (blk : Fin L → Fin w → Fin v) :=
  ∀ t₁ t₂, t₁ ≠ t₂ → ∀ a₁ b₁ a₂ b₂, a₁ ≠ b₁ →
    blk t₁ a₁ = blk t₂ a₂ → blk t₁ b₁ = blk t₂ b₂ → False

def Corr {v w L : ℕ} (blk : Fin L → Fin w → Fin v) (ord : OrderedFamily blk)
    (t : Fin L) (i : Fin (row v)) (j : Fin (row w)) : Prop :=
  ∃ a b : Fin w, ∃ h : a < b, i = edge (blk t a) (blk t b) (ord t a b h) ∧ j = edge a b h

theorem corr_unique {v w L : ℕ} {blk : Fin L → Fin w → Fin v}
    {ord : OrderedFamily blk} {t : Fin L} {i : Fin (row v)} {j j' : Fin (row w)}
    (h : Corr blk ord t i j) (h' : Corr blk ord t i j') : j = j' := by
  obtain ⟨a, b, hab, he, hj⟩ := h
  obtain ⟨c, d, hcd, he', hj'⟩ := h'
  have mono : StrictMono (blk t) := fun _ _ hlt => ord t _ _ hlt
  have hinj := mono.injective
  obtain ⟨ha, hb⟩ := edge_inj (he.symm.trans he')
  cases hinj ha
  cases hinj hb
  exact hj.trans hj'.symm

theorem corr_disjoint {v w L : ℕ} {blk : Fin L → Fin w → Fin v} {ord : OrderedFamily blk}
    (disj : DisjointFamily blk) {t u : Fin L} (hne : t ≠ u)
    {i : Fin (row v)} {j l : Fin (row w)} (h : Corr blk ord t i j) (h' : Corr blk ord u i l) : False := by
  obtain ⟨a, b, hab, hi, _⟩ := h
  obtain ⟨c, d, hcd, hi', _⟩ := h'
  obtain ⟨ea, eb⟩ := edge_inj (hi.symm.trans hi')
  exact disj t u hne a b c d hab.ne ea eb

noncomputable def mask {v w L : ℕ} (blk : Fin L → Fin w → Fin v) (ord : OrderedFamily blk)
    (p : ℕ) (i : Fin (row v)) : Bool := by
  classical
  exact decide (∃ t : Fin L, t.val < p ∧ ∃ j, Corr blk ord t i j)

theorem mask_spec {v w L : ℕ} {blk : Fin L → Fin w → Fin v} {ord : OrderedFamily blk}
    {p : ℕ} {i : Fin (row v)} : mask blk ord p i = true ↔
    ∃ t : Fin L, t.val < p ∧ ∃ j, Corr blk ord t i j := by
  classical
  simp [mask]

noncomputable def selector {v w L : ℕ} (blk : Fin L → Fin w → Fin v) (ord : OrderedFamily blk)
    (t : Fin L) (h : Fin (row v) → Bool) (i : Fin (row v)) : Sum Bool (Fin (row w)) := by
  classical
  exact if H : ∃ j, Corr blk ord t i j then .inr (Classical.choose H) else .inl (h i)

theorem select_active {v w L : ℕ} {blk : Fin L → Fin w → Fin v} {ord : OrderedFamily blk}
    {t : Fin L} {h : Fin (row v) → Bool} {i : Fin (row v)} {j : Fin (row w)}
    (hi : Corr blk ord t i j) : selector blk ord t h i = .inr j := by
  classical
  unfold selector
  rw [dif_pos (show ∃ l, Corr blk ord t i l from ⟨j, hi⟩)]
  exact congrArg Sum.inr (corr_unique (Classical.choose_spec _) hi)

theorem select_inactive {v w L : ℕ} {blk : Fin L → Fin w → Fin v} {ord : OrderedFamily blk}
    {t : Fin L} {h : Fin (row v) → Bool} {i : Fin (row v)}
    (hi : ¬ ∃ j, Corr blk ord t i j) : selector blk ord t h i = .inl (h i) := by
  classical
  simp [selector, hi]


theorem getD_edge {n : ℕ} (x : Fin (row n) → Bool) (a b : Fin n) (hab : a < b) :
    (List.ofFn x).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = x (edge a b hab) := by
  change (List.ofFn x).getD (edge a b hab).val false = _
  simp


abbrev Colorable {n : ℕ} (c : ℕ) (x : Fin (row n)→Bool) :=
  ∃ f : Fin n→Fin c,∀ (a b : Fin n) (hab : a<b),x (edge a b hab)=true → f a≠f b

theorem liftClique {v w L k : ℕ} {B : Fin L→Fin w→Fin v} (order : OrderedFamily B) (t : Fin L)
    {x : Fin (row v)→Bool} {y : Fin (row w)→Bool}
    (localEdge : ∀ (a b : Fin w) (hab : a<b),x (edge (B t a) (B t b) (order t a b hab))=y (edge a b hab)) :
    Clique w k y → Clique v k x := by
  rintro ⟨K,hK,adj⟩
  have strict : StrictMono (B t) := fun _ _ hij=>order t _ _ hij
  let e : Fin w ↪ Fin v := ⟨B t,strict.injective⟩
  refine ⟨K.map e,by simpa using hK,?_⟩
  rintro _ hi _ hj hij
  obtain ⟨i,hiK,rfl⟩:=Finset.mem_map.mp hi
  obtain ⟨j,hjK,rfl⟩:=Finset.mem_map.mp hj
  have small : i<j := strict.lt_iff_lt.mp hij
  exact (localEdge i j small).trans (adj i hiK j hjK small)

theorem paint {v w c : ℕ} (B : Fin w→Fin v) (strict : StrictMono B)
    (outside : Fin (row v)→Bool) (x : Fin (row v)→Bool) (y : Fin (row w)→Bool)
    (avoid : ∀ (i j : Fin v) (p : i<j),outside (edge i j p)=true →
      (∀a,B a≠i) ∧ (∀b,B b≠j))
    (control : ∀ (i j : Fin v) (p : i<j),x (edge i j p)=true →
      outside (edge i j p)=true ∨ ∃ (a b : Fin w) (r : a<b),B a=i ∧ B b=j ∧ y (edge a b r)=true)
    (old : Colorable c outside) (good : Colorable c y) : Colorable c x := by
  classical
  obtain ⟨f,hf⟩:=old
  obtain ⟨g,hg⟩:=good
  let put (u : Fin v) : Fin c := if h : ∃a,B a=u then g h.choose else f u
  have atOld {u : Fin v} (h : ∀a,B a≠u) : put u=f u := by simp [put,not_exists.mpr h]
  have atNew (a : Fin w) : put (B a)=g a := by
    have ex : ∃j,B j=B a:=⟨a,rfl⟩
    simp only [put,dif_pos ex]
    exact congrArg g (strict.injective ex.choose_spec)
  refine ⟨put,?_⟩
  intro i j p q
  rcases control i j p q with old|⟨a,b,r,ea,eb,h⟩
  · obtain ⟨left,right⟩:=avoid i j p old
    rw [atOld left,atOld right]
    exact hf i j p old
  · rw [←ea,←eb,atNew,atNew]
    exact hg a b r h

open PEqualNP.Outside.L_clb_465_aux.Split

theorem separated {v w L k c T : ℕ} (B : Fin L→Fin w→Fin v) (ord : OrderedFamily B)
    (apart : ∀ u t : Fin L,u≠t → ∀a b,B u a≠B t b)
    (cc : 0<c) (zones : 2^T≤L) (C : Circuit) (legal : FanInTwo C) (cnt : notCount C≤T)
    (positive : ∀x,Clique v k x → C.eval (List.ofFn x)=true)
    (negative : ∀x : Fin (row v)→Bool,Colorable (n:=v) c x → C.eval (List.ofFn x)=false) :
    ∃ Q : Circuit,Monotone2 Q ∧ Q.size≤C.size+T+2 ∧
      (∀y,Clique w k y → Q.eval (List.ofFn y)=true) ∧
      (∀y : Fin (row w)→Bool,Colorable (n:=w) c y → Q.eval (List.ofFn y)=false) := by
  classical
  let F := mask B ord
  have grow : ∀i j,i≤j → LeF (F i) (F j) := by
    intro i j h a m
    obtain ⟨t,lt,corr⟩:=mask_spec.mp m
    exact mask_spec.mpr ⟨t,lt_of_lt_of_le lt h,corr⟩
  have zer : Colorable c (fun _ : Fin (row v)=>false) := ⟨fun _=>⟨0,cc⟩,by simp⟩
  obtain ⟨u,h,M,_,ult,sub,hcol,mono,sz,yes,no⟩:=main (row v) (Clique v k) (Colorable (n:=v) c)
    F grow T C.size 0 L (fun _=>false) C (by simpa using zones) (by intro i; simp) zer
    legal le_rfl cnt (fun x _=>positive x) (fun x _ _=>negative x)
  let t : Fin L := ⟨u,ult⟩
  have disj : DisjointFamily B := fun i j ne a _ b _ _ e _=>apart i j ne a b e
  obtain ⟨Q,hQ,hSz,eval⟩:=restrictCircuit M mono (selector B ord t h)
  refine ⟨Q,hQ,by omega,?_⟩
  have tag (y : Fin (row w)→Bool) :
      (Clique w k y → Q.eval (List.ofFn y)=true) ∧
      (Colorable c y → Q.eval (List.ofFn y)=false) := by
    let x : Fin (row v)→Bool:=fun i=>(selector B ord t h i).elim id y
    have active {i j} (a : Corr B ord t i j) : x i=y j := by simp [x,select_active a]
    have inactive {i} (a : ¬∃j,Corr B ord t i j) : x i=h i := by simp [x,select_inactive a]
    have lo : LeF h x := by
      intro i old
      have notActive : ¬∃j,Corr B ord t i j := by
        rintro ⟨j,hj⟩
        obtain ⟨z,lt,l,hl⟩:=mask_spec.mp (sub i old)
        exact corr_disjoint disj (fun e=> (ne_of_lt lt) (congrArg Fin.val e)) hl hj
      exact (inactive notActive).trans old
    have hi : LeF x (F (u+1)) := by
      intro i edgeYes
      by_cases a : ∃j,Corr B ord t i j
      · exact mask_spec.mpr ⟨t,Nat.lt_succ_self u,a⟩
      · exact grow u (u+1) (by omega) i (sub i ((inactive a).symm.trans edgeYes))
    have equal := eval y
    change Q.eval (List.ofFn y)=M.eval (List.ofFn x) at equal
    rw [equal]
    constructor
    · intro z
      apply yes x lo
      apply liftClique ord t (y:=y) _ z
      exact fun a b ab=>active ⟨a,b,ab,rfl,rfl⟩
    · intro z
      apply no x lo hi
      apply paint (B t) (fun _ _ a=>ord t _ _ a) h x y _ _ hcol z
      · intro i j ij old
        obtain ⟨z,lt,idx,a,b,ab,loc,_⟩:=mask_spec.mp (sub _ old)
        have same:=edge_inj loc
        have neq : z≠t := fun e=> (ne_of_lt lt) (congrArg Fin.val e)
        exact ⟨fun f eq=>apart z t neq a f (same.1.symm.trans eq.symm),
               fun f eq=>apart z t neq b f (same.2.symm.trans eq.symm)⟩
      · intro i j ij hx
        by_cases a : ∃z,Corr B ord t (edge i j ij) z
        · right
          obtain ⟨z,a,b,ab,loc,small⟩:=a
          have hit:=active (i:=edge i j ij) (j:=z) ⟨a,b,ab,loc,small⟩
          have same:=edge_inj loc
          exact ⟨a,b,ab,same.1.symm,same.2.symm,small ▸ hit.symm.trans hx⟩
        · exact Or.inl ((inactive a).symm.trans hx)
  exact ⟨fun y=>(tag y).1,fun y=>(tag y).2⟩

def packed {v w L : ℕ} (cap : L*w≤v) (t : Fin L) (a : Fin w) : Fin v :=
  ⟨t*w+a,lt_of_lt_of_le (by
    calc t.val*w+a.val < t.val*w+w := Nat.add_lt_add_left a.isLt _
         _ = (t.val+1)*w := (Nat.succ_mul _ _).symm
         _ ≤ L*w := Nat.mul_le_mul_right _ t.isLt) cap⟩

theorem packed_order {v w L : ℕ} (cap : L*w≤v) : OrderedFamily (packed cap) :=
  fun _ _ _ h=>Nat.add_lt_add_left h _

theorem packed_apart {v w L : ℕ} (cap : L*w≤v) : ∀ u t : Fin L,u≠t → ∀a b,packed cap u a≠packed cap t b := by
  intro u t ne a b eq
  have e:=congrArg Fin.val eq
  change u.val*w+a.val=t.val*w+b.val at e
  have h (i j : Fin L) (ij : i<j) (c : Fin w) : i.val*w+c.val<j.val*w := by
    calc i.val*w+c.val < i.val*w+w := Nat.add_lt_add_left c.isLt _
         _ = (i.val+1)*w := (Nat.succ_mul _ _).symm
         _ ≤ j.val*w := Nat.mul_le_mul_right _ (show i.val+1≤j.val from ij)
  rcases lt_or_gt_of_ne ne with p|q
  · have z:=h u t p a; omega
  · have z:=h t u q b; omega

end PEqualNP.Outside.L_clb_465_aux.Block
namespace PEqualNP.Outside.L_clb_465_aux.Block
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem packed_floor {v q k l T : ℕ} (C : Circuit) (full : 2^T*q≤v)
    (hl : 2≤l) (budget : l*(l-1)≤k-1) (hk : 1<k) (legal : FanInTwo C)
    (cnt : (C.gates.filter (fun g=>g.op.eval [true]=false)).length≤T)
    (positive : ∀x : Fin (row v)→Bool,(∃K : Finset (Fin v),K.card=k ∧ ∀i∈K,∀j∈K,
      (i:ℕ)<j → (List.ofFn x).getD (j.val*(j.val-1)/2+i.val) false=true) → C.eval (List.ofFn x)=true)
    (negative : ∀x : Fin (row v)→Bool,(∃ f : Fin v→Fin (k-1),∀i j : Fin v,(i:ℕ)<j →
      (List.ofFn x).getD (j.val*(j.val-1)/2+i.val) false=true → f i≠f j) → C.eval (List.ofFn x)=false) :
    (q/(16*k*l^4*(Nat.log 2 q+1)^2))^l≤C.size+T+3 := by
  obtain ⟨Q,mono,sz,yes,no⟩:=separated (k:=k) (c:=k-1) (packed full) (packed_order full) (packed_apart full)
    (by omega) le_rfl C legal cnt (fun x h=>positive x ((clique_iff x).mp h)) (fun x h=>by
      obtain ⟨f,prop⟩:=h
      apply negative x
      refine ⟨f,?_⟩
      intro i j ij edgeYes
      exact prop i j ij ((getD_edge x i j ij) ▸ edgeYes))
  have lower:=PEqualNP.Outside.L_clb_237 q (k-1) k l Q hl budget (by omega) mono
    (fun x h=>yes x ((clique_iff x).mpr h)) (fun x h=>by
      obtain ⟨f,p⟩:=h
      apply no x
      refine ⟨f,?_⟩
      intro i j ij edgeYes
      exact p i j ij ((getD_edge x i j ij).trans edgeYes))
  omega
end PEqualNP.Outside.L_clb_465_aux.Block

namespace PEqualNP.Outside.L_clb_465_aux.Block
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_clb_465_aux.Split

def projected {n m : ℕ} (f : Fin n → Sum Bool (Fin m)) (y : Fin m → Bool) : Fin n → Bool :=
  fun i => (f i).elim id y

theorem projected_bounds {n m : ℕ} (f : Fin n → Sum Bool (Fin m)) (y : Fin m → Bool) :
    LeF (projected f (fun _=>false)) (projected f y) ∧
    LeF (projected f y) (projected f (fun _=>true)) := by
  constructor <;> intro i h <;> cases e : f i <;> simp_all [projected]

theorem isolated_floor {v q k l L : ℕ} (C : Circuit) (legal : FanInTwo C)
    (B : Fin L → Fin q → Fin v) (ord : OrderedFamily B) (t : Fin L) (h : Fin (row v)→Bool)
    (avoid : ∀ i j (ij : i<j),h (edge i j ij)=true → (∀a,B t a≠i) ∧ (∀b,B t b≠j))
    (hcol : Colorable (k-1) h) (hl : 2≤l) (budget : l*(l-1)≤k-1) (hk : 1<k)
    (stable : record C.gates (List.ofFn (projected (selector B ord t h) (fun _=>false))) =
      record C.gates (List.ofFn (projected (selector B ord t h) (fun _=>true))))
    (positive : ∀x,Clique v k x → C.eval (List.ofFn x)=true)
    (negative : ∀x : Fin (row v)→Bool,Colorable (n:=v) (k-1) x → C.eval (List.ofFn x)=false) :
    (q/(16*k*l^4*(Nat.log 2 q+1)^2))^l≤C.size+2 := by
  classical
  let f := selector B ord t h
  let lo := List.ofFn (projected f (fun _=>false))
  let hi := List.ofFn (projected f (fun _=>true))
  let M := locked C lo
  obtain ⟨Q,hm,sz,eval⟩:=restrictCircuit M (locked_mono C lo legal) f
  have sizeM : M.size=C.size := lock_length C.gates lo
  have tag (y : Fin (row q)→Bool) :
      (Clique q k y → Q.eval (List.ofFn y)=true) ∧
      (Colorable (k-1) y → Q.eval (List.ofFn y)=false) := by
    let x := projected f y
    have active {i j} (a : Corr B ord t i j) : x i=y j := by simp [x,projected,f,select_active a]
    have inactive {i} (a : ¬∃j,Corr B ord t i j) : x i=h i := by simp [x,projected,f,select_inactive a]
    obtain ⟨low,high⟩:=projected_bounds f y
    have matchEval : Q.eval (List.ofFn y)=C.eval (List.ofFn x) :=
      (eval y).trans (locked_eval C legal lo (List.ofFn x) hi (by simp [lo]) (by simp [hi])
        (leW_ofFn _ _ _ low) (leW_ofFn _ _ _ high) stable)
    rw [matchEval]
    constructor
    · intro z
      exact positive x (liftClique ord t (y:=y) (fun a b ab=>active ⟨a,b,ab,rfl,rfl⟩) z)
    · intro z
      apply negative x
      apply paint (B t) (fun _ _ a=>ord t _ _ a) h x y avoid _ hcol z
      intro i j ij hx
      by_cases a : ∃z,Corr B ord t (edge i j ij) z
      · right
        obtain ⟨z,a,b,ab,loc,small⟩:=a
        have hit:=active (i:=edge i j ij) (j:=z) ⟨a,b,ab,loc,small⟩
        have iden:=edge_inj loc
        exact ⟨a,b,ab,iden.1.symm,iden.2.symm,small ▸ hit.symm.trans hx⟩
      · exact Or.inl ((inactive a).symm.trans hx)
  have lower:=PEqualNP.Outside.L_clb_237 q (k-1) k l Q hl budget (by omega) hm
    (fun x hyes=>(tag x).1 ((clique_iff x).mpr hyes)) (fun x hno=>by
      obtain ⟨col,p⟩:=hno
      apply (tag x).2
      exact ⟨col,fun i j ij hx=>p i j ij ((getD_edge x i j ij).trans hx)⟩)
  omega

end PEqualNP.Outside.L_clb_465_aux.Block

namespace PEqualNP.Outside.L_clb_465_aux.Split
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def depthN : List Gate → ℕ
  | [] => 0
  | g::gs => if g.op=.not then depthN gs+1 else depthN gs

theorem record_len (gs : List Gate) (w : List Bool) : (record gs w).length=depthN gs := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => by_cases op : g.op=.not <;> simp [record,depthN,op,ih]

def profile : List Bool → ℕ
  | [] => 0
  | b::bs => (if b then 2^bs.length else 0) + profile bs

theorem profile_lt (bs : List Bool) : profile bs<2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp only [profile,List.length_cons,pow_succ,ite_false,ite_true,
      Bool.false_eq_true,zero_add] <;> omega

theorem profile_inj (as bs : List Bool) (hlen : as.length=bs.length) (eq : profile as=profile bs) :
    as=bs := by
  induction as generalizing bs with
  | nil => simpa using hlen.symm
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at hlen
      have ha:=profile_lt as
      have hb:=profile_lt bs
      rw [hlen] at ha
      cases a <;> cases b <;> simp [profile,hlen] at eq ⊢ <;> first | exact ih _ hlen eq | omega

theorem profile_drop (gs : List Gate) (u v : List Bool) (len : u.length=v.length) (le : LeW u v)
    (legal : ∀ g ∈ gs, MonoGate g ∨ g.op=.not) :
    profile (record gs v)≤profile (record gs u) := by
  induction gs generalizing u v with
  | nil => exact le_rfl
  | cons g gs ih =>
    have rest : ∀ a∈gs,MonoGate a ∨ a.op=.not := fun a ha=>legal a (List.mem_cons_of_mem _ ha)
    have tail (b : valAt g u=true → valAt g v=true) :
        profile (record gs (stp v g))≤profile (record gs (stp u g)) :=
      ih _ _ (by simp [stp,len]) (snocLe _ _ len le _ _ b) rest
    by_cases op : g.op=.not
    · simp only [record,op,if_true,profile,record_len]
      have anti:=valAnti g op u v len le
      cases a : valAt g u <;> cases b : valAt g v
      · simpa using tail (by simp [a])
      · simp [a,b] at anti
      · have h:=profile_lt (record gs (stp v g))
        rw [record_len] at h
        have bound : profile (record gs (stp v g)) ≤ 2^(depthN gs)+profile (record gs (stp u g)) := by omega
        simpa using bound
      · simpa using tail (by simp [b])
    · simpa only [record,op,if_false] using tail (eval_mono g ((legal g (List.mem_cons_self ..)).resolve_right op) u v le)

theorem adjacent_stable (gs : List Gate) (legal : ∀ g ∈ gs, MonoGate g ∨ g.op=.not)
    (n R : ℕ) (chain : ℕ→Fin n→Bool)
    (rising : ∀i, LeF (chain i) (chain (i+1))) (long : 2^(depthN gs)≤R) :
    ∃ i<R, record gs (List.ofFn (chain i))=record gs (List.ofFn (chain (i+1))) := by
  let p := fun i=>profile (record gs (List.ofFn (chain i)))
  by_contra! no
  have down (i : ℕ) (hi : i<R) : p (i+1)<p i := by
    have dec : p (i+1)≤p i:=profile_drop gs _ _ (by simp) (leW_ofFn _ _ _ (rising i)) legal
    refine lt_of_le_of_ne dec ?_
    intro eq
    exact no i hi (profile_inj _ _ (by simp [record_len]) eq.symm)
  have price (i : ℕ) (hi : i≤R) : p i+i≤p 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have a:=down i (by omega)
      have b:=ih (by omega)
      omega
  have lower:=price R le_rfl
  have upper : p 0 < 2^(depthN gs) := by
    simpa only [p,record_len] using profile_lt (record gs (List.ofFn (chain 0)))
  omega

end PEqualNP.Outside.L_clb_465_aux.Split

namespace PEqualNP.Outside.L_clb_465_aux.Block
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def span {n : ℕ} (p : ℕ) (hp : p≤n) : Finset (Fin n) :=
  Finset.univ.map (Fin.castLEEmb hp)

theorem span_card {n p : ℕ} (hp : p≤n) : (span p hp).card=p := by simp [span]

theorem mem_span {n p : ℕ} (hp : p≤n) (i : Fin n) : i∈span p hp ↔ i.val<p := by
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp hi
    exact j.isLt
  · intro h
    exact Finset.mem_map.mpr ⟨⟨i.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩

def poolEdge {v q a b : ℕ} (cap : q+a+b≤v) (z : Fin a × Fin b) : Fin (row v) :=
  let x : Fin v := ⟨q+z.1.val,by have:=z.1.isLt; omega⟩
  let y : Fin v := ⟨q+a+z.2.val,by have:=z.2.isLt; omega⟩
  edge x y (by change q+z.1.val<q+a+z.2.val; have:=z.1.isLt; omega)

theorem poolInj {v q a b : ℕ} (cap : q+a+b≤v) : Function.Injective (poolEdge cap) := by
  intro s t eq
  dsimp only [poolEdge] at eq
  obtain ⟨ex,ey⟩:=edge_inj eq
  have x : q+s.1.val=q+t.1.val := congrArg Fin.val ex
  have y : q+a+s.2.val=q+a+t.2.val := congrArg Fin.val ey
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def orderPool {v q a b : ℕ} (cap : q+a+b≤v) : Fin (a*b) ↪ Fin (row v) :=
  finProdFinEquiv.symm.toEmbedding.trans ⟨poolEdge cap,poolInj cap⟩

theorem extent {q n R : ℕ} (hq : 5≤q) (hn : q*q≤n) (hR : 8*R*row q≤n*(n-1)) :
    ∃a b, q+a+b≤n ∧ R*row q≤a*b := by
  let b:=n/2
  have hq': 2*q+1≤b := by
    change 2*q+1≤n/2
    have hqq : 4*q+2≤q*q := by
      obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le hq
      nlinarith [Nat.zero_le (u^2)]
    omega
  let a:=b-q
  have eq : q+a=b := by dsimp [a]; omega
  have bn : 2*b≤n ∧ n≤2*b+1 := by dsimp [b]; omega
  have lim : n*(n-1)≤(2*b+1)*(2*b) := Nat.mul_le_mul bn.2 (by omega)
  refine ⟨a,b,by omega,?_⟩
  have h0 : b+1≤2*a := by omega
  have mul:=Nat.mul_le_mul_right (4*b) h0
  nlinarith


abbrev Bits (n : ℕ) := Fin n → Bool

def lit {n : ℕ} (a : Finset (Fin n)) : Bits n := fun i=>decide (i∈a)
def weight {n : ℕ} (x : Bits n) := (Finset.univ.filter (fun i=>x i=true)).card

theorem weight_lit {n : ℕ} (a : Finset (Fin n)) : weight (lit a)=a.card := by
  simp [weight,lit]

def tailSet {n M : ℕ} (pool : Fin M ↪ Fin n) (j : ℕ) : Finset (Fin n) :=
  (span (min j M) (Nat.min_le_right _ _)).map pool

theorem tail_card {n M : ℕ} (pool : Fin M ↪ Fin n) (j : ℕ) (h : j≤M) :
    (tailSet pool j).card=j := by simp [tailSet,span_card,Nat.min_eq_left h]

theorem tail_grows {n M : ℕ} (pool : Fin M ↪ Fin n) {i j : ℕ} (ij : i≤j) :
    tailSet pool i ⊆ tailSet pool j := by
  intro e he
  obtain ⟨u,hu,eq⟩:=Finset.mem_map.mp he
  exact Finset.mem_map.mpr ⟨u,(mem_span _ _).mpr
    (lt_of_lt_of_le ((mem_span _ _).mp hu) (min_le_min ij le_rfl)),eq⟩

theorem tail_pair {n M : ℕ} (pool : Fin M ↪ Fin n) (K : Finset (Fin n))
    (out : ∀i,pool i∉K) (j : ℕ) (cap : (j+1)*K.card≤M) :
    weight (lit (K∪tailSet pool (j*K.card))) =
      weight (lit (tailSet pool ((j+1)*K.card))) := by
  have dis : Disjoint K (tailSet pool (j*K.card)) := by
    apply Finset.disjoint_left.mpr
    intro e he h2
    obtain ⟨u,_,rfl⟩:=Finset.mem_map.mp h2
    exact out u he
  have before : j*K.card≤M := (Nat.mul_le_mul_right _ (Nat.le_succ j)).trans cap
  rw [weight_lit,weight_lit,Finset.card_union_of_disjoint dis,tail_card _ _ before,tail_card _ _ cap]
  rw [Nat.add_mul,one_mul,Nat.add_comm]

theorem outside_of_pool {v q a b : ℕ} {cap : q+a+b≤v} (j : Fin (a*b))
    {i t : Fin v} (it : i<t) (eq : orderPool cap j = edge i t it) :
    q ≤ i.val ∧ i.val<q+a ∧ q+a≤t.val := by
  let z : Fin a × Fin b := finProdFinEquiv.symm j
  have e : poolEdge cap z=edge i t it := eq
  dsimp only [poolEdge] at e
  obtain ⟨hx,hy⟩:=edge_inj e
  have x : q+z.1.val=i.val := congrArg Fin.val hx
  have y : q+a+z.2.val=t.val := congrArg Fin.val hy
  have bound:=z.1.isLt
  omega

end PEqualNP.Outside.L_clb_465_aux.Block

namespace PEqualNP.Outside.L_clb_465_aux.Block
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_clb_465_aux.Split

noncomputable def core {v q b : ℕ} (B : Fin b → Fin q → Fin v) (ord : OrderedFamily B)
    (t : Fin b) : Finset (Fin (row v)) := by
  classical
  exact Finset.univ.filter (fun i=> ∃ j,Corr B ord t i j)

theorem core_mem {v q b : ℕ} (B : Fin b → Fin q → Fin v) (ord : OrderedFamily B) (t : Fin b)
    (i : Fin (row v)) : i∈core B ord t ↔ ∃j,Corr B ord t i j := by classical simp [core]

theorem core_card {v q b : ℕ} (B : Fin b → Fin q → Fin v) (ord : OrderedFamily B) (t : Fin b) :
    (core B ord t).card≤row q := by
  classical
  let K := core B ord t
  have has (i : K) := (core_mem B ord t i.val).mp i.property
  let pick : K→Fin (row q) := fun i=>(has i).choose
  have hit (i : K) : Corr B ord t i.val (pick i) := (has i).choose_spec
  have inj : Function.Injective pick := by
    intro i j e
    obtain ⟨a,b,ab,fi,si⟩:=hit i
    obtain ⟨c,d,cd,fj,sj⟩:=hit j
    obtain ⟨ac,bd⟩:=edge_inj (si.symm.trans (e.trans sj))
    subst c; subst d
    exact Subtype.ext (fi.trans fj.symm)
  simpa [K] using Fintype.card_le_of_injective pick inj

theorem sym_floor {q v k l R : ℕ} (C : Circuit) (legal : FanInTwo C)
    (hq : 5≤q) (vlarge : q*q≤v) (cap : 8*R*row q≤v*(v-1))
    (long : 2^(depthN C.gates)≤R) (hl : 2≤l) (budget : l*(l-1)≤k-1) (hk : 3≤k)
    (invar : ∀x y : Bits (row v),weight x=weight y →
      record C.gates (List.ofFn x)=record C.gates (List.ofFn y))
    (positive : ∀x,Clique v k x → C.eval (List.ofFn x)=true)
    (negative : ∀x : Fin (row v)→Bool,Colorable (n:=v) (k-1) x → C.eval (List.ofFn x)=false) :
    (q/(16*k*l^4*(Nat.log 2 q+1)^2))^l≤C.size+2 := by
  classical
  obtain ⟨a,b,room,cost⟩:=extent hq vlarge cap
  have qv : q≤v := by omega
  let B : Fin 1→Fin q→Fin v := fun _=>Fin.castLE qv
  let ord : OrderedFamily B := fun _ _ _ h=>h
  let K := core B ord 0
  let pool := orderPool room
  have sz : K.card≤row q := core_card B ord 0
  have out (j : Fin (a*b)) : pool j∉K := by
    intro mem
    obtain ⟨z,c,d,cd,loc,_⟩:=(core_mem B ord 0 _).mp mem
    obtain ⟨h,_⟩:=outside_of_pool j _ loc
    change q≤c.val at h
    exact (Nat.not_le_of_gt c.isLt) h
  let E : ℕ→Finset (Fin (row v)) := fun j=>tailSet pool (j*K.card)
  let g : ℕ→Bits (row v) := fun j=>lit (E j)
  have grow (j : ℕ) : LeF (g j) (g (j+1)) := by
    intro i hi
    have mem : i∈E j:=by simpa [g,lit] using hi
    have mem' : i∈E (j+1):=tail_grows pool (Nat.mul_le_mul_right _ (Nat.le_succ j)) mem
    simpa [g,lit] using mem'
  have law : ∀ gate∈C.gates,MonoGate gate ∨ gate.op=.not := by
    intro gate inside
    have opt := (legal gate inside).1
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at opt
    unfold MonoGate; tauto
  obtain ⟨i,ltR,pause⟩:=adjacent_stable C.gates law (row v) R g grow long
  have bound : (i+1)*K.card≤a*b := (Nat.mul_le_mul ltR sz).trans cost
  have outside (e : Fin (row v)) (mem : e∈E i) : ∃j,pool j=e := by
    obtain ⟨j,_,eq⟩:=Finset.mem_map.mp mem
    exact ⟨j,eq⟩
  have apart (e : Fin (row v)) (mem : e∈K) : e∉E i := by
    intro haveE
    obtain ⟨j,eq⟩:=outside e haveE
    exact out j (eq.symm ▸ mem)
  let sel := selector B ord 0 (g i)
  have low : projected sel (fun _=>false)=g i := by
    funext e
    by_cases h : ∃j,Corr B ord 0 e j
    · obtain ⟨j,hj⟩:=h
      have no:=apart e ((core_mem B ord 0 e).mpr ⟨j,hj⟩)
      simp [projected,sel,select_active hj,g,lit,no]
    · simp [projected,sel,select_inactive h]
  have high : projected sel (fun _=>true)=lit (K∪E i) := by
    funext e
    by_cases h : ∃j,Corr B ord 0 e j
    · obtain ⟨j,hj⟩:=h
      have mem : e∈K := (core_mem B ord 0 e).mpr ⟨j,hj⟩
      simp [projected,sel,select_active hj,lit,mem]
    · have no : e∉K:=fun hh=>h ((core_mem B ord 0 e).mp hh)
      simp [projected,sel,select_inactive h,lit,g,no]
  have stable : record C.gates (List.ofFn (projected sel (fun _=>false))) =
      record C.gates (List.ofFn (projected sel (fun _=>true))) := by
    rw [low,high,pause]
    exact invar _ _ (tail_pair pool K out i bound).symm
  have edgeCase (c d : Fin v) (cd : c<d) (yes : g i (edge c d cd)=true) :
      q≤c.val ∧ c.val<q+a ∧ q+a≤d.val := by
    obtain ⟨u,eq⟩:=outside _ (by simpa [g,lit] using yes)
    exact outside_of_pool u cd eq
  apply isolated_floor C legal B ord 0 (g i) _ _ hl budget (by omega) stable positive negative
  · intro c d cd yes
    obtain ⟨lc,mid,rd⟩:=edgeCase c d cd yes
    constructor <;> intro z eq <;> have val:=congrArg Fin.val eq <;>
      change z.val=_ at val <;> have:=z.isLt <;> omega
  · let color : Fin v → Fin (k-1) := fun j=>if j.val<q+a then ⟨0,by omega⟩ else ⟨1,by omega⟩
    refine ⟨color,?_⟩
    intro c d cd yes
    obtain ⟨_,left,right⟩:=edgeCase c d cd yes
    have nod : ¬d.val<q+a := by omega
    simp [color,left,nod]

end PEqualNP.Outside.L_clb_465_aux.Block

namespace PEqualNP.Outside.L_clb_465_aux.Block
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_clb_465_aux.Split
def MixedDegrees (α β : Type) := Sum α (Sum α β)

def swapSides {α β : Type} : MixedDegrees α β → MixedDegrees α β
  | .inl x => .inr (.inl x)
  | .inr (.inl x) => .inl x
  | .inr (.inr x) => .inr (.inr x)

def degreeIso (α β : Type) : MixedDegrees α β ≃ MixedDegrees α β := by
  have inv : Function.Involutive (@swapSides α β) := by
    rintro (x|x|x) <;> rfl
  exact ⟨swapSides,swapSides,inv,inv⟩

theorem histogramStep {α β : Type} (d r : ℕ) (old : β→ℕ)
    (bip clique : MixedDegrees α β→ℕ)
    (bl : ∀x,bip (.inl x)=d+r) (br : ∀x,bip (.inr (.inl x))=d+2*r)
    (bc : ∀x,bip (.inr (.inr x))=old x)
    (cl : ∀x,clique (.inl x)=d+2*r) (cr : ∀x,clique (.inr (.inl x))=d+r)
    (cc : ∀x,clique (.inr (.inr x))=old x) :
    ∀x,clique x=bip (degreeIso α β x) := by
  rintro (x|x|x)
  · exact (cl x).trans (br x).symm
  · exact (cr x).trans (bl x).symm
  · exact (cc x).trans (bc x).symm

theorem schedule_length (q t n m L : ℕ) (hq : 5≤q) (ht : 2≤t) (hm : 2≤m)
    (hn : n=q*(2*t+1)) (lines : 2*m*L≤n*(n-1)/(q*(q-1))) : L≤2*t*t := by
  have ratio : (2*t+1)^2*q≤8*t^2*(q-1) := by
    obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le hq
    obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le ht
    rw [show 5+u-1=4+u by omega]
    ring_nf
    omega
  have lim : n*(n-1)≤(8*t*t)*(q*(q-1)) := by
    calc n*(n-1)≤n*n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
         _ = ((2*t+1)^2*q)*q := by rw [hn]; ring
         _ ≤ (8*t^2*(q-1))*q := Nat.mul_le_mul_right q ratio
         _ = _ := by ring
  have dpos : 0<q*(q-1) := Nat.mul_pos (by omega) (by omega)
  have old := ((Nat.mul_le_mul_right (q*(q-1)) lines).trans (Nat.div_mul_le_self _ _)).trans lim
  by_contra! h
  have growth : 8*t*t<4*L := by
    have scaled:=Nat.mul_lt_mul_of_pos_left h (by decide : 0<4)
    nlinarith
  have greater : 8*t*t<2*m*L := lt_of_lt_of_le growth
    (Nat.mul_le_mul_right L (by omega))
  exact (Nat.not_lt_of_ge old) (Nat.mul_lt_mul_of_pos_right greater dpos)

theorem paintTwoShores {v q c : ℕ} (B : Fin q→Fin v) (strict : StrictMono B)
    (side : Fin v→Bool) (loc : ∀a,side (B a)=false) (cc : 0<c)
    (x : Fin (row v)→Bool) (y : Fin (row q)→Bool)
    (cover : ∀i j (ij : i<j),x (edge i j ij)=true →
      side i≠side j ∨ ∃ (a b : Fin q) (ab : a<b),B a=i ∧ B b=j ∧ y (edge a b ab)=true)
    (good : Colorable c y) : Colorable (c+1) x := by
  classical
  obtain ⟨col,valid⟩:=good
  let left (vtx : Fin v) : Fin c := if h : ∃a,B a=vtx then col h.choose else ⟨0,cc⟩
  have on (a : Fin q) : left (B a)=col a := by
    have ex : ∃j,B j=B a:=⟨a,rfl⟩
    simp only [left,dif_pos ex]
    exact congrArg col (strict.injective ex.choose_spec)
  let paint (vtx : Fin v) : Fin (c+1) :=
    if side vtx then ⟨c,by omega⟩ else Fin.castLE (Nat.le_succ c) (left vtx)
  have leftAt {vtx} (e : side vtx=false) : (paint vtx).val=(left vtx).val := by simp [paint,e]
  have rightAt {vtx} (e : side vtx=true) : (paint vtx).val=c := by simp [paint,e]
  refine ⟨paint,?_⟩
  intro i j ij hx
  rcases cover i j ij hx with crossing|⟨a,b,ab,ea,eb,hy⟩
  · intro eq
    have z:=congrArg Fin.val eq
    cases hi : side i <;> cases hj : side j
    · exact crossing (hi.trans hj.symm)
    · rw [leftAt hi,rightAt hj] at z
      exact (Nat.ne_of_lt (left i).isLt) z
    · rw [rightAt hi,leftAt hj] at z
      exact (Nat.ne_of_lt (left j).isLt) z.symm
    · exact crossing (hi.trans hj.symm)
  · rw [←ea,←eb]
    intro eq
    have z:=congrArg Fin.val eq
    rw [leftAt (loc a),leftAt (loc b),on,on] at z
    exact valid a b ab hy (Fin.ext z)

end PEqualNP.Outside.L_clb_465_aux.Block

namespace PEqualNP.Outside.L_clb_465_aux.Block
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_clb_465_aux.Split

def degreeAt {v : ℕ} (x : Bits (row v)) (i : Fin v) : ℕ :=
  (Finset.univ.filter (fun j : Fin v=> if h : i<j then x (edge i j h) else
    if h' : j<i then x (edge j i h') else false)).card

theorem twoShore_floor {v q R k c l : ℕ} (C : Circuit) (legal : FanInTwo C)
    (chain : ℕ→Bits (row v)) (grow : ∀i,LeF (chain i) (chain (i+1)))
    (long : 2^(depthN C.gates)≤R) (B : Fin R→Fin q→Fin v) (ord : OrderedFamily B)
    (side : Fin R→Fin v→Bool) (leftSide : ∀t a,side t (B t a)=false)
    (bip : ∀(t : Fin R) i j (ij : i<j),chain t.val (edge i j ij)=true → side t i≠side t j)
    (sameDegree : ∀t : Fin R,∃p : Fin v≃Fin v,∀a,
      degreeAt (chain (t.val+1)) a =
      degreeAt (projected (selector B ord t (chain t.val)) (fun _=>true)) (p a))
    (invar : ∀(x y : Bits (row v)) (p : Fin v≃Fin v),(∀a,degreeAt x a=degreeAt y (p a)) →
      record C.gates (List.ofFn x)=record C.gates (List.ofFn y))
    (hl : 2≤l) (cc : 0<c) (budget : l*(l-1)≤c) (room : c+1≤k-1)
    (positive : ∀x,Clique v k x → C.eval (List.ofFn x)=true)
    (negative : ∀x : Bits (row v),Colorable (n:=v) (k-1) x → C.eval (List.ofFn x)=false) :
    (q/(16*k*l^4*(Nat.log 2 q+1)^2))^l≤C.size+2 := by
  classical
  have law : ∀g∈C.gates,MonoGate g ∨ g.op=.not := by
    intro g hg
    have op:=(legal g hg).1
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op
    unfold MonoGate; tauto
  obtain ⟨idx,ltR,pause⟩:=adjacent_stable C.gates law _ R chain grow long
  let t : Fin R := ⟨idx,ltR⟩
  let h:=chain idx
  let f:=selector B ord t h
  have lo : projected f (fun _=>false)=h := by
    funext i
    by_cases act : ∃j,Corr B ord t i j
    · obtain ⟨j,hj⟩:=act
      have v := select_active (h:=h) hj
      obtain ⟨a,b,ab,loc,_⟩:=hj
      have clear : h i=false := by
        cases e : h i with
        | false => rfl
        | true =>
          rw [loc] at e
          have impossible:=bip t _ _ (ord t a b ab) e
          simp only [leftSide] at impossible
      simp [projected,f,v,clear]
    · simp [projected,f,select_inactive act]
  obtain ⟨perm,equal⟩:=sameDegree t
  have fixed : record C.gates (List.ofFn (projected f (fun _=>false))) =
     record C.gates (List.ofFn (projected f (fun _=>true))) := by
    rw [lo]
    exact pause.trans (invar _ _ perm equal)
  let low:=List.ofFn (projected f (fun _=>false))
  let high:=List.ofFn (projected f (fun _=>true))
  obtain ⟨Q,hm,sz,ev⟩:=restrictCircuit (locked C low) (locked_mono C low legal) f
  have sameSize : (locked C low).size=C.size := lock_length C.gates low
  have tags (y : Bits (row q)) :
      (Clique q k y → Q.eval (List.ofFn y)=true) ∧
      (Colorable c y → Q.eval (List.ofFn y)=false) := by
    let x:=projected f y
    have act {i j} (a : Corr B ord t i j) : x i=y j := by simp [x,projected,f,select_active a]
    have off {i} (a : ¬∃j,Corr B ord t i j) : x i=h i := by simp [x,projected,f,select_inactive a]
    obtain ⟨lb,ub⟩:=projected_bounds f y
    have eq : Q.eval (List.ofFn y)=C.eval (List.ofFn x) :=
      (ev y).trans (locked_eval C legal low _ high (by simp [low]) (by simp [high])
        (leW_ofFn _ _ _ lb) (leW_ofFn _ _ _ ub) fixed)
    rw [eq]
    constructor
    · exact fun z=>positive x (liftClique ord t (y:=y) (fun a b ab=>act ⟨a,b,ab,rfl,rfl⟩) z)
    · intro good
      have col := paintTwoShores (B t) (fun _ _ a=>ord t _ _ a) (side t) (leftSide t) cc x y (by
        intro i j ij yes
        by_cases a : ∃z,Corr B ord t (edge i j ij) z
        · obtain ⟨z,a,b,ab,loc,small⟩:=a
          have hit:=act (i:=edge i j ij) (j:=z) ⟨a,b,ab,loc,small⟩
          have iden:=edge_inj loc
          exact Or.inr ⟨a,b,ab,iden.1.symm,iden.2.symm,small ▸ hit.symm.trans yes⟩
        · exact Or.inl (bip t i j ij ((off a).symm.trans yes))) good
      obtain ⟨col,rule⟩:=col
      apply negative x
      refine ⟨fun i=>Fin.castLE room (col i),?_⟩
      intro i j ij yes e
      exact rule i j ij yes (Fin.ext (congrArg Fin.val e))
  have lower:=PEqualNP.Outside.L_clb_237 q c k l Q hl budget (by omega) hm
    (fun x hyes=>(tags x).1 ((clique_iff x).mpr hyes)) (fun x hno=>by
      obtain ⟨col,p⟩:=hno
      apply (tags x).2
      exact ⟨col,fun i j ij yes=>p i j ij ((getD_edge x i j ij).trans yes)⟩)
  omega

end PEqualNP.Outside.L_clb_465_aux.Block
