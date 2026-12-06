import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29643

private abbrev Cell := Fin 14 × Fin 34

private def enc (p : Cell) : ℕ := p.1.val * 34 + p.2.val

private def dec (v : ℕ) (hv : v < 476) : Cell :=
  (⟨v / 34, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨v % 34, Nat.mod_lt v (by omega)⟩)

private theorem enc_lt (p : Cell) : enc p < 476 := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  dsimp [enc]
  nlinarith

private theorem enc_inj : Function.Injective enc := by
  intro p q h
  dsimp [enc] at h
  have hp := p.2.isLt
  have hq := q.2.isLt
  have h1 : p.1.val = q.1.val := by omega
  have h2 : p.2.val = q.2.val := by omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private theorem enc_dec (v : ℕ) (hv : v < 476) : enc (dec v hv) = v := by
  dsimp [enc, dec]
  have := Nat.div_add_mod v 34
  omega

private theorem dec_enc (p : Cell) : dec (enc p) (enc_lt p) = p :=
  enc_inj (enc_dec (enc p) (enc_lt p))

private def eastCol (c : Fin 34) : Fin 34 :=
  ⟨(c.val + 1) % 34, Nat.mod_lt _ (by omega)⟩

private theorem eastCol_inj : Function.Injective eastCol := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  have hv : (a.val + 1) % 34 = (b.val + 1) % 34 := congrArg Fin.val h
  apply Fin.ext
  by_cases ha1 : a.val + 1 < 34
  · rw [Nat.mod_eq_of_lt ha1] at hv
    by_cases hb1 : b.val + 1 < 34
    · rw [Nat.mod_eq_of_lt hb1] at hv
      omega
    · have : b.val + 1 = 34 := by omega
      rw [this, Nat.mod_self] at hv
      omega
  · have ha2 : a.val + 1 = 34 := by omega
    rw [ha2, Nat.mod_self] at hv
    by_cases hb1 : b.val + 1 < 34
    · rw [Nat.mod_eq_of_lt hb1] at hv
      omega
    · omega

private def east (p : Cell) : Cell := (p.1, eastCol p.2)

private def outN (p : Cell) : Finset Cell :=
  insert (east p)
    ((if h : p.2.val % 2 = 0 ∧ p.1.val + 1 < 14 then {(⟨p.1.val + 1, h.2⟩, p.2)} else ∅) ∪
     (if h : p.2.val % 2 = 1 ∧ 1 ≤ p.1.val then {(⟨p.1.val - 1, by omega⟩, p.2)} else ∅))

private def supp (p : Cell) : Finset Cell := insert p (outN p)

private theorem east_mem_outN (p : Cell) : east p ∈ outN p :=
  Finset.mem_insert_self _ _

private theorem mem_supp_self (p : Cell) : p ∈ supp p :=
  Finset.mem_insert_self _ _

private theorem outN_subset_supp (p : Cell) : outN p ⊆ supp p :=
  Finset.subset_insert _ _

private def cellS : Cell := (⟨0, by omega⟩, ⟨0, by omega⟩)
private def cellT : Cell := (⟨0, by omega⟩, ⟨17, by omega⟩)

private def units (a : ℕ → Bool) : Prop := a 0 = true ∧ a 17 = false

private def rowOK (a : ℕ → Bool) (p : Cell) : Prop :=
  ∃ q ∈ outN p, a (enc q) = a (enc p)

private def models (a : ℕ → Bool) (S : Finset Cell) : Prop :=
  units a ∧ ∀ p ∈ S, rowOK a p

private def satCl (a : ℕ → Bool) (C : Finset (ℕ × Bool)) : Prop :=
  ∃ l ∈ C, a l.1 = l.2

private def entails (S : Finset Cell) (C : Finset (ℕ × Bool)) : Prop :=
  ∀ a, models a S → satCl a C

private def small (C : Finset (ℕ × Bool)) : Prop :=
  ∃ S : Finset Cell, S.card ≤ 36 ∧ entails S C

private def mdl (rd cd v : ℕ) : Bool :=
  let r := v / 34
  let c := v % 34
  if r < rd then decide (c = 0 ∨ c = 33)
  else if r = rd then decide (c ≤ cd ∨ c = 33)
  else false

private theorem mdl_enc (rd cd : ℕ) (p : Cell) :
    mdl rd cd (enc p) =
      if p.1.val < rd then decide (p.2.val = 0 ∨ p.2.val = 33)
      else if p.1.val = rd then decide (p.2.val ≤ cd ∨ p.2.val = 33)
      else false := by
  have hp2 := p.2.isLt
  have hdiv : enc p / 34 = p.1.val := by
    dsimp [enc]
    omega
  have hmod : enc p % 34 = p.2.val := by
    dsimp [enc]
    omega
  dsimp [mdl]
  rw [hdiv, hmod]

private theorem mdl_units (rd cd : ℕ) (hrd : 1 ≤ rd) : units (mdl rd cd) := by
  constructor
  · dsimp [mdl]
    have hlt : (0 : ℕ) / 34 < rd := by omega
    simp [hlt]
  · dsimp [mdl]
    have hlt : (17 : ℕ) / 34 < rd := by omega
    simp [hlt]

private theorem mdl_rowOK (rd cd : ℕ) (hrd1 : 1 ≤ rd) (hrd2 : rd + 1 < 14) (hcd : cd + 2 < 34)
    (p : Cell) (hne : p.1.val ≠ rd ∨ p.2.val ≠ cd) : rowOK (mdl rd cd) p := by
  have hr := p.1.isLt
  have hc := p.2.isLt
  by_cases hlt : p.1.val < rd
  · by_cases hc0 : p.2.val = 0
    · refine ⟨(⟨p.1.val + 1, by omega⟩, p.2), ?_, ?_⟩
      · dsimp [outN]
        apply Finset.mem_insert_of_mem
        apply Finset.mem_union_left
        have hev : p.2.val % 2 = 0 ∧ p.1.val + 1 < 14 := by omega
        simp [hev]
      · rw [mdl_enc, mdl_enc]
        by_cases hnext : p.1.val + 1 < rd
        · simp [hlt, hnext, hc0]
        · have heq : p.1.val + 1 = rd := by omega
          simp [hlt, heq, hc0]
    · by_cases hcm1 : p.2.val = 33
      · refine ⟨east p, east_mem_outN p, ?_⟩
        rw [mdl_enc, mdl_enc]
        have he : (east p).2.val = 0 := by dsimp [east, eastCol]; omega
        have hr2 : (east p).1.val = p.1.val := rfl
        simp [hr2, hlt, he, hcm1]
      · by_cases hcm2 : p.2.val = 32
        · refine ⟨(⟨p.1.val + 1, by omega⟩, p.2), ?_, ?_⟩
          · dsimp [outN]
            apply Finset.mem_insert_of_mem
            apply Finset.mem_union_left
            have hev : p.2.val % 2 = 0 ∧ p.1.val + 1 < 14 := by omega
            simp [hev]
          · rw [mdl_enc, mdl_enc]
            by_cases hnext : p.1.val + 1 < rd
            · simp [hlt, hnext, hcm2]
            · have heq : p.1.val + 1 = rd := by omega
              have hltcd2 : cd < 32 := by omega
              simp [hlt, heq, hcm2, hltcd2]
        · refine ⟨east p, east_mem_outN p, ?_⟩
          rw [mdl_enc, mdl_enc]
          have he : (east p).2.val = p.2.val + 1 := by dsimp [east, eastCol]; omega
          have hr2 : (east p).1.val = p.1.val := rfl
          have hnem1 : p.2.val + 1 ≠ 33 := by omega
          simp [hr2, hlt, he, hc0, hcm1, hnem1]
  · by_cases heq : p.1.val = rd
    · by_cases hcm1 : p.2.val = 33
      · refine ⟨east p, east_mem_outN p, ?_⟩
        rw [mdl_enc, mdl_enc]
        have he : (east p).2.val = 0 := by dsimp [east, eastCol]; omega
        have hr2 : (east p).1.val = p.1.val := rfl
        simp [hr2, heq, he, hcm1]
      · by_cases hltcd : p.2.val < cd
        · refine ⟨east p, east_mem_outN p, ?_⟩
          rw [mdl_enc, mdl_enc]
          have he : (east p).2.val = p.2.val + 1 := by dsimp [east, eastCol]; omega
          have hr2 : (east p).1.val = p.1.val := rfl
          have hle1 : p.2.val ≤ cd := by omega
          have hle2 : p.2.val + 1 ≤ cd := by omega
          simp [hr2, heq, he, hle1, hle2]
        · by_cases hcm2 : p.2.val = 32
          · refine ⟨(⟨p.1.val + 1, by omega⟩, p.2), ?_, ?_⟩
            · dsimp [outN]
              apply Finset.mem_insert_of_mem
              apply Finset.mem_union_left
              have hev : p.2.val % 2 = 0 ∧ p.1.val + 1 < 14 := by omega
              simp [hev]
            · rw [mdl_enc, mdl_enc]
              have hltcd2 : cd < 32 := by omega
              simp [heq, hcm2, hltcd2]
          · have hgtcd : cd < p.2.val := by
              cases hne with
              | inl h => exact absurd heq h
              | inr h => omega
            refine ⟨east p, east_mem_outN p, ?_⟩
            rw [mdl_enc, mdl_enc]
            have he : (east p).2.val = p.2.val + 1 := by dsimp [east, eastCol]; omega
            have hr2 : (east p).1.val = p.1.val := rfl
            have hn1 : ¬ (p.2.val ≤ cd) := by omega
            have hn2 : ¬ (p.2.val + 1 ≤ cd) := by omega
            have hnem1 : p.2.val + 1 ≠ 33 := by omega
            simp [hr2, heq, he, hn1, hn2, hcm1, hnem1]
    · refine ⟨east p, east_mem_outN p, ?_⟩
      rw [mdl_enc, mdl_enc]
      have hr2 : (east p).1.val = p.1.val := rfl
      simp [hr2, hlt, heq]

private theorem sourceModel (S : Finset Cell) (hS : S.card ≤ 36) : ∃ a, models a S := by
  let D : Finset Cell :=
    (Finset.univ.filter (fun r : Fin 14 => 1 ≤ r.val ∧ r.val + 1 < 14)) ×ˢ
    (Finset.univ.filter (fun c : Fin 34 => c.val + 2 < 34))
  have hDcard : D.card = 384 := by
    have h1 : (Finset.univ.filter (fun r : Fin 14 => 1 ≤ r.val ∧ r.val + 1 < 14)).card = 12 := by
      decide
    have h2 : (Finset.univ.filter (fun c : Fin 34 => c.val + 2 < 34)).card = 32 := by
      decide
    dsimp [D]
    rw [Finset.card_product, h1, h2]
  have hlt : S.card < D.card := by omega
  obtain ⟨d, hdD, hdS⟩ : ∃ d ∈ D, d ∉ S := by
    by_contra h
    push Not at h
    have hle := Finset.card_le_card h
    omega
  have hdspec : (1 ≤ d.1.val ∧ d.1.val + 1 < 14) ∧ d.2.val + 2 < 34 := by
    simpa [D] using hdD
  refine ⟨mdl d.1.val d.2.val, mdl_units d.1.val d.2.val hdspec.1.1, ?_⟩
  intro p hp
  have hne : p ≠ d := fun h => hdS (h ▸ hp)
  have hne2 : p.1.val ≠ d.1.val ∨ p.2.val ≠ d.2.val := by
    by_contra hc
    push Not at hc
    exact hne (Prod.ext (Fin.ext hc.1) (Fin.ext hc.2))
  exact mdl_rowOK d.1.val d.2.val hdspec.1.1 hdspec.1.2 hdspec.2 p hne2

private theorem hall_finset {α β : Type} [DecidableEq α] [DecidableEq β] [Inhabited β] :
    ∀ n (t : α → Finset β) (S : Finset α), S.card = n → (∀ U ⊆ S, U.card ≤ (U.biUnion t).card) →
      ∃ f : α → β, Set.InjOn f S ∧ ∀ x ∈ S, f x ∈ t x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t S hcard hHall
    by_cases hne : S.Nonempty
    · by_cases htight : ∃ U ⊆ S, U.Nonempty ∧ U ≠ S ∧ U.card = (U.biUnion t).card
      · obtain ⟨U, hUS, hUne, hUneS, hUeq⟩ := htight
        have hUlt : U.card < n := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUS, hUneS⟩)
        obtain ⟨f1, hf1inj, hf1mem⟩ := ih U.card hUlt t U rfl (fun W hWU => hHall W (hWU.trans hUS))
        let B := U.biUnion t
        let V := S \ U
        have hVlt : V.card < n := by
          have hsum := Finset.card_sdiff_add_card_eq_card hUS
          have hpos : 0 < U.card := hUne.card_pos
          dsimp [V]
          omega
        let t2 : α → Finset β := fun x => t x \ B
        have hHallV : ∀ W ⊆ V, W.card ≤ (W.biUnion t2).card := by
          intro W hWV
          have hdisj : Disjoint U W := by
            rw [Finset.disjoint_left]
            intro x hxU hxW
            exact (Finset.mem_sdiff.mp (hWV hxW)).2 hxU
          have hsub : U ∪ W ⊆ S := Finset.union_subset hUS (hWV.trans Finset.sdiff_subset)
          have hUW := hHall (U ∪ W) hsub
          rw [Finset.card_union_of_disjoint hdisj] at hUW
          have hbu : (U ∪ W).biUnion t ⊆ B ∪ W.biUnion t2 := by
            intro y hy
            rw [Finset.mem_biUnion] at hy
            obtain ⟨x, hx, hyx⟩ := hy
            by_cases hyB : y ∈ B
            · exact Finset.mem_union_left _ hyB
            · apply Finset.mem_union_right
              rw [Finset.mem_biUnion]
              have hxW : x ∈ W := by
                rcases Finset.mem_union.mp hx with hxU | hxW
                · exact absurd (Finset.mem_biUnion.mpr ⟨x, hxU, hyx⟩) hyB
                · exact hxW
              exact ⟨x, hxW, Finset.mem_sdiff.mpr ⟨hyx, hyB⟩⟩
          have hle := Finset.card_le_card hbu
          have hun := Finset.card_union_le B (W.biUnion t2)
          have hBeq : U.card = B.card := hUeq
          omega
        obtain ⟨f2, hf2inj, hf2mem⟩ := ih V.card hVlt t2 V rfl hHallV
        refine ⟨fun x => if x ∈ U then f1 x else f2 x, ?_, ?_⟩
        · intro x hx y hy hxy
          by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
          · simp only [hxU, hyU, ite_true] at hxy
            exact hf1inj hxU hyU hxy
          · simp only [hxU, hyU, ite_true, ite_false] at hxy
            have hyV : y ∈ V := Finset.mem_sdiff.mpr ⟨hy, hyU⟩
            have h1 : f1 x ∈ B := Finset.mem_biUnion.mpr ⟨x, hxU, hf1mem x hxU⟩
            have h2 : f2 y ∉ B := (Finset.mem_sdiff.mp (hf2mem y hyV)).2
            exact absurd (hxy ▸ h1) h2
          · simp only [hxU, hyU, ite_true, ite_false] at hxy
            have hxV : x ∈ V := Finset.mem_sdiff.mpr ⟨hx, hxU⟩
            have h1 : f1 y ∈ B := Finset.mem_biUnion.mpr ⟨y, hyU, hf1mem y hyU⟩
            have h2 : f2 x ∉ B := (Finset.mem_sdiff.mp (hf2mem x hxV)).2
            exact absurd (hxy.symm ▸ h1) h2
          · simp only [hxU, hyU, ite_false] at hxy
            exact hf2inj (Finset.mem_sdiff.mpr ⟨hx, hxU⟩) (Finset.mem_sdiff.mpr ⟨hy, hyU⟩) hxy
        · intro x hx
          by_cases hxU : x ∈ U
          · simp only [hxU, ite_true]
            exact hf1mem x hxU
          · simp only [hxU, ite_false]
            exact (Finset.mem_sdiff.mp (hf2mem x (Finset.mem_sdiff.mpr ⟨hx, hxU⟩))).1
      · push Not at htight
        obtain ⟨a, haS⟩ := hne
        have hta : 1 ≤ (t a).card := by
          have := hHall {a} (Finset.singleton_subset_iff.mpr haS)
          simpa using this
        obtain ⟨b, hba⟩ := Finset.card_pos.mp (by omega : 0 < (t a).card)
        let S' := S.erase a
        have hS'lt : S'.card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem haS
        let t' : α → Finset β := fun x => (t x).erase b
        have hHall' : ∀ U ⊆ S', U.card ≤ (U.biUnion t').card := by
          intro U hUS'
          by_cases hUne : U.Nonempty
          · have hUS : U ⊆ S := hUS'.trans (Finset.erase_subset a S)
            have hUneS : U ≠ S := fun h => (Finset.notMem_erase a S) (hUS' (h ▸ haS))
            have hle := hHall U hUS
            have hneeq := htight U hUS hUne hUneS
            have hltU : U.card < (U.biUnion t).card := Nat.lt_of_le_of_ne hle hneeq
            have hsub : (U.biUnion t).erase b ⊆ U.biUnion t' := by
              intro y hy
              obtain ⟨hyb, hyU⟩ := Finset.mem_erase.mp hy
              obtain ⟨x, hxU, hyx⟩ := Finset.mem_biUnion.mp hyU
              exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_erase.mpr ⟨hyb, hyx⟩⟩
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.pred_card_le_card_erase (s := U.biUnion t) (a := b)
            omega
          · rw [Finset.not_nonempty_iff_eq_empty.mp hUne]
            simp
        obtain ⟨f', hf'inj, hf'mem⟩ := ih S'.card hS'lt t' S' rfl hHall'
        refine ⟨Function.update f' a b, ?_, ?_⟩
        · intro x hx y hy hxy
          by_cases hxa : x = a <;> by_cases hya : y = a
          · exact hxa.trans hya.symm
          · subst hxa
            simp only [Function.update_self, Function.update_of_ne hya] at hxy
            have hyS' : y ∈ S' := Finset.mem_erase.mpr ⟨hya, hy⟩
            exact absurd hxy.symm (Finset.mem_erase.mp (hf'mem y hyS')).1
          · subst hya
            simp only [Function.update_self, Function.update_of_ne hxa] at hxy
            have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxa, hx⟩
            exact absurd hxy (Finset.mem_erase.mp (hf'mem x hxS')).1
          · simp only [Function.update_of_ne hxa, Function.update_of_ne hya] at hxy
            exact hf'inj (Finset.mem_erase.mpr ⟨hxa, hx⟩) (Finset.mem_erase.mpr ⟨hya, hy⟩) hxy
        · intro x hx
          by_cases hxa : x = a
          · subst hxa
            simpa using hba
          · simp only [Function.update_of_ne hxa]
            exact (Finset.mem_erase.mp (hf'mem x (Finset.mem_erase.mpr ⟨hxa, hx⟩))).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨fun _ => default, by simp, by simp⟩

private theorem peel_rows {α β : Type} [DecidableEq α] [DecidableEq β] [Inhabited β]
    (t : α → Finset β) (S : Finset α) (P : Finset β)
    (hne : S.Nonempty) (hS : S.card ≤ (S.biUnion t \ P).card) :
    ∃ U ⊆ S, U ≠ S ∧ ∃ f : α → β, Set.InjOn f (S \ U : Finset α) ∧
      ∀ x ∈ S \ U, f x ∈ t x \ (P ∪ U.biUnion t) := by
  let C : Finset (Finset α) := S.powerset.erase S
  have hCne : C.Nonempty := by
    refine ⟨∅, Finset.mem_erase.mpr ⟨hne.ne_empty.symm, Finset.mem_powerset.mpr (Finset.empty_subset S)⟩⟩
  let sc : Finset α → ℤ := fun U => ((U.biUnion t \ P).card : ℤ) - (U.card : ℤ)
  obtain ⟨U, hUC, hUmin⟩ := Finset.exists_min_image C sc hCne
  have hUS : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_erase.mp hUC).2
  have hUneS : U ≠ S := (Finset.mem_erase.mp hUC).1
  have hUle0 : sc U ≤ 0 := by
    have h0mem : (∅ : Finset α) ∈ C :=
      Finset.mem_erase.mpr ⟨hne.ne_empty.symm, Finset.mem_powerset.mpr (Finset.empty_subset S)⟩
    have := hUmin ∅ h0mem
    simpa [sc] using this
  let t' : α → Finset β := fun x => t x \ (P ∪ U.biUnion t)
  have hHall : ∀ W ⊆ S \ U, W.card ≤ (W.biUnion t').card := by
    intro W hW
    have hdisj : Disjoint U W := by
      rw [Finset.disjoint_left]
      intro x hxU hxW
      exact (Finset.mem_sdiff.mp (hW hxW)).2 hxU
    have hUWsub : U ∪ W ⊆ S := Finset.union_subset hUS (hW.trans Finset.sdiff_subset)
    have hscUW : sc U ≤ sc (U ∪ W) := by
      by_cases heq : U ∪ W = S
      · rw [heq]
        have : (0 : ℤ) ≤ sc S := by dsimp [sc]; omega
        omega
      · exact hUmin (U ∪ W) (Finset.mem_erase.mpr ⟨heq, Finset.mem_powerset.mpr hUWsub⟩)
    have hbu : (U ∪ W).biUnion t \ P ⊆ (U.biUnion t \ P) ∪ W.biUnion t' := by
      intro y hy
      obtain ⟨hyUW, hyP⟩ := Finset.mem_sdiff.mp hy
      by_cases hyU : y ∈ U.biUnion t
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyU, hyP⟩)
      · apply Finset.mem_union_right
        obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.mp hyUW
        have hxW : x ∈ W := by
          rcases Finset.mem_union.mp hx with hxU | hxW
          · exact absurd (Finset.mem_biUnion.mpr ⟨x, hxU, hyx⟩) hyU
          · exact hxW
        exact Finset.mem_biUnion.mpr ⟨x, hxW, Finset.mem_sdiff.mpr ⟨hyx, by simp [hyP, hyU]⟩⟩
    have hcard1 := Finset.card_le_card hbu
    have hcard2 := Finset.card_union_le (U.biUnion t \ P) (W.biUnion t')
    have hcard3 := Finset.card_union_of_disjoint hdisj
    dsimp [sc] at hscUW
    omega
  obtain ⟨f, hfinj, hfmem⟩ := hall_finset (S \ U).card t' (S \ U) rfl hHall
  exact ⟨U, hUS, hUneS, f, hfinj, hfmem⟩

private theorem repair_free :
    ∀ n (T : Finset Cell), T.card = n → ∀ a : ℕ → Bool,
      ∃ a' : ℕ → Bool, (∀ x, x ∉ T.image enc → a' x = a x) ∧ ∀ p ∈ T, rowOK a' p := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hcard a
    by_cases hesc : ∃ p ∈ T, ∃ q ∈ outN p, q ∉ T
    · obtain ⟨p, hpT, q, hqp, hqT⟩ := hesc
      let a1 := Function.update a (enc p) (a (enc q))
      let T' := T.erase p
      have hlt : T'.card < n := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hpT
      obtain ⟨a', hagree, hok⟩ := ih T'.card hlt T' rfl a1
      refine ⟨a', ?_, ?_⟩
      · intro x hx
        have hxT' : x ∉ T'.image enc := by
          intro h
          apply hx
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
          exact Finset.mem_image.mpr ⟨r, (Finset.mem_erase.mp hr).2, rfl⟩
        have hxp : x ≠ enc p := fun h => hx (Finset.mem_image.mpr ⟨p, hpT, h.symm⟩)
        rw [hagree x hxT']
        exact Function.update_of_ne hxp _ _
      · intro r hr
        by_cases hrp : r = p
        · subst r
          refine ⟨q, hqp, ?_⟩
          have hpnot : enc p ∉ T'.image enc := by
            intro h
            obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h
            exact (Finset.mem_erase.mp hu).1 (enc_inj heq)
          have hqnot : enc q ∉ T'.image enc := by
            intro h
            obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h
            exact hqT ((enc_inj heq) ▸ (Finset.mem_erase.mp hu).2)
          have hqpne : enc q ≠ enc p := fun h => hqT ((enc_inj h) ▸ hpT)
          rw [hagree (enc q) hqnot, hagree (enc p) hpnot]
          simp [a1, hqpne]
        · exact hok r (Finset.mem_erase.mpr ⟨hrp, hr⟩)
    · push Not at hesc
      refine ⟨fun x => if x ∈ T.image enc then true else a x, ?_, ?_⟩
      · intro x hx
        simp [hx]
      · intro p hp
        refine ⟨east p, east_mem_outN p, ?_⟩
        have heT : east p ∈ T := hesc p hp (east p) (east_mem_outN p)
        have h1 : enc p ∈ T.image enc := Finset.mem_image.mpr ⟨p, hp, rfl⟩
        have h2 : enc (east p) ∈ T.image enc := Finset.mem_image.mpr ⟨east p, heT, rfl⟩
        simp [h1, h2]

private theorem repair_matched :
    ∀ n (T : Finset Cell), T.card = n → ∀ (f : Cell → Cell),
      Set.InjOn f T → (∀ p ∈ T, f p ∈ supp p) → ∀ a : ℕ → Bool,
      ∃ a' : ℕ → Bool, (∀ x, x ∉ (T.image f).image enc → a' x = a x) ∧ ∀ p ∈ T, rowOK a' p := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hcard f hfinj hfmem a
    by_cases hsrc : ∃ p ∈ T, p ∉ T.image f
    · obtain ⟨p, hpT, hpnot⟩ := hsrc
      have hfpne : f p ≠ p := fun h => hpnot (Finset.mem_image.mpr ⟨p, hpT, h⟩)
      have hfpout : f p ∈ outN p := by
        rcases Finset.mem_insert.mp (hfmem p hpT) with h | h
        · exact absurd h hfpne
        · exact h
      let a1 := Function.update a (enc (f p)) (a (enc p))
      let T' := T.erase p
      have hlt : T'.card < n := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hpT
      have hfinj' : Set.InjOn f T' := hfinj.mono (by intro x hx; exact (Finset.mem_erase.mp hx).2)
      have hfmem' : ∀ q ∈ T', f q ∈ supp q := fun q hq => hfmem q (Finset.mem_erase.mp hq).2
      obtain ⟨a', hagree, hok⟩ := ih T'.card hlt T' rfl f hfinj' hfmem' a1
      refine ⟨a', ?_, ?_⟩
      · intro x hx
        have hxT' : x ∉ (T'.image f).image enc := by
          intro h
          apply hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_image.mpr ⟨f r, Finset.mem_image.mpr ⟨r, (Finset.mem_erase.mp hr).2, rfl⟩, rfl⟩
        have hxfp : x ≠ enc (f p) :=
          fun h => hx (Finset.mem_image.mpr ⟨f p, Finset.mem_image.mpr ⟨p, hpT, rfl⟩, h.symm⟩)
        rw [hagree x hxT']
        exact Function.update_of_ne hxfp _ _
      · intro r hr
        by_cases hrp : r = p
        · subst r
          refine ⟨f p, hfpout, ?_⟩
          have hpnot' : enc p ∉ (T'.image f).image enc := by
            intro h
            obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
            exact hpnot (Finset.mem_image.mpr ⟨u, (Finset.mem_erase.mp hu).2, enc_inj heq⟩)
          have hfpnot' : enc (f p) ∉ (T'.image f).image enc := by
            intro h
            obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
            have heqf : f u = f p := enc_inj heq
            exact (Finset.mem_erase.mp hu).1 (hfinj (Finset.mem_erase.mp hu).2 hpT heqf)
          have hne_enc : enc p ≠ enc (f p) := fun h => hfpne (enc_inj h).symm
          rw [hagree (enc (f p)) hfpnot', hagree (enc p) hpnot']
          simp [a1, hne_enc]
        · exact hok r (Finset.mem_erase.mpr ⟨hrp, hr⟩)
    · push Not at hsrc
      obtain ⟨a', hagree, hok⟩ := repair_free T.card T rfl a
      refine ⟨a', ?_, hok⟩
      intro x hx
      apply hagree
      intro h
      apply hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨r, hsrc r hr, rfl⟩

private theorem area_le_sq (a x y : ℕ → ℕ) :
    ∀ n : ℕ, (∀ i < n, a i > 0 → 1 ≤ x i + y i) →
      (∀ i < n, a i ≤ 2 * (∑ j ∈ Finset.range i, x j) + x i) →
      (∑ i ∈ Finset.range n, a i) ≤ (∑ i ∈ Finset.range n, (x i + y i)) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro _ _
    simp
  | succ n ih =>
    intro hpos hbd
    have hih := ih (fun i hi => hpos i (by omega)) (fun i hi => hbd i (by omega))
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hXle : (∑ j ∈ Finset.range n, x j) ≤ (∑ j ∈ Finset.range n, (x j + y j)) :=
      Finset.sum_le_sum (fun j _ => by omega)
    by_cases ha0 : a n = 0
    · rw [ha0, Nat.add_zero]
      have hle : (∑ i ∈ Finset.range n, (x i + y i)) ≤
          (∑ i ∈ Finset.range n, (x i + y i)) + (x n + y n) := by omega
      exact le_trans hih (Nat.pow_le_pow_left hle 2)
    · have h1 : 1 ≤ x n + y n := hpos n (by omega) (by omega)
      have h2 : a n ≤ 2 * (∑ j ∈ Finset.range n, x j) + x n := hbd n (by omega)
      have h3 : x n ≤ x n + y n := by omega
      nlinarith

private theorem partial_ring_bdy (A : Finset (Fin 34)) (hpos : 0 < A.card) (hlt : A.card < 34) :
    ∃ c ∈ A, eastCol c ∉ A := by
  by_contra h
  push Not at h
  obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hpos
  have hstep : ∀ d : ℕ, (⟨(c0.val + d) % 34, Nat.mod_lt _ (by omega)⟩ : Fin 34) ∈ A := by
    intro d
    induction d with
    | zero =>
      have heq0 : (⟨(c0.val + 0) % 34, Nat.mod_lt _ (by omega)⟩ : Fin 34) = c0 := by
        apply Fin.ext
        simp [Nat.mod_eq_of_lt c0.isLt]
      rw [heq0]
      exact hc0
    | succ d ih =>
      have hnxt := h _ ih
      have heq : eastCol ⟨(c0.val + d) % 34, Nat.mod_lt _ (by omega)⟩ =
          ⟨(c0.val + (d + 1)) % 34, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        dsimp [eastCol]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rwa [heq] at hnxt
  have hall : Finset.univ ⊆ A := by
    intro c _
    have hc := c.isLt
    have hc0lt := c0.isLt
    let d := (c.val + 34 - c0.val) % 34
    have heq : (⟨(c0.val + d) % 34, Nat.mod_lt _ (by omega)⟩ : Fin 34) = c := by
      apply Fin.ext
      dsimp [d]
      omega
    simpa [heq] using hstep d
  have hle := Finset.card_le_card hall
  simp at hle
  omega

private theorem half_even_card :
    (Finset.univ.filter (fun c : Fin 34 => c.val % 2 = 0)).card = 17 := by
  decide

private theorem half_odd_card :
    (Finset.univ.filter (fun c : Fin 34 => c.val % 2 = 1)).card = 17 := by
  decide

private theorem fin_sum_eq_range (f : Fin 14 → ℕ) :
    (∑ r : Fin 14, f r) = ∑ i ∈ Finset.range 14, (if h : i < 14 then f ⟨i, h⟩ else 0) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun r _ => by simp [r.isLt])

private theorem bounded_from_zero (a e o pe po : Fin 14 → ℕ) (r0 : Fin 14)
    (hsplit : ∀ r, a r = e r + o r)
    (hr0 : a r0 = 0)
    (h_e_le_o : ∀ r, e r ≤ o r + po r)
    (h_o_le_e : ∀ r, o r ≤ e r + pe r)
    (h_up : ∀ (r : Fin 14) (hr : r.val + 1 < 14), e r ≤ e ⟨r.val + 1, hr⟩ + pe ⟨r.val + 1, hr⟩)
    (h_down : ∀ (r : Fin 14) (hr : r.val + 1 < 14), o ⟨r.val + 1, hr⟩ ≤ o r + po r)
    (h_pos : ∀ r, 0 < a r → 1 ≤ pe r + po r) :
    (∑ r : Fin 14, a r) ≤ (∑ r : Fin 14, (pe r + po r)) ^ 2 := by
  have hr0lt := r0.isLt
  have h_o_r0 : o r0 = 0 := by have := hsplit r0; omega
  have h_e_r0 : e r0 = 0 := by have := hsplit r0; omega
  let aU : ℕ → ℕ := fun i => if h : r0.val + i < 14 then a ⟨r0.val + i, h⟩ else 0
  let xU : ℕ → ℕ := fun i => if h : r0.val + i < 14 then po ⟨r0.val + i, h⟩ else 0
  let yU : ℕ → ℕ := fun i => if i = 0 then 0 else if h : r0.val + i < 14 then pe ⟨r0.val + i, h⟩ else 0
  have hteleU : ∀ i (hi : r0.val + i < 14),
      o ⟨r0.val + i, hi⟩ ≤ ∑ j ∈ Finset.range i, xU j := by
    intro i
    induction i with
    | zero =>
      intro hi
      have heq0 : (⟨r0.val + 0, hi⟩ : Fin 14) = r0 := Fin.ext rfl
      rw [heq0, h_o_r0]
      exact Nat.zero_le _
    | succ i ih =>
      intro hi
      rw [Finset.sum_range_succ]
      have hstep := h_down ⟨r0.val + i, by omega⟩ hi
      have heq1 : (⟨(⟨r0.val + i, by omega⟩ : Fin 14).val + 1, hi⟩ : Fin 14) = ⟨r0.val + (i + 1), hi⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq1] at hstep
      have hih := ih (by omega)
      have hxi : xU i = po ⟨r0.val + i, by omega⟩ := by
        dsimp [xU]; split_ifs <;> omega
      omega
  have hsumU : (∑ i ∈ Finset.range (14 - r0.val), aU i) ≤
      (∑ i ∈ Finset.range (14 - r0.val), (xU i + yU i)) ^ 2 := by
    apply area_le_sq aU xU yU (14 - r0.val)
    · intro i hi hpos
      have hi' : r0.val + i < 14 := by omega
      by_cases hi0 : i = 0
      · subst hi0
        dsimp [aU] at hpos
        simp [hr0lt, hr0] at hpos
      · have ha : 0 < a ⟨r0.val + i, hi'⟩ := by simpa [aU, hi'] using hpos
        have hp := h_pos ⟨r0.val + i, hi'⟩ ha
        dsimp [xU, yU]
        simp [hi', hi0]
        omega
    · intro i hi
      have hi' : r0.val + i < 14 := by omega
      have ho := hteleU i hi'
      have he := h_e_le_o ⟨r0.val + i, hi'⟩
      have hs := hsplit ⟨r0.val + i, hi'⟩
      have haU : aU i = a ⟨r0.val + i, hi'⟩ := by dsimp [aU]; simp [hi']
      have hxU : xU i = po ⟨r0.val + i, hi'⟩ := by dsimp [xU]; simp [hi']
      rw [haU, hxU]
      omega
  let aD : ℕ → ℕ := fun i => if i ≤ r0.val then a ⟨r0.val - i, by omega⟩ else 0
  let xD : ℕ → ℕ := fun i => if i ≤ r0.val then pe ⟨r0.val - i, by omega⟩ else 0
  let yD : ℕ → ℕ := fun i => if i = 0 then 0 else if i ≤ r0.val then po ⟨r0.val - i, by omega⟩ else 0
  have hteleD : ∀ i (hi : i ≤ r0.val),
      e ⟨r0.val - i, by omega⟩ ≤ ∑ j ∈ Finset.range i, xD j := by
    intro i
    induction i with
    | zero =>
      intro hi
      have heq0 : (⟨r0.val - 0, by omega⟩ : Fin 14) = r0 := Fin.ext rfl
      rw [heq0, h_e_r0]
      exact Nat.zero_le _
    | succ i ih =>
      intro hi
      rw [Finset.sum_range_succ]
      have hstep := h_up ⟨r0.val - (i + 1), by omega⟩ (by dsimp; omega)
      have heq1 : (⟨(⟨r0.val - (i + 1), by omega⟩ : Fin 14).val + 1, by dsimp; omega⟩ : Fin 14) =
          ⟨r0.val - i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq1] at hstep
      have hih := ih (by omega)
      have hxi : xD i = pe ⟨r0.val - i, by omega⟩ := by
        dsimp [xD]; split_ifs <;> omega
      omega
  have hsumD : (∑ i ∈ Finset.range (r0.val + 1), aD i) ≤
      (∑ i ∈ Finset.range (r0.val + 1), (xD i + yD i)) ^ 2 := by
    apply area_le_sq aD xD yD (r0.val + 1)
    · intro i hi hpos
      have hi' : i ≤ r0.val := by omega
      by_cases hi0 : i = 0
      · subst hi0
        dsimp [aD] at hpos
        simp [hr0] at hpos
      · have ha : 0 < a ⟨r0.val - i, by omega⟩ := by simpa [aD, hi'] using hpos
        have hp := h_pos ⟨r0.val - i, by omega⟩ ha
        dsimp [xD, yD]
        simp [hi', hi0]
        omega
    · intro i hi
      have hi' : i ≤ r0.val := by omega
      have he := hteleD i hi'
      have ho := h_o_le_e ⟨r0.val - i, by omega⟩
      have hs := hsplit ⟨r0.val - i, by omega⟩
      have haD : aD i = a ⟨r0.val - i, by omega⟩ := by dsimp [aD]; simp [hi']
      have hxD : xD i = pe ⟨r0.val - i, by omega⟩ := by dsimp [xD]; simp [hi']
      rw [haD, hxD]
      omega
  have hS_eq : (∑ r : Fin 14, a r) =
      (∑ i ∈ Finset.range (14 - r0.val), aU i) + (∑ i ∈ Finset.range (r0.val + 1), aD i) := by
    rw [fin_sum_eq_range a]
    have hsplit_sum := Finset.sum_range_add
      (fun i => if h : i < 14 then a ⟨i, h⟩ else 0) (r0.val + 1) (14 - r0.val - 1)
    rw [show (r0.val + 1) + (14 - r0.val - 1) = 14 by omega] at hsplit_sum
    have h1 : (∑ i ∈ Finset.range (r0.val + 1), aD i) =
        ∑ j ∈ Finset.range (r0.val + 1), (if h : j < 14 then a ⟨j, h⟩ else 0) := by
      conv_rhs => rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hle : i ≤ r0.val := by omega
      have hlt : r0.val - i < 14 := by omega
      dsimp [aD]
      simp [hle, hlt]
    have h2 : (∑ i ∈ Finset.range (14 - r0.val), aU i) =
        ∑ j ∈ Finset.range (14 - r0.val - 1), (if h : r0.val + 1 + j < 14 then a ⟨r0.val + 1 + j, h⟩ else 0) := by
      have hk : 14 - r0.val = (14 - r0.val - 1) + 1 := by omega
      rw [hk, Finset.sum_range_succ']
      have ha0 : aU 0 = 0 := by dsimp [aU]; simp [hr0lt, hr0]
      rw [ha0, Nat.add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hlt1 : r0.val + (j + 1) < 14 := by omega
      have hlt2 : r0.val + 1 + j < 14 := by omega
      have hfin : (⟨r0.val + (j + 1), hlt1⟩ : Fin 14) = ⟨r0.val + 1 + j, hlt2⟩ := Fin.ext (by dsimp; omega)
      dsimp [aU]
      simp [hlt1, hlt2, hfin]
    rw [hsplit_sum, h1, h2, Nat.add_comm]
  have hB_eq : (∑ r : Fin 14, (pe r + po r)) =
      (∑ i ∈ Finset.range (14 - r0.val), (xU i + yU i)) +
      (∑ i ∈ Finset.range (r0.val + 1), (xD i + yD i)) := by
    rw [fin_sum_eq_range (fun r => pe r + po r)]
    have hk1 : 14 - r0.val = (14 - r0.val - 1) + 1 := by omega
    have hsplit_sum := Finset.sum_range_add
      (fun i => if h : i < 14 then pe ⟨i, h⟩ + po ⟨i, h⟩ else 0) (r0.val + 1) (14 - r0.val - 1)
    rw [show (r0.val + 1) + (14 - r0.val - 1) = 14 by omega] at hsplit_sum
    rw [hsplit_sum, Finset.sum_range_succ]
    conv_rhs => rw [hk1, Finset.sum_range_succ', Finset.sum_range_succ']
    have h0U : xU 0 + yU 0 = po r0 := by simp [xU, yU, hr0lt]
    have h0D : xD 0 + yD 0 = pe r0 := by simp [xD, yD]
    have htailU : (∑ j ∈ Finset.range (14 - r0.val - 1), (xU (j + 1) + yU (j + 1))) =
        ∑ j ∈ Finset.range (14 - r0.val - 1),
          (if h : r0.val + 1 + j < 14 then pe ⟨r0.val + 1 + j, h⟩ + po ⟨r0.val + 1 + j, h⟩ else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hlt1 : r0.val + (j + 1) < 14 := by omega
      have hlt2 : r0.val + 1 + j < 14 := by omega
      have hfin : (⟨r0.val + (j + 1), hlt1⟩ : Fin 14) = ⟨r0.val + 1 + j, hlt2⟩ := Fin.ext (by dsimp; omega)
      dsimp [xU, yU]
      simp [hlt1, hlt2, hfin]
      omega
    have htailD : (∑ j ∈ Finset.range r0.val, (xD (j + 1) + yD (j + 1))) =
        ∑ j ∈ Finset.range r0.val, (if h : j < 14 then pe ⟨j, h⟩ + po ⟨j, h⟩ else 0) := by
      conv_rhs => rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hle1 : j + 1 ≤ r0.val := by omega
      have heq1 : r0.val - 1 - j = r0.val - (j + 1) := by omega
      have hlt1 : r0.val - (j + 1) < 14 := by omega
      dsimp [xD, yD]
      simp [hle1, heq1, hlt1]
    rw [h0U, h0D, htailU, htailD]
    simp [hr0lt]
    omega
  rw [hS_eq, hB_eq, add_sq]
  omega

private theorem hallBound (S : Finset Cell) (hlo : 36 < S.card) (hhi : S.card ≤ 72) :
    7 ≤ (S.biUnion supp \ S).card := by
  let Bout : Finset Cell := S.biUnion supp \ S
  let A : Fin 14 → Finset (Fin 34) := fun r => Finset.univ.filter (fun c => (r, c) ∈ S)
  let U : Fin 14 → Finset (Fin 34) := fun r => Finset.univ.filter (fun c => (r, c) ∈ Bout)
  let e : Fin 14 → ℕ := fun r => ((A r).filter (fun c => c.val % 2 = 0)).card
  let o : Fin 14 → ℕ := fun r => ((A r).filter (fun c => c.val % 2 = 1)).card
  let pe : Fin 14 → ℕ := fun r => ((U r).filter (fun c => c.val % 2 = 0)).card
  let po : Fin 14 → ℕ := fun r => ((U r).filter (fun c => c.val % 2 = 1)).card
  have hA_split : ∀ r, (A r).card = e r + o r := by
    intro r
    have hdisj : Disjoint ((A r).filter (fun c => c.val % 2 = 0)) ((A r).filter (fun c => c.val % 2 = 1)) := by
      rw [Finset.disjoint_left]; intro c h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    have hun : ((A r).filter (fun c => c.val % 2 = 0)) ∪ ((A r).filter (fun c => c.val % 2 = 1)) = A r := by
      ext c; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h0 : c.val % 2 = 0
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, by omega⟩
    dsimp [e, o]
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hU_split : ∀ r, (U r).card = pe r + po r := by
    intro r
    have hdisj : Disjoint ((U r).filter (fun c => c.val % 2 = 0)) ((U r).filter (fun c => c.val % 2 = 1)) := by
      rw [Finset.disjoint_left]; intro c h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    have hun : ((U r).filter (fun c => c.val % 2 = 0)) ∪ ((U r).filter (fun c => c.val % 2 = 1)) = U r := by
      ext c; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h0 : c.val % 2 = 0
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, by omega⟩
    dsimp [pe, po]
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hS_sum : (∑ r : Fin 14, (A r).card) = S.card := by
    have hrow : ∀ r : Fin 14, (A r).card = (S.filter (fun p : Cell => p.1 = r)).card := by
      intro r
      refine Finset.card_bij (fun c _ => (r, c)) ?_ ?_ ?_
      · intro c hc; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).2, rfl⟩
      · intro c1 _ c2 _ h; exact (Prod.mk.inj h).2
      · intro p hp
        obtain ⟨hpS, hpr⟩ := Finset.mem_filter.mp hp
        refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hpr.symm rfl⟩
        show (r, p.2) ∈ S
        rwa [← hpr]
    simp_rw [hrow]
    exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  have hBout_sum : (∑ r : Fin 14, (U r).card) = Bout.card := by
    have hrow : ∀ r : Fin 14, (U r).card = (Bout.filter (fun p : Cell => p.1 = r)).card := by
      intro r
      refine Finset.card_bij (fun c _ => (r, c)) ?_ ?_ ?_
      · intro c hc; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).2, rfl⟩
      · intro c1 _ c2 _ h; exact (Prod.mk.inj h).2
      · intro p hp
        obtain ⟨hpB, hpr⟩ := Finset.mem_filter.mp hp
        refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hpr.symm rfl⟩
        show (r, p.2) ∈ Bout
        rwa [← hpr]
    simp_rw [hrow]
    exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Bout) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  have hAU_disj : ∀ r, Disjoint (A r) (U r) := by
    intro r
    rw [Finset.disjoint_left]
    intro c hcA hcU
    have h1 : (r, c) ∈ S := (Finset.mem_filter.mp hcA).2
    have h2 : (r, c) ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hcU).2).2
    exact h2 h1
  have hin_AU : ∀ p q, p ∈ S → q ∈ outN p → q.2 ∈ A q.1 ∨ q.2 ∈ U q.1 := by
    intro p q hp hq
    by_cases hqS : q ∈ S
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqS⟩)
    · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨?_, hqS⟩⟩)
      exact Finset.mem_biUnion.mpr ⟨p, hp, outN_subset_supp p hq⟩
  have h_e_le_o : ∀ r, e r ≤ o r + po r := by
    intro r
    have hsub : ((A r).filter (fun c => c.val % 2 = 0)).image eastCol ⊆
        ((A r).filter (fun c => c.val % 2 = 1)) ∪ ((U r).filter (fun c => c.val % 2 = 1)) := by
      intro c' hc'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      obtain ⟨hcA, hcev⟩ := Finset.mem_filter.mp hc
      have hcS : (r, c) ∈ S := (Finset.mem_filter.mp hcA).2
      have hodd : (eastCol c).val % 2 = 1 := by
        have hclt := c.isLt
        dsimp [eastCol]
        omega
      rcases hin_AU (r, c) (east (r, c)) hcS (east_mem_outN (r, c)) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hodd⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hodd⟩)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ eastCol_inj] at h1
    have h2 := Finset.card_union_le ((A r).filter (fun c => c.val % 2 = 1)) ((U r).filter (fun c => c.val % 2 = 1))
    dsimp [e, o, po]
    omega
  have h_o_le_e : ∀ r, o r ≤ e r + pe r := by
    intro r
    have hsub : ((A r).filter (fun c => c.val % 2 = 1)).image eastCol ⊆
        ((A r).filter (fun c => c.val % 2 = 0)) ∪ ((U r).filter (fun c => c.val % 2 = 0)) := by
      intro c' hc'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      obtain ⟨hcA, hcodd⟩ := Finset.mem_filter.mp hc
      have hcS : (r, c) ∈ S := (Finset.mem_filter.mp hcA).2
      have hev : (eastCol c).val % 2 = 0 := by
        have hclt := c.isLt
        dsimp [eastCol]
        omega
      rcases hin_AU (r, c) (east (r, c)) hcS (east_mem_outN (r, c)) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hev⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hev⟩)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ eastCol_inj] at h1
    have h2 := Finset.card_union_le ((A r).filter (fun c => c.val % 2 = 0)) ((U r).filter (fun c => c.val % 2 = 0))
    dsimp [e, o, pe]
    omega
  have h_up : ∀ (r : Fin 14) (hr : r.val + 1 < 14),
      e r ≤ e ⟨r.val + 1, hr⟩ + pe ⟨r.val + 1, hr⟩ := by
    intro r hr
    have hsub : (A r).filter (fun c => c.val % 2 = 0) ⊆
        ((A ⟨r.val + 1, hr⟩).filter (fun c => c.val % 2 = 0)) ∪
        ((U ⟨r.val + 1, hr⟩).filter (fun c => c.val % 2 = 0)) := by
      intro c hc
      obtain ⟨hcA, hcev⟩ := Finset.mem_filter.mp hc
      have hcS : (r, c) ∈ S := (Finset.mem_filter.mp hcA).2
      have hmem : ((⟨r.val + 1, hr⟩ : Fin 14), c) ∈ outN (r, c) := by
        dsimp [outN]
        apply Finset.mem_insert_of_mem
        apply Finset.mem_union_left
        have hcond : c.val % 2 = 0 ∧ r.val + 1 < 14 := ⟨hcev, hr⟩
        simp [hcond]
      rcases hin_AU (r, c) (⟨r.val + 1, hr⟩, c) hcS hmem with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hcev⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hcev⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      ((A ⟨r.val + 1, hr⟩).filter (fun c => c.val % 2 = 0))
      ((U ⟨r.val + 1, hr⟩).filter (fun c => c.val % 2 = 0))
    dsimp [e, pe]
    omega
  have h_down : ∀ (r : Fin 14) (hr : r.val + 1 < 14),
      o ⟨r.val + 1, hr⟩ ≤ o r + po r := by
    intro r hr
    have hsub : (A ⟨r.val + 1, hr⟩).filter (fun c => c.val % 2 = 1) ⊆
        ((A r).filter (fun c => c.val % 2 = 1)) ∪ ((U r).filter (fun c => c.val % 2 = 1)) := by
      intro c hc
      obtain ⟨hcA, hcodd⟩ := Finset.mem_filter.mp hc
      have hcS : (⟨r.val + 1, hr⟩, c) ∈ S := (Finset.mem_filter.mp hcA).2
      have hmem : (r, c) ∈ outN (⟨r.val + 1, hr⟩, c) := by
        dsimp [outN]
        apply Finset.mem_insert_of_mem
        apply Finset.mem_union_right
        have hcond : c.val % 2 = 1 ∧ 1 ≤ r.val + 1 := ⟨hcodd, by omega⟩
        simp [hcond]
      rcases hin_AU (⟨r.val + 1, hr⟩, c) (r, c) hcS hmem with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hcodd⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hcodd⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ((A r).filter (fun c => c.val % 2 = 1)) ((U r).filter (fun c => c.val % 2 = 1))
    dsimp [o, po]
    omega
  have h_partial : ∀ r, 0 < (A r).card → (A r).card < 34 → 1 ≤ (U r).card := by
    intro r hpos hlt
    obtain ⟨c, hcA, hce⟩ := partial_ring_bdy (A r) hpos hlt
    have hcS : (r, c) ∈ S := (Finset.mem_filter.mp hcA).2
    rcases hin_AU (r, c) (east (r, c)) hcS (east_mem_outN (r, c)) with h1 | h2
    · exact absurd h1 hce
    · exact Finset.card_pos.mpr ⟨eastCol c, h2⟩
  have h_e_le_half : ∀ r, e r + pe r ≤ 17 := by
    intro r
    have hdisj : Disjoint ((A r).filter (fun c => c.val % 2 = 0)) ((U r).filter (fun c => c.val % 2 = 0)) :=
      (hAU_disj r).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsub : ((A r).filter (fun c => c.val % 2 = 0)) ∪ ((U r).filter (fun c => c.val % 2 = 0)) ⊆
        Finset.univ.filter (fun c : Fin 34 => c.val % 2 = 0) := by
      intro c hc
      rcases Finset.mem_union.mp hc with h | h <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, half_even_card] at h1
    exact h1
  have h_o_le_half : ∀ r, o r + po r ≤ 17 := by
    intro r
    have hdisj : Disjoint ((A r).filter (fun c => c.val % 2 = 1)) ((U r).filter (fun c => c.val % 2 = 1)) :=
      (hAU_disj r).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsub : ((A r).filter (fun c => c.val % 2 = 1)) ∪ ((U r).filter (fun c => c.val % 2 = 1)) ⊆
        Finset.univ.filter (fun c : Fin 34 => c.val % 2 = 1) := by
      intro c hc
      rcases Finset.mem_union.mp hc with h | h <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, half_odd_card] at h1
    exact h1
  have hA_le_m : ∀ r, (A r).card ≤ 34 := by
    intro r
    have := Finset.card_le_univ (A r)
    simpa using this
  by_contra hlt_w2
  change ¬ (7 ≤ Bout.card) at hlt_w2
  have hBout_le : Bout.card ≤ 6 := by omega
  have hBout_pepo : (∑ r : Fin 14, (pe r + po r)) = Bout.card := by
    rw [← hBout_sum]
    exact Finset.sum_congr rfl (fun r _ => (hU_split r).symm)
  by_cases hemp : ∃ r0 : Fin 14, (A r0).card = 0
  · obtain ⟨r0, hr0⟩ := hemp
    by_cases hfull : ∃ r1 : Fin 14, (A r1).card = 34
    · obtain ⟨r1, hr1⟩ := hfull
      have h_o_r0 : o r0 = 0 := by have := hA_split r0; omega
      have h_e_r0 : e r0 = 0 := by have := hA_split r0; omega
      have h_e_r1 : e r1 = 17 := by
        have h1 := hA_split r1; have h2 := h_e_le_half r1; have h3 := h_o_le_half r1; omega
      have h_o_r1 : o r1 = 17 := by
        have h1 := hA_split r1; have h2 := h_e_le_half r1; have h3 := h_o_le_half r1; omega
      let poN : ℕ → ℕ := fun i => if h : i < 14 then po ⟨i, h⟩ else 0
      let peN : ℕ → ℕ := fun i => if h : i < 14 then pe ⟨i, h⟩ else 0
      by_cases hord : r0.val ≤ r1.val
      · have htele : ∀ d (hd : r0.val + d < 14),
            o ⟨r0.val + d, hd⟩ ≤ ∑ i ∈ Finset.range d, poN (r0.val + i) := by
          intro d
          induction d with
          | zero =>
            intro hd
            have heq0 : (⟨r0.val + 0, hd⟩ : Fin 14) = r0 := Fin.ext rfl
            rw [heq0, h_o_r0]
            exact Nat.zero_le _
          | succ d ih =>
            intro hd
            rw [Finset.sum_range_succ]
            have hstep := h_down ⟨r0.val + d, by omega⟩ hd
            have heq1 : (⟨(⟨r0.val + d, by omega⟩ : Fin 14).val + 1, hd⟩ : Fin 14) = ⟨r0.val + (d + 1), hd⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq1] at hstep
            have hih := ih (by omega)
            have hpo : poN (r0.val + d) = po ⟨r0.val + d, by omega⟩ := by dsimp [poN]; split_ifs <;> omega
            omega
        have hsum_le : (∑ i ∈ Finset.range (r1.val - r0.val), poN (r0.val + i)) ≤ Bout.card := by
          rw [← hBout_sum, fin_sum_eq_range (fun r => (U r).card)]
          have hsp1 := Finset.sum_range_add
            (fun i => if h : i < 14 then (U ⟨i, h⟩).card else 0) (r0.val + (r1.val - r0.val)) (14 - r1.val)
          rw [show r0.val + (r1.val - r0.val) + (14 - r1.val) = 14 by have := r1.isLt; omega] at hsp1
          have hsp2 := Finset.sum_range_add
            (fun i => if h : i < 14 then (U ⟨i, h⟩).card else 0) r0.val (r1.val - r0.val)
          have hstep1 : (∑ i ∈ Finset.range (r1.val - r0.val), poN (r0.val + i)) ≤
              ∑ i ∈ Finset.range (r1.val - r0.val), (if h : r0.val + i < 14 then (U ⟨r0.val + i, h⟩).card else 0) := by
            apply Finset.sum_le_sum
            intro i hi
            have hi' : r0.val + i < 14 := by have := Finset.mem_range.mp hi; have := r1.isLt; omega
            have hs := hU_split ⟨r0.val + i, hi'⟩
            dsimp [poN]
            simp [hi']
            omega
          rw [hsp1, hsp2]
          omega
        have h1 := htele (r1.val - r0.val) (by have := r1.isLt; omega)
        have heqr1 : (⟨r0.val + (r1.val - r0.val), by have := r1.isLt; omega⟩ : Fin 14) = r1 := Fin.ext (by dsimp; omega)
        rw [heqr1, h_o_r1] at h1
        omega
      · have htele : ∀ d (hd : r1.val + d < 14),
            e r1 ≤ e ⟨r1.val + d, hd⟩ + ∑ i ∈ Finset.range d, peN (r1.val + i + 1) := by
          intro d
          induction d with
          | zero =>
            intro hd
            have heq0 : (⟨r1.val + 0, hd⟩ : Fin 14) = r1 := Fin.ext rfl
            rw [heq0]
            simp
          | succ d ih =>
            intro hd
            rw [Finset.sum_range_succ]
            have hstep := h_up ⟨r1.val + d, by omega⟩ hd
            have heq1 : (⟨(⟨r1.val + d, by omega⟩ : Fin 14).val + 1, hd⟩ : Fin 14) = ⟨r1.val + (d + 1), hd⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq1] at hstep
            have hih := ih (by omega)
            have hd' : r1.val + d + 1 < 14 := by omega
            have hpe : peN (r1.val + d + 1) = pe ⟨r1.val + (d + 1), hd⟩ := by
              have hfin : (⟨r1.val + d + 1, hd'⟩ : Fin 14) = ⟨r1.val + (d + 1), hd⟩ := Fin.ext (by dsimp; omega)
              dsimp [peN]
              simp [hd', hfin]
            omega
        have hsum_le : (∑ i ∈ Finset.range (r0.val - r1.val), peN (r1.val + i + 1)) ≤ Bout.card := by
          rw [← hBout_sum, fin_sum_eq_range (fun r => (U r).card)]
          have hsp1 := Finset.sum_range_add
            (fun i => if h : i < 14 then (U ⟨i, h⟩).card else 0) ((r1.val + 1) + (r0.val - r1.val)) (14 - r0.val - 1)
          rw [show (r1.val + 1) + (r0.val - r1.val) + (14 - r0.val - 1) = 14 by have := r0.isLt; omega] at hsp1
          have hsp2 := Finset.sum_range_add
            (fun i => if h : i < 14 then (U ⟨i, h⟩).card else 0) (r1.val + 1) (r0.val - r1.val)
          have hstep1 : (∑ i ∈ Finset.range (r0.val - r1.val), peN (r1.val + i + 1)) ≤
              ∑ i ∈ Finset.range (r0.val - r1.val), (if h : (r1.val + 1) + i < 14 then (U ⟨(r1.val + 1) + i, h⟩).card else 0) := by
            apply Finset.sum_le_sum
            intro i hi
            have hi' : (r1.val + 1) + i < 14 := by have := Finset.mem_range.mp hi; have := r0.isLt; omega
            have heq : r1.val + i + 1 = (r1.val + 1) + i := by omega
            have hs := hU_split ⟨(r1.val + 1) + i, hi'⟩
            dsimp [peN]
            simp [heq, hi']
            omega
          rw [hsp1, hsp2]
          omega
        have h1 := htele (r0.val - r1.val) (by have := r0.isLt; omega)
        have heqr0 : (⟨r1.val + (r0.val - r1.val), by have := r0.isLt; omega⟩ : Fin 14) = r0 := Fin.ext (by dsimp; omega)
        rw [heqr0, h_e_r0, h_e_r1] at h1
        omega
    · push Not at hfull
      have hlt_m : ∀ r, (A r).card < 34 := fun r => Nat.lt_of_le_of_ne (hA_le_m r) (hfull r)
      have hbd := bounded_from_zero (fun r => (A r).card) e o pe po r0 hA_split hr0
        h_e_le_o h_o_le_e h_up h_down
        (fun r hpos => by have := h_partial r hpos (hlt_m r); have := hU_split r; omega)
      rw [hS_sum, hBout_pepo] at hbd
      nlinarith
  · push Not at hemp
    have hpos_all : ∀ r, 0 < (A r).card := fun r => Nat.pos_of_ne_zero (hemp r)
    by_cases hfull : ∃ r1 : Fin 14, (A r1).card = 34
    · obtain ⟨r1, hr1⟩ := hfull
      let eb' : Fin 14 → ℕ := fun r => 17 - e r - pe r
      let ob' : Fin 14 → ℕ := fun r => 17 - o r - po r
      let ac : Fin 14 → ℕ := fun r => eb' r + ob' r
      have hac_eq : ∀ r, (A r).card + (U r).card + ac r = 34 := by
        intro r
        have h1 := hA_split r
        have h2 := hU_split r
        have h3 := h_e_le_half r
        have h4 := h_o_le_half r
        dsimp [ac, eb', ob']
        omega
      have h_ac_r1 : ac r1 = 0 := by
        have h1 := hA_split r1; have h2 := h_e_le_half r1; have h3 := h_o_le_half r1
        dsimp [ac, eb', ob']; omega
      have hbd := bounded_from_zero ac ob' eb' po pe r1
        (fun r => by dsimp [ac]; omega) h_ac_r1
        (fun r => by have h1 := h_e_le_o r; have h2 := h_e_le_half r; have h3 := h_o_le_half r; dsimp [eb', ob']; omega)
        (fun r => by have h1 := h_o_le_e r; have h2 := h_e_le_half r; have h3 := h_o_le_half r; dsimp [eb', ob']; omega)
        (fun r hr => by have h1 := h_down r hr; have h2 := h_o_le_half r; have h3 := h_o_le_half ⟨r.val + 1, hr⟩; dsimp [ob']; omega)
        (fun r hr => by have h1 := h_up r hr; have h2 := h_e_le_half r; have h3 := h_e_le_half ⟨r.val + 1, hr⟩; dsimp [eb']; omega)
        (fun r hpos => by
          have hltm : (A r).card < 34 := by have := hac_eq r; omega
          have := h_partial r (hpos_all r) hltm
          have := hU_split r
          omega)
      have hBout_pope : (∑ r : Fin 14, (po r + pe r)) = Bout.card := by
        rw [← hBout_pepo]
        exact Finset.sum_congr rfl (fun r _ => Nat.add_comm _ _)
      rw [hBout_pope] at hbd
      have htot : S.card + Bout.card + (∑ r : Fin 14, ac r) = 476 := by
        rw [← hS_sum, ← hBout_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        have : (∑ r : Fin 14, ((A r).card + (U r).card + ac r)) = ∑ _r : Fin 14, 34 :=
          Finset.sum_congr rfl (fun r _ => hac_eq r)
        simpa using this
      nlinarith
    · push Not at hfull
      have hge : 14 ≤ Bout.card := by
        rw [← hBout_sum]
        have h1 : (∑ _r : Fin 14, 1) ≤ ∑ r : Fin 14, (U r).card :=
          Finset.sum_le_sum (fun r _ => h_partial r (hpos_all r) (Nat.lt_of_le_of_ne (hA_le_m r) (hfull r)))
        simpa using h1
      omega

private theorem compress (C : Finset (ℕ × Bool)) (hC : C.card ≤ 5) :
    ∀ n (S : Finset Cell), S.card = n → n ≤ 72 → entails S C →
      ∃ T : Finset Cell, T.card ≤ 36 ∧ entails T C := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hhi hEnt
    by_cases hle : S.card ≤ 36
    · exact ⟨S, hle, hEnt⟩
    · have hlo : 36 < S.card := by omega
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      let PC : Finset Cell := C.biUnion (fun l => if h : l.1 < 476 then {dec l.1 h} else ∅)
      let P : Finset Cell := insert cellS (insert cellT PC)
      have hPCcard : PC.card ≤ C.card := by
        calc PC.card ≤ ∑ l ∈ C, (if h : l.1 < 476 then ({dec l.1 h} : Finset Cell) else ∅).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _l ∈ C, 1 := Finset.sum_le_sum (fun l _ => by split_ifs <;> simp)
          _ = C.card := by simp
      have hPcard : P.card ≤ 7 := by
        have h1 := Finset.card_insert_le cellS (insert cellT PC)
        have h2 := Finset.card_insert_le cellT PC
        dsimp [P]
        omega
      have hbdy : 7 ≤ (S.biUnion supp \ S).card := hallBound S hlo (by omega)
      have hSsub : S ⊆ S.biUnion supp := fun p hp => Finset.mem_biUnion.mpr ⟨p, hp, mem_supp_self p⟩
      have hUnion : S.card + (S.biUnion supp \ S).card = (S.biUnion supp).card := by
        have := Finset.card_sdiff_add_card_eq_card hSsub
        omega
      have hSdiffP : S.card ≤ (S.biUnion supp \ P).card := by
        have h1 : (S.biUnion supp).card ≤ (S.biUnion supp \ P).card + P.card := by
          have := Finset.card_sdiff_add_card_inter (S.biUnion supp) P
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S.biUnion supp) (s₂ := P))
          omega
        omega
      obtain ⟨U, hUS, hUneS, f, hfinj, hfmem⟩ := peel_rows supp S P hne hSdiffP
      have hUlt : U.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUS, hUneS⟩)
      have hEntU : entails U C := by
        intro a haU
        have hfmem' : ∀ p ∈ S \ U, f p ∈ supp p := fun p hp => (Finset.mem_sdiff.mp (hfmem p hp)).1
        obtain ⟨a', hagree, hokT⟩ := repair_matched (S \ U).card (S \ U) rfl f hfinj hfmem' a
        have hnot_P : ∀ q ∈ P, enc q ∉ ((S \ U).image f).image enc := by
          intro q hq h
          obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          have hqfp : f p = q := enc_inj heq
          have hnot := (Finset.mem_sdiff.mp (hfmem p hp)).2
          exact hnot (Finset.mem_union_left _ (hqfp ▸ hq))
        have hnot_U : ∀ q ∈ U.biUnion supp, enc q ∉ ((S \ U).image f).image enc := by
          intro q hq h
          obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          have hqfp : f p = q := enc_inj heq
          have hnot := (Finset.mem_sdiff.mp (hfmem p hp)).2
          exact hnot (Finset.mem_union_right _ (hqfp ▸ hq))
        have hmodS : models a' S := by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · have h0 : enc cellS = 0 := rfl
            rw [← h0, hagree (enc cellS) (hnot_P cellS (Finset.mem_insert_self _ _)), h0]
            exact haU.1.1
          · have ht : enc cellT = 17 := rfl
            rw [← ht, hagree (enc cellT) (hnot_P cellT (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))), ht]
            exact haU.1.2
          · intro p hpS
            by_cases hpU : p ∈ U
            · obtain ⟨q, hqp, heq⟩ := haU.2 p hpU
              refine ⟨q, hqp, ?_⟩
              have hp1 : p ∈ U.biUnion supp := Finset.mem_biUnion.mpr ⟨p, hpU, mem_supp_self p⟩
              have hq1 : q ∈ U.biUnion supp := Finset.mem_biUnion.mpr ⟨p, hpU, outN_subset_supp p hqp⟩
              rw [hagree (enc q) (hnot_U q hq1), hagree (enc p) (hnot_U p hp1)]
              exact heq
            · exact hokT p (Finset.mem_sdiff.mpr ⟨hpS, hpU⟩)
        obtain ⟨l, hlC, hla'⟩ := hEnt a' hmodS
        refine ⟨l, hlC, ?_⟩
        by_cases hltN : l.1 < 476
        · have hmemPC : dec l.1 hltN ∈ PC :=
            Finset.mem_biUnion.mpr ⟨l, hlC, by simp [hltN]⟩
          have hmemP : dec l.1 hltN ∈ P :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmemPC)
          have hsame := hagree (enc (dec l.1 hltN)) (hnot_P _ hmemP)
          rw [enc_dec l.1 hltN] at hsame
          exact hsame.symm.trans hla'
        · have hnot : l.1 ∉ ((S \ U).image f).image enc := by
            intro h
            obtain ⟨q, _, heq⟩ := Finset.mem_image.mp h
            have := enc_lt q
            omega
          exact (hagree l.1 hnot).symm.trans hla'
      exact ih U.card hUlt U rfl (by omega) hEntU

private theorem resolve_small (C1 C2 : Finset (ℕ × Bool)) (x : ℕ)
    (h1 : small C1) (h2 : small C2)
    (hcard : (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ 5) :
    small (C1.erase (x, true) ∪ C2.erase (x, false)) := by
  obtain ⟨S1, hS1, hE1⟩ := h1
  obtain ⟨S2, hS2, hE2⟩ := h2
  let C := C1.erase (x, true) ∪ C2.erase (x, false)
  have hE12 : entails (S1 ∪ S2) C := by
    intro a ha
    have ha1 : models a S1 := ⟨ha.1, fun p hp => ha.2 p (Finset.mem_union_left _ hp)⟩
    have ha2 : models a S2 := ⟨ha.1, fun p hp => ha.2 p (Finset.mem_union_right _ hp)⟩
    cases hx : a x
    · obtain ⟨l, hl, hla⟩ := hE1 a ha1
      have hne : l ≠ (x, true) := by rintro rfl; simp [hx] at hla
      exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hl⟩), hla⟩
    · obtain ⟨l, hl, hla⟩ := hE2 a ha2
      have hne : l ≠ (x, false) := by rintro rfl; simp [hx] at hla
      exact ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hl⟩), hla⟩
  have hUcard : (S1 ∪ S2).card ≤ 72 := by
    have := Finset.card_union_le S1 S2
    omega
  exact compress C hcard (S1 ∪ S2).card (S1 ∪ S2) rfl hUcard hE12

private def ringGraph : List (List ℕ) :=
  (List.range (14 * 34)).map (fun v =>
    ((v / 34) * 34 + (v % 34 + 1) % 34) ::
      ((if (v % 34) % 2 = 0 ∧ v / 34 + 1 < 14 then [v + 34] else ([] : List ℕ)) ++
       (if (v % 34) % 2 = 1 ∧ 1 ≤ v / 34 then [v - 34] else ([] : List ℕ))))

private theorem ringGraph_len : ringGraph.length = 476 := by
  simp [ringGraph]

private theorem mem_ringGraph_iff (p : Cell) (y : ℕ) :
    y ∈ (ringGraph.getD (enc p) []).toFinset ↔ ∃ q ∈ outN p, enc q = y := by
  have hlt : enc p < 476 := enc_lt p
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  have hdiv : enc p / 34 = p.1.val := by
    dsimp [enc]
    omega
  have hmod : enc p % 34 = p.2.val := by
    dsimp [enc]
    omega
  have hget : ringGraph.getD (enc p) [] =
      (p.1.val * 34 + (p.2.val + 1) % 34) ::
        ((if p.2.val % 2 = 0 ∧ p.1.val + 1 < 14 then [enc p + 34] else []) ++
         (if p.2.val % 2 = 1 ∧ 1 ≤ p.1.val then [enc p - 34] else [])) := by
    rw [ringGraph, List.getD_eq_getElem _ _ (by simp; exact hlt), List.getElem_map, List.getElem_range, hdiv, hmod]
  rw [hget, List.mem_toFinset]
  simp only [List.mem_cons, List.mem_append]
  constructor
  · intro hy
    rcases hy with rfl | hy1 | hy2
    · exact ⟨east p, east_mem_outN p, rfl⟩
    · split_ifs at hy1 with h
      · simp only [List.mem_singleton] at hy1
        refine ⟨(⟨p.1.val + 1, h.2⟩, p.2), ?_, ?_⟩
        · dsimp [outN]
          apply Finset.mem_insert_of_mem
          apply Finset.mem_union_left
          simp [h]
        · dsimp [enc]; omega
      · simp at hy1
    · split_ifs at hy2 with h
      · simp only [List.mem_singleton] at hy2
        refine ⟨(⟨p.1.val - 1, by omega⟩, p.2), ?_, ?_⟩
        · dsimp [outN]
          apply Finset.mem_insert_of_mem
          apply Finset.mem_union_right
          simp [h]
        · dsimp [enc]
          have : (p.1.val - 1) * 34 + 34 = p.1.val * 34 := by
            have := Nat.sub_add_cancel h.2
            calc (p.1.val - 1) * 34 + 34 = (p.1.val - 1 + 1) * 34 := by ring
              _ = p.1.val * 34 := by rw [this]
          omega
      · simp at hy2
  · rintro ⟨q, hq, rfl⟩
    dsimp [outN] at hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact Or.inl rfl
    · rcases Finset.mem_union.mp hq' with h1 | h2
      · right; left
        split_ifs with h
        · simp [h] at h1
          subst h1
          simp only [List.mem_singleton]
          dsimp [enc]
          omega
        · simp [h] at h1
      · right; right
        split_ifs with h
        · simp [h] at h2
          subst h2
          simp only [List.mem_singleton]
          dsimp [enc]
          have : (p.1.val - 1) * 34 + 34 = p.1.val * 34 := by
            have := Nat.sub_add_cancel h.2
            calc (p.1.val - 1) * 34 + 34 = (p.1.val - 1 + 1) * 34 := by ring
              _ = p.1.val * 34 := by rw [this]
          omega
        · simp [h] at h2

private theorem small_base (D : Finset (ℕ × Bool))
    (hD : D ∈ (([{(0, true)}, {(17, false)}] : List (Finset (ℕ × Bool))) ++
      (List.range ringGraph.length).map (fun v => (insert (v, false) ((ringGraph.getD v []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
      (List.range ringGraph.length).map (fun v => (insert (v, true) ((ringGraph.getD v []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool))))) :
    small D := by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hD
  rcases hD with ((rfl | rfl) | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
  · refine ⟨∅, by simp, fun a ha => ⟨(0, true), by simp, ha.1.1⟩⟩
  · refine ⟨∅, by simp, fun a ha => ⟨(17, false), by simp, ha.1.2⟩⟩
  · rw [ringGraph_len] at hv
    refine ⟨{dec v hv}, by simp, ?_⟩
    intro a ha
    cases hvcol : a v
    · exact ⟨(v, false), Finset.mem_insert_self _ _, hvcol⟩
    · obtain ⟨q, hqp, hqeq⟩ := ha.2 (dec v hv) (Finset.mem_singleton_self _)
      rw [enc_dec v hv] at hqeq
      refine ⟨(enc q, true), Finset.mem_insert_of_mem ?_, hqeq.trans hvcol⟩
      apply Finset.mem_image.mpr
      have hmem := (mem_ringGraph_iff (dec v hv) (enc q)).mpr ⟨q, hqp, rfl⟩
      rw [enc_dec v hv] at hmem
      exact ⟨enc q, hmem, rfl⟩
  · rw [ringGraph_len] at hv
    refine ⟨{dec v hv}, by simp, ?_⟩
    intro a ha
    cases hvcol : a v
    · obtain ⟨q, hqp, hqeq⟩ := ha.2 (dec v hv) (Finset.mem_singleton_self _)
      rw [enc_dec v hv] at hqeq
      refine ⟨(enc q, false), Finset.mem_insert_of_mem ?_, hqeq.trans hvcol⟩
      apply Finset.mem_image.mpr
      have hmem := (mem_ringGraph_iff (dec v hv) (enc q)).mpr ⟨q, hqp, rfl⟩
      rw [enc_dec v hv] at hmem
      exact ⟨enc q, hmem, rfl⟩
    · exact ⟨(v, true), Finset.mem_insert_self _ _, hvcol⟩

private theorem not_small_empty : ¬ small ∅ := by
  rintro ⟨S, hS, hEnt⟩
  obtain ⟨a, ha⟩ := sourceModel S hS
  obtain ⟨l, hl, _⟩ := hEnt a ha
  simp at hl

end PEqualNP.Outside.L_lib_29643

theorem PEqualNP.Outside.L_lib_29643 : (
let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C
let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
¬ Der (Cls (Ring 14 34) 0 17) 5 ∅
) := by
  intro Der Cls Ring hDer
  exact PEqualNP.Outside.L_lib_29643.not_small_empty
    (hDer PEqualNP.Outside.L_lib_29643.small
      (fun D hD => PEqualNP.Outside.L_lib_29643.small_base D hD)
      (fun C1 C2 x h1 h2 _ _ _ hcard => PEqualNP.Outside.L_lib_29643.resolve_small C1 C2 x h1 h2 hcard))
