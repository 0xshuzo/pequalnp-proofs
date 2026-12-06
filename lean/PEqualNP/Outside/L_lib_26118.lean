import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold

namespace PEqualNP.Outside.L_lib_26118

def cVars (Cl : List (List ℕ)) (c : ℕ) : Finset ℕ :=
  (Finset.range (Cl.getD c []).length).image (fun p => (Cl.getD c []).getD p 0 / 2)

def varsOf (Cl : List (List ℕ)) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (cVars Cl)

def Flat (Cl : List (List ℕ)) (S : Finset ℕ) : Prop :=
  ∀ Y : Finset ℕ, Y ⊆ S → Y.card ≤ (varsOf Cl Y).card

theorem varsOf_mono (Cl : List (List ℕ)) {A B : Finset ℕ} (h : A ⊆ B) :
    varsOf Cl A ⊆ varsOf Cl B :=
  Finset.biUnion_subset_biUnion_of_subset_left (cVars Cl) h

theorem varsOf_union (Cl : List (List ℕ)) (A B : Finset ℕ) :
    varsOf Cl (A ∪ B) = varsOf Cl A ∪ varsOf Cl B :=
  Finset.union_biUnion

theorem exists_max_card (S : Finset (Finset ℕ)) (hS : S.Nonempty) :
    ∃ M ∈ S, ∀ T ∈ S, T.card ≤ M.card := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨M, hM, hmax⟩ := ih hs
      by_cases hle : M.card ≤ a.card
      · refine ⟨a, Finset.mem_insert_self a s, fun T hT => ?_⟩
        rcases Finset.mem_insert.mp hT with rfl | hTs
        · exact le_rfl
        · exact (hmax T hTs).trans hle
      · refine ⟨M, Finset.mem_insert_of_mem hM, fun T hT => ?_⟩
        rcases Finset.mem_insert.mp hT with rfl | hTs
        · omega
        · exact hmax T hTs
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun T hT => by rw [Finset.mem_singleton.mp hT]⟩

theorem varsOf_inter_subset (Cl : List (List ℕ)) (A B : Finset ℕ) :
    varsOf Cl (A ∩ B) ⊆ varsOf Cl A ∩ varsOf Cl B := by
  intro x hx
  simp only [varsOf, Finset.mem_biUnion, Finset.mem_inter] at hx ⊢
  obtain ⟨c, ⟨hcA, hcB⟩, hxc⟩ := hx
  exact ⟨⟨c, hcA, hxc⟩, ⟨c, hcB, hxc⟩⟩

theorem tight_union (Cl : List (List ℕ)) {M T1 T2 : Finset ℕ}
    (hflat : Flat Cl M) (h1 : T1 ⊆ M) (h2 : T2 ⊆ M)
    (ht1 : T1.card = (varsOf Cl T1).card) (ht2 : T2.card = (varsOf Cl T2).card) :
    (T1 ∪ T2).card = (varsOf Cl (T1 ∪ T2)).card := by
  have hu_le : (T1 ∪ T2).card ≤ (varsOf Cl (T1 ∪ T2)).card :=
    hflat (T1 ∪ T2) (Finset.union_subset h1 h2)
  have hi_le : (T1 ∩ T2).card ≤ (varsOf Cl (T1 ∩ T2)).card :=
    hflat (T1 ∩ T2) (Finset.inter_subset_left.trans h1)
  have hvi : (varsOf Cl (T1 ∩ T2)).card ≤ (varsOf Cl T1 ∩ varsOf Cl T2).card :=
    Finset.card_le_card (varsOf_inter_subset Cl T1 T2)
  have hcm := Finset.card_union_add_card_inter T1 T2
  have hcv := Finset.card_union_add_card_inter (varsOf Cl T1) (varsOf Cl T2)
  rw [← varsOf_union] at hcv
  omega

theorem extend_flat (Cl : List (List ℕ)) (k : ℕ) (X : Finset ℕ)
    (hk : ∀ S : Finset ℕ, S ⊆ Finset.range Cl.length → S.card ≤ (varsOf Cl S).card + k)
    (hXsub : X ⊆ Finset.range Cl.length) (hXflat : Flat Cl X) :
    ∃ D : Finset ℕ, D ⊆ Finset.range Cl.length ∧ D.card ≤ k ∧
      X ⊆ Finset.range Cl.length \ D ∧ Flat Cl (Finset.range Cl.length \ D) := by
  classical
  let U := Finset.range Cl.length
  let F := U.powerset.filter (fun S => X ⊆ S ∧ Flat Cl S)
  have hXmem : X ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hXsub, Finset.Subset.rfl, hXflat⟩
  obtain ⟨M, hMmem, hMmax⟩ := exists_max_card F ⟨X, hXmem⟩
  simp only [F, Finset.mem_filter, Finset.mem_powerset] at hMmem
  obtain ⟨hMsub, hXM, hMflat⟩ := hMmem
  let Ts := M.powerset.filter (fun T => T.card = (varsOf Cl T).card)
  have hEmem : (∅ : Finset ℕ) ∈ Ts := by
    simp only [Ts, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset M, by simp [varsOf]⟩
  obtain ⟨Tstar, hTmem, hTmax⟩ := exists_max_card Ts ⟨∅, hEmem⟩
  simp only [Ts, Finset.mem_filter, Finset.mem_powerset] at hTmem
  obtain ⟨hTsub, hTtight⟩ := hTmem
  let D := U \ M
  have hDsub : D ⊆ U := Finset.sdiff_subset
  have hUdiff : U \ D = M := Finset.sdiff_sdiff_eq_self hMsub
  have hDvars : ∀ c ∈ D, cVars Cl c ⊆ varsOf Cl Tstar := by
    intro c hcD
    have hcU : c ∈ U := (Finset.mem_sdiff.mp hcD).1
    have hcM : c ∉ M := (Finset.mem_sdiff.mp hcD).2
    have hnotflat : ¬ Flat Cl (insert c M) := by
      intro hfl
      have hmem : insert c M ∈ F := by
        simp only [F, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset hcU hMsub, hXM.trans (Finset.subset_insert c M), hfl⟩
      have hle := hMmax (insert c M) hmem
      rw [Finset.card_insert_of_notMem hcM] at hle
      omega
    simp only [Flat, not_forall, not_le] at hnotflat
    obtain ⟨Y, hYsub, hYlt⟩ := hnotflat
    have hcY : c ∈ Y := by
      by_contra hnc
      have hYM : Y ⊆ M := by
        intro z hz
        have := hYsub hz
        simp only [Finset.mem_insert] at this
        rcases this with rfl | hzm
        · exact absurd hz hnc
        · exact hzm
      have := hMflat Y hYM
      omega
    let Y0 := Y.erase c
    have hY0M : Y0 ⊆ M := by
      intro z hz
      have hne : z ≠ c := (Finset.mem_erase.mp hz).1
      have hzY : z ∈ Y := (Finset.mem_erase.mp hz).2
      have := hYsub hzY
      simp only [Finset.mem_insert] at this
      exact this.resolve_left hne
    have hYcard : Y.card = Y0.card + 1 := (Finset.card_erase_add_one hcY).symm
    have hY0le : Y0.card ≤ (varsOf Cl Y0).card := hMflat Y0 hY0M
    have hVsub : varsOf Cl Y0 ⊆ varsOf Cl Y := varsOf_mono Cl (Finset.erase_subset c Y)
    have hVle : (varsOf Cl Y0).card ≤ (varsOf Cl Y).card := Finset.card_le_card hVsub
    have hY0tight : Y0.card = (varsOf Cl Y0).card := by omega
    have hVeq : varsOf Cl Y0 = varsOf Cl Y :=
      Finset.eq_of_subset_of_card_le hVsub (by omega)
    have hUtight : (Tstar ∪ Y0).card = (varsOf Cl (Tstar ∪ Y0)).card :=
      tight_union Cl hMflat hTsub hY0M hTtight hY0tight
    have hUmem : Tstar ∪ Y0 ∈ Ts := by
      simp only [Ts, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset hTsub hY0M, hUtight⟩
    have hUle : (Tstar ∪ Y0).card ≤ Tstar.card := hTmax (Tstar ∪ Y0) hUmem
    have hUeq : Tstar = Tstar ∪ Y0 :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left hUle
    have hY0T : Y0 ⊆ Tstar := by
      rw [hUeq]
      exact Finset.subset_union_right
    intro x hx
    have hxY : x ∈ varsOf Cl Y := by
      simp only [varsOf, Finset.mem_biUnion]
      exact ⟨c, hcY, hx⟩
    rw [← hVeq] at hxY
    exact varsOf_mono Cl hY0T hxY
  have hWsub : Tstar ∪ D ⊆ U := Finset.union_subset (hTsub.trans hMsub) hDsub
  have hdisj : Disjoint Tstar D :=
    Finset.disjoint_left.mpr (fun z hzT hzD => (Finset.mem_sdiff.mp hzD).2 (hTsub hzT))
  have hWcard : (Tstar ∪ D).card = Tstar.card + D.card :=
    Finset.card_union_of_disjoint hdisj
  have hWvars : varsOf Cl (Tstar ∪ D) ⊆ varsOf Cl Tstar := by
    intro x hx
    simp only [varsOf, Finset.mem_biUnion, Finset.mem_union] at hx
    obtain ⟨c, hcT | hcD, hxc⟩ := hx
    · simp only [varsOf, Finset.mem_biUnion]
      exact ⟨c, hcT, hxc⟩
    · exact hDvars c hcD hxc
  have hWle := hk (Tstar ∪ D) hWsub
  have hWvle := Finset.card_le_card hWvars
  have hDcard : D.card ≤ k := by omega
  refine ⟨D, hDsub, hDcard, ?_, ?_⟩
  · rw [hUdiff]; exact hXM
  · rw [hUdiff]; exact hMflat

end PEqualNP.Outside.L_lib_26118

theorem PEqualNP.Outside.L_lib_26118 : (∀ (Cl : List (List ℕ)) (k : ℕ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let vars : Finset ℕ → Finset ℕ := fun S => S.biUnion (fun c => (Finset.range (len c)).image (fun p => lit c p / 2))
  let bad : Finset ℕ → Prop := fun X => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c ∈ X → nae A c
  (∀ X : Finset ℕ, X ⊆ Finset.range m → X.card ≤ (vars X).card + k) →
  ((∃ X : Finset ℕ, X ⊆ Finset.range m ∧ bad X ∧ ∀ Y : Finset ℕ, Y ⊆ X → Y.card ≤ (vars Y).card) ↔
   (∃ D : Finset ℕ, D ⊆ Finset.range m ∧ D.card ≤ k ∧ bad (Finset.range m \ D) ∧
      ∀ Y : Finset ℕ, Y ⊆ Finset.range m \ D → Y.card ≤ (vars Y).card))) := by
  intro Cl k m len lit nae vars bad hk
  constructor
  · rintro ⟨X, hXsub, hXbad, hXflat⟩
    obtain ⟨D, hDsub, hDcard, hXD, hDflat⟩ :=
      PEqualNP.Outside.L_lib_26118.extend_flat Cl k X hk hXsub hXflat
    refine ⟨D, hDsub, hDcard, ?_, hDflat⟩
    rintro ⟨A, hA⟩
    exact hXbad ⟨A, fun c hc => hA c (hXD hc)⟩
  · rintro ⟨D, _, _, hbad, hflat⟩
    exact ⟨Finset.range Cl.length \ D, Finset.sdiff_subset, hbad, hflat⟩
