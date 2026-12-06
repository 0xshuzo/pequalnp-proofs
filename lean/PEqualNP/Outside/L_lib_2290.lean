import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2290_aux

noncomputable section

open Finset Function

variable {A B Q : Type}

def nbr [DecidableEq A] (R : A → B → Prop) (U : Finset A) (P : Finset B) : Finset A := by
  classical
  exact U.filter (fun a => ∃ b ∈ P, R a b)

theorem memNbr [DecidableEq A] (R : A → B → Prop) (U : Finset A) (P : Finset B) (a : A) :
    a ∈ nbr R U P ↔ a ∈ U ∧ ∃ b ∈ P, R a b := by
  simp [nbr]

theorem nbrSub [DecidableEq A] (R : A → B → Prop) (U : Finset A) (P : Finset B) :
    nbr R U P ⊆ U := fun a ha => ((memNbr R U P a).mp ha).1

theorem eraseNbr [DecidableEq A] (R : A → B → Prop) (U : Finset A) (P : Finset B) (a : A) :
    nbr R (U.erase a) P = (nbr R U P).erase a := by
  ext x
  simp only [memNbr, mem_erase]
  tauto

theorem unionNbr [DecidableEq A] [DecidableEq B] (R : A → B → Prop) (U : Finset A)
    (P P' : Finset B) :
    nbr R U (P ∪ P') = nbr R U P ∪ nbr R U P' := by
  ext a
  simp [memNbr, or_and_right, exists_or, and_or_left]

theorem interNbr [DecidableEq A] [DecidableEq B] (R : A → B → Prop) (U : Finset A)
    (P P' : Finset B) :
    nbr R U (P ∩ P') ⊆ nbr R U P ∩ nbr R U P' := by
  intro a ha
  obtain ⟨ha, b, hb, hr⟩ := (memNbr R U _ a).mp ha
  exact mem_inter.mpr ⟨(memNbr R U P a).mpr ⟨ha, b, (mem_inter.mp hb).1, hr⟩,
    (memNbr R U P' a).mpr ⟨ha, b, (mem_inter.mp hb).2, hr⟩⟩

def Match (R : A → B → Prop) (U : Finset A) (T : Finset B) : Prop :=
  ∃ f : T → A, Injective f ∧ ∀ b, f b ∈ U ∧ R (f b) b.val

theorem matchIff [DecidableEq A] [DecidableEq B]
    (R : A → B → Prop) (U : Finset A) (T : Finset B) :
    Match R U T ↔ ∀ P ⊆ T, P.card ≤ (nbr R U P).card := by
  classical
  let rep (b : T) := U.filter (fun a => R a b.val)
  have hn (P : Finset T) : P.biUnion rep = nbr R U (P.map (Embedding.subtype _)) := by
    ext a
    simp only [mem_biUnion, rep, mem_filter, memNbr, mem_map, Embedding.subtype_apply]
    constructor
    · rintro ⟨b, hb, hu, hr⟩
      exact ⟨hu, b.val, ⟨b, hb, rfl⟩, hr⟩
    · rintro ⟨hu, b, ⟨b', hb', rfl⟩, hr⟩
      exact ⟨b', hb', hu, hr⟩
  have h := (Finset.all_card_le_biUnion_card_iff_existsInjective' rep).symm
  have hrep : Match R U T ↔ ∃ f : T → A, Injective f ∧ ∀ b, f b ∈ rep b := by
    simp only [Match, rep, mem_filter]
  rw [hrep, h]
  constructor
  · intro h P hp
    let P' := P.subtype (· ∈ T)
    have hmap : P'.map (Embedding.subtype _) = P := Finset.subtype_map_of_mem hp
    have hh := h P'
    rw [hn, hmap, ← card_map (Embedding.subtype (· ∈ T)), hmap] at hh
    exact hh
  · intro h P
    rw [hn, ← card_map (Embedding.subtype (· ∈ T))]
    exact h _ (fun _ hx => by obtain ⟨a, _, rfl⟩ := mem_map.mp hx; exact a.property)

def Tight [DecidableEq A] (R : A → B → Prop) (U : Finset A) (T : Finset B)
    (a : A) (P : Finset B) : Prop :=
  P ⊆ T ∧ a ∈ nbr R U P ∧ (nbr R U P).card = P.card+1

theorem tightUnion [DecidableEq A] [DecidableEq B] (R : A → B → Prop)
    (U : Finset A) (T : Finset B) (a : A) (hs : Match R (U.erase a) T)
    (P P' : Finset B) (hp : Tight R U T a P) (hq : Tight R U T a P') :
    Tight R U T a (P ∪ P') := by
  have hpu : P ∪ P' ⊆ T := union_subset hp.1 hq.1
  have hpi : P ∩ P' ⊆ T := inter_subset_left.trans hp.1
  have hHall := (matchIff R (U.erase a) T).mp hs
  have h1 := hHall _ hpu
  have h2 := (hHall _ hpi).trans (card_le_card (interNbr R (U.erase a) P P'))
  have h3 : (nbr R (U.erase a) P).card = P.card := by
    rw [eraseNbr, card_erase_of_mem hp.2.1, hp.2.2]; omega
  have h4 : (nbr R (U.erase a) P').card = P'.card := by
    rw [eraseNbr, card_erase_of_mem hq.2.1, hq.2.2]; omega
  have h5 := card_union_add_card_inter (nbr R (U.erase a) P) (nbr R (U.erase a) P')
  rw [← unionNbr, h3, h4, ← card_union_add_card_inter P P'] at h5
  have hm : a ∈ nbr R U (P ∪ P') := by rw [unionNbr]; exact mem_union_left _ hp.2.1
  rw [eraseNbr, card_erase_of_mem hm] at h1 h5
  refine ⟨hpu, hm, ?_⟩
  have hp0 : 0 < (nbr R U (P ∪ P')).card := card_pos.mpr ⟨a, hm⟩
  omega

theorem failurePair [DecidableEq A] [DecidableEq B] (R : A → B → Prop) (U : Finset A)
    (T : Finset B) {a b : A} (hab : a ≠ b)
    (ha : Match R (U.erase a) T) (hb : Match R (U.erase b) T) :
    ¬Match R ((U.erase a).erase b) T ↔ ∃ P, Tight R U T a P ∧ b ∈ nbr R U P := by
  classical
  have H₁ := (matchIff R (U.erase a) T).mp ha
  have H₂ := (matchIff R (U.erase b) T).mp hb
  rw [matchIff]
  constructor
  · intro h
    push Not at h
    obtain ⟨P, hPT, hp⟩ := h
    have h1 := H₁ P hPT
    have h2 := H₂ P hPT
    rw [eraseNbr] at h1 h2
    rw [eraseNbr, eraseNbr] at hp
    have hma : a ∈ nbr R U P := by
      by_contra hn
      rw [erase_eq_of_notMem hn] at hp
      omega
    have hmb : b ∈ nbr R U P := by
      by_contra hn
      rw [erase_eq_of_notMem (fun h => hn (mem_of_mem_erase h))] at hp
      omega
    have hmb' := mem_erase.mpr ⟨hab.symm, hmb⟩
    rw [card_erase_of_mem hmb', card_erase_of_mem hma] at hp
    rw [card_erase_of_mem hma] at h1
    have hP : 0 < P.card := by omega
    exact ⟨P, ⟨hPT, hma, by omega⟩, hmb⟩
  · rintro ⟨P, ⟨hPT, hma, hc⟩, hmb⟩ h
    have H := h P hPT
    have hm : b ∈ (nbr R U P).erase a := mem_erase.mpr ⟨hab.symm, hmb⟩
    rw [eraseNbr, eraseNbr, card_erase_of_mem hm, card_erase_of_mem hma, hc] at H
    have hpos : 0 < P.card := by
      have hn := card_pos.mpr (show ((nbr R U P).erase a).Nonempty from ⟨b, hm⟩)
      rwa [card_erase_of_mem hma, hc, Nat.add_sub_cancel] at hn
    omega

def Parallel [DecidableEq A] (R : A → B → Prop) (U : Finset A) (T : Finset B)
    (row : Q → A) (i j : Q) : Prop :=
  i = j ∨ ∃ P, Tight R U T (row i) P ∧ row j ∈ nbr R U P

theorem parallel_symm [DecidableEq A] (R : A → B → Prop) (U : Finset A) (T : Finset B)
    (row : Q → A) : ∀ {i j}, Parallel R U T row i j → Parallel R U T row j i := by
  intro i j h
  rcases h with h | ⟨P, ⟨ht, hi, hc⟩, hj⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨P, ⟨ht, hj, hc⟩, hi⟩

theorem parallel_trans [DecidableEq A] [DecidableEq B] (R : A → B → Prop)
    (U : Finset A) (T : Finset B) (row : Q → A)
    (hs : ∀ i, Match R (U.erase (row i)) T) :
    ∀ {i j k}, Parallel R U T row i j → Parallel R U T row j k → Parallel R U T row i k := by
  intro i j k hij hjk
  rcases hij with rfl | ⟨P, ⟨hp, hi, hpc⟩, hj⟩
  · exact hjk
  rcases hjk with rfl | ⟨P', hq, hk⟩
  · exact Or.inr ⟨P, ⟨hp, hi, hpc⟩, hj⟩
  have h := tightUnion R U T (row j) (hs j) P P' ⟨hp, hj, hpc⟩ hq
  refine Or.inr ⟨P ∪ P', ⟨h.1, ?_, h.2.2⟩, ?_⟩
  · rw [unionNbr]; exact mem_union_left _ hi
  · rw [unionNbr]; exact mem_union_right _ hk

theorem nonparallel [DecidableEq A] [DecidableEq B] [Fintype Q] [Nontrivial Q]
    (R : A → B → Prop) (U : Finset A) (T : Finset B) (row : Q → A)
    (hs : ∀ i, Match R (U.erase (row i)) T) (hcard : U.card = T.card + 2)
    (g : A → B) (hg : Injective g)
    (hg' : ∀ a ∈ U, (∀ i, a ≠ row i) → g a ∈ T ∧ R a (g a)) :
    ∃ i j, ¬Parallel R U T row i j := by
  classical
  by_contra! h
  obtain ⟨i, j, hij⟩ := exists_pair_ne Q
  have hP (j' : Q) : ∃ P, Tight R U T (row i) P ∧ row j' ∈ nbr R U P := by
    by_cases h' : i = j'
    · subst j'
      obtain ⟨P, hp, _⟩ := (h i j).resolve_left hij
      exact ⟨P, hp, hp.2.1⟩
    · exact (h i j').resolve_left h'
  choose P hPt hPmem using hP
  have hcomb : ∀ s : Finset Q, Tight R U T (row i) ((P i) ∪ s.biUnion P) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hPt i
    | @insert a s ha ih =>
      rw [biUnion_insert, ← union_assoc, union_comm (P i) (P a), union_assoc]
      exact tightUnion R U T (row i) (hs i) _ _ (hPt a) ih
  let J := P i ∪ Finset.univ.biUnion P
  have hJ := hcomb (Finset.univ : Finset Q)
  have hN (a : Q) : row a ∈ nbr R U J := by
    obtain ⟨ha, b, hb, hr⟩ := (memNbr R U (P a) (row a)).mp (hPmem a)
    exact (memNbr R U J _).mpr ⟨ha, b, mem_union_right _ (mem_biUnion.mpr ⟨a, mem_univ _, hb⟩), hr⟩
  have hle : (U \ nbr R U J).card ≤ (T \ J).card := by
    apply card_le_card_of_injOn g _ hg.injOn
    intro a ha
    obtain ⟨ha, hn⟩ := mem_sdiff.mp ha
    have hh := hg' a ha (fun i he => hn (he.symm ▸ hN i))
    exact mem_sdiff.mpr ⟨hh.1, fun hb => hn ((memNbr R U J a).mpr ⟨ha, g a, hb, hh.2⟩)⟩
  rw [card_sdiff_of_subset (nbrSub R U J), card_sdiff_of_subset hJ.1, hJ.2.2] at hle
  have hh := card_le_card hJ.1
  omega

theorem simultaneously (P P' : Q → Q → Prop)
    (hs : ∀ {i j}, P i j → P j i) (ht : ∀ {i j k}, P i j → P j k → P i k)
    (hs' : ∀ {i j}, P' i j → P' j i) (ht' : ∀ {i j k}, P' i j → P' j k → P' i k)
    (h₁ : ∃ i j, ¬P i j) (h₂ : ∃ i j, ¬P' i j) :
    ∃ i j, ¬P i j ∧ ¬P' i j := by
  classical
  by_contra! h
  obtain ⟨i, j, hij⟩ := h₁
  obtain ⟨l, m, hlm⟩ := h₂
  have hh := h i j hij
  have hi (k : Q) : P' i k := by
    by_cases hk : P i k
    · exact ht' hh (h j k (fun hjk => hij (ht hk (hs hjk))))
    · exact h i k hk
  exact hlm (ht' (hs' (hi l)) (hi m))

abbrev Site (n : ℕ) := Fin n × Fin n

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def Fits {n : ℕ} (E : Finset (Site n)) (σ : Perm n) := ∀ i, (i, σ i) ∈ E

def perms {n : ℕ} (E : Finset (Site n)) : Finset (Perm n) := by
  classical
  exact univ.filter (Fits E)

theorem memPerms {n : ℕ} (E : Finset (Site n)) (σ : Perm n) :
    σ ∈ perms E ↔ Fits E σ := by
  simp [perms]

def singles {n : ℕ} (E X : Finset (Site n)) := X.biUnion fun e => perms (E ∪ {e})

theorem memSingles {n : ℕ} (E X : Finset (Site n)) (σ : Perm n) :
    σ ∈ singles E X ↔ ∃ e ∈ X, Fits (E ∪ {e}) σ := by
  simp [singles, memPerms]

theorem cardSingles {n : ℕ} (E X : Finset (Site n)) (hE : perms E = ∅) :
    (singles E X).card = ∑ e ∈ X, (perms (E ∪ {e})).card := by
  change (X.biUnion (fun e => perms (E ∪ {e}))).card = _
  apply Finset.card_biUnion
  intro e he f hf hef
  apply Finset.disjoint_left.mpr
  intro σ hσ hσ'
  have hE' : Fits E σ := by
    intro i
    rcases mem_union.mp ((memPerms _ _).mp hσ i) with h | he'
    · exact h
    rcases mem_union.mp ((memPerms _ _).mp hσ' i) with h | hf'
    · exact h
    · exact (hef ((mem_singleton.mp he').symm.trans (mem_singleton.mp hf'))).elim
  have hm := (memPerms _ _).mpr hE'
  simp [hE] at hm

theorem singlesSubset {n : ℕ} (E X : Finset (Site n)) :
    singles E X ⊆ perms (E ∪ X) := by
  intro σ h
  obtain ⟨e, he, hσ⟩ := (memSingles E X σ).mp h
  apply (memPerms _ _).mpr
  intro i
  rcases mem_union.mp (hσ i) with h' | h'
  · exact mem_union_left _ h'
  · exact mem_union_right _ ((mem_singleton.mp h').symm ▸ he)

theorem excess {n : ℕ} (E X : Finset (Site n)) (hE : perms E = ∅) :
    (∑ e ∈ X, (perms (E ∪ {e})).card) < (perms (E ∪ X)).card ↔
      ∃ σ : Perm n, Fits (E ∪ X) σ ∧ σ ∉ singles E X := by
  rw [← cardSingles E X hE]
  constructor
  · intro h
    obtain ⟨σ, hσ, hσ'⟩ := exists_mem_notMem_of_card_lt_card h
    exact ⟨σ, (memPerms _ _).mp hσ, hσ'⟩
  · rintro ⟨σ, hσ, hs⟩
    apply card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨singlesSubset E X, fun h => hs (h.symm ▸ (memPerms _ _).mpr hσ)⟩

def zeros {n : ℕ} (E X : Finset (Site n)) :=
  X.filter fun e => (perms (E ∪ {e})).card = 0

def Conclusion {n : ℕ} (E X : Finset (Site n)) :=
  ∃ Y : Finset (Site n), Y ⊆ X ∧ zeros E X ⊆ Y ∧
    (Y.filter (fun e => 0 < (perms (E ∪ {e})).card)).card ≤ 2 ∧
    (∑ e ∈ Y, (perms (E ∪ {e})).card) < (perms (E ∪ Y)).card

theorem finishWith {n : ℕ} (E X L : Finset (Site n)) (hE : perms E = ∅)
    (hLX : L ⊆ X) (hL : L.card ≤ 2) (σ : Perm n)
    (hσ : Fits (E ∪ (zeros E X ∪ L)) σ) (hn : σ ∉ singles E (zeros E X ∪ L)) :
    Conclusion E X := by
  refine ⟨zeros E X ∪ L, union_subset (filter_subset _ _) hLX, subset_union_left, ?_,
    (excess _ _ hE).mpr ⟨σ, hσ, hn⟩⟩
  apply le_trans (card_le_card _) hL
  intro e he
  rcases mem_union.mp (mem_filter.mp he).1 with hb | hb
  · have hz := (mem_filter.mp hb).2
    exact False.elim ((Nat.ne_of_gt (mem_filter.mp he).2) hz)
  · exact hb

theorem deficiency {n : ℕ} (H : Finset (Site n)) (hH : ¬∃ σ : Perm n, Fits H σ) :
    ∃ S : Finset (Fin n), (nbr (fun a b => (b,a) ∈ H) univ S).card < S.card := by
  classical
  have h : ¬Match (fun a b => (b,a) ∈ H) univ (univ : Finset (Fin n)) := by
    rintro ⟨f, h₁, h₂⟩
    let F (x : Fin n) := f ⟨x, mem_univ _⟩
    have hF : Injective F := fun x y he => congrArg Subtype.val (h₁ he)
    exact hH ⟨Equiv.ofBijective F ⟨hF, Finite.surjective_of_injective hF⟩, fun i => (h₂ ⟨i, mem_univ _⟩).2⟩
  rw [matchIff] at h
  push Not at h
  obtain ⟨S, -, hS⟩ := h
  exact ⟨S, hS⟩

theorem combine {n : ℕ} (H : Finset (Site n)) (S T : Finset (Fin n))
    (i j u v a b : Fin n) (hS : S.card = T.card+1)
    (hi : i ∈ S) (hj : j ∈ S) (hu : u ∉ S) (hv : v ∈ T)
    (ha : a ∉ T) (hb : b ∉ T) (hij : i ≠ j) (hab : a ≠ b) (huv : (u,v) ∈ H)
    (hL : Match (fun x y => (x,y) ∈ H) ((S.erase i).erase j) (T.erase v))
    (hR : Match (fun y x => (x,y) ∈ H) ((Tᶜ.erase a).erase b) (Sᶜ.erase u)) :
    ∃ σ : Perm n, Fits (H ∪ {(i,a),(j,b)}) σ ∧ σ i = a ∧ σ j = b := by
  classical
  obtain ⟨fl, hfl, hl⟩ := hL
  obtain ⟨fr, hfr, hr⟩ := hR
  let SL := (S.erase i).erase j
  let TL := T.erase v
  let SR := Sᶜ.erase u
  let TR := (Tᶜ.erase a).erase b
  let f (x : TL) : SL := ⟨fl x, (hl x).1⟩
  have hf : Injective f := fun x y he => hfl (congrArg Subtype.val he)
  have hc : Nat.card SL ≤ Nat.card TL := by
    simp only [Nat.card_eq_finsetCard, SL, TL, card_erase_of_mem hi,
      card_erase_of_mem hv, card_erase_of_mem (mem_erase.mpr ⟨hij.symm, hj⟩)]
    omega
  let e : TL ≃ SL := Equiv.ofBijective f (hf.bijective_of_nat_card_le hc)
  have hs₁ : i ≠ u := fun h => hu (h ▸ hi)
  have hs₂ : j ≠ u := fun h => hu (h ▸ hj)
  let F (x : Fin n) : Fin n :=
    if hi' : x = i then a else if hj' : x = j then b else if hu' : x = u then v
    else if hx : x ∈ S then (e.symm ⟨x, mem_erase.mpr ⟨hj', mem_erase.mpr ⟨hi', hx⟩⟩⟩).val
    else fr ⟨x, mem_erase.mpr ⟨hu', mem_compl.mpr hx⟩⟩
  have Fi : F i = a := by simp [F]
  have Fj : F j = b := by simp [F, hij.symm]
  have Fu : F u = v := by simp [F, hs₁.symm, hs₂.symm]
  have FL (x) (hx : x ∈ SL) : F x = (e.symm ⟨x,hx⟩).val := by
    have h : x ≠ j ∧ x ≠ i ∧ x ∈ S := by simpa only [SL, mem_erase] using hx
    have h' : x ≠ u := fun he => hu (he ▸ h.2.2)
    simp [F, h.1, h.2.1, h.2.2, h']
  have FR (x) (hx : x ∈ SR) : F x = fr ⟨x,hx⟩ := by
    have h : x ≠ u ∧ x ∉ S := by simpa only [SR, mem_erase, mem_compl] using hx
    have h' : x ≠ i := fun he => h.2 (he.symm ▸ hi)
    have h'' : x ≠ j := fun he => h.2 (he.symm ▸ hj)
    simp [F, h.1, h.2, h', h'']
  have cls (x : Fin n) : x = i ∨ x = j ∨ x = u ∨ x ∈ SL ∨ x ∈ SR := by
    simp only [SL, SR, mem_erase, mem_compl]
    tauto
  have FL' (x) (hx : x ∈ SL) : F x ∈ TL := by rw [FL x hx]; exact (e.symm ⟨x,hx⟩).property
  have FR' (x) (hx : x ∈ SR) : F x ∈ TR := by rw [FR x hx]; exact (hr ⟨x,hx⟩).1
  have hFL (x) (hx : x ∈ SL) : F x ≠ v ∧ F x ∈ T := by
    simpa only [TL, mem_erase] using FL' x hx
  have hFR (x) (hx : x ∈ SR) : F x ≠ b ∧ F x ≠ a ∧ F x ∉ T := by
    simpa only [TR, mem_erase, mem_compl] using FR' x hx
  let tag (w : Fin n) : ℕ := if w = a then 0 else if w = b then 1 else
    if w = v then 2 else if w ∈ T then 3 else 4
  have av : a ≠ v := fun h => ha (h.symm ▸ hv)
  have bv : b ≠ v := fun h => hb (h.symm ▸ hv)
  have tFi : tag (F i) = 0 := by simp [Fi, tag]
  have tFj : tag (F j) = 1 := by simp [Fj, tag, hab.symm]
  have tFu : tag (F u) = 2 := by simp [Fu, tag, av.symm, bv.symm]
  have tFL (x) (hx : x ∈ SL) : tag (F x) = 3 := by
    obtain ⟨hy, ht⟩ := hFL x hx
    have h1 : F x ≠ a := fun h => ha (h ▸ ht)
    have h2 : F x ≠ b := fun h => hb (h ▸ ht)
    simp [tag, h1, h2, hy, ht]
  have tFR (x) (hx : x ∈ SR) : tag (F x) = 4 := by
    obtain ⟨h1, h2, ht⟩ := hFR x hx
    have h3 : F x ≠ v := fun h => ht (h.symm ▸ hv)
    simp [tag, h1, h2, ht, h3]
  have hinj : Injective F := by
    intro x y he
    rcases cls x with rfl | rfl | rfl | hxl | hxr <;>
      rcases cls y with rfl | rfl | rfl | hyl | hyr
    all_goals try rfl
    all_goals
      first
      | rw [FL _ hxl, FL _ hyl] at he
        exact congrArg Subtype.val (e.symm.injective (Subtype.ext he))
      | rw [FR _ hxr, FR _ hyr] at he
        exact congrArg Subtype.val (hfr he)
      | have htag := congrArg tag he
        simp (disch := assumption) only [tFi, tFj, tFu, tFL, tFR, Nat.reduceEqDiff] at htag
  let σ := Equiv.ofBijective F ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨σ, ?_, Fi, Fj⟩
  intro x
  change (x, F x) ∈ _
  rcases cls x with rfl | rfl | rfl | hxl | hxr
  · simp [Fi]
  · simp [Fj]
  · rw [Fu]; exact mem_union_left _ huv
  · apply mem_union_left
    rw [FL x hxl]
    have h := (hl (e.symm ⟨x,hxl⟩)).2
    have he : fl (e.symm ⟨x,hxl⟩) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x,hxl⟩)
    rwa [he] at h
  · apply mem_union_left
    rw [FR x hxr]
    exact (hr ⟨x,hxr⟩).2

theorem main {n : ℕ} (E X : Finset (Site n)) (hE : perms E = ∅)
    (σ : Perm n) (hσ : Fits (E ∪ X) σ) (hnew : σ ∉ singles E X) :
    Conclusion E X := by
  classical
  let Z := zeros E X
  let H := E ∪ Z
  by_cases hH : ∃ τ : Perm n, Fits H τ
  · obtain ⟨τ, ht⟩ := hH
    apply finishWith E X ∅ hE (empty_subset _) (by simp) τ (by simpa using ht)
    intro hn
    simp only [union_empty] at hn
    obtain ⟨e, he, hh⟩ := (memSingles E Z τ).mp hn
    have hc := (mem_filter.mp he).2
    have hp := card_pos.mpr ⟨τ, (memPerms _ _).mpr hh⟩
    omega
  obtain ⟨S, hdef⟩ := deficiency H hH
  let T := nbr (fun a b => (b,a) ∈ H) univ S
  change T.card < S.card at hdef
  have edgeH {x y : Fin n} (hx : x ∈ S) (hy : (x,y) ∈ H) : y ∈ T :=
    (memNbr _ _ _ _).mpr ⟨mem_univ _, x, hx, hy⟩
  let goodSite (e : Site n) := 0 < (perms (E ∪ {e})).card
  have singleFits (e : Site n) (he : goodSite e) : ∃ τ : Perm n, Fits (H ∪ {e}) τ := by
    obtain ⟨τ, ht⟩ := card_pos.mp he
    refine ⟨τ, fun i => ?_⟩
    rcases mem_union.mp ((memPerms _ _).mp ht i) with h | h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_right _ h
  have crosses (e : Site n) (he : goodSite e) : e.1 ∈ S ∧ e.2 ∉ T := by
    obtain ⟨τ, ht⟩ := singleFits e he
    by_contra hn
    have hc : S.card ≤ T.card := card_le_card_of_injOn τ (fun x hx => by
      rcases mem_union.mp (ht x) with h | h
      · exact edgeH hx h
      · have heq := mem_singleton.mp h
        have hx' := congrArg Prod.fst heq
        have hy : τ x = e.2 := congrArg Prod.snd heq
        rw [hy]
        by_contra hnot
        exact hn ⟨hx' ▸ hx, hnot⟩) τ.injective.injOn
    omega
  have fitElse {x : Fin n} (hx : ¬(x ∈ S ∧ σ x ∉ T)) : (x,σ x) ∈ H := by
    rcases mem_union.mp (hσ x) with ha | ha
    · exact mem_union_left _ ha
    by_cases hg : goodSite (x,σ x)
    · exact False.elim (hx (crosses _ hg))
    · have hz : (perms (E ∪ {(x, σ x)})).card = 0 := Nat.eq_zero_of_not_pos hg
      exact mem_union_right _ (mem_filter.mpr ⟨ha, hz⟩)
  let C := S.filter fun x => σ x ∉ T
  have cmem (x : C) : x.val ∈ S ∧ σ x.val ∉ T := mem_filter.mp x.property
  have csite (x : C) : (x.val, σ x.val) ∈ X ∧ goodSite (x.val, σ x.val) := by
    have hnot : (x.val, σ x.val) ∉ H := fun h => (cmem x).2 (edgeH (cmem x).1 h)
    have hX := (mem_union.mp (hσ x.val)).resolve_left (fun h => hnot (mem_union_left _ h))
    refine ⟨hX, Nat.pos_of_ne_zero (fun h => hnot ?_)⟩
    exact mem_union_right _ (mem_filter.mpr ⟨hX, h⟩)
  by_cases hsmall : C.card ≤ 2
  · let L := C.image fun x => (x, σ x)
    have hL : L ⊆ X := by
      intro e he
      obtain ⟨x, hx, rfl⟩ := mem_image.mp he
      exact (csite ⟨x, hx⟩).1
    have hfit : Fits (E ∪ (Z ∪ L)) σ := by
      intro x
      by_cases hx : x ∈ C
      · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨x, hx, rfl⟩))
      · have hn : ¬(x ∈ S ∧ σ x ∉ T) := fun h => hx (mem_filter.mpr h)
        rcases mem_union.mp (fitElse hn) with he | hz
        · exact mem_union_left _ he
        · exact mem_union_right _ (mem_union_left _ hz)
    refine finishWith E X L hE hL (card_image_le.trans hsmall) σ hfit (fun hn => hnew ?_)
    obtain ⟨e, he, hf⟩ := (memSingles _ _ _).mp hn
    exact (memSingles _ _ _).mpr ⟨e, (union_subset (filter_subset _ _) hL) he, hf⟩
  let _ : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  obtain ⟨i₀, j₀, hne⟩ := exists_pair_ne C
  let row (i : C) := i.val
  let col (i : C) := σ i.val
  have rowI : Injective row := Subtype.val_injective
  have colI : Injective col := σ.injective.comp rowI
  have sw (i : C) : ∃ τ : Perm n, τ (row i) = col i ∧
      (∀ x, x ≠ row i → (x, τ x) ∈ H) ∧ (S.erase (row i)).image τ ⊆ T := by
    obtain ⟨τ, ht⟩ := singleFits _ (csite i).2
    have ht₁ : τ (row i) = col i := by
      have hn : ¬Fits H τ := fun h => hH ⟨τ, h⟩
      unfold Fits at hn
      push Not at hn
      obtain ⟨x, hx⟩ := hn
      have he := mem_singleton.mp ((mem_union.mp (ht x)).resolve_left hx)
      have hx' : x = row i := congrArg Prod.fst he
      exact hx' ▸ congrArg Prod.snd he
    have ht₂ (x : Fin n) (hx : x ≠ row i) : (x,τ x) ∈ H :=
      (mem_union.mp (ht x)).resolve_right (fun h => hx (congrArg Prod.fst (mem_singleton.mp h)))
    refine ⟨τ, ht₁, ht₂, ?_⟩
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨hn, hs⟩ := mem_erase.mp hx
    exact edgeH hs (ht₂ x hn)
  have hST : S.card = T.card + 1 := by
    obtain ⟨τ, _, _, hs⟩ := sw i₀
    have hc := card_le_card hs
    rw [card_image_of_injective _ τ.injective, card_erase_of_mem (cmem i₀).1] at hc
    omega
  have hsur (i : C) : ∃ τ : Perm n, τ (row i) = col i ∧
      (∀ x, x ≠ row i → (x,τ x) ∈ H) ∧ (S.erase (row i)).image τ = T := by
    obtain ⟨τ, ht₁, ht₂, ht₃⟩ := sw i
    exact ⟨τ, ht₁, ht₂, eq_of_subset_of_card_le ht₃ (by
      rw [card_image_of_injective _ τ.injective, card_erase_of_mem (cmem i).1]
      omega)⟩
  have backward : ∃ u, u ∉ S ∧ σ u ∈ T := by
    by_contra! h
    have he : row j₀ ∈ S.erase (row i₀) := mem_erase.mpr ⟨rowI.ne hne.symm, (cmem j₀).1⟩
    have hc : T.card ≤ ((S.erase (row i₀)).erase (row j₀)).card := by
      apply card_le_card_of_injOn σ.symm _ σ.symm.injective.injOn
      intro v hv
      have hh : σ (σ.symm v) ∈ T := by simpa using hv
      have hvS : σ.symm v ∈ S := by
        by_contra hn
        exact h _ hn hh
      have hf (i : C) : σ.symm v ≠ row i := by
        intro he
        rw [he] at hh
        exact (cmem i).2 hh
      exact mem_erase.mpr ⟨hf j₀, mem_erase.mpr ⟨hf i₀, hvS⟩⟩
    rw [card_erase_of_mem he, card_erase_of_mem (cmem i₀).1] at hc
    have hsc : 1 < S.card := (by omega : 1 < C.card).trans_le (card_le_card (filter_subset _ _))
    omega
  obtain ⟨u, hu, hv⟩ := backward
  let v := σ u
  change v ∈ T at hv
  let U := Sᶜ
  let V := Tᶜ
  let TL := T.erase v
  let TR := U.erase u
  let RL (x y : Fin n) := (x,y) ∈ H
  let RR (y x : Fin n) := (x,y) ∈ H
  have leftOne (i : C) : Match RL (S.erase (row i)) TL := by
    obtain ⟨τ, _, ht₂, ht₃⟩ := hsur i
    refine ⟨fun y => τ.symm y.val, fun y z h => Subtype.ext (τ.symm.injective h), ?_⟩
    intro y
    have hyT : y.val ∈ T := mem_of_mem_erase y.property
    rw [← ht₃] at hyT
    obtain ⟨x, hx, he⟩ := mem_image.mp hyT
    have hq : τ.symm y.val = x := τ.symm_apply_eq.mpr he.symm
    refine ⟨?_, ?_⟩
    · change τ.symm y.val ∈ _
      rwa [hq]
    · have hh := ht₂ x (mem_erase.mp hx).1
      change (τ.symm y.val, y.val) ∈ H
      rwa [hq, ← he]
  have rightOne (i : C) : Match RR (V.erase (col i)) TR := by
    obtain ⟨τ, ht₁, ht₂, ht₃⟩ := hsur i
    refine ⟨fun x => τ x.val, fun y z h => Subtype.ext (τ.injective h), ?_⟩
    intro x
    have hx : x.val ∉ S := mem_compl.mp (mem_of_mem_erase x.property)
    have hxi : x.val ≠ row i := fun hh => hx (hh.symm ▸ (cmem i).1)
    have hy : τ x.val ∉ T := by
      intro hy
      rw [← ht₃] at hy
      obtain ⟨w, hw, he⟩ := mem_image.mp hy
      exact hx (τ.injective he ▸ mem_of_mem_erase hw)
    exact ⟨mem_erase.mpr ⟨fun h => hxi (τ.injective (h.trans ht₁.symm)), mem_compl.mpr hy⟩, ht₂ _ hxi⟩
  have leftCard : S.card = TL.card + 2 := by
    change S.card = (T.erase v).card + 2
    rw [card_erase_of_mem hv]
    have htp := card_pos.mpr ⟨v,hv⟩
    omega
  have rightCard : V.card = TR.card + 2 := by
    have hum : u ∈ U := mem_compl.mpr hu
    have huc := card_pos.mpr ⟨u,hum⟩
    change V.card = (U.erase u).card + 2
    rw [card_erase_of_mem hum]
    simp only [U, V, card_compl, Fintype.card_fin] at huc ⊢
    omega
  have leftPartial (x) (hx : x ∈ S) (hh : ∀ i, x ≠ row i) : σ x ∈ TL ∧ RL x (σ x) := by
    have ht : σ x ∈ T := by
      by_contra hn
      exact hh ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩ rfl
    have hv' : σ x ≠ v := fun h => hu (σ.injective h ▸ hx)
    exact ⟨mem_erase.mpr ⟨hv', ht⟩, fitElse (fun hn => hn.2 ht)⟩
  have rightPartial (y) (hy : y ∈ V) (hh : ∀ i, y ≠ col i) :
      σ.symm y ∈ TR ∧ RR y (σ.symm y) := by
    have hy' := mem_compl.mp hy
    have hs' : σ.symm y ∉ S := by
      intro h
      have hC : σ.symm y ∈ C := mem_filter.mpr ⟨h, by simpa⟩
      exact hh ⟨σ.symm y,hC⟩ (σ.apply_symm_apply y).symm
    have hu' : σ.symm y ≠ u := fun h => hy' ((σ.symm_apply_eq.mp h).symm ▸ hv)
    refine ⟨mem_erase.mpr ⟨hu', mem_compl.mpr hs'⟩, ?_⟩
    have hf := fitElse (x := σ.symm y) (fun hn => hs' hn.1)
    simpa [RR] using hf
  obtain ⟨i, j, hLeft, hRight⟩ := simultaneously (Parallel RL S TL row) (Parallel RR V TR col)
    (parallel_symm RL S TL row) (parallel_trans RL S TL row leftOne)
    (parallel_symm RR V TR col) (parallel_trans RR V TR col rightOne)
    (nonparallel RL S TL row leftOne leftCard σ σ.injective leftPartial)
    (nonparallel RR V TR col rightOne rightCard σ.symm σ.symm.injective rightPartial)
  have hij : i ≠ j := fun h => hLeft (Or.inl h)
  have hL : Match RL ((S.erase (row i)).erase (row j)) TL := by
    by_contra hn
    exact hLeft (Or.inr ((failurePair RL S TL (rowI.ne hij) (leftOne i) (leftOne j)).mp hn))
  have hR : Match RR ((V.erase (col i)).erase (col j)) TR := by
    by_contra hn
    exact hRight (Or.inr ((failurePair RR V TR (colI.ne hij) (rightOne i) (rightOne j)).mp hn))
  have huv : (u,v) ∈ H := fitElse (fun h => hu h.1)
  let L : Finset (Site n) := {(row i, col i), (row j, col j)}
  obtain ⟨τ, ht, ht₁, ht₂⟩ := combine H S T (row i) (row j) u v (col i) (col j) hST
    (cmem i).1 (cmem j).1 hu hv (cmem i).2 (cmem j).2 (rowI.ne hij) (colI.ne hij) huv hL hR
  have hLX : L ⊆ X := by
    intro e he
    simp only [L, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact (csite i).1
    · exact (csite j).1
  have hcL : L.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have ht' : Fits (E ∪ (Z ∪ L)) τ := by simpa only [H, L, union_assoc] using ht
  refine finishWith E X L hE hLX hcL τ ht' (fun hn => ?_)
  obtain ⟨e, _, he⟩ := (memSingles _ _ _).mp hn
  have unique (a : C) (ha : τ (row a) = col a) : (row a, col a) = e := by
    have h := he (row a)
    rw [ha] at h
    rcases mem_union.mp h with hh | hh
    · exact False.elim ((cmem a).2 (edgeH (cmem a).1 (mem_union_left _ hh)))
    · exact mem_singleton.mp hh
  exact rowI.ne hij (congrArg Prod.fst ((unique i ht₁).trans (unique j ht₂).symm))

end

end PEqualNP.Outside.L_lib_2290_aux

theorem PEqualNP.Outside.L_lib_2290 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : ℕ) (E X : Finset (Fin n × Fin n)),
  let p := fun A : Finset (Fin n × Fin n) =>
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ => ∀ i, (i, σ i) ∈ E ∪ A)).card
  let total := fun A : Finset (Fin n × Fin n) => ∑ e ∈ A, p {e}
  p ∅ = 0 → total X < p X →
  ∃ Y : Finset (Fin n × Fin n), Y ⊆ X ∧
    X.filter (fun e => p {e} = 0) ⊆ Y ∧
    (Y.filter (fun e => 0 < p {e})).card ≤ 2 ∧ total Y < p Y := by
  dsimp only
  intro n E X hE hX
  have he : (L_lib_2290_aux.perms (E ∪ ∅)).card = 0 := by
    unfold L_lib_2290_aux.perms L_lib_2290_aux.Fits
    convert hE using 1 <;> congr!
  rw [Finset.union_empty, Finset.card_eq_zero] at he
  have hx : (∑ e ∈ X, (L_lib_2290_aux.perms (E ∪ {e})).card) <
      (L_lib_2290_aux.perms (E ∪ X)).card := by
    unfold L_lib_2290_aux.perms L_lib_2290_aux.Fits
    convert hX using 1 <;> congr!
  obtain ⟨σ, hs, hn⟩ := (L_lib_2290_aux.excess E X he).mp hx
  have h := L_lib_2290_aux.main E X he σ hs hn
  unfold L_lib_2290_aux.Conclusion L_lib_2290_aux.zeros L_lib_2290_aux.perms L_lib_2290_aux.Fits at h
  convert h using 1 <;> congr!
