import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_676

abbrev Pair (α : Type*) := Finset α × Finset α

def Cross {α : Type*} (P : Set (Pair α)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ i, i ∈ p.1 → i ∈ q.2 →
    ∃ j ∈ p.1, j ∈ q.2 ∧ j ≠ i

lemma intervalInjection {α : Type*} [DecidableEq α] (s : Finset α) (P : Set (Pair α))
    (hP : ∀ p ∈ P, p.1 ⊆ s ∧ p.2 ⊆ s ∧ Disjoint p.1 p.2)
    (hcross : Cross P) :
    ∃ f : Pair α → Finset α, Set.InjOn f P ∧
      ∀ p ∈ P, p.1 ⊆ f p ∧ f p ⊆ s ∧ Disjoint (f p) p.2 := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty =>
    refine ⟨fun _ => ∅, ?_, ?_⟩
    · intro p hp q hq _
      exact Prod.ext
        ((Finset.subset_empty.mp (hP p hp).1).trans
          (Finset.subset_empty.mp (hP q hq).1).symm)
        ((Finset.subset_empty.mp (hP p hp).2.1).trans
          (Finset.subset_empty.mp (hP q hq).2.1).symm)
    · intro p hp
      exact ⟨(hP p hp).1, le_rfl, by simp⟩
  | @insert i s his ih =>
    let drop (p : Pair α) : Pair α := (p.1.erase i, p.2.erase i)
    let side (p : Pair α) : Prop :=
      i ∈ p.1 ∨ (i ∉ p.2 ∧ ∃ q ∈ P, i ∈ q.2 ∧ drop q = drop p)
    let Q (k : Bool) : Set (Pair α) := drop '' {p ∈ P | side p ↔ k = true}
    have noRight {p} (hp : p ∈ P) (hs : side p) : i ∉ p.2 :=
      hs.elim (fun hi => Finset.disjoint_left.mp (hP p hp).2.2 hi) And.left
    have noLeft {p} (hs : ¬ side p) : i ∉ p.1 := fun hi => hs (Or.inl hi)
    have noClash {p q} (hp : p ∈ P) (hq : q ∈ P) (hl : i ∈ p.1) (hr : i ∈ q.2)
        (he : drop p = drop q) : False := by
      obtain ⟨j, hjp, hjq, hji⟩ := hcross p hp q hq i hl hr
      have hjp' : j ∈ (drop q).1 := by
        rw [← he]
        exact Finset.mem_erase.mpr ⟨hji, hjp⟩
      exact Finset.disjoint_left.mp (hP q hq).2.2
        (Finset.mem_of_mem_erase hjp') hjq
    have leftAgree {p q} (hp : p ∈ P) (ht : side q)
        (he : drop p = drop q) (hi : i ∈ p.1) : i ∈ q.1 := by
      rcases ht with hiq | ⟨_, r, hr, hir, her⟩
      · exact hiq
      · exact (noClash hp hr hi hir (he.trans her.symm)).elim
    have rightAgree {p q} (hp : p ∈ P) (ht : ¬ side q)
        (he : drop p = drop q) (hi : i ∈ p.2) : i ∈ q.2 := by
      by_contra hiq
      exact ht (Or.inr ⟨hiq, p, hp, hi, he⟩)
    have restore {x y : Finset α} (he : x.erase i = y.erase i)
        (hi : i ∈ x ↔ i ∈ y) : x = y := by
      ext j
      by_cases hji : j = i
      · simpa [hji] using hi
      · simpa [Finset.mem_erase, hji] using
          (show j ∈ x.erase i ↔ j ∈ y.erase i by rw [he])
    have unique {p q} (hp : p ∈ P) (hq : q ∈ P) (hh : side p ↔ side q)
        (he : drop p = drop q) : p = q := by
      by_cases hs : side p
      · have ht := hh.mp hs
        exact Prod.ext
          (restore (congrArg Prod.fst he)
            ⟨leftAgree hp ht he, leftAgree hq hs he.symm⟩)
          (restore (congrArg Prod.snd he)
            ⟨fun h => (noRight hp hs h).elim, fun h => (noRight hq ht h).elim⟩)
      · have ht : ¬ side q := fun h => hs (hh.mpr h)
        exact Prod.ext
          (restore (congrArg Prod.fst he)
            ⟨fun h => (noLeft hs h).elim, fun h => (noLeft ht h).elim⟩)
          (restore (congrArg Prod.snd he)
            ⟨rightAgree hp ht he, rightAgree hq hs he.symm⟩)
    have inGround {x : Finset α} (hx : x ⊆ insert i s) : x.erase i ⊆ s := by
      intro j hj
      obtain ⟨hji, hjx⟩ := Finset.mem_erase.mp hj
      exact Finset.mem_insert.mp (hx hjx) |>.resolve_left hji
    have hQ (k) : ∀ p ∈ Q k, p.1 ⊆ s ∧ p.2 ⊆ s ∧ Disjoint p.1 p.2 := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨h₁, h₂, hd⟩ := hP p hp.1
      exact ⟨inGround h₁, inGround h₂,
        hd.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)⟩
    have crossQ (k) : Cross (Q k) := by
      rintro _ ⟨p, ⟨hp, hpk⟩, rfl⟩ _ ⟨q, ⟨hq, hqk⟩, rfl⟩ j hjp hjq
      obtain ⟨r, hrp, hrq, hrj⟩ := hcross p hp q hq j
        (Finset.mem_of_mem_erase hjp) (Finset.mem_of_mem_erase hjq)
      have hri : r ≠ i := by
        intro h
        subst r
        cases k with
        | false => exact noLeft (fun hs => by simpa using hpk.mp hs) hrp
        | true => exact noRight hq (hqk.mpr rfl) hrq
      exact ⟨r, Finset.mem_erase.mpr ⟨hri, hrp⟩, Finset.mem_erase.mpr ⟨hri, hrq⟩, hrj⟩
    obtain ⟨f₀, inj₀, hf₀⟩ := ih (Q false) (hQ false) (crossQ false)
    obtain ⟨f₁, inj₁, hf₁⟩ := ih (Q true) (hQ true) (crossQ true)
    have mem₀ {p} (hp : p ∈ P) (hs : ¬ side p) : drop p ∈ Q false :=
      ⟨p, ⟨hp, by simpa using hs⟩, rfl⟩
    have mem₁ {p} (hp : p ∈ P) (hs : side p) : drop p ∈ Q true :=
      ⟨p, ⟨hp, by simpa using hs⟩, rfl⟩
    have absent {t : Finset α} (ht : t ⊆ s) : i ∉ t := fun hi => his (ht hi)
    refine ⟨fun p => if side p then insert i (f₁ (drop p)) else f₀ (drop p), ?_, ?_⟩
    · intro p hp q hq he
      by_cases hs : side p <;> by_cases ht : side q
      · have hi := absent (hf₁ _ (mem₁ hp hs)).2.1
        have hj := absent (hf₁ _ (mem₁ hq ht)).2.1
        simp only [ite_eq_left hs, ite_eq_left ht] at he
        have he' := congrArg (fun t : Finset α => t.erase i) he
        change (insert i (f₁ (drop p))).erase i = (insert i (f₁ (drop q))).erase i at he'
        rw [Finset.erase_insert hi, Finset.erase_insert hj] at he'
        exact unique hp hq (iff_of_true hs ht) (inj₁ (mem₁ hp hs) (mem₁ hq ht) he')
      · simp only [ite_eq_left hs, ite_eq_right ht] at he
        exact (absent (hf₀ _ (mem₀ hq ht)).2.1) (he ▸ Finset.mem_insert_self _ _) |>.elim
      · simp only [ite_eq_right hs, ite_eq_left ht] at he
        exact (absent (hf₀ _ (mem₀ hp hs)).2.1) (he.symm ▸ Finset.mem_insert_self _ _) |>.elim
      · simp only [ite_eq_right hs, ite_eq_right ht] at he
        exact unique hp hq (iff_of_false hs ht) (inj₀ (mem₀ hp hs) (mem₀ hq ht) he)
    · intro p hp
      by_cases hs : side p
      · obtain ⟨h₁, h₂, hd⟩ := hf₁ _ (mem₁ hp hs)
        simp only [ite_eq_left hs]
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          by_cases hji : j = i
          · simp [hji]
          · exact Finset.mem_insert_of_mem (h₁ (Finset.mem_erase.mpr ⟨hji, hj⟩))
        · intro j hj
          exact (Finset.mem_insert.mp hj).elim
            (fun h => h ▸ Finset.mem_insert_self _ _) (fun h => Finset.mem_insert_of_mem (h₂ h))
        · refine Finset.disjoint_left.mpr fun j hj hjp => ?_
          have hji : j ≠ i := fun h => noRight hp hs (h ▸ hjp)
          exact Finset.disjoint_left.mp hd
            ((Finset.mem_insert.mp hj).resolve_left hji) (Finset.mem_erase.mpr ⟨hji, hjp⟩)
      · obtain ⟨h₁, h₂, hd⟩ := hf₀ _ (mem₀ hp hs)
        simp only [ite_eq_right hs]
        refine ⟨?_, fun _ hj => Finset.mem_insert_of_mem (h₂ hj), ?_⟩
        · intro j hj
          exact h₁ (Finset.mem_erase.mpr ⟨fun h => noLeft hs (h ▸ hj), hj⟩)
        · refine Finset.disjoint_left.mpr fun j hj hjp => ?_
          have hji : j ≠ i := fun h => absent h₂ (h ▸ hj)
          exact Finset.disjoint_left.mp hd hj (Finset.mem_erase.mpr ⟨hji, hjp⟩)


abbrev Marked (α : Type*) := Σ _ : Pair α, α × α

def markedPairs {α : Type*} (P : Set (Pair α)) : Set (Marked α) :=
  {p | p.1 ∈ P ∧ p.2.1 ∈ p.1.1 ∧ p.2.2 ∈ p.1.2}

structure Fits {α : Type*} [DecidableEq α] (z : Finset α) (p : Marked α) : Prop where
  outside : p.2.1 ∉ z
  inside : p.2.2 ∈ z
  left : p.1.1.erase p.2.1 ⊆ z
  right : Disjoint z (p.1.2.erase p.2.2)

lemma markedInjection {α : Type*} [Fintype α] [DecidableEq α] (P : Set (Pair α))
    (hd : ∀ p ∈ P, Disjoint p.1 p.2) (hc : Cross P) :
    ∃ z : Marked α → Finset α, Set.InjOn (fun p => (z p, p.2)) (markedPairs P) ∧
      ∀ p ∈ markedPairs P, Fits (z p) p := by
  classical
  let trim (p : Marked α) : Pair α := (p.1.1.erase p.2.1, p.1.2.erase p.2.2)
  let E (a b : α) : Set (Pair α) :=
    trim '' {p ∈ markedPairs P | p.2 = (a, b)}
  have disj {p : Marked α} (hp : p ∈ markedPairs P) : Disjoint p.1.1 p.1.2 :=
    hd p.1 hp.1
  have swapLeft {p : Marked α} (hp : p ∈ markedPairs P) : p.2.2 ∉ p.1.1 :=
    fun h => Finset.disjoint_left.mp (disj hp) h hp.2.2
  have swapRight {p : Marked α} (hp : p ∈ markedPairs P) : p.2.1 ∉ p.1.2 :=
    Finset.disjoint_left.mp (disj hp) hp.2.1
  have hE (a b) : ∀ u ∈ E a b,
      u.1 ⊆ (Finset.univ.erase a).erase b ∧
      u.2 ⊆ (Finset.univ.erase a).erase b ∧ Disjoint u.1 u.2 := by
    rintro _ ⟨p, ⟨hp, hmarks⟩, rfl⟩
    have ha : p.2.1 = a := congrArg Prod.fst hmarks
    have hb : p.2.2 = b := congrArg Prod.snd hmarks
    refine ⟨?_, ?_, (disj hp).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)⟩
    · intro i hi
      obtain ⟨hia, hix⟩ := Finset.mem_erase.mp hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => swapLeft hp ((h.trans hb.symm) ▸ hix), hia ∘ (·.trans ha.symm)⟩
    · intro i hi
      obtain ⟨hib, hic⟩ := Finset.mem_erase.mp hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨hib ∘ (·.trans hb.symm), fun h => swapRight hp ((h.trans ha.symm) ▸ hic)⟩
  have crossE (a b) : Cross (E a b) := by
    rintro _ ⟨p, ⟨hp, hpa⟩, rfl⟩ _ ⟨q, ⟨hq, hqa⟩, rfl⟩ i hi hj
    have hmarks : p.2 = q.2 := hpa.trans hqa.symm
    obtain ⟨j, hja, hjb, hji⟩ := hc p.1 hp.1 q.1 hq.1 i
      (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj)
    have hja' : j ≠ p.2.1 := fun h =>
      swapRight hq ((h.trans (congrArg Prod.fst hmarks)) ▸ hjb)
    have hjb' : j ≠ q.2.2 := fun h =>
      swapLeft hp ((h.trans (congrArg Prod.snd hmarks).symm) ▸ hja)
    exact ⟨j, Finset.mem_erase.mpr ⟨hja', hja⟩, Finset.mem_erase.mpr ⟨hjb', hjb⟩, hji⟩
  choose f hf hfit using fun a b =>
    intervalInjection ((Finset.univ.erase a).erase b) (E a b) (hE a b) (crossE a b)
  have memE {p : Marked α} (hp : p ∈ markedPairs P) : trim p ∈ E p.2.1 p.2.2 :=
    ⟨p, ⟨hp, rfl⟩, rfl⟩
  let rep (p : Marked α) := f p.2.1 p.2.2 (trim p)
  have ground {p} (hp : p ∈ markedPairs P) :
      rep p ⊆ (Finset.univ.erase p.2.1).erase p.2.2 := (hfit _ _ _ (memE hp)).2.1
  have markOutside {p} (hp : p ∈ markedPairs P) : p.2.2 ∉ rep p :=
    fun h => (Finset.mem_erase.mp (ground hp h)).1 rfl
  refine ⟨fun p => insert p.2.2 (rep p), ?_, ?_⟩
  · rintro ⟨x, a, b⟩ hp ⟨y, a', b'⟩ hq h
    have he : (a, b) = (a', b') := congrArg Prod.snd h
    cases Prod.mk.inj he with
    | intro ea eb =>
      subst a'
      subst b'
      have he' := congrArg (fun v => v.1.erase b) h
      change (insert b (rep ⟨x, a, b⟩)).erase b = (insert b (rep ⟨y, a, b⟩)).erase b at he'
      rw [Finset.erase_insert (markOutside hp), Finset.erase_insert (markOutside hq)] at he'
      have htrim := hf a b (memE hp) (memE hq) he'
      obtain ⟨_, hax, hbx⟩ := hp
      obtain ⟨_, hay, hby⟩ := hq
      have hxy : x = y := Prod.ext
        ((Finset.insert_erase hax).symm.trans
          ((congrArg (insert a) (congrArg Prod.fst htrim)).trans (Finset.insert_erase hay)))
        ((Finset.insert_erase hbx).symm.trans
          ((congrArg (insert b) (congrArg Prod.snd htrim)).trans (Finset.insert_erase hby)))
      subst y
      rfl
  · intro p hp
    obtain ⟨hl, hg, hr⟩ := hfit _ _ _ (memE hp)
    refine ⟨?_, Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro h
      rcases Finset.mem_insert.mp h with he | he
      · exact swapLeft hp (he ▸ hp.2.1)
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hg he))).1 rfl
    · exact fun _ hi => Finset.mem_insert_of_mem (hl hi)
    · refine Finset.disjoint_left.mpr fun i hz hi => ?_
      rcases Finset.mem_insert.mp hz with he | he
      · exact (Finset.mem_erase.mp hi).1 he
      · exact Finset.disjoint_left.mp hr he hi


lemma countByLabels {ι α : Type*} [DecidableEq α] (T : Finset ι) (s : Finset α)
    (label slot : ι → α) (k : ℕ)
    (hlabel : ∀ p ∈ T, label p ∈ s)
    (hinj : Set.InjOn (fun p => (label p, slot p)) (T : Set ι))
    (hslot : ∀ p ∈ T, ∃ t : Finset α, t.card ≤ k ∧
      ∀ q ∈ T, label q = label p → slot q ∈ t) : T.card ≤ s.card * k := by
  classical
  calc
    T.card = ∑ a ∈ s, (T.filter fun p => label p = a).card :=
      Finset.card_eq_sum_card_fiberwise hlabel
    _ ≤ ∑ _a ∈ s, k := by
      apply Finset.sum_le_sum
      intro a _
      by_cases hn : (T.filter fun p => label p = a).Nonempty
      · obtain ⟨p, hp⟩ := hn
        obtain ⟨hpT, hpa⟩ := Finset.mem_filter.mp hp
        obtain ⟨t, htk, hqt⟩ := hslot p hpT
        refine le_trans (Finset.card_le_card_of_injOn slot ?_ ?_) htk
        · intro q hq
          obtain ⟨hqT, hqa⟩ := Finset.mem_filter.mp hq
          exact hqt q hqT (hqa.trans hpa.symm)
        · intro q hq r hr he
          obtain ⟨hqT, hqa⟩ := Finset.mem_filter.mp hq
          obtain ⟨hrT, hra⟩ := Finset.mem_filter.mp hr
          exact hinj hqT hrT (Prod.ext (hqa.trans hra.symm) he)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
        exact Nat.zero_le _
    _ = s.card * k := by simp

lemma markedCapacity {α : Type*} [Fintype α] [DecidableEq α] (P : Set (Pair α))
    (hd : ∀ p ∈ P, Disjoint p.1 p.2) (hc : Cross P)
    (T : Finset (Marked α)) (z : Finset α) (l m : ℕ)
    (hT : ∀ p ∈ T, p ∈ markedPairs P)
    (hcard : ∀ p ∈ P, p.1.card = l ∧ p.2.card = m)
    (hfit : ∀ p ∈ T, Fits z p)
    (hinj : Set.InjOn (fun p : Marked α => p.2) (T : Set (Marked α))) :
    T.card ≤ min ((z.card - (l - 1)) * zᶜ.card) ((zᶜ.card - (m - 1)) * z.card) := by
  have swapLeft {p : Marked α} (hp : p ∈ T) : p.2.2 ∉ p.1.1 := by
    have h := hT p hp
    exact Finset.disjoint_left.mp (hd _ h.1).symm h.2.2
  have swapRight {p : Marked α} (hp : p ∈ T) : p.2.1 ∉ p.1.2 := by
    have h := hT p hp
    exact Finset.disjoint_left.mp (hd _ h.1) h.2.1
  have crossHit {p q : Marked α} (hp : p ∈ T) (hq : q ∈ T)
      (i : α) (hi₁ : i ∈ p.1.1) (hi₂ : i ∈ q.1.2)
      (ha : p.2.1 ∉ q.1.2) : False := by
    have equalMark {j : α} (hj₁ : j ∈ p.1.1) (hj₂ : j ∈ q.1.2) : j = q.2.2 := by
      have hja : j ≠ p.2.1 := fun h => ha (h ▸ hj₂)
      by_contra hjb
      exact Finset.disjoint_left.mp (hfit q hq).right
        ((hfit p hp).left (Finset.mem_erase.mpr ⟨hja, hj₁⟩))
        (Finset.mem_erase.mpr ⟨hjb, hj₂⟩)
    obtain ⟨j, hj₁, hj₂, hji⟩ := hc _ (hT p hp).1 _ (hT q hq).1 i hi₁ hi₂
    exact hji ((equalMark hj₁ hj₂).trans (equalMark hi₁ hi₂).symm)
  apply le_min
  · rw [Nat.mul_comm]
    refine countByLabels T zᶜ (fun p => p.2.1) (fun p => p.2.2) _ ?_ hinj ?_
    · intro p hp
      exact Finset.mem_compl.mpr (hfit p hp).outside
    · intro p hp
      have hcp := hcard _ (hT p hp).1
      refine ⟨z \ p.1.1.erase p.2.1, ?_, ?_⟩
      · rw [Finset.card_sdiff_of_subset (hfit p hp).left,
          Finset.card_erase_of_mem (hT p hp).2.1, hcp.1]
      · intro q hq ha
        refine Finset.mem_sdiff.mpr ⟨(hfit q hq).inside, ?_⟩
        intro h
        exact crossHit hp hq q.2.2 (Finset.mem_of_mem_erase h) (hT q hq).2.2
          (ha ▸ swapRight hq)
  · rw [Nat.mul_comm]
    refine countByLabels T z (fun p => p.2.2) (fun p => p.2.1) _ ?_ ?_ ?_
    · intro p hp
      exact (hfit p hp).inside
    · intro p hp q hq he
      exact hinj hp hq (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
    · intro q hq
      have hcq := hcard _ (hT q hq).1
      have hr : q.1.2.erase q.2.2 ⊆ zᶜ := by
        intro i hi
        exact Finset.mem_compl.mpr (Finset.disjoint_left.mp (hfit q hq).right.symm hi)
      refine ⟨zᶜ \ q.1.2.erase q.2.2, ?_, ?_⟩
      · rw [Finset.card_sdiff_of_subset hr,
          Finset.card_erase_of_mem (hT q hq).2.2, hcq.2]
      · intro p hp hb
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (hfit p hp).outside, ?_⟩
        intro h
        have hbp : q.2.2 ∉ p.1.1 := hb ▸ swapLeft hp
        have noIntersection {i : α} (hi₁ : i ∈ p.1.1) (hi₂ : i ∈ q.1.2) : i = p.2.1 := by
          by_contra hia
          have hib : i ≠ q.2.2 := fun e => hbp (e ▸ hi₁)
          exact Finset.disjoint_left.mp (hfit q hq).right
            ((hfit p hp).left (Finset.mem_erase.mpr ⟨hia, hi₁⟩))
            (Finset.mem_erase.mpr ⟨hib, hi₂⟩)
        obtain ⟨j, hj₁, hj₂, hja⟩ := hc _ (hT p hp).1 _ (hT q hq).1 p.2.1
          (hT p hp).2.1 (Finset.mem_of_mem_erase h)
        exact hja (noIntersection hj₁ hj₂)


lemma disjointBound (n l g : ℕ) (D : Finset (Pair (Fin n))) (hl : 1 ≤ l)
    (hn : l + g + 1 ≤ n)
    (hd : ∀ p ∈ D, Disjoint p.1 p.2) (hc : Cross (D : Set (Pair (Fin n))))
    (hcard : ∀ p ∈ D, p.1.card = l ∧ p.2.card = n - l - g) :
    D.card * (l * (n - l - g)) ≤
      (Finset.range (g + 1)).sum (fun e : ℕ =>
        Nat.choose n (l + e) * min ((e + 1) * (n - l - e)) ((g - e + 1) * (l + e))) := by
  classical
  let M : Finset (Marked (Fin n)) := D.sigma fun p => p.1 ×ˢ p.2
  have markMem {p : Marked (Fin n)} (hp : p ∈ M) :
      p ∈ markedPairs (D : Set (Pair (Fin n))) := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_sigma.mp hp
    exact ⟨h₁, Finset.mem_product.mp h₂⟩
  have hM : M.card = D.card * (l * (n - l - g)) := by
    rw [Finset.card_sigma]
    calc
      _ = ∑ _p ∈ D, (l * (n - l - g)) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.card_product, (hcard p hp).1, (hcard p hp).2]
      _ = _ := by simp
  obtain ⟨z, hinj, hfit⟩ := markedInjection (D : Set (Pair (Fin n))) hd hc
  have rankBounds {p : Marked (Fin n)} (hp : p ∈ M) :
      l ≤ (z p).card ∧ (z p).card ≤ l + g := by
    have hm := markMem hp
    have hf := hfit p hm
    have hcp := hcard _ hm.1
    have hd' := Finset.disjoint_left.mp (hd p.1 hm.1)
    have hb : p.2.2 ∉ p.1.1.erase p.2.1 :=
      fun h => hd' (Finset.mem_of_mem_erase h) hm.2.2
    have ha : p.2.1 ∉ p.1.2.erase p.2.2 := fun h => hd' hm.2.1 (Finset.mem_of_mem_erase h)
    have h₁ : insert p.2.2 (p.1.1.erase p.2.1) ⊆ z p :=
      fun _ hi => (Finset.mem_insert.mp hi).elim (fun e => e ▸ hf.inside) (fun h => hf.left h)
    have h₂ : insert p.2.1 (p.1.2.erase p.2.2) ⊆ (z p)ᶜ := by
      intro i hi
      refine Finset.mem_compl.mpr ?_
      rcases Finset.mem_insert.mp hi with e | h
      · exact e ▸ hf.outside
      · exact Finset.disjoint_left.mp hf.right.symm h
    have h₁' := Finset.card_le_card h₁
    have h₂' := Finset.card_le_card h₂
    rw [Finset.card_insert_of_notMem hb, Finset.card_erase_of_mem hm.2.1, hcp.1] at h₁'
    rw [Finset.card_insert_of_notMem ha, Finset.card_erase_of_mem hm.2.2, hcp.2,
      Finset.card_compl, Fintype.card_fin] at h₂'
    omega
  let rank (p : Marked (Fin n)) := (z p).card - l
  let R (e : ℕ) := M.filter fun p => rank p = e
  have mapsRank : Set.MapsTo rank (M : Set (Marked (Fin n))) (Finset.range (g + 1) : Set ℕ) := by
    intro p hp
    have h := (rankBounds hp).2
    exact Finset.mem_range.mpr (by dsimp [rank]; omega)
  rw [← hM, Finset.card_eq_sum_card_fiberwise mapsRank]
  apply Finset.sum_le_sum
  intro e he
  have he' := Finset.mem_range.mp he
  let S := (Finset.univ : Finset (Fin n)).powersetCard (l + e)
  have mapsLevel : Set.MapsTo z (R e : Set (Marked (Fin n))) (S : Set (Finset (Fin n))) := by
    intro p hp
    obtain ⟨hpM, hpe⟩ := Finset.mem_filter.mp hp
    have h := (rankBounds hpM).1
    dsimp [rank] at hpe
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩
  let k := min ((e + 1) * (n - l - e)) ((g - e + 1) * (l + e))
  change (R e).card ≤ Nat.choose n (l + e) * k
  calc
    (R e).card = ∑ t ∈ S, ((R e).filter fun p => z p = t).card :=
      Finset.card_eq_sum_card_fiberwise mapsLevel
    _ ≤ ∑ _t ∈ S, k := by
      apply Finset.sum_le_sum
      intro t ht
      let T := (R e).filter fun p => z p = t
      change T.card ≤ k
      have hT {p : Marked (Fin n)} (hp : p ∈ T) :
          p ∈ markedPairs (D : Set (Pair (Fin n))) ∧ z p = t := by
        obtain ⟨hpr, hpt⟩ := Finset.mem_filter.mp hp
        exact ⟨markMem (Finset.mem_filter.mp hpr).1, hpt⟩
      have hcT := markedCapacity (D : Set (Pair (Fin n))) hd hc T t l (n - l - g)
        (fun _ hp => (hT hp).1) hcard
        (fun p hp => (hT hp).2 ▸ hfit p (hT hp).1)
        (fun _ hp _ hq h => hinj (hT hp).1 (hT hq).1
          (Prod.ext ((hT hp).2.trans (hT hq).2.symm) h))
      have hct := (Finset.mem_powersetCard.mp ht).2
      have hcc : tᶜ.card = n - (l + e) := by
        rw [Finset.card_compl, Fintype.card_fin, hct]
      have hleft : t.card - (l - 1) = e + 1 := by omega
      have hright : tᶜ.card - (n - l - g - 1) = g - e + 1 := by omega
      rw [hleft, hright, hcc, hct, ← Nat.sub_sub] at hcT
      exact hcT
    _ = Nat.choose n (l + e) * k := by
      simp [S, Finset.card_powersetCard]


private lemma l_clb_673 : (
  ∀ (n l g : ℕ) (A B : Finset (Finset (Fin n))), 1 ≤ l → l + g + 1 ≤ n →
    (∀ x ∈ A, x.card = l) → (∀ y ∈ B, y.card = l + g) →
    (∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) →
    ((A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)).card * (l * (n - l - g)) ≤
      (Finset.range (g + 1)).sum (fun e : ℕ =>
        Nat.choose n (l + e) * min ((e + 1) * (n - l - e)) ((g - e + 1) * (l + e)))
  ) := by
  classical
  intro n l g A B hl hn hA hB hfree
  let F := (A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)
  let flip : (Finset (Fin n) × Finset (Fin n)) ↪ (Finset (Fin n) × Finset (Fin n)) :=
    ⟨fun p => (p.1, p.2ᶜ), by
      intro x y h
      change (x.1, x.2ᶜ) = (y.1, y.2ᶜ) at h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact Prod.ext h₁ (compl_injective h₂)⟩
  let D := F.map flip
  have recover {p : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ D) :
      ∃ x ∈ A, ∃ y ∈ B, x ⊆ y ∧ p = (x, yᶜ) := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hAB, hsub⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqA, hqB⟩ := Finset.mem_product.mp hAB
    exact ⟨q.1, hqA, q.2, hqB, hsub, rfl⟩
  have hd : ∀ p ∈ D, Disjoint p.1 p.2 := by
    intro p hp
    obtain ⟨x, hx, y, hy, hsub, rfl⟩ := recover hp
    exact Finset.disjoint_left.mpr fun _ hi h => Finset.mem_compl.mp h (hsub hi)
  have hc : Cross (D : Set (Finset (Fin n) × Finset (Fin n))) := by
    intro p hp q hq i hpi hqi
    obtain ⟨x, hx, y, hy, _, rfl⟩ := recover hp
    obtain ⟨u, hu, v, hv, _, rfl⟩ := recover hq
    by_contra h
    apply hfree x hx v hv
    refine Finset.card_eq_one.mpr ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hji
      exact h ⟨j, hj.1, Finset.mem_compl.mpr hj.2, hji⟩
    · rintro rfl
      exact ⟨hpi, Finset.mem_compl.mp hqi⟩
  have hcard : ∀ p ∈ D, p.1.card = l ∧ p.2.card = n - l - g := by
    intro p hp
    obtain ⟨x, hx, y, hy, _, rfl⟩ := recover hp
    refine ⟨hA x hx, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hB y hy, Nat.sub_sub]
  have h := disjointBound n l g D hl hn hd hc hcard
  dsimp only [D] at h
  rwa [Finset.card_map] at h


private lemma sum_min_eq : ∀ g : ℕ,
    (Finset.range (g + 1)).sum (fun e : ℕ => min (e + 1) (g - e + 1)) = (g + 2) ^ 2 / 4 := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    match g with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hmid : (Finset.range (k + 1)).sum (fun e : ℕ => min (e + 1 + 1) (k + 2 - (e + 1) + 1)) =
          (Finset.range (k + 1)).sum (fun e : ℕ => min (e + 1) (k - e + 1) + 1) := by
        refine Finset.sum_congr rfl fun e he => ?_
        have hek : e ≤ k := by have := Finset.mem_range.mp he; omega
        omega
      rw [hmid, Finset.sum_add_distrib, ih k (by omega), Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hmin0 : min (0 + 1) (k + 2 - 0 + 1) = 1 := by omega
      have hminLast : min (k + 1 + 1 + 1) (k + 2 - (k + 1 + 1) + 1) = 1 := by omega
      rw [hmin0, hminLast]
      have hsq : (k + 2 + 2) ^ 2 = (k + 2) ^ 2 + (k + 3) * 4 := by ring
      rw [hsq, Nat.add_mul_div_right _ _ (by decide : 0 < 4)]
      omega

end PEqualNP.Outside.L_clb_676

theorem PEqualNP.Outside.L_clb_676 : (
  ∀ (n μ g : ℕ) (A B : Finset (Finset (Fin n))), 1 ≤ μ → n = 2 * μ + g →
    (∀ x ∈ A, x.card = μ) → (∀ y ∈ B, y.card = μ + g) →
    (∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) →
    ((A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)).card * μ ^ 2 ≤
      (g + 2) ^ 2 / 4 * (μ + g) * Nat.choose n (n / 2)
  ) := by
  intro n μ g A B hμ hn hA hB hfree
  have h673 := PEqualNP.Outside.L_clb_676.l_clb_673 n μ g A B hμ (by omega) hA hB hfree
  have hsub : μ * (n - μ - g) = μ ^ 2 := by
    have : n - μ - g = μ := by omega
    rw [this, sq]
  rw [hsub] at h673
  refine h673.trans ?_
  calc
    (Finset.range (g + 1)).sum (fun e : ℕ =>
        Nat.choose n (μ + e) * min ((e + 1) * (n - μ - e)) ((g - e + 1) * (μ + e)))
      ≤ (Finset.range (g + 1)).sum (fun e : ℕ =>
          min (e + 1) (g - e + 1) * ((μ + g) * Nat.choose n (n / 2))) := by
        refine Finset.sum_le_sum fun e he => ?_
        have heg : e ≤ g := by have := Finset.mem_range.mp he; omega
        have hch : Nat.choose n (μ + e) ≤ Nat.choose n (n / 2) := Nat.choose_le_middle (μ + e) n
        have hmin : min ((e + 1) * (n - μ - e)) ((g - e + 1) * (μ + e)) ≤
            min (e + 1) (g - e + 1) * (μ + g) := by
          rcases le_total (e + 1) (g - e + 1) with h | h
          · rw [min_eq_left h]
            exact (min_le_left _ _).trans (Nat.mul_le_mul_left _ (by omega))
          · rw [min_eq_right h]
            exact (min_le_right _ _).trans (Nat.mul_le_mul_left _ (by omega))
        calc Nat.choose n (μ + e) * min ((e + 1) * (n - μ - e)) ((g - e + 1) * (μ + e))
            ≤ Nat.choose n (n / 2) * (min (e + 1) (g - e + 1) * (μ + g)) :=
              Nat.mul_le_mul hch hmin
          _ = min (e + 1) (g - e + 1) * ((μ + g) * Nat.choose n (n / 2)) := by ring
    _ = (Finset.range (g + 1)).sum (fun e : ℕ => min (e + 1) (g - e + 1)) *
          ((μ + g) * Nat.choose n (n / 2)) := by rw [← Finset.sum_mul]
    _ = (g + 2) ^ 2 / 4 * ((μ + g) * Nat.choose n (n / 2)) := by
        rw [PEqualNP.Outside.L_clb_676.sum_min_eq]
    _ = (g + 2) ^ 2 / 4 * (μ + g) * Nat.choose n (n / 2) := by ring
