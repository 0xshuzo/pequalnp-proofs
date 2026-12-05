import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
namespace PEqualNP.Outside.V_meta_125273__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))
def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)
def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'
variable {bop uop goal}
theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h
theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)
theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)
theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega
theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
end Live
section Por
variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)
def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def livePor : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'
variable {bop uop goal}
theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]
def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s := by
  have h0 : reachAv bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor
end Por
section Lists
theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl
theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl
theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp
lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L
def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest
lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp
theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩
end MaskOps
section Encoding
def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l
theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega
def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)
lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]
lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def mkPairs0 (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

def hdP (pq : ℕ × ℕ) : Bool := Nat.beq (pq.1 / 6) (pq.2 / 6) || Nat.beq (pq.1 % 6) (pq.2 % 6)
def hdL : List (ℕ × ℕ) → ℕ → List ℕ
  | [], _ => []
  | x :: l, s => bif hdP x then s :: hdL l (s + 1) else hdL l (s + 1)
def mulH (L : ℕ) : ℕ := if L % 37 = 0 then 1 else 37
def ixH (n : ℕ) (h : List ℕ) : List ℕ := if n ≤ 64 then [] else (List.range 64).map fun t => h.getD ((t * mulH h.length) % h.length) 0
def mkPre (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := (ixH P.length (hdL P 0)).map fun r => P.getD r (0, 0)
def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  mkPre (mkPairs0 M target cells) ++ mkPairs0 M target cells
lemma hdL_lt (r : ℕ) : ∀ (P : List (ℕ × ℕ)) (s : ℕ), r ∈ hdL P s → r < s + P.length
  | [], s, h => by simp [hdL] at h
  | x :: l, s, h => by
    simp only [hdL, List.length_cons] at h ⊢
    cases hx : hdP x
    · rw [hx] at h; have := hdL_lt r l (s + 1) h; omega
    · rw [hx] at h
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := hdL_lt r l (s + 1) h; omega
lemma ixH_lt {P : List (ℕ × ℕ)} {r : ℕ} (h : r ∈ ixH P.length (hdL P 0)) : r < P.length := by
  unfold ixH at h
  split_ifs at h with hl
  · simp at h
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    by_cases hb : t * mulH (hdL P 0).length % (hdL P 0).length < (hdL P 0).length
    · rw [List.getD_eq_getElem _ _ hb]
      have := hdL_lt _ P 0 (List.getElem_mem hb); omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hb)]; omega
lemma mkPre_length (P : List (ℕ × ℕ)) : (mkPre P).length = if P.length ≤ 64 then 0 else 64 := by
  unfold mkPre ixH; split_ifs <;> simp
lemma mkPre_mem {P : List (ℕ × ℕ)} {x : ℕ × ℕ} (h : x ∈ mkPre P) : x ∈ P := by
  unfold mkPre at h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  rw [List.getD_eq_getElem _ _ (ixH_lt hr)]
  exact List.getElem_mem _
lemma valid_mkPairs0 (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs0 M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs0, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩
lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  rcases List.mem_append.mp hpq with h | h
  · exact valid_mkPairs0 M target cells pq (mkPre_mem h)
  · exact valid_mkPairs0 M target cells pq h
end Encoding
structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq
structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
  deriving DecidableEq
section FastEval
def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl
theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]
theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]
def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws
def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)
def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws
theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp
def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]
def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]
def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws
def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT
def bOneK (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb : ℕ) (pre mid post : List W) (tt pz0 : ℕ) (z : W) (baseZ : ℕ) : Bool :=
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (z :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (z :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (z :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (z :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext))))
def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    bOneK m60 guard d maxNext sz next a b sa sb pre mid post tt pz0 ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ baseZ)
def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (bOneG m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)
def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut
def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def uOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def uOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (uOneG m60 guard d maxNext sz next a preCut pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (porOk1 ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def KWSpanSpec (step source packed n : ℕ) : Prop :=
  ∀ r, packed.testBit r = true ↔ ∃ j < n, source.testBit (r + j * step) = true
def kwSpanLinear (s x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => kwSpanLinear s x n ||| (x >>> (n*s))
def kwSpanCore (s x : ℕ) : ℕ → ℕ → ℕ
  | 0, n => kwSpanLinear s x n
  | f+1, n =>
    if n ≤ 1 then kwSpanLinear s x n else
    let h := n/2
    let a := kwSpanCore s x f h
    let b := a ||| (a >>> (h*s))
    if n%2 = 0 then b else b ||| (x >>> ((h+h)*s))
def kwSpan (step n x : ℕ) : ℕ := kwSpanCore step x 5 n
def kwRowStarts (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => kwRowStarts d n ||| 2 ^ (n*d)
def kwRowBits (rowStarts d x : ℕ) : ℕ := rowStarts &&& kwSpan 1 d x
def kwColBits (n d x : ℕ) : ℕ := (2^d-1) &&& kwSpan d n x
def kwPairs (ps ns : List ℕ) := ps.flatMap fun p => ns.map (fun q => (p,q))
def kwPos (M t : ℕ) (cells : List ℕ) := cells.filter fun b => M.testBit b && t.testBit b
def kwNeg (M t : ℕ) (cells : List ℕ) := cells.filter fun b => M.testBit b && !t.testBit b
def qUnsignedCovers : List W → ℕ × ℕ
  | [] => (0,0)
  | w :: rest =>
    let c := qUnsignedCovers rest
    (w.s1 ||| c.1, (w.s1 &&& c.1) ||| c.2)
def qSignedMasks (dup : ℕ) (w : W) : ℕ × ℕ :=
  let u := w.s1 ^^^ (w.s1 &&& dup)
  let p := u &&& w.s0
  (p,u ^^^ p)
def qSide (d : Bool) (x : ℕ × ℕ) : ℕ := if d then x.1 else x.2
def qPairOr (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 ||| b.1,a.2 ||| b.2)
def qForceFold (dup : ℕ) : List W → ℕ × ℕ
  | [] => (0,0)
  | w::ws =>
    let x := qSignedMasks dup w
    let tail := qForceFold dup ws
    if x.1 == 0 || x.2 == 0 then tail else qPairOr x tail
def qForceMasks (ws : List W) := qForceFold (qUnsignedCovers ws).2 ws
def QForcePrivate (ws : List W) (w : W) (r : ℕ) (d : Bool) : Prop :=
  w ∈ ws ∧ w.s1.testBit r = true ∧ w.s0.testBit r = d ∧ ∀ u ∈ ws, u.s1.testBit r = true → u = w
def kwForce (n d rowStarts : ℕ) (ws : List W) : Bool :=
  let a := qForceMasks ws
  (kwRowBits rowStarts d a.1 &&& kwRowBits rowStarts d a.2 == 0) &&
  (kwColBits n d a.1 &&& kwColBits n d a.2 == 0)
def stP {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : β := Prod.rec (motive := fun _ => β) f p
theorem stP_eq {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : stP p f = f p.1 p.2 := by cases p; rfl
def qCovS (ws : List W) : ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
    (fun w _ ih => stP ih fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) ws
def qForceFoldS (dup : ℕ) (ws : List W) : ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
    (fun w _ ih => stP ih fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
        stT (Nat.land u w.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
            (t1, t2) (Nat.beq p 0)) ws

def fdN (a s : ℕ) : ℕ := Nat.lor a (Nat.shiftRight a s)

def rowT (L x : ℕ) : ℕ := Nat.lor (Nat.add (Nat.land x L) L) x

def colT (d x : ℕ) : ℕ :=
  fdN (fdN (fdN (fdN (fdN x (Nat.mul 16 d)) (Nat.mul 8 d)) (Nat.mul 4 d)) (Nat.mul 2 d)) (Nat.mul 1 d)
def kwForceM (d L H cm full : ℕ) (ws : List W) : Bool :=
  stP (qCovS ws) fun _ dp => stT dp fun dup =>
    stP (qForceFoldS dup ws) fun a1 a2 => stT (Nat.land a1 full) fun x => stT (Nat.land a2 full) fun y =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false
            (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
            (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
          true (Nat.beq y 0))
        true (Nat.beq x 0)
def kwTop (n d : ℕ) : ℕ := Nat.shiftRight (Nat.mul (kwRowStarts d n) (Nat.pow 2 d)) 1
def kwFull (n d : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.mul n d)) 1

def shW (D : ℕ) (ws : List W) : List W :=
  List.rec (motive := fun _ => List W) []
    (fun w _ ih => (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D, Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: ih) ws
def preD (n d : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) 64 0 (Nat.ble (Nat.mul n d) 64)
def qFoldR (B dup : ℕ) (ws : List W) : ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
    (fun w _ ih => stP ih fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
        stT (Nat.land u w.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble B q))
            (Nat.ble B p)) ws
def kwForceR (d L H cm full D : ℕ) (ws : List W) : Bool :=
  stP (qCovS ws) fun _ dp => stT dp fun dup =>
    stP (qFoldR (Nat.pow 2 D) dup ws) fun a1 a2 =>
    stT (Nat.land (Nat.shiftRight a1 D) full) fun x => stT (Nat.land (Nat.shiftRight a2 D) full) fun y =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false
            (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
            (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
          true (Nat.beq y 0))
        true (Nat.beq x 0)

structure V where
  p : ℕ
  m : ℕ
  c : ℕ

def ndf (x y : ℕ) : ℕ := Nat.xor x (Nat.land x y)
def vCol (p m U : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ)
    (Bool.rec (motive := fun _ => ℕ) 0 p (Nat.beq (Nat.land m U) 0))
    (Bool.rec (motive := fun _ => ℕ) m (Nat.lor p m) (Nat.beq (Nat.land m U) 0))
    (Nat.beq (Nat.land p U) 0)
def vMk (U p m : ℕ) : V := ⟨p, m, vCol p m U⟩
def vOf (D U : ℕ) (w : W) : V := vMk U (Nat.shiftRight w.s0 D) (Nat.shiftRight (Nat.xor w.s1 w.s0) D)
def vAll (D U : ℕ) (k : List V → Bool) (ws : List W) : List V → Bool :=
  List.rec (motive := fun _ => List V → Bool) k (fun w _ ih acc => ih (vOf D U w :: acc)) ws
def vAcc (k : ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) : ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool) k
    (fun v _ ih a b c e => ih (Nat.lor a v.p) (Nat.lor b v.m) (Nat.lor c v.c) (Nat.lor e (Nat.land c v.c))) vs
def vFix (v : V) (z : ℕ) : V :=
  Bool.rec (motive := fun _ => V)
    (Bool.rec (motive := fun _ => V) ⟨0, 0, 0⟩ ⟨0, 0, Nat.land v.c v.p⟩ (Nat.beq (Nat.land z v.m) 0))
    (Bool.rec (motive := fun _ => V) ⟨0, 0, Nat.land v.c v.m⟩ v (Nat.beq (Nat.land z v.m) 0))
    (Nat.beq (Nat.land z v.p) 0)
def vUp1 (on : ℕ) (v : V) : V :=
  Bool.rec (motive := fun _ => V) (vFix v (Nat.land v.c on)) v (Nat.beq (Nat.land v.c on) 0)
def vUpd (on : ℕ) (k : List V → Bool) (vs : List V) : List V → Bool :=
  List.rec (motive := fun _ => List V → Bool) k (fun v _ ih acc => ih (vUp1 on v :: acc)) vs
def rowS (d L H cm x : ℕ) : ℕ := Nat.mul (Nat.shiftRight (Nat.land H (rowT L x)) (Nat.pred d)) cm
def colS (d cm RS x : ℕ) : ℕ := Nat.mul (Nat.land cm (colT d x)) RS
def vR4 (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (on A B C E : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) (vUpd on (fun vs' => ih vs' A B C E) vs []) (ih vs A B C E) (Nat.beq on 0))
      (Nat.beq (Nat.land C E) 0))
    (Nat.beq (Nat.land A B) 0)
def vR3 (d L H cm RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b fp fn on : ℕ) : Bool :=
  vR4 ih vs on
    (Nat.lor A (rowS d L H cm (Nat.lor fp (ndf C b))))
    (Nat.lor B (rowS d L H cm (Nat.lor fn (ndf E a))))
    (Nat.lor C (colS d cm RS (Nat.lor fn (ndf A a))))
    (Nat.lor E (colS d cm RS (Nat.lor fp (ndf B b))))
def vR2 (d L H cm full RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b c1 c2 p m g : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (vR3 d L H cm RS ih vs A B C E a b (ndf full (Nat.lor m c1)) (ndf full (Nat.lor p c1)) (ndf full (Nat.lor g c2)))
    (Nat.beq (ndf full (Nat.lor g c1)) 0)
def vR1 (d L H cm full RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b c1 c2 p m : ℕ) : Bool :=
  vR2 d L H cm full RS ih vs A B C E a b c1 c2 p m (Nat.lor p m)
def vR0 (d L H cm full RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b c1 c2 : ℕ) : Bool :=
  vR1 d L H cm full RS ih vs A B C E a b c1 c2 (ndf a (Nat.lor B C)) (ndf b (Nat.lor A E))
def vRound (d L H cm full RS : ℕ) : ℕ → List V → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => List V → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih vs A B C E => vAcc (vR0 d L H cm full RS ih vs A B C E) vs 0 0 0 0)
def qProp (fuel d L H cm full RS D : ℕ) (ws : List W) : Bool :=
  stP (qCovS ws) fun u1 u2 =>
      vAll D (Nat.shiftRight (ndf u1 u2) D) (fun vs => vRound d L H cm full RS fuel vs 0 0 0 0) ws []
def kwGuardQ (cell target k : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) true
    (stT (kwPos cell target (List.range 49)).length fun n =>
     stT (kwNeg cell target (List.range 49)).length fun d =>
     stT (kwTop n d) fun H => stT (kwFull n d) fun full =>
     stT (Nat.xor full H) fun L =>
     stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D =>
     Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) true (stT (kwRowStarts d n) fun RS => qProp 4 d L H cm full RS D ws) (Nat.ble 1 d))
       (kwForceR d L H cm full D ws))
    (Nat.beq k (Nat.succ (lenW ws)))
def kwGuardH (m60 cell target k : ℕ) (ws : List W) : Bool := kwGuardQ cell target k ws
lemma kwNoReach (c w : Bool) (h : !w = true) : !(c && w) = true := by
  cases c <;> simp_all
def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ ls pz ws => kwGuardH m60 cell target (k2+3) ws && stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp
def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne bOneL bOneG bOneK kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne uOneL uOneG kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp
theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(kwGuardH m60 cell target (k+3) s.ws && stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) = true
  apply kwNoReach
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)
end FastEval
section Soundness
def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)
structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b
lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]
lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4
lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp
lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]
lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega
def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k
lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩
theorem kwSpanZero (step source : ℕ) : KWSpanSpec step source 0 0 := by
  intro r
  simp
theorem kwSpanOne (step source : ℕ) : KWSpanSpec step source source 1 := by
  intro r
  simp
theorem kwSpanMerge {step src a b n m : ℕ}
    (ha : KWSpanSpec step src a n) (hb : KWSpanSpec step src b m) :
    KWSpanSpec step src (a ||| (b >>> (n * step))) (n + m) := by
  intro r
  rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true, ha r, hb (n*step+r)]
  constructor
  · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
    · exact ⟨j, by omega, h⟩
    · refine ⟨n+j, by omega, ?_⟩
      simpa only [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  · rintro ⟨j, hj, h⟩
    by_cases hlt : j < n
    · exact Or.inl ⟨j, hlt, h⟩
    · right
      refine ⟨j-n, by omega, ?_⟩
      have he : n + (j-n) = j := by omega
      have hw : r + j*step = n*step+r+(j-n)*step := by
        conv_lhs => rw [← he, Nat.add_mul]
        ac_rfl
      rwa [← hw]
theorem kwSpanLinear_spec (s x n : ℕ) : KWSpanSpec s x (kwSpanLinear s x n) n := by
  induction n with
  | zero => exact kwSpanZero _ _
  | succ n ih => exact kwSpanMerge ih (kwSpanOne _ _)
theorem kwSpanCore_spec (s x f n : ℕ) : KWSpanSpec s x (kwSpanCore s x f n) n := by
  induction f generalizing n with
  | zero => exact kwSpanLinear_spec _ _ _
  | succ f ih =>
    simp only [kwSpanCore]
    split
    · exact kwSpanLinear_spec _ _ _
    · have h := kwSpanMerge (ih (n/2)) (ih (n/2))
      split
      · rename_i hn
        have hn' : n/2+n/2 = n := by omega
        rwa [hn'] at h
      · rename_i hn
        have hn' : n/2+n/2+1 = n := by omega
        have hh := kwSpanMerge h (kwSpanOne s x)
        rwa [hn'] at hh
theorem kwSpan_testBit (step n x r : ℕ) :
    (kwSpan step n x).testBit r = true ↔ ∃ j < n, x.testBit (r+j*step) = true :=
  kwSpanCore_spec step x 5 n r
theorem kwRowStarts_bit (d n r : ℕ) :
    (kwRowStarts d n).testBit r = true ↔ ∃ i < n, r=i*d := by
  induction n with
  | zero => simp [kwRowStarts]
  | succ n ih =>
    rw [kwRowStarts, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, h⟩ | he)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, he.symm⟩
    · rintro ⟨i, hi, h⟩
      by_cases hl : i < n
      · exact Or.inl ⟨i, hl, h⟩
      · have : i = n := by omega
        subst i
        exact Or.inr h.symm
theorem kwRows_overlap {n d x y : ℕ}
    (h : kwRowBits (kwRowStarts d n) d x &&& kwRowBits (kwRowStarts d n) d y ≠ 0) :
    ∃ i < n, (∃ j < d, x.testBit (i*d+j) = true) ∧ (∃ j < d, y.testBit (i*d+j) = true) := by
  obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
  simp only [kwRowBits, Nat.testBit_land, Bool.and_eq_true, kwRowStarts_bit, kwSpan_testBit, Nat.mul_one] at hr
  obtain ⟨⟨⟨i,hi,he⟩, hx⟩, _, hy⟩ := hr
  subst r
  exact ⟨i,hi,hx,hy⟩
theorem kwCols_overlap {n d x y : ℕ}
    (h : kwColBits n d x &&& kwColBits n d y ≠ 0) :
    ∃ j < d, (∃ i < n, x.testBit (i*d+j) = true) ∧ (∃ i < n, y.testBit (i*d+j) = true) := by
  obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
  simp only [kwColBits, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, kwSpan_testBit] at hr
  obtain ⟨⟨hi, hx⟩, _, hy⟩ := hr
  exact ⟨r,hi, by simpa only [Nat.add_comm r] using hx, by simpa only [Nat.add_comm r] using hy⟩
theorem kwPairs_length (ps ns : List ℕ) : (kwPairs ps ns).length = ps.length * ns.length := by
  induction ps with
  | nil => simp [kwPairs]
  | cons p ps ih => change (ns.map _ ++ kwPairs ps ns).length = _
                    simp only [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
theorem kwPairs_index_lt {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
    i * ns.length + j < (kwPairs ps ns).length := by
  rw [kwPairs_length]
  calc
    _ < i * ns.length + ns.length := Nat.add_lt_add_left hj _
    _ = (i+1) * ns.length := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hi
theorem kwPairs_get {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
    (kwPairs ps ns)[i * ns.length + j]'(kwPairs_index_lt hi hj) = (ps[i],ns[j]) := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      simp only [kwPairs, List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
    | succ i =>
      have h' : i < ps.length := by simpa using hi
      have hh := ih h'
      simp only [kwPairs, List.flatMap_cons, Nat.succ_mul, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp; omega)]
      simpa only [kwPairs,List.length_map,show i * ns.length + ns.length + j - ns.length = i * ns.length + j by omega] using hh
def QDir (d : Bool) (w i j : ℕ) := w.testBit i = d ∧ w.testBit j = !d
structure Q2Fact (pairs : List (ℕ × ℕ)) (s : Finset ℕ) where
  word : ℕ
  color : ℕ → Option Bool
  mono : ∀ i j, QDir true word i j → ∃ w ∈ s, color w = none ∧ QDir true w i j
  covers : ∀ i j, (i,j) ∈ pairs → word.testBit i ≠ word.testBit j ∨
    ∃ w ∈ s, ∃ d : Bool, color w = some d ∧ QDir d w i j
def QUnate (pairs : List (ℕ × ℕ)) (s : Finset ℕ) (sg : ℕ → Bool) : Prop :=
  ∀ i j, (i,j) ∈ pairs → ∃ w ∈ s, QDir (sg w) w i j
theorem q2_of_unate {ps s sg} (h : QUnate ps s sg) : Nonempty (Q2Fact ps s) := by
  refine ⟨⟨0,fun w => some (sg w), ?_, ?_⟩⟩
  · intro i j hh; simp [QDir] at hh
  · intro i j hij; obtain ⟨w,hw,hd⟩ := h i j hij; exact Or.inr ⟨w,hw,sg w,rfl,hd⟩
theorem qDir_ne {d : Bool} {w i j : ℕ} (h : QDir d w i j) : w.testBit i ≠ w.testBit j := by
  obtain ⟨h1,h2⟩ := h; rw [h1,h2]; cases d <;> decide
theorem qDir_bop {d : Bool} {M a b z i j : ℕ} (hz : z ∈ bopM M a b) (h : QDir d z i j) :
    QDir d a i j ∨ QDir d b i j := by
  cases d
  · exact bopM_anti M i j a b z hz h
  · exact bopM_mon M i j a b z hz h
theorem q2_pure {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ}
    (na : a ∉ r) (nb : b ∉ r) (hz : z ∈ bopM M a b) (old : Q2Fact ps (insert z r)) :
    Nonempty (Q2Fact ps (insert a (insert b r))) := by
  let color := fun w => if w = a ∨ w = b then old.color z else old.color w
  have move {d : Bool} {c : Option Bool} {i j w : ℕ} (hw : w ∈ insert z r) (hc : old.color w = c)
      (hd : QDir d w i j) : ∃ v ∈ insert a (insert b r), color v = c ∧ QDir d v i j := by
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases qDir_bop hz hd with ha | hb
      · exact ⟨a,by simp,by simp [color,hc],ha⟩
      · exact ⟨b,by simp,by simp [color,hc],hb⟩
    · have hna : w ≠ a := fun e => na (e ▸ hw)
      have hnb : w ≠ b := fun e => nb (e ▸ hw)
      exact ⟨w,by simp [hw],by simp [color,hna,hnb,hc],hd⟩
  refine ⟨⟨old.word,color,?_,?_⟩⟩
  · intro i j hq
    obtain ⟨w,hw,hc,hd⟩ := old.mono i j hq
    exact move hw hc hd
  · intro i j hij; rcases old.covers i j hij with hq | ⟨w,hw,d,hc,hd⟩
    · exact Or.inl hq
    · obtain ⟨v,hv,vc,vd⟩ := move hw hc hd; exact Or.inr ⟨v,hv,d,vc,vd⟩
theorem q2_unary {ps : List (ℕ × ℕ)} {M a z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
    (hm : ∀ p ∈ ps, M.testBit p.1 = true ∧ M.testBit p.2 = true)
    (hz : z ∈ uopM M a) (old : QUnate ps (insert z r) sg) :
    Nonempty (Q2Fact ps (insert a r)) := by
  let c := fun v => if v = a then none else some (sg v)
  refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
  intro i j hij; obtain ⟨v,hv,hd⟩ := old i j hij
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact Or.inl (uopM_sep M i j (hm _ hij).1 (hm _ hij).2 a v hz (qDir_ne hd))
  · by_cases eq : v = a
    · exact Or.inl (eq ▸ qDir_ne hd)
    · exact Or.inr ⟨v,by simp [hv],sg v,by simp [c,eq],hd⟩
theorem q2_shared {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
    (hab : a ≠ b) (hz : z ∈ bopM M a b) (hb : b ∈ r → sg b = sg z)
    (old : QUnate ps (insert z r) sg) : Nonempty (Q2Fact ps (insert a (insert b r))) := by
  let c := fun v => if v = a then none else if v = b then some (sg z) else some (sg v)
  refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
  intro i j hij; obtain ⟨v,hv,hd⟩ := old i j hij
  rcases Finset.mem_insert.mp hv with rfl | hv
  · rcases qDir_bop hz hd with ha | hb'
    · exact Or.inl (qDir_ne ha)
    · exact Or.inr ⟨b,by simp,sg v,by simp [c,Ne.symm hab],hb'⟩
  · by_cases ea : v = a
    · exact Or.inl (ea ▸ qDir_ne hd)
    · refine Or.inr ⟨v,by simp [hv],sg v,?_,hd⟩
      by_cases eb : v = b
      · subst v; simp [c,Ne.symm hab,hb hv]
      · simp [c,ea,eb]
theorem qUnate_tight {M target : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
    (hp : ∀ p ∈ ps, target.testBit p.1 = true ∧ target.testBit p.2 = false)
    (h : liveTrace (bopM M) (uopM M) target zs s) (hc : s.card = zs.length+1) :
    QUnate ps s (fun _ => true) := by
  intro i j him
  exact liveTrace_tight (fun w => QDir true w i j) (hp _ him) (fun _ _ _ hz h => qDir_bop hz h) h hc
theorem qUnate_slack {M target : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
    (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (h : liveTrace (bopM M) (uopM M) target zs s) (hc : zs.length ≤ s.card) : ∃ sg, QUnate ps s sg := by
  have card := liveTrace_card h
  by_cases eq : s.card = zs.length+1
  · exact ⟨_,qUnate_tight (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) h eq⟩
  · obtain ⟨R,S,hR,hS,hd,hc'⟩ := liveTrace_slack1_split hp zs s h (by omega)
    refine ⟨fun w => decide (w ∈ R),?_⟩
    intro i j hm
    obtain ⟨idx,hi,he⟩ := List.getElem_of_mem hm
    rcases hc' idx hi with ⟨w,hw,hd'⟩ | ⟨w,hw,hd'⟩
    · exact ⟨w,hR hw,by simpa [QDir,he,hw] using hd'⟩
    · have nr := Finset.disjoint_right.mp hd hw
      exact ⟨w,hS hw,by simpa [QDir,he,nr] using hd'⟩
theorem q2_of_trace {M target : ℕ} {ps : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {s : Finset ℕ}
    (h : liveTrace (bopM M) (uopM M) target zs s) (hc : zs.length ≤ s.card+1) :
    Nonempty (Q2Fact ps s) := by
  induction zs generalizing s with
  | nil =>
    obtain ⟨sg,hs⟩ := qUnate_slack hp h (by simp); exact q2_of_unate hs
  | cons z zs ih =>
    by_cases small : (z::zs).length ≤ s.card
    · obtain ⟨sg,hs⟩ := qUnate_slack hp h small; exact q2_of_unate hs
    have exactCard : s.card = zs.length := by simp only [List.length_cons] at hc small; omega
    rcases h with ⟨s',⟨F,r,hok,hout,hs,rfl⟩,ht⟩
    have znot : z ∉ r := fun hz => hout (hs ▸ Finset.mem_union_right _ hz)
    have newCard : (insert z r).card = r.card+1 := Finset.card_insert_of_notMem znot
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · have hset : s = insert a (insert b r) := by rw [hs]; ext w; simp
      rw [hset] at exactCard ⊢
      by_cases ha : a ∈ r <;> by_cases hb : b ∈ r
      · have rc : r.card = zs.length := by simpa [ha,hb] using exactCard
        exact q2_shared hab hz (fun _ => rfl) (qUnate_tight (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) ht (by omega))
      · have rc : r.card+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
        obtain ⟨sg,hsg⟩ := qUnate_slack hp ht (by omega)
        exact q2_shared hab hz (fun h => (hb h).elim) hsg
      · have rc : r.card+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
        obtain ⟨sg,hsg⟩ := qUnate_slack hp ht (by omega)
        have hz' : z ∈ bopM M b a := by simpa [bopM,Nat.and_comm b a,Nat.or_comm b a] using hz
        rw [Finset.insert_comm a b]
        exact q2_shared (Ne.symm hab) hz' (fun h => (ha h).elim) hsg
      · have rc : r.card+1+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
        obtain ⟨ft⟩ := ih ht (by omega)
        exact q2_pure ha hb hz ft
    · have hset : s = insert a r := by rw [hs]; ext; simp
      rw [hset] at exactCard ⊢
      have rc : zs.length ≤ r.card+1 := by rw [← exactCard]; exact Finset.card_insert_le _ _
      obtain ⟨sg,hsg⟩ := qUnate_slack hp ht (by omega)
      exact q2_unary (fun p h => ⟨(hp p h).1,(hp p h).2.2.1⟩) hz hsg
def QUniq (s : Finset ℕ) (w i j : ℕ) : Prop :=
  ∀ v ∈ s, v.testBit i ≠ v.testBit j → v = w
theorem qUniqueQDir {ps s w i j} (q : Q2Fact ps s) (hu : QUniq s w i j)
    (diff : q.word.testBit i ≠ q.word.testBit j) :
    q.color w = none ∧ (q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) := by
  cases h1 : q.word.testBit i <;> cases h2 : q.word.testBit j <;> simp_all only [ne_eq,not_true_eq_false]
  · obtain ⟨v,hv,vc,v1,v0⟩ := q.mono j i ⟨h2,h1⟩
    have eq := hu v hv (by simp [v0,v1])
    subst w; exact ⟨vc,v0.symm,v1.symm⟩
  · obtain ⟨v,hv,vc,v1,v0⟩ := q.mono i j ⟨h1,h2⟩
    have eq := hu v hv (by simp [v1,v0])
    subst w; exact ⟨vc,v1.symm,v0.symm⟩
theorem qUnique_alt {ps s w i j} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hu : QUniq s w i j) :
    (q.color w = none ∧ q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) ∨
    (∃ d, q.color w = some d ∧ QDir d w i j) := by
  rcases q.covers i j hp with hd | ⟨v,hv,d,vc,vd⟩
  · exact Or.inl (qUniqueQDir q hu hd)
  · have eq := hu v hv (qDir_ne vd)
    subst w; exact Or.inr ⟨d,vc,vd⟩
theorem qShared_forced {ps s w i j i' j'} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hp' : (i',j') ∈ ps)
    (hu : QUniq s w i j) (hu' : QUniq s w i' j') (opp : w.testBit i ≠ w.testBit i') :
    q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j := by
  rcases qUnique_alt q hp hu with hh | ⟨d,hd,hi,_⟩
  · exact hh.2
  · rcases qUnique_alt q hp' hu' with hh | ⟨d',hd',hi',_⟩
    · simp [hd] at hh
    · have he : d = d' := Option.some.inj (hd.symm.trans hd')
      exact (opp (hi.trans (he.trans hi'.symm))).elim
theorem qCover_mem {ws : List W} {w : W} {r : ℕ} (hm : w ∈ ws) (hw : w.s1.testBit r = true) :
    (qUnsignedCovers ws).1.testBit r = true := by
  induction ws with
  | nil => simp at hm
  | cons a t ih =>
    rw [qUnsignedCovers, Nat.testBit_lor, Bool.or_eq_true]
    rcases List.mem_cons.mp hm with he | ht
    · subst w; exact Or.inl hw
    · exact Or.inr (ih ht)
theorem qCover_double {ws : List W} {a b : W} {r : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b)
    (h1 : a.s1.testBit r = true) (h2 : b.s1.testBit r = true) : (qUnsignedCovers ws).2.testBit r = true := by
  induction ws with
  | nil => simp at ha
  | cons w t ih =>
    rw [qUnsignedCovers, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true]
    rcases List.mem_cons.mp ha with e1 | t1 <;> rcases List.mem_cons.mp hb with e2 | t2
    · exact False.elim (hne (e1.trans e2.symm))
    · subst a; exact Or.inl ⟨h1,qCover_mem t2 h2⟩
    · subst b; exact Or.inl ⟨h2,qCover_mem t1 h1⟩
    · exact Or.inr (ih t1 t2)
theorem qSigned_true {dup : ℕ} {w : W} {r : ℕ} {d : Bool} (h : (qSide d (qSignedMasks dup w)).testBit r = true) :
    w.s1.testBit r = true ∧ dup.testBit r = false ∧ w.s0.testBit r = d := by
  cases d <;> cases h1 : w.s1.testBit r <;> cases hd : dup.testBit r <;> cases h0 : w.s0.testBit r <;>
    simp_all [qSide,qSignedMasks,Nat.testBit_xor]
theorem qSide_or (d : Bool) (a b : ℕ × ℕ) :
    qSide d (qPairOr a b) = qSide d a ||| qSide d b := by cases d <;> rfl
theorem qForceFold_bit {dup r : ℕ} {ws : List W} {d : Bool} :
    (qSide d (qForceFold dup ws)).testBit r = true →
    ∃ w ∈ ws, (qSide d (qSignedMasks dup w)).testBit r = true ∧ qSide (!d) (qSignedMasks dup w) ≠ 0 := by
  induction ws with
  | nil => cases d <;> simp [qForceFold,qSide]
  | cons w t ih =>
    intro h
    simp only [qForceFold] at h
    split at h
    · obtain ⟨u,ht,hb,hm⟩ := ih h
      exact ⟨u,List.mem_cons_of_mem _ ht,hb,hm⟩
    · rename_i hn
      rw [qSide_or,Nat.testBit_lor,Bool.or_eq_true] at h
      rcases h with hw | ht
      · refine ⟨w,List.mem_cons_self,hw,?_⟩
        cases d <;> simp_all [qSide,Bool.or_eq_true]
      · obtain ⟨u,hu,hb,hm⟩ := ih ht
        exact ⟨u,List.mem_cons_of_mem _ hu,hb,hm⟩
theorem qSigned_private {ws : List W} {w : W} {r : ℕ} {d : Bool} (hm : w ∈ ws)
    (h : (qSide d (qSignedMasks (qUnsignedCovers ws).2 w)).testBit r = true) : QForcePrivate ws w r d := by
  obtain ⟨hw,hd,h0⟩ := qSigned_true h
  refine ⟨hm,hw,h0,?_⟩
  intro u hu hb
  by_contra hn
  have hh := qCover_double hu hm hn hb hw
  simp_all
theorem qForce_private {ws : List W} {r : ℕ} {d : Bool}
    (h : (qSide d (qForceMasks ws)).testBit r = true) :
    ∃ w, QForcePrivate ws w r d ∧ ∃ s, QForcePrivate ws w s (!d) := by
  obtain ⟨w,hm,hw,hn⟩ := qForceFold_bit h
  obtain ⟨s,hs⟩ := Nat.exists_testBit_of_ne_zero hn
  exact ⟨w,qSigned_private hm hw,s,qSigned_private hm hs⟩
theorem kwForce_sound {n d : ℕ} {ws : List W} (rows cols : ℕ → Bool)
    (hp : ∀ i < n, ∀ j < d, (qForceMasks ws).1.testBit (i*d+j) = true → rows i = true ∧ cols j = false)
    (hn : ∀ i < n, ∀ j < d, (qForceMasks ws).2.testBit (i*d+j) = true → rows i = false ∧ cols j = true) :
    kwForce n d (kwRowStarts d n) ws = true := by
  simp only [kwForce,Bool.and_eq_true,beq_iff_eq]
  constructor
  · by_contra h
    obtain ⟨i,hi,⟨j,hj,h1⟩,j',hj',h2⟩ := kwRows_overlap h
    have := (hp i hi j hj h1).1
    have := (hn i hi j' hj' h2).1
    simp_all
  · by_contra h
    obtain ⟨j,hj,⟨i,hi,h1⟩,i',hi',h2⟩ := kwCols_overlap h
    have := (hp i hi j hj h1).2
    have := (hn i' hi' j hj h2).2
    simp_all
theorem qForce_private_data {M : ℕ} {ws : List W} {w : W} {ps lanes : List (ℕ × ℕ)} {r : ℕ} {d : Bool}
    (hf : ∀ v ∈ ws, WWF M ps lanes v) (hp : QForcePrivate ws w r d) :
    ∃ hr : r < ps.length,
      QUniq (ws.map W.tt).toFinset w.tt ps[r].1 ps[r].2 ∧ QDir d w.tt ps[r].1 ps[r].2 := by
  obtain ⟨hm,h1,h0,hu⟩ := hp
  rw [WWF_testBit_s1 (hf w hm)] at h1
  by_cases hr : r < ps.length
  · rw [dite_eq_left hr] at h1
    rw [WWF_testBit_s0 (hf w hm),dite_eq_left hr] at h0
    refine ⟨hr,?_,?_⟩
    · intro v hv hne
      obtain ⟨u,hmu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      have hot : u.s1.testBit r = true := by
        rw [WWF_testBit_s1 (hf u hmu),dite_eq_left hr]
        simpa using hne
      exact congrArg W.tt (hu u hmu hot)
    · unfold QDir
      cases hP : w.tt.testBit ps[r].1 <;> cases hN : w.tt.testBit ps[r].2 <;> cases d <;> simp_all
  · simp [hr] at h1
theorem qForce_endpoints {M : ℕ} {ws : List W} {ps ns : List ℕ} {lanes : List (ℕ × ℕ)} {d : Bool}
    (q : Q2Fact (kwPairs ps ns) (ws.map W.tt).toFinset) (hf : ∀ v ∈ ws, WWF M (kwPairs ps ns) lanes v)
    {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length)
    (h : (qSide d (qForceMasks ws)).testBit (i*ns.length+j) = true) :
    q.word.testBit ps[i] = d ∧ q.word.testBit ns[j] = !d := by
  obtain ⟨v,pv,r,pr⟩ := qForce_private h
  obtain ⟨_,u1,d1⟩ := qForce_private_data hf pv
  obtain ⟨hr,u2,d2⟩ := qForce_private_data hf pr
  rw [kwPairs_get hi hj] at u1 d1
  have hm : (ps[i],ns[j]) ∈ kwPairs ps ns := kwPairs_get hi hj ▸ List.getElem_mem (kwPairs_index_lt hi hj)
  have hm' := List.getElem_mem hr
  have opp : v.tt.testBit ps[i] ≠ v.tt.testBit (kwPairs ps ns)[r].1 := by
    rw [d1.1, d2.1]; cases d <;> decide
  obtain ⟨hpos,hneg⟩ := qShared_forced q hm (by simpa only [Prod.mk.eta] using hm') u1 u2 opp
  exact ⟨hpos.trans d1.1,hneg.trans d1.2⟩
theorem qForce_mkPairs {M t : ℕ} {cells : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
    (q : Q2Fact (mkPairs0 M t cells) (ws.map W.tt).toFinset)
    (hf : ∀ v ∈ ws, WWF M (mkPairs0 M t cells) lanes v) :
    kwForce (kwPos M t cells).length (kwNeg M t cells).length
      (kwRowStarts (kwNeg M t cells).length (kwPos M t cells).length) ws = true := by
  let ps := kwPos M t cells; let ns := kwNeg M t cells
  let rows := fun i => if hh : i < ps.length then q.word.testBit ps[i] else false
  let cols := fun j => if hh : j < ns.length then q.word.testBit ns[j] else false
  apply kwForce_sound rows cols
  · intro i hi j hj h
    have hh := qForce_endpoints (ps := ps) (ns := ns) (d := true) q hf hi hj h
    have hi' : i < ps.length := hi
    have hj' : j < ns.length := hj
    simpa [rows,cols,hi',hj'] using hh
  · intro i hi j hj h
    have hh := qForce_endpoints (ps := ps) (ns := ns) (d := false) q hf hi hj h
    have hi' : i < ps.length := hi
    have hj' : j < ns.length := hj
    simpa [rows,cols,hi',hj'] using hh
theorem nbeq0 (a : ℕ) : Nat.beq a 0 = (a == 0) := by
  by_cases h : a = 0
  · subst h; rfl
  · have h1 : Nat.beq a 0 = false := by
      cases hh : Nat.beq a 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hh) h
    rw [h1]; symm; simpa using h
theorem qCovS_eq (ws : List W) : qCovS ws = qUnsignedCovers ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have e : qCovS (w :: ws) = stP (qCovS ws)
      (fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) := rfl
    rw [e, stP_eq, ih]
    simp only [stT_eq, qUnsignedCovers]
    rfl
theorem qForceFoldS_eq (dup : ℕ) (ws : List W) : qForceFoldS dup ws = qForceFold dup ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have e : qForceFoldS dup (w :: ws) = stP (qForceFoldS dup ws)
      (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
        stT (Nat.land u w.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
            (t1, t2) (Nat.beq p 0)) := rfl
    rw [e, stP_eq, ih]
    simp only [stT_eq, qForceFold, qSignedMasks, qPairOr, nbeq0]
    generalize qForceFold dup ws = tail
    obtain ⟨t1, t2⟩ := tail
    have e1 : Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0 = (w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0 := rfl
    have e2 : Nat.xor (Nat.xor w.s1 (Nat.land w.s1 dup)) ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0)
        = (w.s1 ^^^ (w.s1 &&& dup)) ^^^ ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0) := rfl
    simp only [e1, e2]
    by_cases hp : ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0) = 0
    · simp [hp]
    · by_cases hq : ((w.s1 ^^^ (w.s1 &&& dup)) ^^^ ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0)) = 0
      · simp [hp, hq]
        cases ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0 == 0) <;> rfl
      · simp [hp, hq]
        rw [beq_false_of_ne hp, beq_false_of_ne hq]
theorem fdN_bit {a s r : ℕ} (h : (fdN a s).testBit r = true) : a.testBit r = true ∨ a.testBit (r + s) = true := by
  have h' : (a ||| (a >>> s)).testBit r = true := h
  rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true, Nat.add_comm s r] at h'
  exact h'
theorem fdN_ex {x a c d : ℕ} (ha : ∀ r, a.testBit r = true → ∃ t, x.testBit (r + t * d) = true) :
    ∀ r, (fdN a (Nat.mul c d)).testBit r = true → ∃ t, x.testBit (r + t * d) = true := by
  intro r h
  rcases fdN_bit h with h | h
  · exact ha r h
  · obtain ⟨t, ht⟩ := ha _ h
    refine ⟨c + t, ?_⟩
    have e : r + (c + t) * d = r + Nat.mul c d + t * d := by
      show r + (c + t) * d = r + c * d + t * d
      rw [Nat.add_mul]; omega
    rw [e]; exact ht
theorem colT_bit {d x r : ℕ} (h : (colT d x).testBit r = true) : ∃ t, x.testBit (r + t * d) = true :=
  fdN_ex (fdN_ex (fdN_ex (fdN_ex (fdN_ex (fun r h => ⟨0, by simpa using h⟩))))) r h
theorem rowT_bit {n d L x i : ℕ} (hd : 0 < d) (hL : ∀ i < n, L.testBit (i * d + (d - 1)) = false) (hi : i < n)
    (h : (rowT L x).testBit (i * d + (d - 1)) = true) : ∃ j < d, x.testBit (i * d + j) = true := by
  by_contra hc
  have hz : ∀ j < d, x.testBit (i * d + j) = false := by
    intro j hj
    cases hx : x.testBit (i * d + j)
    · rfl
    · exact absurd ⟨j, hj, hx⟩ hc
  have h' : (((x &&& L) + L) ||| x).testBit (i * d + (d - 1)) = true := h
  rw [Nat.testBit_lor, hz (d - 1) (by omega), Bool.or_false] at h'
  generalize hm : i * d = m at *
  have hA : ∀ r, m ≤ r → ((x &&& L) % 2 ^ (m + d)).testBit r = false := by
    intro r hr
    rw [Nat.testBit_mod_two_pow, Nat.testBit_land]
    by_cases hr2 : r < m + d
    · have := hz (r - m) (by omega)
      rw [show m + (r - m) = r by omega] at this
      simp [this]
    · simp [hr2]
  have hB : L % 2 ^ (m + d) < 2 ^ (m + (d - 1)) := by
    apply Nat.lt_pow_two_of_testBit
    intro r hr
    rw [Nat.testBit_mod_two_pow]
    by_cases hr2 : r < m + d
    · rw [show r = m + (d - 1) by omega, ← hm, hL i hi]; simp
    · simp [hr2]
  have key : (x &&& L) % 2 ^ (m + d) + L % 2 ^ (m + d) < 2 ^ (m + (d - 1)) := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · have hm0 : m = 0 := by rw [← hm, h0]; simp
      have : (x &&& L) % 2 ^ (m + d) < 2 ^ 0 := Nat.lt_pow_two_of_testBit _ (fun r hr => hA r (by omega))
      have e : (2:ℕ) ^ 0 = 1 := rfl
      omega
    · have hprev : L.testBit (m - 1) = false := by
        have := hL (i - 1) (by omega)
        have e : (i - 1) * d + (d - 1) = m - 1 := by
          rw [Nat.sub_mul, hm]; have : d ≤ m := by rw [← hm]; exact Nat.le_mul_of_pos_left d h0
          omega
        rwa [e] at this
      have hmd : d ≤ m := by rw [← hm]; exact Nat.le_mul_of_pos_left d h0
      have hA' : (x &&& L) % 2 ^ (m + d) < 2 ^ (m - 1) := by
        apply Nat.lt_pow_two_of_testBit
        intro r hr
        by_cases e : r = m - 1
        · rw [e, Nat.testBit_mod_two_pow, Nat.testBit_land, hprev]; simp
        · exact hA r (by omega)
      have hlo : (L % 2 ^ (m + d)) % 2 ^ m < 2 ^ (m - 1) := by
        apply Nat.lt_pow_two_of_testBit
        intro r hr
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        by_cases e : r = m - 1
        · rw [e, hprev]; simp
        · have : ¬ r < m := by omega
          simp [this]
      have hhi : (L % 2 ^ (m + d)) / 2 ^ m < 2 ^ (d - 1) := by
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add]; exact hB
      have hdm := Nat.div_add_mod (L % 2 ^ (m + d)) (2 ^ m)
      have e2 : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.pow_succ]
        omega
      have hmul : 2 ^ m * ((L % 2 ^ (m + d)) / 2 ^ m + 1) ≤ 2 ^ m * 2 ^ (d - 1) := Nat.mul_le_mul_left _ hhi
      rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add] at hmul
      omega
  have hlt : ((x &&& L) + L) % 2 ^ (m + d) < 2 ^ (m + (d - 1)) := by
    rw [Nat.add_mod]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) key
  have hf := Nat.testBit_lt_two_pow hlt
  rw [Nat.testBit_mod_two_pow] at hf
  have : m + (d - 1) < m + d := by omega
  simp [this, h'] at hf
theorem kwTop_bit {n d r : ℕ} : (kwTop n d).testBit r = true ↔ ∃ i < n, 0 < d ∧ r = i * d + (d - 1) := by
  have e : kwTop n d = (kwRowStarts d n * 2 ^ d) >>> 1 := rfl
  rw [e, Nat.testBit_shiftRight, Nat.testBit_mul_two_pow, Bool.and_eq_true, decide_eq_true_eq, kwRowStarts_bit]
  constructor
  · rintro ⟨h1, i, hi, h2⟩
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp at h2
    · exact ⟨i, hi, h0, by omega⟩
  · rintro ⟨i, hi, h0, h⟩
    exact ⟨by omega, i, hi, by omega⟩
theorem kwFull_bit {n d r : ℕ} : (kwFull n d).testBit r = true ↔ r < n * d := by
  have e : kwFull n d = 2 ^ (n * d) - 1 := rfl
  rw [e, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
theorem kwForceM_of {n d : ℕ} {ws : List W} (h : kwForce n d (kwRowStarts d n) ws = true) :
    kwForceM d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) ws = true := by
  unfold kwForceM
  simp only [stP_eq, stT_eq, qCovS_eq, qForceFoldS_eq]
  unfold kwForce qForceMasks at h
  dsimp only at h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  obtain ⟨hr, hc⟩ := h
  generalize (qForceFold (qUnsignedCovers ws).2 ws).1 = a1 at *
  generalize (qForceFold (qUnsignedCovers ws).2 ws).2 = a2 at *
  have hfull : ∀ a q : ℕ, (Nat.land a (kwFull n d)).testBit q = true → a.testBit q = true ∧ q < n * d := by
    intro a q hq
    have hq' : (a &&& kwFull n d).testBit q = true := hq
    rw [Nat.testBit_land, Bool.and_eq_true, kwFull_bit] at hq'
    exact hq'
  have hrow : Nat.land (kwTop n d) (Nat.land (rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a1 (kwFull n d)))
      (rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a2 (kwFull n d)))) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.zero_testBit]
    by_contra hne
    rw [Bool.not_eq_false] at hne
    have hne' : (kwTop n d &&& (rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a1 (kwFull n d)) &&&
      rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a2 (kwFull n d)))).testBit r = true := hne
    rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, kwTop_bit] at hne'
    obtain ⟨⟨i, hi, hd, rfl⟩, h1, h2⟩ := hne'
    have hL : ∀ i < n, (Nat.xor (kwFull n d) (kwTop n d)).testBit (i * d + (d - 1)) = false := by
      intro i hi
      have e : (Nat.xor (kwFull n d) (kwTop n d)) = kwFull n d ^^^ kwTop n d := rfl
      have hlt : i * d + (d - 1) < n * d := by
        have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
        rw [Nat.add_mul] at this; omega
      rw [e, Nat.testBit_xor, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
    obtain ⟨j1, hj1, hx⟩ := rowT_bit hd hL hi h1
    obtain ⟨j2, hj2, hy⟩ := rowT_bit hd hL hi h2
    have b : (kwRowBits (kwRowStarts d n) d a1 &&& kwRowBits (kwRowStarts d n) d a2).testBit (i * d) = true := by
      simp only [kwRowBits, Nat.testBit_land, Bool.and_eq_true, kwRowStarts_bit, kwSpan_testBit, Nat.mul_one]
      exact ⟨⟨⟨i, hi, rfl⟩, j1, hj1, (hfull _ _ hx).1⟩, ⟨i, hi, rfl⟩, j2, hj2, (hfull _ _ hy).1⟩
    rw [hr] at b; simp at b
  have hcol : Nat.land (Nat.sub (Nat.pow 2 d) 1) (Nat.land (colT d (Nat.land a1 (kwFull n d))) (colT d (Nat.land a2 (kwFull n d)))) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.zero_testBit]
    by_contra hne
    rw [Bool.not_eq_false] at hne
    have hne' : ((2 ^ d - 1) &&& (colT d (Nat.land a1 (kwFull n d)) &&& colT d (Nat.land a2 (kwFull n d)))).testBit r = true := hne
    rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hne'
    obtain ⟨hrd, h1, h2⟩ := hne'
    obtain ⟨t1, hx⟩ := colT_bit h1
    obtain ⟨t2, hy⟩ := colT_bit h2
    have tn : ∀ t, r + t * d < n * d → t < n := by
      intro t ht
      exact Nat.lt_of_mul_lt_mul_right (a := d) (by omega)
    have b : (kwColBits n d a1 &&& kwColBits n d a2).testBit r = true := by
      simp only [kwColBits, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, kwSpan_testBit]
      exact ⟨⟨hrd, t1, tn _ (hfull _ _ hx).2, (hfull _ _ hx).1⟩, hrd, t2, tn _ (hfull _ _ hy).2, (hfull _ _ hy).1⟩
    rw [hc] at b; simp at b
  rw [hrow, hcol]
  cases Nat.beq (Nat.land a1 (kwFull n d)) 0 <;> cases Nat.beq (Nat.land a2 (kwFull n d)) 0 <;> rfl
theorem shW_eq (D : ℕ) (ws : List W) : shW D ws = ws.map fun w =>
    (⟨w.tt, w.lo >>> D, w.hi >>> D, w.s0 >>> D, w.s1 >>> D, w.a, w.b, w.c⟩ : W) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have e : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
      Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
    rw [e, ih]; rfl
theorem preD_eq (M t : ℕ) (cells : List ℕ) :
    preD (kwPos M t cells).length (kwNeg M t cells).length = (mkPre (mkPairs0 M t cells)).length := by
  have e : mkPairs0 M t cells = kwPairs (kwPos M t cells) (kwNeg M t cells) := rfl
  rw [mkPre_length, e, kwPairs_length]
  unfold preD
  cases h : Nat.ble (Nat.mul (kwPos M t cells).length (kwNeg M t cells).length) 64
  · have : ¬ (kwPos M t cells).length * (kwNeg M t cells).length ≤ 64 := fun hh => by
      rw [← Nat.ble_eq] at hh
      exact Bool.false_ne_true (h.symm.trans hh)
    rw [if_neg this]
  · have hh : (kwPos M t cells).length * (kwNeg M t cells).length ≤ 64 := Nat.ble_eq.mp h
    rw [if_pos hh]
theorem loOf_shift (A P : List (ℕ × ℕ)) (w : ℕ) : loOf (A ++ P) w >>> A.length = loOf P w := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_shiftRight, testBit_loOf, testBit_loOf]
  by_cases hr : r < P.length
  · have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
    rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
    simp
  · have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
    rw [dif_neg hr, dif_neg h2]
theorem hiOf_shift (A P : List (ℕ × ℕ)) (w : ℕ) : hiOf (A ++ P) w >>> A.length = hiOf P w := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_shiftRight, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < P.length
  · have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
    rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
    simp
  · have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
    rw [dif_neg hr, dif_neg h2]
theorem WWF_shift {M : ℕ} {A P lanes : List (ℕ × ℕ)} {w : W} (h : WWF M (A ++ P) lanes w) :
    WWF M P lanes ⟨w.tt, w.lo >>> A.length, w.hi >>> A.length, w.s0 >>> A.length, w.s1 >>> A.length, w.a, w.b, w.c⟩ where
  sub := h.sub
  hlo := by show w.lo >>> A.length = _; rw [h.hlo, loOf_shift]
  hhi := by show w.hi >>> A.length = _; rw [h.hhi, hiOf_shift]
  hs1 := by show w.s1 >>> A.length = (w.lo >>> A.length) ^^^ (w.hi >>> A.length); rw [h.hs1, Nat.shiftRight_xor_distrib]
  hs0 := by show w.s0 >>> A.length = (w.lo >>> A.length) &&& (w.s1 >>> A.length); rw [h.hs0, Nat.shiftRight_and_distrib]
  ha := h.ha
  hb := h.hb
  hc := h.hc
theorem qForce_shift {M t : ℕ} {cells : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
    (q : Q2Fact (mkPairs M t cells) (ws.map W.tt).toFinset)
    (hf : ∀ v ∈ ws, WWF M (mkPairs M t cells) lanes v) :
    kwForce (kwPos M t cells).length (kwNeg M t cells).length
      (kwRowStarts (kwNeg M t cells).length (kwPos M t cells).length)
      (shW (preD (kwPos M t cells).length (kwNeg M t cells).length) ws) = true := by
  rw [preD_eq, shW_eq]
  have e : (ws.map fun w => (⟨w.tt, w.lo >>> (mkPre (mkPairs0 M t cells)).length, w.hi >>> (mkPre (mkPairs0 M t cells)).length,
      w.s0 >>> (mkPre (mkPairs0 M t cells)).length, w.s1 >>> (mkPre (mkPairs0 M t cells)).length, w.a, w.b, w.c⟩ : W)).map W.tt
      = ws.map W.tt := by
    rw [List.map_map]; rfl
  refine qForce_mkPairs (lanes := lanes) ?_ ?_
  · rw [e]
    exact ⟨q.word, q.color, q.mono, fun i j h => q.covers i j (List.mem_append_right _ h)⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact WWF_shift (hf u hu)
theorem bleS (D p : ℕ) : Nat.ble (Nat.pow 2 D) p = !Nat.beq (Nat.shiftRight p D) 0 := by
  have e : Nat.shiftRight p D = p / 2 ^ D := Nat.shiftRight_eq_div_pow p D
  rw [e]
  cases h : Nat.ble (Nat.pow 2 D) p
  · have h1 : ¬ 2 ^ D ≤ p := fun hh => by
      have := Nat.ble_eq.mpr hh
      exact Bool.false_ne_true (h.symm.trans this)
    rw [Nat.div_eq_of_lt (by omega)]; rfl
  · have h1 : 2 ^ D ≤ p := Nat.ble_eq.mp h
    have h2 : 0 < p / 2 ^ D := Nat.div_pos h1 (Nat.two_pow_pos D)
    cases h3 : Nat.beq (p / 2 ^ D) 0
    · rfl
    · have := Nat.beq_eq.mp h3; omega
theorem qCovS_sh (D : ℕ) (ws : List W) :
    qCovS (shW D ws) = (Nat.shiftRight (qCovS ws).1 D, Nat.shiftRight (qCovS ws).2 D) := by
  induction ws with
  | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
  | cons w ws ih =>
    have e1 : ∀ (v : W) (vs : List W), qCovS (v :: vs) =
        (v.s1 ||| (qCovS vs).1, (v.s1 &&& (qCovS vs).1) ||| (qCovS vs).2) := by
      intro v vs
      have h : qCovS (v :: vs) = stP (qCovS vs) (fun c1 c2 => stT c1 fun u => stT c2 fun dd =>
        (Nat.lor v.s1 u, Nat.lor (Nat.land v.s1 u) dd)) := rfl
      rw [h]; simp only [stP_eq, stT_eq]; rfl
    have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
      Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
    rw [e2, e1, e1, ih]
    refine Prod.ext ?_ ?_
    · exact (Nat.shiftRight_or_distrib).symm
    · change ((w.s1 >>> D) &&& ((qCovS ws).1 >>> D)) ||| ((qCovS ws).2 >>> D) = ((w.s1 &&& (qCovS ws).1) ||| (qCovS ws).2) >>> D
      rw [Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib]
theorem qFoldR_sh (D dup : ℕ) (ws : List W) :
    qForceFoldS (Nat.shiftRight dup D) (shW D ws) =
      (Nat.shiftRight (qFoldR (Nat.pow 2 D) dup ws).1 D, Nat.shiftRight (qFoldR (Nat.pow 2 D) dup ws).2 D) := by
  induction ws with
  | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
  | cons w ws ih =>
    have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
      Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
    have f1 : ∀ (dp : ℕ) (v : W) (vs : List W), qForceFoldS dp (v :: vs) =
        stP (qForceFoldS dp vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor v.s1 (Nat.land v.s1 dp)) fun u =>
        stT (Nat.land u v.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
            (t1, t2) (Nat.beq p 0)) := fun _ _ _ => rfl
    have f2 : ∀ (v : W) (vs : List W), qFoldR (Nat.pow 2 D) dup (v :: vs) =
        stP (qFoldR (Nat.pow 2 D) dup vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor v.s1 (Nat.land v.s1 dup)) fun u =>
        stT (Nat.land u v.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble (Nat.pow 2 D) q))
            (Nat.ble (Nat.pow 2 D) p)) := fun _ _ => rfl
    rw [e2, f1, f2, ih]
    simp only [stP_eq, stT_eq, bleS]
    have eu : Nat.xor (Nat.shiftRight w.s1 D) (Nat.land (Nat.shiftRight w.s1 D) (Nat.shiftRight dup D)) =
        Nat.shiftRight (Nat.xor w.s1 (Nat.land w.s1 dup)) D := by
      change (w.s1 >>> D) ^^^ ((w.s1 >>> D) &&& (dup >>> D)) = (w.s1 ^^^ (w.s1 &&& dup)) >>> D
      rw [Nat.shiftRight_xor_distrib, Nat.shiftRight_and_distrib]
    rw [eu]
    generalize Nat.xor w.s1 (Nat.land w.s1 dup) = u
    have ep : Nat.land (Nat.shiftRight u D) (Nat.shiftRight w.s0 D) = Nat.shiftRight (Nat.land u w.s0) D := by
      change (u >>> D) &&& (w.s0 >>> D) = (u &&& w.s0) >>> D
      rw [Nat.shiftRight_and_distrib]
    rw [ep]
    generalize Nat.land u w.s0 = p
    have eq : Nat.xor (Nat.shiftRight u D) (Nat.shiftRight p D) = Nat.shiftRight (Nat.xor u p) D := by
      change (u >>> D) ^^^ (p >>> D) = (u ^^^ p) >>> D
      rw [Nat.shiftRight_xor_distrib]
    rw [eq]
    generalize Nat.xor u p = q
    have eo : ∀ a b : ℕ, Nat.lor (Nat.shiftRight a D) (Nat.shiftRight b D) = Nat.shiftRight (Nat.lor a b) D := by
      intro a b
      change (a >>> D) ||| (b >>> D) = (a ||| b) >>> D
      rw [Nat.shiftRight_or_distrib]
    rw [eo, eo]
    cases Nat.beq (Nat.shiftRight p D) 0 <;> cases Nat.beq (Nat.shiftRight q D) 0 <;> rfl
theorem kwForceR_eq (d L H cm full D : ℕ) (ws : List W) :
    kwForceR d L H cm full D ws = kwForceM d L H cm full (shW D ws) := by
  unfold kwForceR kwForceM
  simp only [stP_eq, stT_eq]
  rw [qCovS_sh]
  simp only [qFoldR_sh]

def pickM (I : List W) : ℕ → List W :=
  List.rec (motive := fun _ => ℕ → List W) (fun _ => [])
    (fun w _ ih m => Bool.rec (motive := fun _ => List W) (ih (Nat.div m 2)) (w :: ih (Nat.div m 2)) (Nat.beq (Nat.mod m 2) 1)) I
def rootM (b : ℕ) (I : List W) (m : ℕ) : St := ⟨0, Nat.sub b (sumC (pickM I m)), pickM I m⟩
theorem all_of_eq {L R : List St} {f : St → Bool} (e : L = R) (h : R.all f = true) : L.all f = true := by
  subst e; exact h
theorem tb_ndf (x y r : ℕ) : (ndf x y).testBit r = (x.testBit r && !y.testBit r) := by
  have e : ndf x y = x ^^^ (x &&& y) := rfl
  rw [e, Nat.testBit_xor, Nat.testBit_land]
  cases x.testBit r <;> cases y.testBit r <;> rfl
theorem tb_lor (x y r : ℕ) : (Nat.lor x y).testBit r = (x.testBit r || y.testBit r) := Nat.testBit_lor x y r
theorem tb_land (x y r : ℕ) : (Nat.land x y).testBit r = (x.testBit r && y.testBit r) := Nat.testBit_land x y r
theorem tb_xor (x y r : ℕ) : (Nat.xor x y).testBit r = (x.testBit r ^^ y.testBit r) := Nat.testBit_xor x y r
theorem tb_shr (x D r : ℕ) : (Nat.shiftRight x D).testBit r = x.testBit (D + r) := Nat.testBit_shiftRight x
theorem bne0 {x : ℕ} (h : Nat.beq x 0 = false) : ∃ r, x.testBit r = true := by
  apply Nat.exists_testBit_of_ne_zero
  intro e; subst e; exact Bool.noConfusion h
theorem mulRow {d : ℕ} (hd : 0 < d) : ∀ (n z : ℕ), z < 2 ^ n → (∀ k, z.testBit k = true → k % d = 0) →
    ∀ r, (z * (2 ^ d - 1)).testBit r = true → z.testBit (r / d * d) = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z hz hk r hr
    by_cases z0 : z = 0
    · subst z0; simp at hr
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hz; omega
      · exact h
    have hlow : z % 2 ^ d ≤ 1 := by
      have : z % 2 ^ d < 2 ^ 1 := by
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        rw [Nat.testBit_mod_two_pow]
        by_cases h1 : i < d
        · cases hb : z.testBit i
          · simp
          · have := hk i hb; rw [Nat.mod_eq_of_lt h1] at this; omega
        · simp [h1]
      omega
    have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
    have hb : z % 2 ^ d * (2 ^ d - 1) < 2 ^ d := by
      calc _ ≤ 1 * (2 ^ d - 1) := Nat.mul_le_mul_right _ hlow
        _ < 2 ^ d := by omega
    have e : z * (2 ^ d - 1) = 2 ^ d * (z / 2 ^ d * (2 ^ d - 1)) + z % 2 ^ d * (2 ^ d - 1) := by
      conv_lhs => rw [← Nat.div_add_mod z (2 ^ d)]
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [e, Nat.testBit_two_pow_mul_add _ hb] at hr
    by_cases h : r < d
    · rw [ite_eq_left h] at hr
      rw [Nat.div_eq_of_lt h, Nat.zero_mul]
      have : z % 2 ^ d = 1 := by
        rcases Nat.lt_or_ge (z % 2 ^ d) 1 with h0 | h0
        · have : z % 2 ^ d = 0 := by omega
          rw [this, Nat.zero_mul, Nat.zero_testBit] at hr; exact Bool.noConfusion hr
        · omega
      have h2 : (z % 2 ^ d).testBit 0 = true := by rw [this]; rfl
      rw [Nat.testBit_mod_two_pow] at h2
      simpa [hd] using h2
    · rw [ite_eq_right h] at hr
      have hlt : z / 2 ^ d < 2 ^ (n - d) := by
        by_cases hdn : d ≤ n
        · rw [Nat.div_lt_iff_lt_mul hpos, ← Nat.pow_add]; rwa [Nat.sub_add_cancel hdn]
        · have : z < 2 ^ d := Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.div_eq_of_lt this]; exact Nat.two_pow_pos _
      have h3 := ih (n - d) (by omega) (z / 2 ^ d) hlt (by
        intro k hk2
        rw [Nat.testBit_div_two_pow] at hk2
        have := hk _ hk2
        rwa [Nat.add_mod_right] at this) (r - d) hr
      rw [Nat.testBit_div_two_pow] at h3
      have e2 : (r - d) / d * d + d = r / d * d := by
        have : r / d = (r - d) / d + 1 := by
          conv_lhs => rw [show r = (r - d) + d by omega]
          exact Nat.add_div_right _ hd
        rw [this, Nat.add_mul, Nat.one_mul]
      rwa [e2] at h3
theorem rowS_bit {n d x r : ℕ} (hd : 0 < d)
    (h : (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) x).testBit r = true) :
    r < n * d ∧ ∃ r', r' / d = r / d ∧ x.testBit r' = true := by
  have hL : ∀ i < n, (Nat.xor (kwFull n d) (kwTop n d)).testBit (i * d + (d - 1)) = false := by
    intro i hi
    have hlt : i * d + (d - 1) < n * d := by
      have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
      rw [Nat.add_mul] at this; omega
    rw [tb_xor, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
  generalize hz : Nat.shiftRight (Nat.land (kwTop n d) (rowT (Nat.xor (kwFull n d) (kwTop n d)) x)) (Nat.pred d) = z at *
  have hzb : ∀ k, z.testBit k = true → ∃ i < n, k = i * d ∧ ∃ j < d, x.testBit (i * d + j) = true := by
    intro k hk
    rw [← hz, tb_shr, tb_land, Bool.and_eq_true, kwTop_bit] at hk
    obtain ⟨⟨i, hi, _, e⟩, h2⟩ := hk
    have e' : d - 1 + k = i * d + (d - 1) := e
    refine ⟨i, hi, by omega, ?_⟩
    have h2' : (rowT (Nat.xor (kwFull n d) (kwTop n d)) x).testBit (d - 1 + k) = true := h2
    rw [e'] at h2'
    exact rowT_bit hd hL hi h2'
  have h' : (z * (2 ^ d - 1)).testBit r = true := by rw [← hz]; exact h
  have h1 := mulRow hd z z Nat.lt_two_pow_self (fun k hk => by
    obtain ⟨i, _, e, _⟩ := hzb k hk; rw [e]; exact Nat.mul_mod_left i d) r h'
  obtain ⟨i, hi, e, j, hj, hx⟩ := hzb _ h1
  have ei : r / d = i := Nat.eq_of_mul_eq_mul_right hd e
  refine ⟨?_, i * d + j, ?_, hx⟩
  · rw [← Nat.div_lt_iff_lt_mul hd, ei]; exact hi
  · rw [ei, Nat.mul_comm i d, Nat.mul_add_div hd, Nat.div_eq_of_lt hj, Nat.add_zero]
theorem mulCol {d c : ℕ} (hd : 0 < d) (hc : c < 2 ^ d) : ∀ n, c * kwRowStarts d n < 2 ^ (n * d) ∧
    ∀ r, (c * kwRowStarts d n).testBit r = true → r < n * d ∧ c.testBit (r % d) = true := by
  intro n
  induction n with
  | zero => exact ⟨by simp [kwRowStarts], fun r h => by simp [kwRowStarts] at h⟩
  | succ n ih =>
    have hlt : kwRowStarts d n < 2 ^ (n * d) := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      cases hb : (kwRowStarts d n).testBit i
      · rfl
      · obtain ⟨j, hj, e⟩ := (kwRowStarts_bit d n i).mp hb
        have : j * d < n * d := Nat.mul_lt_mul_of_pos_right hj hd
        omega
    have e0 : kwRowStarts d (n + 1) = 2 ^ (n * d) * 1 + kwRowStarts d n := by
      rw [Nat.two_pow_add_eq_or_of_lt hlt, Nat.mul_one, Nat.or_comm]; rfl
    have e : c * kwRowStarts d (n + 1) = 2 ^ (n * d) * c + c * kwRowStarts d n := by
      rw [e0, Nat.mul_add, Nat.mul_one, Nat.mul_comm c]
    constructor
    · rw [e, Nat.add_mul, Nat.one_mul, Nat.pow_add]
      calc _ < 2 ^ (n * d) * c + 2 ^ (n * d) := Nat.add_lt_add_left ih.1 _
        _ = 2 ^ (n * d) * (c + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ _ := Nat.mul_le_mul_left _ hc
    · intro r hr
      rw [e, Nat.testBit_two_pow_mul_add _ ih.1] at hr
      by_cases h : r < n * d
      · rw [ite_eq_left h] at hr
        obtain ⟨h1, h2⟩ := ih.2 r hr
        exact ⟨by rw [Nat.add_mul]; omega, h2⟩
      · rw [ite_eq_right h] at hr
        have hrd : r - n * d < d := by
          by_contra hge
          have : c < 2 ^ (r - n * d) := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.testBit_lt_two_pow this] at hr; exact Bool.noConfusion hr
        refine ⟨by rw [Nat.add_mul]; omega, ?_⟩
        have : r % d = r - n * d := by
          conv_lhs => rw [show r = (r - n * d) + n * d by omega]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrd]
        rwa [this]
theorem colS_bit {n d x r : ℕ} (hd : 0 < d)
    (h : (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) x).testBit r = true) :
    r < n * d ∧ ∃ r', r' % d = r % d ∧ x.testBit r' = true := by
  have hc : Nat.land (Nat.sub (Nat.pow 2 d) 1) (colT d x) < 2 ^ d := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [tb_land]
    have : (Nat.sub (Nat.pow 2 d) 1).testBit i = false := by
      have e : Nat.sub (Nat.pow 2 d) 1 = 2 ^ d - 1 := rfl
      rw [e, Nat.testBit_two_pow_sub_one]; simp; omega
    rw [this]; rfl
  obtain ⟨h1, h2⟩ := (mulCol hd hc n).2 r h
  refine ⟨h1, ?_⟩
  rw [tb_land, Bool.and_eq_true] at h2
  obtain ⟨t, ht⟩ := colT_bit h2.2
  exact ⟨r % d + t * d, by rw [Nat.add_mul_mod_self_right, Nat.mod_mod], ht⟩
theorem vAll_eq (D U : ℕ) (k : List V → Bool) (ws : List W) : ∀ acc, vAll D U k ws acc = k ((ws.map (vOf D U)).reverse ++ acc) := by
  induction ws with
  | nil => intro acc; rfl
  | cons w ws ih =>
    intro acc
    have e : vAll D U k (w :: ws) acc = vAll D U k ws (vOf D U w :: acc) := rfl
    rw [e, ih]; simp
theorem vUpd_eq (on : ℕ) (k : List V → Bool) (vs : List V) : ∀ acc, vUpd on k vs acc = k ((vs.map (vUp1 on)).reverse ++ acc) := by
  induction vs with
  | nil => intro acc; rfl
  | cons v vs ih =>
    intro acc
    have e : vUpd on k (v :: vs) acc = vUpd on k vs (vUp1 on v :: acc) := rfl
    rw [e, ih]; simp
def orF (f : V → ℕ) : List V → ℕ → ℕ
  | [], a => a
  | v :: vs, a => orF f vs (Nat.lor a (f v))
def dupF : List V → ℕ → ℕ → ℕ
  | [], _, e => e
  | v :: vs, c, e => dupF vs (Nat.lor c v.c) (Nat.lor e (Nat.land c v.c))
theorem vAcc_eq (k : ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) : ∀ a b c e,
    vAcc k vs a b c e = k (orF V.p vs a) (orF V.m vs b) (orF V.c vs c) (dupF vs c e) := by
  induction vs with
  | nil => intros; rfl
  | cons v vs ih =>
    intro a b c e
    have h : vAcc k (v :: vs) a b c e = vAcc k vs (Nat.lor a v.p) (Nat.lor b v.m) (Nat.lor c v.c) (Nat.lor e (Nat.land c v.c)) := rfl
    rw [h, ih]; rfl
theorem orF_bit (f : V → ℕ) (r : ℕ) (vs : List V) : ∀ a, (a.testBit r = true ∨ ∃ v ∈ vs, (f v).testBit r = true) →
    (orF f vs a).testBit r = true := by
  induction vs with
  | nil => intro a h; rcases h with h | ⟨v, hv, _⟩; exact h; simp at hv
  | cons v vs ih =>
    intro a h
    apply ih
    rw [tb_lor, Bool.or_eq_true]
    rcases h with h | ⟨u, hu, hb⟩
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact Or.inl (Or.inr hb)
      · exact Or.inr ⟨u, hu, hb⟩

theorem dupF_bit {r : ℕ} (L : List (V × ℕ)) : ∀ c e, (dupF (L.map Prod.fst) c e).testBit r = false →
    e.testBit r = false ∧ (c.testBit r = true → ∀ x ∈ L, x.1.c.testBit r = false) ∧
    ∀ x ∈ L, ∀ y ∈ L, x.1.c.testBit r = true → y.1.c.testBit r = true → x = y := by
  induction L with
  | nil => intro c e h; exact ⟨h, fun _ x hx => by simp at hx, fun x hx => by simp at hx⟩
  | cons z L ih =>
    intro c e h
    obtain ⟨h1, h2, h3⟩ := ih _ _ h
    rw [tb_lor, tb_land, Bool.or_eq_false_iff] at h1
    rw [tb_lor, Bool.or_eq_true] at h2
    have hz : c.testBit r = true → z.1.c.testBit r = false := by
      intro hc; have := h1.2; rw [hc, Bool.true_and] at this; exact this
    refine ⟨h1.1, ?_, ?_⟩
    · intro hc x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hz hc
      · exact h2 (Or.inl hc) x hx
    · intro x hx y hy bx by'
      rcases List.mem_cons.mp hx with ex | mx <;> rcases List.mem_cons.mp hy with ey | my
      · rw [ex, ey]
      · rw [ex] at bx; rw [h2 (Or.inr bx) y my] at by'; exact Bool.noConfusion by'
      · rw [ey] at by'; rw [h2 (Or.inr by') x mx] at bx; exact Bool.noConfusion bx
      · exact h3 x mx y my bx by'

structure QD (N d : ℕ) (T : List ℕ) where
  row : ℕ → Bool
  col : ℕ → Bool
  kap : ℕ → Option Bool
  sp : ℕ → ℕ → Bool
  sm : ℕ → ℕ → Bool
  h1 : ∀ r < N, row (r / d) = true → col (r % d) = false → ∃ t ∈ T, kap t = none ∧ sp t r = true
  h2 : ∀ r < N, row (r / d) = false → col (r % d) = true → ∃ t ∈ T, kap t = none ∧ sm t r = true
  h3 : ∀ r < N, row (r / d) = col (r % d) → ∃ t ∈ T, (kap t = some true ∧ sp t r = true) ∨ (kap t = some false ∧ sm t r = true)
  hx : ∀ t r, sp t r = true → sm t r = true → False
def VOk {N d : ℕ} {T : List ℕ} (q : QD N d T) (v : V) (t : ℕ) : Prop :=
  ((∀ r < N, v.p.testBit r = q.sp t r ∧ v.m.testBit r = q.sm t r) ∨ ((∀ r, v.p.testBit r = false ∧ v.m.testBit r = false) ∧ q.kap t ≠ none)) ∧
  (q.kap t = some true → ∀ r < N, q.sp t r = true → v.c.testBit r = true) ∧
  (q.kap t = some false → ∀ r < N, q.sm t r = true → v.c.testBit r = true)
theorem vUp1_ok {N d : ℕ} {T : List ℕ} {q : QD N d T} {v : V} {t on : ℕ} (hv : VOk q v t)
    (hon : ∀ r, on.testBit r = true → v.c.testBit r = true → r < N ∧
      ((q.kap t = some true ∧ q.sp t r = true) ∨ (q.kap t = some false ∧ q.sm t r = true))) :
    VOk q (vUp1 on v) t := by
  unfold vUp1
  cases hz : Nat.beq (Nat.land v.c on) 0
  · show VOk q (vFix v (Nat.land v.c on)) t
    unfold vFix
    have up : ∀ r, (Nat.land (Nat.land v.c on) v.p).testBit r = true → q.kap t = some true ∧ ∀ r < N, v.p.testBit r = q.sp t r := by
      intro r hr
      rw [tb_land, tb_land, Bool.and_eq_true, Bool.and_eq_true] at hr
      obtain ⟨⟨hc, ho⟩, hp⟩ := hr
      obtain ⟨hN, hk⟩ := hon r ho hc
      rcases hv.1 with he | ⟨he, _⟩
      · refine ⟨?_, fun r hr => (he r hr).1⟩
        rcases hk with hk | hk
        · exact hk.1
        · have := (he r hN).1; rw [hp] at this
          exact (q.hx t r this.symm hk.2).elim
      · rw [(he r).1] at hp; exact Bool.noConfusion hp
    have um : ∀ r, (Nat.land (Nat.land v.c on) v.m).testBit r = true → q.kap t = some false ∧ ∀ r < N, v.m.testBit r = q.sm t r := by
      intro r hr
      rw [tb_land, tb_land, Bool.and_eq_true, Bool.and_eq_true] at hr
      obtain ⟨⟨hc, ho⟩, hp⟩ := hr
      obtain ⟨hN, hk⟩ := hon r ho hc
      rcases hv.1 with he | ⟨he, _⟩
      · refine ⟨?_, fun r hr => (he r hr).2⟩
        rcases hk with hk | hk
        · have := (he r hN).2; rw [hp] at this
          exact (q.hx t r hk.2 this.symm).elim
        · exact hk.1
      · rw [(he r).2] at hp; exact Bool.noConfusion hp
    cases hp : Nat.beq (Nat.land (Nat.land v.c on) v.p) 0 <;> cases hm : Nat.beq (Nat.land (Nat.land v.c on) v.m) 0
    · obtain ⟨r, hr⟩ := bne0 hp
      obtain ⟨r', hr'⟩ := bne0 hm
      have a := (up r hr).1; have b := (um r' hr').1
      rw [a] at b; exact Bool.noConfusion (Option.some.inj b)
    · obtain ⟨r, hr⟩ := bne0 hp
      obtain ⟨a, b⟩ := up r hr
      refine ⟨Or.inr ⟨fun r => ⟨Nat.zero_testBit r, Nat.zero_testBit r⟩, by rw [a]; simp⟩, ?_, ?_⟩
      · intro hk r hr hs
        show (Nat.land v.c v.p).testBit r = true
        rw [tb_land, hv.2.1 hk r hr hs, b r hr, hs]; rfl
      · intro hk; rw [a] at hk; exact Bool.noConfusion (Option.some.inj hk)
    · obtain ⟨r, hr⟩ := bne0 hm
      obtain ⟨a, b⟩ := um r hr
      refine ⟨Or.inr ⟨fun r => ⟨Nat.zero_testBit r, Nat.zero_testBit r⟩, by rw [a]; simp⟩, ?_, ?_⟩
      · intro hk; rw [a] at hk; exact Bool.noConfusion (Option.some.inj hk)
      · intro hk r hr hs
        show (Nat.land v.c v.m).testBit r = true
        rw [tb_land, hv.2.2 hk r hr hs, b r hr, hs]; rfl
    · exact hv
  · exact hv
theorem vRound_sound {n d : ℕ} {T : List ℕ} (hd : 0 < d) (q : QD (n * d) d T) : ∀ (fuel : ℕ) (L : List (V × ℕ)) (A B C E : ℕ),
    (∀ x ∈ L, VOk q x.1 x.2) → (∀ t ∈ T, ∃ x ∈ L, x.2 = t) →
    (∀ r, A.testBit r = true → r < n * d ∧ q.row (r / d) = true) →
    (∀ r, B.testBit r = true → r < n * d ∧ q.row (r / d) = false) →
    (∀ r, C.testBit r = true → r < n * d ∧ q.col (r % d) = true) →
    (∀ r, E.testBit r = true → r < n * d ∧ q.col (r % d) = false) →
    vRound d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) (kwRowStarts d n)
      fuel (L.map Prod.fst) A B C E = true := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro L A B C E hL hT hA hB hC hE
    have e : vRound d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) (kwRowStarts d n)
      (fuel + 1) (L.map Prod.fst) A B C E = vAcc (vR0 d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) (kwRowStarts d n)
      (vRound d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) (kwRowStarts d n) fuel) (L.map Prod.fst) A B C E) (L.map Prod.fst) 0 0 0 0 := rfl
    rw [e, vAcc_eq]
    have memL : ∀ x ∈ L, x.1 ∈ L.map Prod.fst := fun x hx => List.mem_map_of_mem hx
    have ga : ∀ r < n * d, q.row (r / d) = true → q.col (r % d) = false → (orF V.p (L.map Prod.fst) 0).testBit r = true := by
      intro r hr h1 h2
      obtain ⟨t, ht, hk, hs⟩ := q.h1 r hr h1 h2
      obtain ⟨x, hx, rfl⟩ := hT t ht
      rcases (hL x hx).1 with he | ⟨_, he⟩
      · exact orF_bit _ _ _ _ (Or.inr ⟨x.1, memL x hx, by rw [(he r hr).1]; exact hs⟩)
      · exact (he hk).elim
    have gb : ∀ r < n * d, q.row (r / d) = false → q.col (r % d) = true → (orF V.m (L.map Prod.fst) 0).testBit r = true := by
      intro r hr h1 h2
      obtain ⟨t, ht, hk, hs⟩ := q.h2 r hr h1 h2
      obtain ⟨x, hx, rfl⟩ := hT t ht
      rcases (hL x hx).1 with he | ⟨_, he⟩
      · exact orF_bit _ _ _ _ (Or.inr ⟨x.1, memL x hx, by rw [(he r hr).2]; exact hs⟩)
      · exact (he hk).elim
    have gc0 : ∀ r < n * d, q.row (r / d) = q.col (r % d) → ∃ x ∈ L, x.1.c.testBit r = true ∧
        ((q.kap x.2 = some true ∧ q.sp x.2 r = true) ∨ (q.kap x.2 = some false ∧ q.sm x.2 r = true)) := by
      intro r hr h1
      obtain ⟨t, ht, hk⟩ := q.h3 r hr h1
      obtain ⟨x, hx, rfl⟩ := hT t ht
      refine ⟨x, hx, ?_, hk⟩
      rcases hk with hk | hk
      · exact (hL x hx).2.1 hk.1 r hr hk.2
      · exact (hL x hx).2.2 hk.1 r hr hk.2
    have gc : ∀ r < n * d, q.row (r / d) = q.col (r % d) → (orF V.c (L.map Prod.fst) 0).testBit r = true := by
      intro r hr h1
      obtain ⟨x, hx, hb, _⟩ := gc0 r hr h1
      exact orF_bit _ _ _ _ (Or.inr ⟨x.1, memL x hx, hb⟩)
    have gu := fun r => dupF_bit (r := r) L 0 0
    generalize orF V.p (L.map Prod.fst) 0 = a at *
    generalize orF V.m (L.map Prod.fst) 0 = b at *
    generalize orF V.c (L.map Prod.fst) 0 = c1 at *
    generalize dupF (L.map Prod.fst) 0 0 = c2 at *
    unfold vR0 vR1 vR2
    have gp : ∀ r < n * d, q.row (r / d) = true → q.col (r % d) = false → (ndf a (Nat.lor B C)).testBit r = true := by
      intro r hr h1 h2
      rw [tb_ndf, tb_lor, ga r hr h1 h2]
      cases hb : B.testBit r
      · cases hc : C.testBit r
        · rfl
        · rw [(hC r hc).2] at h2; exact Bool.noConfusion h2
      · rw [(hB r hb).2] at h1; exact Bool.noConfusion h1
    have gm : ∀ r < n * d, q.row (r / d) = false → q.col (r % d) = true → (ndf b (Nat.lor A E)).testBit r = true := by
      intro r hr h1 h2
      rw [tb_ndf, tb_lor, gb r hr h1 h2]
      cases hb : A.testBit r
      · cases hc : E.testBit r
        · rfl
        · rw [(hE r hc).2] at h2; exact Bool.noConfusion h2
      · rw [(hA r hb).2] at h1; exact Bool.noConfusion h1
    generalize ndf a (Nat.lor B C) = p at *
    generalize ndf b (Nat.lor A E) = m at *
    have cov : Nat.beq (ndf (kwFull n d) (Nat.lor (Nat.lor p m) c1)) 0 = true := by
      cases h : Nat.beq (ndf (kwFull n d) (Nat.lor (Nat.lor p m) c1)) 0
      · obtain ⟨r, hr⟩ := bne0 h
        rw [tb_ndf, tb_lor, tb_lor, Bool.and_eq_true, kwFull_bit] at hr
        obtain ⟨hN, hr⟩ := hr
        cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
        · rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
        · rw [gm r hN h1 h2] at hr; simp at hr
        · rw [gp r hN h1 h2] at hr; simp at hr
        · rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
      · rfl
    rw [cov]
    show vR3 d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) _ _ A B C E a b _ _ _ = true
    have ffp : ∀ r, (ndf (kwFull n d) (Nat.lor m c1)).testBit r = true → r < n * d ∧ q.row (r / d) = true ∧ q.col (r % d) = false := by
      intro r hr
      rw [tb_ndf, tb_lor, Bool.and_eq_true, kwFull_bit] at hr
      obtain ⟨hN, hr⟩ := hr
      refine ⟨hN, ?_⟩
      cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
      · rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
      · rw [gm r hN h1 h2] at hr; simp at hr
      · exact ⟨rfl, rfl⟩
      · rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
    have ffn : ∀ r, (ndf (kwFull n d) (Nat.lor p c1)).testBit r = true → r < n * d ∧ q.row (r / d) = false ∧ q.col (r % d) = true := by
      intro r hr
      rw [tb_ndf, tb_lor, Bool.and_eq_true, kwFull_bit] at hr
      obtain ⟨hN, hr⟩ := hr
      refine ⟨hN, ?_⟩
      cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
      · rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
      · exact ⟨rfl, rfl⟩
      · rw [gp r hN h1 h2] at hr; simp at hr
      · rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
    have fon : ∀ r, (ndf (kwFull n d) (Nat.lor (Nat.lor p m) c2)).testBit r = true → r < n * d ∧ q.row (r / d) = q.col (r % d) ∧ c2.testBit r = false := by
      intro r hr
      rw [tb_ndf, tb_lor, tb_lor, Bool.and_eq_true, kwFull_bit] at hr
      obtain ⟨hN, hr⟩ := hr
      refine ⟨hN, ?_⟩
      cases hc : c2.testBit r
      · refine ⟨?_, rfl⟩
        cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
        · rfl
        · rw [gm r hN h1 h2] at hr; simp at hr
        · rw [gp r hN h1 h2] at hr; simp at hr
        · rfl
      · rw [hc] at hr; simp at hr
    generalize ndf (kwFull n d) (Nat.lor m c1) = fp at *
    generalize ndf (kwFull n d) (Nat.lor p c1) = fn at *
    generalize ndf (kwFull n d) (Nat.lor (Nat.lor p m) c2) = on at *
    unfold vR3
    have nA : ∀ r, (Nat.lor A (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fp (ndf C b)))).testBit r = true →
        r < n * d ∧ q.row (r / d) = true := by
      intro r hr
      rw [tb_lor, Bool.or_eq_true] at hr
      rcases hr with hr | hr
      · exact hA r hr
      · obtain ⟨hN, r', er, hx⟩ := rowS_bit hd hr
        refine ⟨hN, ?_⟩
        rw [← er]
        rw [tb_lor, Bool.or_eq_true, tb_ndf, Bool.and_eq_true] at hx
        rcases hx with hx | ⟨hx, hb⟩
        · exact (ffp r' hx).2.1
        · obtain ⟨hN', hcol⟩ := hC r' hx
          cases h1 : q.row (r' / d)
          · rw [gb r' hN' h1 hcol] at hb; exact Bool.noConfusion hb
          · rfl
    have nB : ∀ r, (Nat.lor B (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fn (ndf E a)))).testBit r = true →
        r < n * d ∧ q.row (r / d) = false := by
      intro r hr
      rw [tb_lor, Bool.or_eq_true] at hr
      rcases hr with hr | hr
      · exact hB r hr
      · obtain ⟨hN, r', er, hx⟩ := rowS_bit hd hr
        refine ⟨hN, ?_⟩
        rw [← er]
        rw [tb_lor, Bool.or_eq_true, tb_ndf, Bool.and_eq_true] at hx
        rcases hx with hx | ⟨hx, hb⟩
        · exact (ffn r' hx).2.1
        · obtain ⟨hN', hcol⟩ := hE r' hx
          cases h1 : q.row (r' / d)
          · rfl
          · rw [ga r' hN' h1 hcol] at hb; exact Bool.noConfusion hb
    have nC : ∀ r, (Nat.lor C (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) (Nat.lor fn (ndf A a)))).testBit r = true →
        r < n * d ∧ q.col (r % d) = true := by
      intro r hr
      rw [tb_lor, Bool.or_eq_true] at hr
      rcases hr with hr | hr
      · exact hC r hr
      · obtain ⟨hN, r', er, hx⟩ := colS_bit hd hr
        refine ⟨hN, ?_⟩
        rw [← er]
        rw [tb_lor, Bool.or_eq_true, tb_ndf, Bool.and_eq_true] at hx
        rcases hx with hx | ⟨hx, hb⟩
        · exact (ffn r' hx).2.2
        · obtain ⟨hN', hrow⟩ := hA r' hx
          cases h1 : q.col (r' % d)
          · rw [ga r' hN' hrow h1] at hb; exact Bool.noConfusion hb
          · rfl
    have nE : ∀ r, (Nat.lor E (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) (Nat.lor fp (ndf B b)))).testBit r = true →
        r < n * d ∧ q.col (r % d) = false := by
      intro r hr
      rw [tb_lor, Bool.or_eq_true] at hr
      rcases hr with hr | hr
      · exact hE r hr
      · obtain ⟨hN, r', er, hx⟩ := colS_bit hd hr
        refine ⟨hN, ?_⟩
        rw [← er]
        rw [tb_lor, Bool.or_eq_true, tb_ndf, Bool.and_eq_true] at hx
        rcases hx with hx | ⟨hx, hb⟩
        · exact (ffp r' hx).2.2
        · obtain ⟨hN', hrow⟩ := hB r' hx
          cases h1 : q.col (r' % d)
          · rfl
          · rw [gb r' hN' hrow h1] at hb; exact Bool.noConfusion hb
    generalize Nat.lor A (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fp (ndf C b))) = A' at *
    generalize Nat.lor B (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fn (ndf E a))) = B' at *
    generalize Nat.lor C (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) (Nat.lor fn (ndf A a))) = C' at *
    generalize Nat.lor E (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) (Nat.lor fp (ndf B b))) = E' at *
    unfold vR4
    have z1 : Nat.beq (Nat.land A' B') 0 = true := by
      cases h : Nat.beq (Nat.land A' B') 0
      · obtain ⟨r, hr⟩ := bne0 h
        rw [tb_land, Bool.and_eq_true] at hr
        have x := (nA r hr.1).2; rw [(nB r hr.2).2] at x; exact Bool.noConfusion x
      · rfl
    have z2 : Nat.beq (Nat.land C' E') 0 = true := by
      cases h : Nat.beq (Nat.land C' E') 0
      · obtain ⟨r, hr⟩ := bne0 h
        rw [tb_land, Bool.and_eq_true] at hr
        have x := (nC r hr.1).2; rw [(nE r hr.2).2] at x; exact Bool.noConfusion x
      · rfl
    rw [z1, z2]
    cases hon : Nat.beq on 0
    · show vUpd on _ (L.map Prod.fst) [] = true
      rw [vUpd_eq, List.append_nil]
      have e2 : ((L.map Prod.fst).map (vUp1 on)).reverse = ((L.map fun x => (vUp1 on x.1, x.2)).reverse).map Prod.fst := by
        rw [List.map_reverse, List.map_map, List.map_map]; rfl
      rw [e2]
      apply ih
      · intro y hy
        rw [List.mem_reverse, List.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        apply vUp1_ok (hL x hx)
        intro r ho hc
        obtain ⟨hN, heq, hd2⟩ := fon r ho
        obtain ⟨y, hy, hyc, hyk⟩ := gc0 r hN heq
        have := (gu r hd2).2.2 x hx y hy hc hyc
        subst this
        exact ⟨hN, hyk⟩
      · intro t ht
        obtain ⟨x, hx, e⟩ := hT t ht
        exact ⟨(vUp1 on x.1, x.2), by rw [List.mem_reverse, List.mem_map]; exact ⟨x, hx, rfl⟩, e⟩
      · exact nA
      · exact nB
      · exact nC
      · exact nE
    · exact ih L A' B' C' E' hL hT nA nB nC nE
def qdOf {ps ns T : List ℕ} (q : Q2Fact (kwPairs ps ns) T.toFinset) : QD (ps.length * ns.length) ns.length T where
  row i := q.word.testBit (ps.getD i 0)
  col j := q.word.testBit (ns.getD j 0)
  kap := q.color
  sp t r := t.testBit (ps.getD (r / ns.length) 0) && !t.testBit (ns.getD (r % ns.length) 0)
  sm t r := !t.testBit (ps.getD (r / ns.length) 0) && t.testBit (ns.getD (r % ns.length) 0)
  h1 := by
    intro r _ h1 h2
    obtain ⟨w, hw, hc, a, b⟩ := q.mono _ _ ⟨h1, h2⟩
    exact ⟨w, List.mem_toFinset.mp hw, hc, by rw [a, b]; rfl⟩
  h2 := by
    intro r _ h1 h2
    obtain ⟨w, hw, hc, a, b⟩ := q.mono _ _ ⟨h2, h1⟩
    exact ⟨w, List.mem_toFinset.mp hw, hc, by rw [a, b]; rfl⟩
  h3 := by
    intro r hr he
    have hd : 0 < ns.length := by
      rcases Nat.eq_zero_or_pos ns.length with h | h
      · rw [h] at hr; simp at hr
      · exact h
    have h1 : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
    have h2 : r % ns.length < ns.length := Nat.mod_lt _ hd
    have hm : (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) ∈ kwPairs ps ns := by
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
      unfold kwPairs
      exact List.mem_flatMap.mpr ⟨_, List.getElem_mem h1, List.mem_map.mpr ⟨_, List.getElem_mem h2, rfl⟩⟩
    rcases q.covers _ _ hm with h | ⟨w, hw, dd, hc, a, b⟩
    · exact (h he).elim
    · refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      cases dd
      · exact Or.inr ⟨hc, by rw [a, b]; rfl⟩
      · exact Or.inl ⟨hc, by rw [a, b]; rfl⟩
  hx := by
    intro t r h1 h2
    cases h : t.testBit (ps.getD (r / ns.length) 0)
    · rw [h] at h1; exact Bool.noConfusion h1
    · rw [h] at h2; exact Bool.noConfusion h2
theorem qProp_sound {ps ns : List ℕ} {D : ℕ} {ws : List W} (hd : 0 < ns.length) (fuel : ℕ)
    (q : Q2Fact (kwPairs ps ns) (ws.map W.tt).toFinset)
    (h1 : ∀ w ∈ ws, ∀ r, w.s1.testBit (D + r) = if h : r < (kwPairs ps ns).length then
      (w.tt.testBit (kwPairs ps ns)[r].1 != w.tt.testBit (kwPairs ps ns)[r].2) else false)
    (h0 : ∀ w ∈ ws, ∀ r, w.s0.testBit (D + r) = if h : r < (kwPairs ps ns).length then
      (w.tt.testBit (kwPairs ps ns)[r].1 && !w.tt.testBit (kwPairs ps ns)[r].2) else false) :
    qProp fuel ns.length (Nat.xor (kwFull ps.length ns.length) (kwTop ps.length ns.length)) (kwTop ps.length ns.length)
      (Nat.sub (Nat.pow 2 ns.length) 1) (kwFull ps.length ns.length) (kwRowStarts ns.length ps.length) D ws = true := by
  have hpair : ∀ r < ps.length * ns.length, ∃ h : r < (kwPairs ps ns).length,
      (kwPairs ps ns)[r] = (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) := by
    intro r hr
    have a : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
    have b : r % ns.length < ns.length := Nat.mod_lt _ hd
    have e := kwPairs_get a b
    have er : r / ns.length * ns.length + r % ns.length = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r _
    refine ⟨by rw [kwPairs_length]; exact hr, ?_⟩
    rw [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, ← e]
    congr 1; exact er.symm
  have bp : ∀ w ∈ ws, ∀ r, (Nat.shiftRight w.s0 D).testBit r = true → r < ps.length * ns.length := by
    intro w hw r hr
    rw [tb_shr, h0 w hw] at hr
    by_contra hc
    rw [dite_eq_right (by rw [kwPairs_length]; exact hc)] at hr; exact Bool.noConfusion hr
  have bm : ∀ w ∈ ws, ∀ r, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = true → r < ps.length * ns.length := by
    intro w hw r hr
    rw [tb_shr, tb_xor, h0 w hw, h1 w hw] at hr
    by_contra hc
    rw [dite_eq_right (by rw [kwPairs_length]; exact hc), dite_eq_right (by rw [kwPairs_length]; exact hc)] at hr; exact Bool.noConfusion hr
  have ep : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (Nat.shiftRight w.s0 D).testBit r = (qdOf q).sp w.tt r := by
    intro w hw r hr
    obtain ⟨h, e⟩ := hpair r hr
    rw [tb_shr, h0 w hw, dite_eq_left h, e]; rfl
  have em : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = (qdOf q).sm w.tt r := by
    intro w hw r hr
    obtain ⟨h, e⟩ := hpair r hr
    rw [tb_shr, tb_xor, h0 w hw, h1 w hw, dite_eq_left h, dite_eq_left h, e]
    show _ = (!w.tt.testBit (ps.getD (r / ns.length) 0) && w.tt.testBit (ns.getD (r % ns.length) 0))
    cases w.tt.testBit (ps.getD (r / ns.length) 0) <;> cases w.tt.testBit (ns.getD (r % ns.length) 0) <;> rfl
  have es : ∀ w ∈ ws, ∀ r, ((qdOf q).sp w.tt r = true ∨ (qdOf q).sm w.tt r = true) → r < ps.length * ns.length → w.s1.testBit (D + r) = true := by
    intro w hw r hr hN
    obtain ⟨h, e⟩ := hpair r hN
    rw [h1 w hw, dite_eq_left h, e]
    rcases hr with hr | hr
    · have hr' : (w.tt.testBit (ps.getD (r / ns.length) 0) && !w.tt.testBit (ns.getD (r % ns.length) 0)) = true := hr
      revert hr'
      cases w.tt.testBit (ps.getD (r / ns.length) 0) <;> cases w.tt.testBit (ns.getD (r % ns.length) 0) <;> simp
    · have hr' : (!w.tt.testBit (ps.getD (r / ns.length) 0) && w.tt.testBit (ns.getD (r % ns.length) 0)) = true := hr
      revert hr'
      cases w.tt.testBit (ps.getD (r / ns.length) 0) <;> cases w.tt.testBit (ns.getD (r % ns.length) 0) <;> simp
  unfold qProp
  rw [stP_eq, vAll_eq, qCovS_eq, List.append_nil]

  have uq : ∀ w ∈ ws, ∀ r < ps.length * ns.length, w.s1.testBit (D + r) = true →
      (Nat.shiftRight (ndf (qUnsignedCovers ws).1 (qUnsignedCovers ws).2) D).testBit r = true →
      (qdOf q).kap w.tt = none ∨ ((qdOf q).kap w.tt = some true ∧ (qdOf q).sp w.tt r = true) ∨
        ((qdOf q).kap w.tt = some false ∧ (qdOf q).sm w.tt r = true) := by
    intro w hw r hN hs hU
    rw [tb_shr, tb_ndf, Bool.and_eq_true] at hU
    have un : ∀ t ∈ ws.map W.tt, ((qdOf q).sp t r = true ∨ (qdOf q).sm t r = true) → t = w.tt := by
      intro t ht hb
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      by_contra hne
      have := qCover_double hu hw (fun e => hne (by rw [e])) (es u hu r hb hN) hs
      rw [this] at hU; simp at hU
    cases a : (qdOf q).row (r / ns.length) <;> cases b : (qdOf q).col (r % ns.length)
    · obtain ⟨t, ht, hk⟩ := (qdOf q).h3 r hN (a.trans b.symm)
      rcases hk with hk | hk
      · have := un t ht (Or.inl hk.2); subst this; exact Or.inr (Or.inl hk)
      · have := un t ht (Or.inr hk.2); subst this; exact Or.inr (Or.inr hk)
    · obtain ⟨t, ht, hk, hh⟩ := (qdOf q).h2 r hN a b
      have := un t ht (Or.inr hh); subst this; exact Or.inl hk
    · obtain ⟨t, ht, hk, hh⟩ := (qdOf q).h1 r hN a b
      have := un t ht (Or.inl hh); subst this; exact Or.inl hk
    · obtain ⟨t, ht, hk⟩ := (qdOf q).h3 r hN (a.trans b.symm)
      rcases hk with hk | hk
      · have := un t ht (Or.inl hk.2); subst this; exact Or.inr (Or.inl hk)
      · have := un t ht (Or.inr hk.2); subst this; exact Or.inr (Or.inr hk)
  generalize Nat.shiftRight (ndf (qUnsignedCovers ws).1 (qUnsignedCovers ws).2) D = U at *
  have eL : (ws.map (vOf D U)).reverse = ((ws.map fun w => (vOf D U w, w.tt)).reverse).map Prod.fst := by
    rw [List.map_reverse, List.map_map]; rfl
  rw [eL]
  apply vRound_sound hd (qdOf q)
  · intro x hx
    rw [List.mem_reverse, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    refine ⟨Or.inl fun r hr => ⟨ep w hw r hr, em w hw r hr⟩, ?_, ?_⟩
    · intro hk r hr hs
      show (vCol (Nat.shiftRight w.s0 D) (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U).testBit r = true
      have hp := (ep w hw r hr).trans hs
      have hm : Nat.beq (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) 0 = true := by
        cases h : Nat.beq (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) 0
        · obtain ⟨r', hr'⟩ := bne0 h
          rw [tb_land, Bool.and_eq_true] at hr'
          have hN := bm w hw r' hr'.1
          have hsm := (em w hw r' hN).symm.trans hr'.1
          rcases uq w hw r' hN (es w hw r' (Or.inr hsm) hN) hr'.2 with hh | hh | hh
          · rw [hk] at hh; exact absurd hh (by simp)
          · exact ((qdOf q).hx _ _ hh.2 hsm).elim
          · rw [hk] at hh; exact Bool.noConfusion (Option.some.inj hh.1)
        · rfl
      unfold vCol
      rw [hm]
      cases Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0
      · exact hp
      · show (Nat.lor _ _).testBit r = true
        rw [tb_lor, hp]; rfl
    · intro hk r hr hs
      show (vCol (Nat.shiftRight w.s0 D) (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U).testBit r = true
      have hp := (em w hw r hr).trans hs
      have hm : Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0 = true := by
        cases h : Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0
        · obtain ⟨r', hr'⟩ := bne0 h
          rw [tb_land, Bool.and_eq_true] at hr'
          have hN := bp w hw r' hr'.1
          have hsm := (ep w hw r' hN).symm.trans hr'.1
          rcases uq w hw r' hN (es w hw r' (Or.inl hsm) hN) hr'.2 with hh | hh | hh
          · rw [hk] at hh; exact absurd hh (by simp)
          · rw [hk] at hh; exact Bool.noConfusion (Option.some.inj hh.1)
          · exact ((qdOf q).hx _ _ hsm hh.2).elim
        · rfl
      unfold vCol
      rw [hm]
      cases Nat.beq (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) 0
      · exact hp
      · show (Nat.lor _ _).testBit r = true
        rw [tb_lor, hp, Bool.or_true]
  · intro t ht
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
    exact ⟨(vOf D U w, w.tt), by rw [List.mem_reverse, List.mem_map]; exact ⟨w, hw, rfl⟩, rfl⟩
  all_goals intro r hr; rw [Nat.zero_testBit] at hr; exact Bool.noConfusion hr
theorem kwGuardQ_of {M target k : ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
    (hf : ∀ v ∈ ws, WWF M (mkPairs M target (List.range 49)) lanes v)
    (h : Nat.beq k (Nat.succ (lenW ws)) = true → Nonempty (Q2Fact (mkPairs M target (List.range 49)) (ws.map W.tt).toFinset)) :
    kwGuardQ M target k ws = true := by
  unfold kwGuardQ
  simp only [stT_eq]
  cases hb : Nat.beq k (Nat.succ (lenW ws))
  · rfl
  · obtain ⟨q⟩ := h hb
    have e1 : kwForceR (kwNeg M target (List.range 49)).length
        (Nat.xor (kwFull (kwPos M target (List.range 49)).length (kwNeg M target (List.range 49)).length) (kwTop (kwPos M target (List.range 49)).length (kwNeg M target (List.range 49)).length))
        (kwTop (kwPos M target (List.range 49)).length (kwNeg M target (List.range 49)).length) (Nat.sub (Nat.pow 2 (kwNeg M target (List.range 49)).length) 1)
        (kwFull (kwPos M target (List.range 49)).length (kwNeg M target (List.range 49)).length)
        (preD (kwPos M target (List.range 49)).length (kwNeg M target (List.range 49)).length) ws = true := by
      rw [kwForceR_eq]; exact kwForceM_of (qForce_shift q hf)
    rw [e1]
    cases hd : Nat.ble 1 (kwNeg M target (List.range 49)).length
    · rfl
    replace hd := Nat.ble_eq.mp hd
    show qProp 4 _ _ _ _ _ _ _ ws = true
    have e0 : mkPairs0 M target (List.range 49) = kwPairs (kwPos M target (List.range 49)) (kwNeg M target (List.range 49)) := rfl
    have q' : Q2Fact (kwPairs (kwPos M target (List.range 49)) (kwNeg M target (List.range 49))) (ws.map W.tt).toFinset :=
      ⟨q.word, q.color, q.mono, fun i j hh => q.covers i j (List.mem_append_right _ hh)⟩
    refine qProp_sound (ps := kwPos M target (List.range 49)) (ns := kwNeg M target (List.range 49)) hd 4 q' ?_ ?_
    · intro w hw r
      have := WWF_testBit_s1 (WWF_shift (hf w hw)) r
      rw [Nat.testBit_shiftRight, ← preD_eq] at this
      exact this
    · intro w hw r
      have := WWF_testBit_s0 (WWF_shift (hf w hw)) r
      rw [Nat.testBit_shiftRight, ← preD_eq] at this
      exact this
theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hpLayout : pairs = mkPairs M target (List.range 49))
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change (kwGuardH (2 ^ pairs.length - 1) M target (k + 3) ws && stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws) = true
        rw [Bool.and_eq_true]
        constructor
        · have hcard : (ws.map W.tt).toFinset.card = ws.length := by
            rw [List.toFinset_card_of_nodup hnd, List.length_map]
          show kwGuardQ M target (k + 3) ws = true
          apply kwGuardQ_of (hpLayout ▸ hwf)
          intro hq
          rw [lenW_eq, Nat.beq_eq] at hq
          obtain ⟨q⟩ := q2_of_trace hp (livePor_to_trace hpor) (by omega)
          exact ⟨hpLayout ▸ q⟩
        · have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
          rw [hst, Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; simp [isGoalW_eq, hg]
          · right; rw [List.any_eq_true]
            obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest
def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 2356296615
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def NE : ℕ := 49
def CE : ℕ := 562949953421311
lemma hCE_def : CE = 2 ^ NE - 1 := by decide +kernel
lemma testBit_CE (r : ℕ) : CE.testBit r = decide (r < NE) := by
 rw [hCE_def, Nat.testBit_two_pow_sub_one]
def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [68719476799, 137438957504, 274878164992, 549772328960, 1100568592384, 2266668990464, 4399137296449, 8798274592898, 17596549185796, 35193098371592, 70386196743184, 140772393486368]
def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)
def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)
lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]
theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]
theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl
lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (2356296615 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
def swapGateWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [swapGateWord]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def permGateWord : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)
def permGateIndex : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)
theorem permGateWord_bit (xs : List (Nat × Nat)) (w k : Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (permGateWord xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : permGateWord xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]
theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    build (bopM m) (uopM m) g k s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next
variable {TT : ℕ}
def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefuteFrom (TT M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TT &&& M) k (avMA M A)
def maskList : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)
def inpA (am : ℕ) : List ℕ := maskList INP_ALL am
theorem subRefute_of_all {M k : ℕ} (h : SubRefuteFrom TARGET_FULL M INP_ALL k) : SubRefute M k := h
theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩
theorem subRefuteFrom_mono' {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : SubRefuteFrom TT M A' k) : SubRefuteFrom TT M A k :=
  fun hb => h' (build_subset hb (avMA_mono h))
theorem subRefuteFrom_mono {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (h' : SubRefuteFrom TT M A' k) : SubRefuteFrom TT M A k :=
  subRefuteFrom_mono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
def RootFree (TT M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TT &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree TT M A K []) :
    SubRefuteFrom TT M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
theorem rootFree_split (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true)
    (h1 : RootFree TT M A' K req) (h2 : RootFree TT M A K (w :: req)) : RootFree TT M A K req := by
  intro zs S hle hS hreq hpor
  by_cases hw : w &&& M ∈ S
  · refine h2 zs S hle hS ?_ hpor
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hw
    · exact hreq r hr'
  · refine h1 zs S hle ?_ hreq hpor
    intro x hx
    have hxA := hS hx
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hxA ⊢
    obtain ⟨⟨a, ha, rfl⟩, h0, h1'⟩ := hxA
    refine ⟨⟨a, ?_, rfl⟩, h0, h1'⟩
    have hb := List.all_eq_true.mp hA a ha
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
    rcases hb with rfl | hmem
    · exact absurd hx hw
    · exact hmem
def reqIn (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def mkInpwA (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NE)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNodeA (TT M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := mkPairs M target (List.range NE)
  Nat.beq (Nat.land M CE) M &&
  Nat.beq target (Nat.land TT M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TT p.1) 0 && !Nat.beq (Nat.land TT p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA TT M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom TT p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree TT M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NE)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NE)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TT &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 17 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NE, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NE
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CE] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NE, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NE
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CE] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_append]
          right
          simp only [mkPairs0, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs rfl hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
def swF (i j w : ℕ) : ℕ :=
  cond (Nat.beq (Nat.land 1 (Nat.shiftRight w i)) (Nat.land 1 (Nat.shiftRight w j))) w
    (Nat.xor w (Nat.lor (Nat.pow 2 i) (Nat.pow 2 j)))
def pgF (xs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) w (fun p _ ih => swF p.1 p.2 ih) xs
theorem swF_eq (i j w : ℕ) : swF i j w = swapGateWord i j w := by
  have key : ∀ a : ℕ, Nat.land 1 (Nat.shiftRight w a) = (w.testBit a).toNat := by
    intro a
    change 1 &&& (w >>> a) = _
    rw [Nat.one_and_eq_mod_two, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
  unfold swF swapGateWord
  rw [key i, key j]
  cases w.testBit i <;> cases w.testBit j <;> rfl
theorem pgF_eq (xs : List (ℕ × ℕ)) (w : ℕ) : pgF xs w = permGateWord xs w := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨i, j⟩ := p
    change swF i j (pgF xs w) = swapGateWord i j (permGateWord xs w)
    rw [swF_eq, ih]
def tbIn (M' p : ℕ) (B : List ℕ) : Bool :=
  !Nat.beq p 0 && !Nat.beq p M' && B.any (fun b => Nat.beq (Nat.land b M') p)
def tbW (xs : List (ℕ × ℕ)) (M M' : ℕ) (B : List ℕ) (w : ℕ) : Bool :=
  Nat.beq w 0 || Nat.beq w M || tbIn M' (pgF xs w) B
abbrev VT (M T : ℕ) (A : List ℕ) (k : ℕ) : Prop := ¬ build (bopM M) (uopM M) T k (avMA M A)
def tbCT (xs : List (ℕ × ℕ)) (M M' T T' : ℕ) (A B : List ℕ) : Bool :=
 Nat.beq (pgF xs M) M' && Nat.beq (pgF xs T) T' &&
  A.all (fun a => tbW xs M M' B (Nat.land a M))
theorem transportT (xs : List (ℕ × ℕ)) {M M' T T' k : ℕ} {A A' : List ℕ}
  (hc : tbCT xs M M' T T' A A' = true) (h : VT M' T' A' k) : VT M T A k := by
 intro hb
 simp only [tbCT, Bool.and_eq_true, Nat.beq_eq, pgF_eq, List.all_eq_true] at hc
 obtain ⟨⟨hM, hT⟩, hA⟩ := hc
 have hb' := permGateWord_build xs M T k (avMA M A) hb
 rw [hM, hT] at hb'
 refine h (build_subset hb' ?_)
 intro y hy
 obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
 simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hw ⊢
 obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hw
 have hw := hA a ha
 have e0 : Nat.beq (Nat.land a M) 0 = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h0
 have e1 : Nat.beq (Nat.land a M) M = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
 rw [tbW, e0, e1, Bool.false_or, Bool.false_or, pgF_eq] at hw
 simp only [tbIn, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Nat.beq_eq] at hw
 obtain ⟨⟨p0, p1⟩, b, hbB, hbe⟩ := hw
 refine ⟨⟨b, hbB, hbe⟩, ?_, ?_⟩
 ·intro h'
  have : Nat.beq (permGateWord xs (Nat.land a M)) 0 = true := Nat.beq_eq.mpr h'
  rw [p0] at this; exact Bool.noConfusion this
 ·intro h'
  have : Nat.beq (permGateWord xs (Nat.land a M)) M' = true := Nat.beq_eq.mpr h'
  rw [p1] at this; exact Bool.noConfusion this
def checkNodeS (TT M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NE)
  Nat.beq (Nat.land M CE) M &&
  Nat.beq target (Nat.land TT M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TT p.1) 0 && !Nat.beq (Nat.land TT p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNodeA TT M target ngoal m60 guard binit K lanes inpw A =
      (checkNodeS TT M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NE)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem dedupNat_mem : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [dedupNat, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [dedupNat, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto
theorem dedupNat_nodup : ∀ (xs acc : List ℕ), acc.Nodup → (dedupNat xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [dedupNat, if_pos hc]; exact ih acc h
    · rw [dedupNat, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem mkInpwA_tt (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (mkInpwA M target lanes A).map W.tt =
      dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem checkW_mkW {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    checkW M pairs lanes (mkW pairs lanes y) = true := by
  have e : checkW M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (packFlatA y lanes) (packFlatA y lanes) && Nat.beq (packFlatB y lanes) (packFlatB y lanes) &&
      Nat.beq (Nat.lor (packFlatA y lanes) (packFlatB y lanes))
        (Nat.lor (packFlatA y lanes) (packFlatB y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem mem_mkInpwA {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ mkInpwA M target lanes A) :
    ∃ x ∈ A, w = mkW (mkPairs M target (List.range NE)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [mkInpwA, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : checkNodeS TT M target ngoal m60 guard binit K lanes = true) :
    checkNodeA TT M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS TT M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom TT p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree TT M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots
lemma tbNat (w i : ℕ) : (w.testBit i).toNat = Nat.land (Nat.shiftRight w i) 1 := by
  show (w.testBit i).toNat = (w >>> i) &&& 1
  rw [Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (w >>> i) with h | h <;> simp [h]
def loOfS (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 ih)) pairs
def hiOfS (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 ih)) pairs
theorem loOfS_eq (pairs : List (ℕ × ℕ)) (w : ℕ) : loOfS pairs w = loOf pairs w := by
  unfold loOf
  induction pairs with
  | nil => rfl
  | cons pq t ih =>
    have e : loOfS (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 (loOfS t w)) := rfl
    rw [e, ih, ← tbNat]; rfl
theorem hiOfS_eq (pairs : List (ℕ × ℕ)) (w : ℕ) : hiOfS pairs w = hiOf pairs w := by
  unfold hiOf
  induction pairs with
  | nil => rfl
  | cons pq t ih =>
    have e : hiOfS (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 (hiOfS t w)) := rfl
    rw [e, ih, ← tbNat]; rfl
def mkWS (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOfS pairs w
  let hi := hiOfS pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
theorem mkWS_eq (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) : mkWS pairs lanes = mkW pairs lanes := by
  funext w; unfold mkWS mkW; simp only [loOfS_eq, hiOfS_eq]
def mkInpwF (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NE)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkWS pairs lanes)
theorem mkInpwF_eq (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    mkInpwF M target lanes A = mkInpwA M target lanes A := by
  unfold mkInpwF mkInpwA; simp only [mkWS_eq]
theorem prove_rootFreeF {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS TT M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom TT p.1 A (p.2 - 1))
    (hRoots : (((mkInpwF M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree TT M A K req :=
  prove_rootFreeS hchk hL (by rw [← mkInpwF_eq]; exact hRoots)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom TT M A K) :
    RootFree TT M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)
abbrev XT (TT m a k : ℕ) := SubRefuteFrom TT m (inpA a) k
abbrev ET (TT m a k : ℕ) (q : List ℕ) := RootFree TT m (inpA a) k q
abbrev DT (TT a : ℕ) (ls : List (ℕ × ℕ)) := ∀ p ∈ ls, XT TT p.1 a (p.2 - 1)
def rq (m60 : ℕ) (rem : List W) : List W → ℕ → List (List W) → List (List W) :=
  List.rec (motive := fun _ => List W → ℕ → List (List W) → List (List W))
    (fun acc X out => Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X m60) m60))
    (fun w _ ih acc X out => stT (Nat.lor X (Nat.lor w.s0 w.s1)) fun Y => ih acc X (ih (w :: acc) Y out)) rem
theorem rq_nil (m60 : ℕ) (acc : List W) (X : ℕ) (out : List (List W)) : rq m60 [] acc X out =
    Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X m60) m60) := rfl
theorem rq_cons (m60 : ℕ) (w : W) (rem acc : List W) (X : ℕ) (out : List (List W)) : rq m60 (w :: rem) acc X out =
    rq m60 rem acc X (rq m60 rem (w :: acc) (Nat.lor X (Nat.lor w.s0 w.s1)) out) := by
  have h : rq m60 (w :: rem) acc X out = stT (Nat.lor X (Nat.lor w.s0 w.s1))
    (fun Y => rq m60 rem acc X (rq m60 rem (w :: acc) Y out)) := rfl
  rw [h, stT_eq]
theorem rq_out (m60 : ℕ) (l : List W) : ∀ (rem acc : List W) (X : ℕ) (out : List (List W)),
    l ∈ out → l ∈ rq m60 rem acc X out
  | [], acc, X, out, h => by
    rw [rq_nil]
    cases Nat.beq (Nat.land X m60) m60
    · exact h
    · exact List.mem_cons_of_mem _ h
  | w :: rem, acc, X, out, h => by
    rw [rq_cons]
    exact rq_out m60 l rem _ _ _ (rq_out m60 l rem _ _ _ h)
theorem rq_mem (m60 : ℕ) {t rem : List W} (h : t.Sublist rem) : ∀ (acc : List W) (X : ℕ) (out : List (List W)),
    (∀ b, m60.testBit b = true → X.testBit b = true ∨ ∃ w ∈ t, (w.s0 ||| w.s1).testBit b = true) →
    t.reverse ++ acc ∈ rq m60 rem acc X out := by
  induction h with
  | slnil =>
    intro acc X out cov
    have e : Nat.land X m60 = m60 := by
      apply Nat.eq_of_testBit_eq; intro b
      have e1 : (Nat.land X m60).testBit b = (X.testBit b && m60.testBit b) := Nat.testBit_land X m60 b
      rw [e1]
      cases hb : m60.testBit b
      · exact Bool.and_false _
      · rcases cov b hb with h | ⟨w, hw, _⟩
        · rw [h]; rfl
        · exact absurd hw List.not_mem_nil
    rw [rq_nil, Nat.beq_eq.mpr e]
    exact List.mem_cons_self
  | cons a _ ih =>
    intro acc X out cov
    rw [rq_cons]
    exact ih acc X _ cov
  | cons_cons a _ ih =>
    intro acc X out cov
    rw [rq_cons, List.reverse_cons, List.append_assoc]
    refine rq_out m60 _ _ _ _ _ (ih (a :: acc) _ out ?_)
    intro b hb
    have e1 : (Nat.lor X (Nat.lor a.s0 a.s1)).testBit b = (X.testBit b || (a.s0 ||| a.s1).testBit b) :=
      Nat.testBit_lor X (a.s0 ||| a.s1) b
    rw [e1]
    rcases cov b hb with h | ⟨w, hw, h⟩
    · left; rw [h]; rfl
    · rcases List.mem_cons.mp hw with rfl | hw
      · left; rw [h, Bool.or_true]
      · exact Or.inr ⟨w, hw, h⟩
theorem ncuts_bit (d : Bool) (b : ℕ) : ∀ l : List W, (ncuts d l).testBit b = true →
    ∃ w ∈ l, (w.s0 ||| w.s1).testBit b = true
  | [], h => by
    have e : ncuts d [] = 0 := rfl
    rw [e, Nat.zero_testBit] at h
    exact Bool.noConfusion h
  | w :: l, h => by
    have e : ncuts d (w :: l) = wsep d w ||| ncuts d l := rfl
    rw [e, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨w, List.mem_cons_self, ?_⟩
      rw [Nat.testBit_lor]
      cases d
      · have h' : w.s0.testBit b = true := h
        rw [h']; rfl
      · have h' : w.s1.testBit b = true := h
        rw [h', Bool.or_true]
    · obtain ⟨v, hv, h2⟩ := ncuts_bit d b l h
      exact ⟨v, List.mem_cons_of_mem _ hv, h2⟩
def rootsQ (m60 : ℕ) (I : List W) (p : List W → Bool) : List (List W) := (rq m60 I.reverse [] 0 []).filter p
theorem rootsQ_all {M m60 guard binit K : ℕ} {req : List ℕ} {I : List W} {g : List W → St} {f : St → Bool}
    (h : ((rootsQ m60 I (fun l => reqIn M req l && okRoot m60 guard binit K l)).map g).all f = true) :
    ((I.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map g).all f = true := by
  rw [List.all_eq_true] at h ⊢
  intro s hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl1, hl2⟩ := List.mem_filter.mp hl
  refine h _ (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨?_, hl2⟩, rfl⟩)
  have hsub : l.reverse.Sublist I.reverse := (List.mem_sublists.mp hl1).reverse
  have hok : okRoot m60 guard binit K l = true := by
    rw [Bool.and_eq_true] at hl2; exact hl2.2
  have hc : ∃ d, ncuts d l = m60 := by
    unfold okRoot at hok
    simp only [Bool.and_eq_true] at hok
    exact ⟨_, Nat.beq_eq.mp hok.1.2⟩
  obtain ⟨d, hd⟩ := hc
  have := rq_mem m60 hsub [] 0 [] (by
    intro b hb
    rw [← hd] at hb
    obtain ⟨w, hw, h2⟩ := ncuts_bit d b l hb
    exact Or.inr ⟨w, List.mem_reverse.mpr hw, h2⟩)
  rwa [List.reverse_reverse, List.append_nil] at this
def evalCase (TT M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
  let target := TT &&& M
  let ngoal := M ^^^ target
  let m60 := 2 ^ (mkPairs M target (List.range NE)).length - 1
  let guard := packedGuard lanes.length
  let binit := packedBInit K lanes
  let inpw := mkInpwF M target lanes A
  checkNodeS TT M target ngoal m60 guard binit K lanes &&
    (((rootsQ m60 inpw (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws))
theorem solveCase {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ}
    (hL : ∀ p ∈ lanes, SubRefuteFrom TT p.1 A (p.2 - 1)) (h : evalCase TT M K lanes A req = true)
    : RootFree TT M A K req := by
  simp only [evalCase, Bool.and_eq_true] at h
  exact prove_rootFreeF h.1 hL (rootsQ_all h.2)
theorem enc_app (a b : List Bool) : enc (a ++ b) = enc a + 2 ^ a.length * enc b := by
  induction a with
  | nil => simp [enc]
  | cons x a ih => simp only [List.cons_append, enc, ih, List.length_cons, pow_succ]; ring
theorem enc_const (b : Bool) (l : List ℕ) : enc (l.map fun _ => b) = b.toNat * (2 ^ l.length - 1) := by
  induction l with
  | nil => simp [enc]
  | cons x l ih =>
    simp only [List.map_cons, enc, ih, List.length_cons, pow_succ]
    have := Nat.one_le_two_pow (n := l.length)
    cases b
    · simp
    · simp only [Bool.toNat_true]; omega
def cpr (w : ℕ) (L : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun c _ ih => Nat.add (Nat.land (Nat.shiftRight w c) 1) (Nat.mul 2 ih)) L
theorem cpr_eq (w : ℕ) (L : List ℕ) : cpr w L = enc (L.map w.testBit) := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    have e : cpr w (c :: L) = Nat.add (Nat.land (Nat.shiftRight w c) 1) (Nat.mul 2 (cpr w L)) := rfl
    rw [e, ih, ← tbNat]; rfl
def loB (w B F : ℕ) (P : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Nat.add (Nat.mul (Nat.land (Nat.shiftRight w p) 1) F) (Nat.mul B ih)) P
def hiB (h B : ℕ) (P : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.add h (Nat.mul B ih)) P
def pr0 (P Z : List ℕ) : List (ℕ × ℕ) := P.flatMap fun p => Z.map fun q => (p, q)
theorem loB_eq (w : ℕ) (Z P : List ℕ) : loB w (2 ^ Z.length) (2 ^ Z.length - 1) P = loOf (pr0 P Z) w := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have e : loB w (2 ^ Z.length) (2 ^ Z.length - 1) (p :: P) =
      Nat.add (Nat.mul (Nat.land (Nat.shiftRight w p) 1) (2 ^ Z.length - 1)) (Nat.mul (2 ^ Z.length) (loB w (2 ^ Z.length) (2 ^ Z.length - 1) P)) := rfl
    have e2 : loOf (pr0 (p :: P) Z) w = enc ((Z.map fun _ => w.testBit p) ++ ((pr0 P Z).map fun pq => w.testBit pq.1)) := by
      unfold loOf pr0; simp [List.flatMap_cons, List.map_append, Function.comp_def]
    rw [e, e2, enc_app, enc_const, ih, ← tbNat, List.length_map]; rfl
theorem hiB_eq (w : ℕ) (Z P : List ℕ) : hiB (cpr w Z) (2 ^ Z.length) P = hiOf (pr0 P Z) w := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have e : hiB (cpr w Z) (2 ^ Z.length) (p :: P) = Nat.add (cpr w Z) (Nat.mul (2 ^ Z.length) (hiB (cpr w Z) (2 ^ Z.length) P)) := rfl
    have e2 : hiOf (pr0 (p :: P) Z) w = enc ((Z.map w.testBit) ++ ((pr0 P Z).map fun pq => w.testBit pq.2)) := by
      unfold hiOf pr0; simp [List.flatMap_cons, List.map_append, Function.comp_def]
    rw [e, e2, enc_app, ih, cpr_eq, List.length_map]; rfl
theorem pre_map (P : List (ℕ × ℕ)) (f : ℕ × ℕ → Bool) (x : ℕ) (hx : ∀ r, x.testBit r = if h : r < P.length then f P[r] else false) :
    (mkPre P).map f = (ixH P.length (hdL P 0)).map x.testBit := by
  unfold mkPre; rw [List.map_map]
  apply List.map_congr_left; intro r hr
  simp only [Function.comp]
  rw [hx, dif_pos (ixH_lt hr), List.getD_eq_getElem _ _ (ixH_lt hr)]
def hdZ (p : ℕ) (Z : List ℕ) (k : ℕ → List ℕ) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) k
    (fun q _ ih s => Bool.rec (motive := fun _ => List ℕ) (stT (Nat.succ s) ih) (s :: stT (Nat.succ s) ih) (hdP (p, q))) Z
def hdG (P Z : List ℕ) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun p _ ih => hdZ p Z ih) P
theorem hdZ_eq (p : ℕ) (Z : List ℕ) (l : List (ℕ × ℕ)) : ∀ s, hdZ p Z (hdL l) s = hdL ((Z.map fun q => (p, q)) ++ l) s := by
  induction Z with
  | nil => intro s; rfl
  | cons q Z ih =>
    intro s
    have e : hdZ p (q :: Z) (hdL l) s = Bool.rec (motive := fun _ => List ℕ) (stT (Nat.succ s) (hdZ p Z (hdL l)))
      (s :: stT (Nat.succ s) (hdZ p Z (hdL l))) (hdP (p, q)) := rfl
    rw [e, stT_eq, ih, List.map_cons, List.cons_append, hdL]
    cases hdP (p, q) <;> rfl
theorem hdG_eq (Z P : List ℕ) : hdG P Z = hdL (pr0 P Z) := by
  induction P with
  | nil => funext s; rfl
  | cons p P ih =>
    have e : hdG (p :: P) Z = hdZ p Z (hdG P Z) := rfl
    funext s; rw [e, ih, hdZ_eq]; rfl
theorem loPre (P : List (ℕ × ℕ)) (w : ℕ) : loOf (mkPre P ++ P) w =
    cpr (loOf P w) (ixH P.length (hdL P 0)) + 2 ^ (ixH P.length (hdL P 0)).length * loOf P w := by
  rw [cpr_eq, ← pre_map P (fun pq => w.testBit pq.1) (loOf P w) (fun r => testBit_loOf P w r)]
  have : (ixH P.length (hdL P 0)).length = ((mkPre P).map fun pq => w.testBit pq.1).length := by
    rw [pre_map P (fun pq => w.testBit pq.1) (loOf P w) (fun r => testBit_loOf P w r), List.length_map]
  rw [this]; show enc ((mkPre P ++ P).map _) = enc _ + _ * enc (P.map _)
  rw [List.map_append, enc_app]
theorem hiPre (P : List (ℕ × ℕ)) (w : ℕ) : hiOf (mkPre P ++ P) w =
    cpr (hiOf P w) (ixH P.length (hdL P 0)) + 2 ^ (ixH P.length (hdL P 0)).length * hiOf P w := by
  rw [cpr_eq, ← pre_map P (fun pq => w.testBit pq.2) (hiOf P w) (fun r => testBit_hiOf P w r)]
  have : (ixH P.length (hdL P 0)).length = ((mkPre P).map fun pq => w.testBit pq.2).length := by
    rw [pre_map P (fun pq => w.testBit pq.2) (hiOf P w) (fun r => testBit_hiOf P w r), List.length_map]
  rw [this]; show enc ((mkPre P ++ P).map _) = enc _ + _ * enc (P.map _)
  rw [List.map_append, enc_app]
def szK (M t : ℕ) (cells : List ℕ) (k : List ℕ → List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → List ℕ → Bool) → Bool) (fun k => k [] [])
    (fun c _ ih k => ih fun P Z => Bool.rec (motive := fun _ => Bool) (k P Z)
      (Bool.rec (motive := fun _ => Bool) (k P (c :: Z)) (k (c :: P) Z) (t.testBit c)) (M.testBit c)) cells k
theorem szK_eq (M t : ℕ) (cells : List ℕ) : ∀ k, szK M t cells k =
    k (cells.filter fun b => M.testBit b && t.testBit b) (cells.filter fun b => M.testBit b && !t.testBit b) := by
  induction cells with
  | nil => intro k; rfl
  | cons c cells ih =>
    intro k
    have e : szK M t (c :: cells) k = szK M t cells fun P Z => Bool.rec (motive := fun _ => Bool) (k P Z)
      (Bool.rec (motive := fun _ => Bool) (k P (c :: Z)) (k (c :: P) Z) (t.testBit c)) (M.testBit c) := rfl
    rw [e, ih, List.filter_cons, List.filter_cons]
    cases M.testBit c <;> cases t.testBit c <;> rfl
def lK (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih fun L => st x fun x => k (x :: L)) l k
theorem lK_eq (l : List ℕ) : ∀ k, lK l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons x l ih =>
    intro k
    have e : lK (x :: l) k = lK l fun L => st x fun x => k (x :: L) := rfl
    rw [e, ih, st_eq]
def wK (P Z IX : List ℕ) (B F E : ℕ) (lanes : List (ℕ × ℕ)) (x : ℕ) (k : W → Bool) : Bool :=
  st (cpr x Z) fun h => st (loB x B F P) fun l0 => st (hiB h B P) fun h0 =>
  st (Nat.add (cpr l0 IX) (Nat.mul E l0)) fun lo => st (Nat.add (cpr h0 IX) (Nat.mul E h0)) fun hi =>
  st (Nat.xor lo hi) fun s1 => st (Nat.land lo s1) fun s0 => st (packFlatA x lanes) fun a => st (packFlatB x lanes) fun b =>
  st (Nat.lor a b) fun c => k ⟨x, lo, hi, s0, s1, a, b, c⟩
theorem pr0_eq (M t : ℕ) (cells : List ℕ) : mkPairs0 M t cells =
    pr0 (cells.filter fun b => M.testBit b && t.testBit b) (cells.filter fun b => M.testBit b && !t.testBit b) := rfl
theorem pr0_len (P Z : List ℕ) : (pr0 P Z).length = P.length * Z.length := by
  unfold pr0; simp [List.length_flatMap]
theorem wK_eq (P Z : List ℕ) (lanes : List (ℕ × ℕ)) (x : ℕ) (k : W → Bool) :
    wK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes x k =
      k (mkW (mkPre (pr0 P Z) ++ pr0 P Z) lanes x) := by
  unfold wK mkW
  simp only [st_eq, loB_eq, hiB_eq]
  rw [loPre, hiPre, pr0_len]; rfl
def wsK (P Z IX : List ℕ) (B F E : ℕ) (lanes : List (ℕ × ℕ)) (xs : List ℕ) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih fun L => wK P Z IX B F E lanes x fun w => k (w :: L)) xs k
theorem wsK_eq (P Z : List ℕ) (lanes : List (ℕ × ℕ)) (xs : List ℕ) : ∀ k : List W → Bool,
    wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes xs k =
      k (xs.map (mkW (mkPre (pr0 P Z) ++ pr0 P Z) lanes)) := by
  induction xs with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes (x :: xs) k =
      wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes xs
        fun L => wK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes x
          fun w => k (w :: L) := rfl
    rw [e, ih, wK_eq]; rfl
def evalCaseG (TT M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
  st (Nat.land TT M) fun t => szK M t (List.range NE) fun P Z => st (P.length * Z.length) fun n =>
  lK (hdG P Z 0) fun h => lK (ixH n h) fun IX => st (2 ^ Z.length) fun B => st (B - 1) fun F => st (2 ^ IX.length) fun E =>
  st (2 ^ (IX.length + n) - 1) fun m60 => st (packedGuard lanes.length) fun guard => st (packedBInit K lanes) fun binit =>
  st (Nat.xor M t) fun ng =>
  lK (dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) []) fun xs =>
  wsK P Z IX B F E lanes xs fun I =>
  (Nat.beq (Nat.land M CE) M && !Nat.beq t 0 && !Nat.beq t M && Nat.ble K 14 &&
    lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
      !Nat.beq (Nat.land TT p.1) 0 && !Nat.beq (Nat.land TT p.1) p.1 &&
      Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))) &&
    (((rootsQ m60 I (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M t ng m60 guard K s.ls s.pz s.ws))
theorem pairs_len (M t : ℕ) : (ixH (mkPairs0 M t (List.range NE)).length (hdL (mkPairs0 M t (List.range NE)) 0)).length + (mkPairs0 M t (List.range NE)).length =
    (mkPairs M t (List.range NE)).length := by
  have h := congrArg List.length (pre_map (mkPairs0 M t (List.range NE)) (fun pq => Nat.testBit 0 pq.1) (loOf (mkPairs0 M t (List.range NE)) 0)
    (fun r => testBit_loOf _ 0 r))
  rw [List.length_map, List.length_map] at h
  unfold mkPairs; rw [List.length_append, h]
theorem evalG {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ} (h : evalCaseG TT M K lanes A req = true) :
    evalCase TT M K lanes A req = true := by
  unfold evalCaseG at h
  simp only [st_eq, szK_eq, lK_eq, hdG_eq, wsK_eq] at h
  rw [← pr0_len, ← pr0_eq, pairs_len] at h
  have e : mkPre (mkPairs0 M (Nat.land TT M) (List.range NE)) ++ mkPairs0 M (Nat.land TT M) (List.range NE) =
    mkPairs M (Nat.land TT M) (List.range NE) := rfl
  rw [e, ← mkWS_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hb : ∀ n : ℕ, Nat.beq n n = true := fun n => Nat.beq_eq.mpr rfl
  unfold evalCase checkNodeS
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, hb _⟩, h2⟩, h3⟩, hb _⟩, hb _⟩, hb _⟩, hb _⟩, h4⟩, h5⟩, h6⟩
theorem ee {TT a : ℕ} : DT TT a [] := ball_nil
theorem cc {TT m a k ls} (h : XT TT m a k) (t : DT TT a ls) : DT TT a ((m,k+1)::ls) := bc h t
theorem sm {TT m a a' k ls} (h : XT TT m a' k) (t : DT TT a ls) (hx : (inpA a).all (fun x => (inpA a').contains x) = true := by decide +kernel) :
  DT TT a ((m,k+1)::ls) := cc (subRefuteFrom_mono hx h) t
theorem xx {TT m a k ls} (h : DT TT a ls) (v : evalCaseG TT m k ls (inpA a) [] = true := by decide +kernel) : XT TT m a k :=
 subRefuteFrom_of_rootFree (solveCase h (evalG v))
theorem zz {TT m a k q ls} (h : DT TT a ls) (v : evalCaseG TT m k ls (inpA a) q = true := by decide +kernel) : ET TT m a k q := solveCase h (evalG v)
theorem sp (w : ℕ) {TT m a a' k : ℕ} {q : List ℕ} (h1 : XT TT m a' k) (h2 : ET TT m a k (w :: q))
  (hA : (inpA a).all (fun x => x == w || (inpA a').contains x) = true := by decide +kernel) : ET TT m a k q :=
 rootFree_split w hA (rootFree_of_subRefuteFrom _ h1) h2
theorem fin {TT m a k} (h : ET TT m a k []) : XT TT m a k := subRefuteFrom_of_rootFree h
def uT (n : ℕ) : List (ℕ × ℕ) :=
 Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ)) (fun _ => [])
  (fun _ ih n => cond (Nat.beq n 0) [] ((Nat.land (Nat.shiftRight n 6) 63, Nat.land n 63) :: ih (Nat.shiftRight n 12))) 40 n
theorem tP (n : ℕ) {TT TT' M M' k : ℕ} {A A' : List ℕ} (h : SubRefuteFrom TT' M' A' k)
  (hc : tbCT (uT n) M M' (TT &&& M) (TT' &&& M') A A' = true := by decide +kernel) : SubRefuteFrom TT M A k := transportT (uT n) hc h
abbrev X : ℕ → ℕ → ℕ → Prop := XT TARGET_FULL
abbrev E : ℕ → ℕ → ℕ → List ℕ → Prop := ET TARGET_FULL
abbrev D : ℕ → List (ℕ × ℕ) → Prop := DT TARGET_FULL
lemma ext_gate {M E : ℕ} (sub : M &&& E = M) {a : Finset ℕ} {z : ℕ}
    (h : stepOk (bopM M) (uopM M) a z) (f : ℕ → ℕ)
    (ok : ∀ x ∈ a, f x &&& M = x) :
    ∃ w, w &&& M = z ∧ stepOk (bopM E) (uopM E) (a.image f) w := by
  have nonflat (w : ℕ) (hw : w &&& M = z) (nz : z ≠ 0 ∧ z ≠ M) : w ≠ 0 ∧ w ≠ E := by
    constructor
    · intro e; subst w; simp at hw; exact nz.1 hw.symm
    · intro e; subst w; rw [Nat.and_comm, sub] at hw; exact nz.2 hw.symm
  rcases h with ⟨x, y, ne, rfl, h⟩ | ⟨x, rfl, h⟩
  · have hx := ok x (by simp)
    have hy := ok y (by simp)
    have diff : f x ≠ f y := by intro eq; rw [eq, hy] at hx; exact ne hx.symm
    rcases Finset.mem_filter.mp h with ⟨hm, nf⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have go (w : ℕ) (hw : w &&& M = z) (hh : w = f x &&& f y ∨ w = f x ||| f y) :
        ∃ w, w &&& M = z ∧ stepOk (bopM E) (uopM E) (({x, y} : Finset ℕ).image f) w :=
      ⟨w, hw, Or.inl ⟨f x, f y, diff, by simp, Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert, Finset.mem_singleton] using hh, nonflat w hw nf⟩⟩⟩
    rcases hm with h1 | h2
    · exact go _ (by rw [restrict_and, hx, hy, h1]) (Or.inl rfl)
    · exact go _ (by rw [restrict_or, hx, hy, h2]) (Or.inr rfl)
  · have hx := ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm, nf⟩
    have hw : (E ^^^ f x) &&& M = z := by rw [restrict_xor sub, hx, Finset.mem_singleton.mp hm]
    exact ⟨_, hw, Or.inr ⟨f x, by simp, Finset.mem_filter.mpr ⟨by simp, nonflat _ hw nf⟩⟩⟩

lemma ext_trace {M E t : ℕ} (sub : M &&& E = M) (zs : List ℕ) :
    ∀ (s : Finset ℕ) (f : ℕ → ℕ), liveTrace (bopM M) (uopM M) t zs s →
      (∀ x ∈ s, f x &&& M = x) →
      ∃ y vs, y &&& M = t ∧ vs.length = zs.length ∧ liveTrace (bopM E) (uopM E) y vs (s.image f) := by
  induction zs with
  | nil =>
    intro s f tr ok
    change s = {t} at tr
    subst s
    exact ⟨f t, [], ok t (by simp), rfl, by simp [liveTrace]⟩
  | cons z zs ih =>
    intro s f tr ok
    obtain ⟨s', ⟨a, r, h, fresh, eq, rfl⟩, tr⟩ := tr
    have hr : r ⊆ s := by rw [eq]; exact Finset.subset_union_right
    obtain ⟨w, hw, hs⟩ := ext_gate sub h f (fun x hx => ok x (eq ▸ Finset.mem_union_left _ hx))
    have hn : w ∉ s.image f := by
      rintro hh
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hh
      have ee := ok x hx
      rw [he, hw] at ee
      exact fresh (ee.symm ▸ hx)
    let g := fun x => if x = z then w else f x
    have gz : g z = w := by simp [g]
    have gr : ∀ x ∈ r, g x = f x := by
      intro x hx
      have hne : x ≠ z := fun hh => fresh (hh ▸ hr hx)
      simp [g, hne]
    have hg : ∀ x ∈ insert z r, g x &&& M = x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | he
      · rw [gz, hw]
      · rw [gr _ he, ok _ (hr he)]
    obtain ⟨y, vs, hy, hl, hv⟩ := ih _ g tr hg
    have ee : r.image g = r.image f := Finset.image_congr gr
    rw [Finset.image_insert, gz, ee] at hv
    exact ⟨y, w :: vs, hy, by simp [hl], _, ⟨a.image f, r.image f, hs, hn, by rw [eq, Finset.image_union], rfl⟩, hv⟩

def ExtB (M d : ℕ) : ℕ := M ||| ((2 ^ d - 1) <<< 36)
def Yj (M j : ℕ) : ℕ := (TARGET_FULL &&& M) ||| (j <<< 36)

lemma sub_ExtB (M d : ℕ) : M &&& ExtB M d = M := by
  unfold ExtB
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor]
  cases M.testBit r <;> simp

lemma ext_range (M d y : ℕ) (hM : M < 2 ^ 36)
    (hy : y &&& M = TARGET_FULL &&& M) : ∃ j < 2 ^ d, y &&& ExtB M d = Yj M j := by
  refine ⟨(y >>> 36) % 2 ^ d, Nat.mod_lt _ (by positivity), ?_⟩
  have hMb : ∀ r, 36 ≤ r → M.testBit r = false := fun r hr =>
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) hr))
  apply Nat.eq_of_testBit_eq; intro r
  have hyr := congrArg (fun n => n.testBit r) hy
  simp only [Nat.testBit_land] at hyr
  simp only [ExtB, Yj, Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h36 : r < 36
  · have hn : ¬ (36 ≤ r) := by omega
    simp [hn, hyr]
  · have hr : 36 ≤ r := by omega
    have e : 36 + (r - 36) = r := by omega
    simp [hr, hMb r hr, e]
    exact Bool.and_comm _ _

def CutP (M d K j : ℕ) (U : List ℕ) : Prop :=
  ∀ y zs, y &&& ExtB M d = Yj M j → zs.length ≤ K →
    ¬ liveTrace (bopM (ExtB M d)) (uopM (ExtB M d)) y zs U.toFinset

def cutOk (M d K j m k : ℕ) (U : List ℕ) : Bool :=
  (m &&& ExtB M d == m) && (Yj M j &&& m != 0) && (Yj M j &&& m != m) &&
    decide (K ≤ k + (U.toFinset.filter (fun w => isFlatOn m w = true)).card)

lemma cutOf {M d K j m k : ℕ} {U : List ℕ} (h : cutOk M d K j m k U = true)
    (l : VT m (Yj M j &&& m) U k) : CutP M d K j U := by
  simp only [cutOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨sub, h0⟩, h1⟩, len⟩ := h
  intro y zs hy hl tr
  have eq : y &&& m = Yj M j &&& m := by
    rw [← hy, Nat.and_assoc, Nat.and_comm (ExtB M d), sub]
  have hinv : ∀ w ∈ U.toFinset, inAvailM m (avMA m U) (w &&& m) := by
    intro w hw
    by_cases e : w &&& m = 0
    · exact Or.inl e
    by_cases e' : w &&& m = m
    · exact Or.inr (Or.inl e')
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨w, List.mem_toFinset.mp hw, rfl⟩), e, e'⟩))
  obtain ⟨n, hn, hb⟩ := liveTrace_proj_submat sub (by rw [eq]; exact h0) (by rw [eq]; exact h1) zs _ _ tr hinv
  rw [eq] at hb
  exact l (build_mono hb (by omega))

abbrev CutEnt := ℕ × ℕ × ℕ
def cutEntOk (M d K : ℕ) (U : List ℕ) (b : CutEnt) : Bool :=
  (b.1 &&& ExtB M d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
    decide (K ≤ b.2.2 + (U.toFinset.filter (fun w => isFlatOn b.1 w = true)).card)
def cutsOk (M d K : ℕ) (U : List ℕ) (L : List CutEnt) : Bool :=
  L.all (cutEntOk M d K U) &&
    (List.range (2 ^ d)).all (fun j => L.any (fun b => Yj M j &&& b.1 == b.2.1))

lemma cuts_cover {M d K : ℕ} {U : List ℕ} {L : List CutEnt} (ok : cutsOk M d K U L = true)
    (pairs : ∀ b ∈ L, VT b.1 b.2.1 U b.2.2) : ∀ j ∈ List.range (2 ^ d), CutP M d K j U := by
  simp only [cutsOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at ok
  intro j hj
  obtain ⟨b, hb, eq⟩ := ok.2 j hj
  have hb' := ok.1 b hb
  simp only [cutEntOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hb'
  obtain ⟨⟨⟨sub, h0⟩, h1⟩, len⟩ := hb'
  refine cutOf (m := b.1) (k := b.2.2) ?_ ?_
  · simp only [cutOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
    rw [eq]
    exact ⟨⟨⟨sub, h0⟩, h1⟩, len⟩
  · rw [eq]; exact pairs b hb

lemma extRoot (a d K M : ℕ) (U : List ℕ) (f : ℕ → ℕ) (hM : M < 2 ^ 36)
    (ok : (inpA a).all (fun w => f (w &&& M) &&& M == w &&& M) = true)
    (eq : (avMA M (inpA a)).image f = U.toFinset)
    (all : ∀ j ∈ List.range (2 ^ d), CutP M d K j U) : RootFree TARGET_FULL M (inpA a) K (inpA a) := by
  intro zs S hl hS req tr
  have es : S = avMA M (inpA a) := by
    apply Finset.Subset.antisymm hS
    intro x hx
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨⟨w, hw, rfl⟩, _, _⟩ := hx
    exact req w hw
  have hok : ∀ x ∈ S, f x &&& M = x := by
    intro x hx
    have hu := hS hx
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hu
    obtain ⟨⟨w, hw, rfl⟩, _, _⟩ := hu
    exact beq_iff_eq.mp (List.all_eq_true.mp ok w hw)
  obtain ⟨y, vs, hy, hv, ht⟩ := ext_trace (sub_ExtB M d) zs S f (livePor_to_trace tr) hok
  obtain ⟨j, hj, e⟩ := ext_range M d y hM hy
  rw [es, eq] at ht
  exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
theorem tV (n : ℕ) {M M' T T' k : ℕ} {A A' : List ℕ} (h : VT M' T' A' k)
  (hc : tbCT (uT n) M M' T T' A A' = true := by decide +kernel) : VT M T A k := transportT (uT n) hc h

abbrev XF (a : ℕ) : Prop := X 68719476735 a 14
abbrev LW0 : ℕ := 68719476799
abbrev LW1 : ℕ := 137438957504
abbrev LW2 : ℕ := 274878164992
abbrev LW3 : ℕ := 549772328960
abbrev LW4 : ℕ := 1100568592384
abbrev LW5 : ℕ := 2266668990464
abbrev LW6 : ℕ := 4399137296449
abbrev LW7 : ℕ := 8798274592898
abbrev LW8 : ℕ := 17596549185796
abbrev LW9 : ℕ := 35193098371592
abbrev LW10 : ℕ := 70386196743184
abbrev LW11 : ℕ := 140772393486368
def c1 : X 47256354860 781 7 := xx ee
def t1 : X 55848419380 1421 7 := tP 0xc43d0556862 c1
def c2 : X 11714604 781 6 := xx ee
def t2 : X 13844532 1421 6 := tP 0xc43d0556 c2
def c3 : X 40812306470 397 6 := xx ee
def t3 : X 40812306470 1421 6 := tP 0x0 c3
def c4 : X 53700403250 1165 6 := xx ee
def t4 : X 53700403250 1421 6 := tP 0x0 c4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c5 : X 57996435510 1421 9 := xx (sm t1 (sm t2 (sm t3 (sm t4 ee))))
def t5 : X 57996435510 1437 9 := tP 0x0 c5
def c6 : X 886259712 1308 6 := xx ee
def t6 : X 886259712 1436 6 := tP 0x0 c6
def t7 : X 23997186048 1436 6 := tP 0x39341945f59a5e0762 c6
def c7 : X 57996435456 1420 6 := xx ee
def t8 : X 41449840640 1436 6 := tP 0x39341945f59a5e0762 c7
def c8 : X 54539264000 1180 6 := xx ee
def t9 : X 54539264000 1436 6 := tP 0x0 c8
def t10 : X 57996435456 1436 6 := tP 0x0 c7
def t11 : X 58888249344 1436 6 := tP 0x39341945f59a5e0762 c8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c9 : X 58902405120 1436 9 := xx (sm t6 (sm t7 (sm t8 (sm t9 (sm t10 (sm t11 ee))))))
def t12 : X 58902405120 1437 9 := tP 0x0 c9
def c10 : X 56720834612 1309 8 := xx ee
def t13 : X 56720834612 1437 8 := tP 0x0 c10
def c11 : X 58888249398 1429 8 := xx ee
def t14 : X 58888249398 1437 8 := tP 0x0 c11
def c12 : X 58902183990 1433 8 := xx ee
def t15 : X 58902183990 1437 8 := tP 0x0 c12
def c13 : X 886259764 1309 7 := xx ee
def t16 : X 886259764 1437 7 := tP 0x0 c13
def c14 : X 23997186070 1433 7 := xx ee
def t17 : X 23997186070 1437 7 := tP 0x0 c14
def t18 : X 55848419380 1437 7 := tP 0xc43d0556862 c1
def c15 : X 41449840678 413 7 := xx ee
def t19 : X 41449840678 1437 7 := tP 0x0 c15
def c16 : X 54539264050 1181 7 := xx ee
def t20 : X 54539264050 1437 7 := tP 0x0 c16
def t21 : X 13844532 1437 6 := tP 0xc43d0556 c2
def t22 : X 886259712 1437 6 := tP 0x0 c6
def t23 : X 23997186048 1437 6 := tP 0x39341945f59a5e0762 c6
def c17 : X 374956054 1437 6 := xx ee
def t24 : X 40812306470 1437 6 := tP 0x0 c3
def t25 : X 41439879206 1437 6 := tP 0x4d951a5dd c3
def t26 : X 41449840640 1437 6 := tP 0x39341945f59a5e0762 c7
def t27 : X 53700403250 1437 6 := tP 0x0 c4
def t28 : X 54539059250 1437 6 := tP 0x4d110151 c8
def t29 : X 54539264000 1437 6 := tP 0x0 c8
abbrev n0_m : ℕ := 0x7ffffffffffffffffffffffffffffffffffffffff
abbrev n0_g : ℕ := 675163426430433459252727395697952800
abbrev n0_b : ℕ := 759558854734237641641017978800187489
abbrev n0_ln : List (ℕ × ℕ) := [(57996435510,10),(58902405120,10),(56720834612,9),(58888249398,9),(58902183990,9),(886259764,8),(23997186070,8),(55848419380,8),(41449840678,8),(54539264050,8),(13844532,7),(886259712,7),(23997186048,7),(374956054,7),(40812306470,7),(41439879206,7),(41449840640,7),(53700403250,7),(54539059250,7),(54539264000,7)]
abbrev n0_f (k : ℕ) (s : St) : Bool := !noptF 58902405174 2219974694 56682430480 n0_m n0_g k s.ls s.pz s.ws
abbrev n0_k := kidsL 58902405174 n0_m n0_g
abbrev n0_L : List St := ((rootsQ n0_m (mkInpwF 58902405174 2219974694 n0_ln (inpA 1437)) (fun l => reqIn 58902405174 [] l && okRoot n0_m n0_g n0_b 11 l)).map (fun l => (⟨0, Nat.sub n0_b (sumC l), l⟩ : St)))
abbrev n0_I : List W := mkInpwF 58902405174 2219974694 n0_ln (inpA 1437)
abbrev n0_R : List St := [127].map (rootM n0_b n0_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n0_e : n0_L = n0_R := by decide +kernel
abbrev n0_Y1 : List St := (n0_R).flatMap (n0_k 10)
def n0_h2 : (n0_Y1.take 2).all (n0_f 10) = true := by decide +kernel
def n0_h3 : ((n0_Y1.drop 2).take 1).all (n0_f 10) = true := by decide +kernel
def n0_h4 : ((n0_Y1.drop 3).take 3).all (n0_f 10) = true := by decide +kernel
def n0_h5 : ((n0_Y1.drop 6).take 3).all (n0_f 10) = true := by decide +kernel
def n0_h6 : ((n0_Y1.drop 9).take 3).all (n0_f 10) = true := by decide +kernel
def n0_h7 : ((n0_Y1.drop 12).take 6).all (n0_f 10) = true := by decide +kernel
def n0_h8 : ((n0_Y1.drop 18).take 5).all (n0_f 10) = true := by decide +kernel
def n0_h9 : ((n0_Y1.drop 23).take 15).all (n0_f 10) = true := by decide +kernel
def n0_h10 : (n0_Y1.drop 38).all (n0_f 10) = true := by decide +kernel
def n0_h1 : (n0_R).all (n0_f 11) = true := expand_refute _ _ _ _ _ 8 _ (by decide +kernel) (all_first n0_Y1 (n0_f 10) 2 n0_h2 (all_next n0_Y1 (n0_f 10) 2 1 n0_h3 (all_next n0_Y1 (n0_f 10) 3 3 n0_h4 (all_next n0_Y1 (n0_f 10) 6 3 n0_h5 (all_next n0_Y1 (n0_f 10) 9 3 n0_h6 (all_next n0_Y1 (n0_f 10) 12 6 n0_h7 (all_next n0_Y1 (n0_f 10) 18 5 n0_h8 (all_next n0_Y1 (n0_f 10) 23 15 n0_h9 n0_h10))))))))
def n0_h0 : (n0_L).all (n0_f 11) = true := all_of_eq n0_e n0_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n0_c : checkNodeS 2356296615 58902405174 2219974694 56682430480 n0_m n0_g n0_b 11 n0_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n0_u : E 58902405174 1437 11 [] := prove_rootFreeF n0_c (sm t5 (sm t12 (sm t13 (sm t14 (sm t15 (sm t16 (sm t17 (sm t18 (sm t19 (sm t20 (sm t21 (sm t22 (sm t23 (sm c17 (sm t24 (sm t25 (sm t26 (sm t27 (sm t28 (sm t29 ee)))))))))))))))))))) (rootsQ_all n0_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c18 : X 58902405174 1437 11 := fin n0_u
def t30 : X 58902405174 2015 11 := tP 0x0 c18
def v1503 : XF 1503 := xx ee
def v1951 : XF 1951 := xx ee
def v2013 : XF 2013 := xx ee
def s2015 : XF 2015 := fin (sp LW9 v1503 (sp LW6 v1951 (sp LW1 v2013 (zz (sm t30 ee)))))
def c19 : X 1864128 202 7 := xx ee
def t31 : X 117469632 1234 7 := tP 0x4984d951a c19
def c20 : X 95680 1218 5 := xx ee
def t32 : X 95680 1234 5 := tP 0x0 c20
def c21 : X 385971648 1234 8 := xx (sm t31 (sm t32 ee))
def t33 : X 14176800781 933 8 := tP 0x60870c818e21a2a034e3983e041e62065a69b6e0721 c21
def t34 : X 218157069 933 7 := tP 0x60870c818831b35a3983da49a4d851b61a c19
def c22 : X 7633661959 421 7 := xx ee
def t35 : X 7633661959 933 7 := tP 0x0 c22
def c23 : X 11995754507 677 7 := xx ee
def t36 : X 11995754507 933 7 := tP 0x0 c23
def c24 : X 15974460 1805 7 := xx ee
def t37 : X 15267323918 933 7 := tP 0x440ce12015a35a42145b52055a59f5d966169b6e07e0 c24
def c25 : X 16357785615 929 7 := xx ee
def t38 : X 16357785615 933 7 := tP 0x0 c25
def c26 : X 460062747 728 7 := xx ee
def t39 : X 16357847040 933 7 := tP 0x1a05b0d911831a35b3993d84994d855b59a6206616a16df71e7a0821 c26
def t40 : X 234938382 933 6 := tP 0x450ce15a35145b51a55b5d965a69b c2
def c27 : X 6555225 586 6 := xx ee
def t41 : X 7633661952 933 6 := tP 0x1a0d91181a025f29e31a35939849855959a62065f69e7a0 c27
def t42 : X 11995709451 933 6 := tP 0x1b0440d91181a125f29e49955859b62165f6de79f7e1 c27
def t43 : X 11995754496 933 6 := tP 0x1b0d91181a125f29e31b3593d849855959b62165f6de7a1 c27
def t44 : X 15267266574 933 6 := tP 0x450e015a3a03e145b51a55f5d96606a17e1821 c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c28 : X 16357847055 933 10 := xx (sm t33 (sm t34 (sm t35 (sm t36 (sm t37 (sm t38 (sm t39 (sm t40 (sm t41 (sm t42 (sm t43 (sm t44 ee))))))))))))
def t45 : X 50164064302 2031 10 := tP 0x531161d7a3 c28
def v1007 : XF 1007 := xx ee
def v1967 : XF 1967 := xx ee
def v2023 : XF 2023 := xx ee
def v2029 : XF 2029 := xx ee
def s2031 : XF 2031 := fin (sp LW10 v1007 (sp LW6 v1967 (sp LW3 v2023 (sp LW1 v2029 (zz (sm t45 ee))))))
def t46 : X 1864128 203 7 := tP 0x0 c19
def c29 : X 6029335 456 5 := xx ee
def t47 : X 1331525 203 5 := tP 0x805410e19420e3133964944d4516 c29
def c30 : X 1864135 203 8 := xx (sm t46 (sm t47 ee))
def t48 : X 11717420 1799 8 := tP 0x904808b0c91481891cb3153543973d54544954d7 c30
def t49 : X 1864128 2250 7 := tP 0x0 c19
def t50 : X 9853248 2250 7 := tP 0x1cb3514d7 c19
def c31 : X 10385856 2250 8 := xx (sm t49 (sm t50 ee))
def t51 : X 13847860 1799 8 := tP 0x8610714c18e1ce21428d2d43113513974124544d7516597 c31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c32 : X 119304640 218 8 := xx ee
def t52 : X 14913080 1799 8 := tP 0xc610714818a1c920b24c28d2ce3163553973d24134544964d55175585995da c32
def t53 : X 15732540 1799 8 := tP 0x20480940d41081461941c921528c2cd3143974954d4516557597 c30
def t54 : X 15974460 1799 8 := tP 0x860c710814c18e1ce2143113513973d14124534934d75155585995da61a65a c32
def t55 : X 15978240 1799 8 := tP 0x18a1c820b24a28b3163543973d64144554944d7515597 c31
def c33 : X 15978300 1799 10 := xx (sm t48 (sm t51 (sm t52 (sm t53 (sm t54 (sm t55 ee))))))
def t56 : X 15978300 2039 10 := tP 0x0 c33
def v1911 : XF 1911 := xx ee
def v1975 : XF 1975 := xx ee
def v2007 : XF 2007 := xx ee
def s2039 : XF 2039 := fin (sp LW7 v1911 (sp LW6 v1975 (sp LW5 v2007 (sp LW4 v2023 (zz (sm t56 ee))))))
def c34 : X 11814043659 225 7 := xx ee
def t57 : X 11814043659 229 7 := tP 0x0 c34
def t58 : X 11814088704 229 7 := tP 0xc04d0cf c34
def c35 : X 11814088715 229 8 := xx (sm t57 (sm t58 ee))
def t59 : X 11814088715 485 8 := tP 0x0 c35
def t60 : X 11814043659 481 7 := tP 0x0 c34
def c36 : X 15036055566 417 6 := xx ee
def t61 : X 15036055566 481 6 := tP 0x0 c36
def c37 : X 16110059535 481 8 := xx (sm t60 (sm t61 ee))
def t62 : X 16110059535 485 8 := tP 0x0 c37
def t63 : X 11814043659 485 7 := tP 0x0 c34
def t64 : X 11814088704 485 7 := tP 0xc04d0cf c34
def c38 : X 3993615 453 7 := xx ee
def t65 : X 3993615 485 7 := tP 0x0 c38
def c39 : X 1022361660 1817 7 := xx ee
def t66 : X 7518056455 485 7 := tP 0x30440ce1201543143553964974da52059f5da69f6e071e75f7a07e0 c39
def c40 : X 13962104845 357 7 := xx ee
def t67 : X 13962104845 485 7 := tP 0x0 c40
def c41 : X 15036112910 421 7 := xx ee
def t68 : X 15036112910 485 7 := tP 0x0 c41
def t69 : X 3461133 485 6 := tP 0x131339f3e04a14e17e1821 c36
def t70 : X 3727374 485 6 := tP 0x35f3a03e1 c36
def c42 : X 16110120975 485 10 := xx (sm t59 (sm t62 (sm t63 (sm t64 (sm t65 (sm t66 (sm t67 (sm t68 (sm t69 (sm t70 ee))))))))))
def t71 : X 1022607420 2043 10 := tP 0x1a0540ce11a15431b35541b45549d4d759d69e6df7207617a07e1 c42
def v1915 : XF 1915 := xx ee
def v1979 : XF 1979 := xx ee
def v2011 : XF 2011 := xx ee
def v2041 : XF 2041 := xx ee
def s2043 : XF 2043 := fin (sp LW7 v1915 (sp LW6 v1979 (sp LW5 v2011 (sp LW1 v2041 (zz (sm t71 ee))))))
def c43 : X 11717420 781 7 := xx ee
def t72 : X 187245 845 7 := tP 0x140ce148195251317557 c43
def c44 : X 9853285 333 7 := xx ee
def t73 : X 9853285 845 7 := tP 0x0 c44
def c45 : X 10918505 589 7 := xx ee
def t74 : X 10918505 845 7 := tP 0x0 c45
def t75 : X 11717420 845 7 := tP 0x0 c43
def t76 : X 11799405 845 7 := tP 0x140cc14819724e315395455 c44
def t77 : X 11983680 845 7 := tP 0x140ce148197214251315 c45
def t78 : X 54093 845 6 := tP 0x50ce148191214255317455557 c2
def c46 : X 9853248 332 6 := xx ee
def t79 : X 9853248 845 6 := tP 0x0 c46
def t80 : X 10750569 845 6 := tP 0x80cc14e209251311391515 c46
def t81 : X 10918464 845 6 := tP 0x20938f515 c46
abbrev n1_m : ℕ := 0xfffffffffffffff
abbrev n1_g : ℕ := 585610922974906400
abbrev n1_b : ℕ := 640511945913018530
abbrev n1_ln : List (ℕ × ℕ) := [(187245,8),(9853285,8),(10918505,8),(11717420,8),(11799405,8),(11983680,8),(54093,7),(9853248,7),(10750569,7),(10918464,7)]
abbrev n1_f (k : ℕ) (s : St) : Bool := !noptF 11983725 3283749 8699976 n1_m n1_g k s.ls s.pz s.ws
abbrev n1_k := kidsL 11983725 n1_m n1_g
abbrev n1_L : List St := ((rootsQ n1_m (mkInpwF 11983725 3283749 n1_ln (inpA 845)) (fun l => reqIn 11983725 [] l && okRoot n1_m n1_g n1_b 10 l)).map (fun l => (⟨0, Nat.sub n1_b (sumC l), l⟩ : St)))
abbrev n1_I : List W := mkInpwF 11983725 3283749 n1_ln (inpA 845)
abbrev n1_R : List St := [63].map (rootM n1_b n1_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n1_e : n1_L = n1_R := by decide +kernel
abbrev n1_Y1 : List St := (n1_R).flatMap (n1_k 9)
def n1_h2 : (n1_Y1.take 18).all (n1_f 9) = true := by decide +kernel
def n1_h3 : (n1_Y1.drop 18).all (n1_f 9) = true := by decide +kernel
def n1_h1 : (n1_R).all (n1_f 10) = true := expand_refute _ _ _ _ _ 7 _ (by decide +kernel) (all_first n1_Y1 (n1_f 9) 18 n1_h2 n1_h3)
def n1_h0 : (n1_L).all (n1_f 10) = true := all_of_eq n1_e n1_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n1_c : checkNodeS 2356296615 11983725 3283749 8699976 n1_m n1_g n1_b 10 n1_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n1_u : E 11983725 845 10 [] := prove_rootFreeF n1_c (sm t72 (sm t73 (sm t74 (sm t75 (sm t76 (sm t77 (sm t78 (sm t79 (sm t80 (sm t81 ee)))))))))) (rootsQ_all n1_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c47 : X 11983725 845 10 := fin n1_u
def t82 : X 11983725 2045 10 := tP 0x0 c47
def v1021 : XF 1021 := xx ee
def v1917 : XF 1917 := xx ee
def s2045 : XF 2045 := fin (sp LW10 v1021 (sp LW7 v1917 (sp LW5 v2013 (sp LW4 v2029 (zz (sm t82 ee))))))
def t83 : X 45108166698 2211 7 := tP 0x54977a3 c34
def c48 : X 3932175 449 5 := xx ee
def t84 : X 10740040330 2211 5 := tP 0x105f0870d31df25f4934e151f7e1 c48
def c49 : X 45108169386 2211 8 := xx (sm t83 (sm t84 ee))
def t85 : X 45108169386 3235 8 := tP 0x0 c49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c50 : X 954207800 1561 8 := xx ee
def t86 : X 62292233856 3235 8 := tP 0xca1221561ca2a12d54e256159f5e26e17237628a3 c50
def t87 : X 45108166698 3235 7 := tP 0x54977a3 c34
def c51 : X 15208122 3203 7 := xx ee
def t88 : X 15208122 3235 7 := tP 0x0 c51
def c52 : X 27924104858 1187 7 := xx ee
def t89 : X 27924104858 3235 7 := tP 0x0 c52
def c53 : X 1022607360 1820 7 := xx ee
def t90 : X 53700201650 3235 7 := tP 0x4e10f1501d12942d538f3d44224564da55659f5da6a26df7237628a3 c53
def c54 : X 60144225848 3107 7 := xx ee
def t91 : X 60144225848 3235 7 := tP 0x0 c54
def c55 : X 14683704 1545 6 := xx ee
def t92 : X 6817434 3235 6 := tP 0x450ca1561cb2d54d7 c55
def t93 : X 14683704 3235 6 := tP 0xca1562d5 c55
def t94 : X 27924104832 3235 6 := tP 0xca1221561ca2a12d54e256159f5e2 c55
def c56 : X 62292233914 3235 10 := xx (sm t85 (sm t86 (sm t87 (sm t88 (sm t89 (sm t90 (sm t91 (sm t92 (sm t93 (sm t94 ee))))))))))
def t95 : X 1022607420 2046 10 := tP 0x5509510f15b1d425528e2da3943d541445a4d751755b59a5dd69f6e17227638a3 c56
def v1918 : XF 1918 := xx ee
def v1982 : XF 1982 := xx ee
def v2014 : XF 2014 := xx ee
def v2044 : XF 2044 := xx ee
def s2046 : XF 2046 := fin (sp LW7 v1918 (sp LW6 v1982 (sp LW5 v2014 (sp LW1 v2044 (zz (sm t95 ee))))))
def c57 : X 13581504 3206 7 := xx ee
def t96 : X 20406153235 461 7 := tP 0x604710a19e1de2922cc31f35e41345e4a24e25e279f c57
def c58 : X 443025050 666 7 := xx ee
def t97 : X 24702091287 461 7 := tP 0x30560870c41221d42542a049452055659f6606e271e79f7e0822 c58
def t98 : X 20406075411 461 6 := tP 0x160430c412219225629e49356259f79f c27
def t99 : X 20406153216 461 6 := tP 0x160d012219224c29e31635042249356259f79f c27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c59 : X 24702185495 461 9 := xx (sm t96 (sm t97 (sm t98 (sm t99 ee))))
def t100 : X 32723435550 923 9 := tP 0x1a0540da12031b35539a42149955b59f65b6e17217a1 c59
def c60 : X 374957462 411 8 := xx ee
def t101 : X 23997187478 923 8 := tP 0x35f3a0422 c60
def c61 : X 32723437470 923 10 := xx (sm t100 (sm t101 ee))
def t102 : X 32723437470 2971 10 := tP 0x0 c61
def c62 : X 29444014107 1697 7 := xx ee
def t103 : X 20724842515 473 7 := tP 0x1f0d31194934db5a16226e1 c62
def t104 : X 23997186070 473 7 := tP 0x5f0830e01221df2602a251f55f6a06e07e2822 c58
def t105 : X 24702091287 473 7 := tP 0x30560870c41221d42542a049452055659f6606e271e79f7e0822 c58
def t106 : X 25087967232 473 7 := tP 0x160540d31124964d462266069b6df71e821 c62
def c63 : X 25087967255 473 9 := xx (sm t103 (sm t104 (sm t105 (sm t106 ee))))
def t107 : X 58902183990 2459 9 := tP 0x549761d7a3 c63
def t108 : X 58902187392 2459 9 := tP 0xb04708810a1cb20b28b49761d7a3 c63
def c64 : X 58902187446 2459 10 := xx (sm t107 (sm t108 ee))
def t109 : X 58902187446 2971 10 := tP 0x0 c64
def t110 : X 62292233914 2715 9 := tP 0xb0470890cb10a1491cc24d28e2d030d3904975155577a3821863 c59
def t111 : X 63265312384 2715 9 := tP 0xb04708910a1cb24b28b49751555761d69b6dd7a3821863 c63
def c65 : X 63265312442 2715 10 := xx (sm t110 (sm t111 ee))
def t112 : X 63265312442 2971 10 := tP 0x0 c65
def t113 : X 66588250046 2971 10 := tP 0x550891211591d42a02da59f5db65b723 c61
def t114 : X 67628433470 2971 10 := tP 0x5508712115b1d42542a02da59f5d96a0723 c65
def t115 : X 67628437376 2971 10 := tP 0x5408812015a1d52092542a12db51559f5d969b6e0723821 c64
def t116 : X 32723435550 2971 9 := tP 0x1a0540da12031b35539a42149955b59f65b6e17217a1 c59
def t117 : X 58902183990 2971 9 := tP 0x549761d7a3 c63
def t118 : X 58902187392 2971 9 := tP 0xb04708810a1cb20b28b49761d7a3 c63
def t119 : X 62292233914 2971 9 := tP 0xb0470890cb10a1491cc24d28e2d030d3904975155577a3821863 c59
def t120 : X 63265312384 2971 9 := tP 0xb04708910a1cb24b28b49751555761d69b6dd7a3821863 c63
def c66 : X 56720624948 2331 7 := xx ee
def t121 : X 56720624948 2843 7 := tP 0x0 c66
def c67 : X 22554170709 335 7 := xx ee
def t122 : X 61083749944 2843 7 := tP 0xb0890cb10a14919d21b25d29c2db31d39b41c49751555d5db6dc7a3821863 c67
def c68 : X 511182750 923 7 := xx ee
def t123 : X 1022365500 2843 7 := tP 0x451cb4d765d c68
def c69 : X 889412981 2375 7 := xx ee
def t124 : X 64440241980 2843 7 := tP 0x20940d41201481942152542a12d43153974234545155575a36206a3722761863 c69
def c70 : X 63250108090 2707 7 := xx ee
def t125 : X 65446871100 2843 7 := tP 0x5509512115b1d42552a02da5a05da65a7237e0 c70
def c71 : X 65446874880 1818 7 := xx ee
def t126 : X 65446874880 2843 7 := tP 0x2142552972d671d8a3 c71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c72 : X 65446874940 2843 9 := xx (sm t121 (sm t122 (sm t123 (sm t124 (sm t125 (sm t126 ee))))))
def t127 : X 65446874940 2971 9 := tP 0x0 c72
def t128 : X 67612184510 2971 9 := tP 0x5408912115b1d52a02da51559f5d965f723 c72
def t129 : X 23997187478 2971 8 := tP 0x35f3a0422 c60
def c73 : X 54539062450 2203 8 := xx ee
def t130 : X 54539062450 2971 8 := tP 0x0 c73
def t131 : X 66588249984 2971 8 := tP 0x540881201d52092542a12d43563a142251556059f5df65f6a07237e1822 c60
abbrev n2_m : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev n2_g : ℕ := 40242876197721568301482641440
abbrev n2_b : ℕ := 44015641043933284318222620769
abbrev n2_ln : List (ℕ × ℕ) := [(32723437470,11),(58902187446,11),(63265312442,11),(66588250046,11),(67628433470,11),(67628437376,11),(32723435550,10),(58902183990,10),(58902187392,10),(62292233914,10),(63265312384,10),(65446874940,10),(67612184510,10),(23997187478,9),(54539062450,9),(66588249984,9)]
abbrev n2_f (k : ℕ) (s : St) : Bool := !noptF 67628437438 2356153254 65272284184 n2_m n2_g k s.ls s.pz s.ws
abbrev n2_k := kidsL 67628437438 n2_m n2_g
abbrev n2_L : List St := ((rootsQ n2_m (mkInpwF 67628437438 2356153254 n2_ln (inpA 2971)) (fun l => reqIn 67628437438 [] l && okRoot n2_m n2_g n2_b 12 l)).map (fun l => (⟨0, Nat.sub n2_b (sumC l), l⟩ : St)))
abbrev n2_I : List W := mkInpwF 67628437438 2356153254 n2_ln (inpA 2971)
abbrev n2_R : List St := [255].map (rootM n2_b n2_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n2_e : n2_L = n2_R := by decide +kernel
abbrev n2_Y1 : List St := (n2_R).flatMap (n2_k 11)
def n2_h2 : (n2_Y1.take 4).all (n2_f 11) = true := by decide +kernel
def n2_h3 : ((n2_Y1.drop 4).take 2).all (n2_f 11) = true := by decide +kernel
def n2_h4 : (n2_Y1.drop 6).all (n2_f 11) = true := by decide +kernel
def n2_h1 : (n2_R).all (n2_f 12) = true := expand_refute _ _ _ _ _ 9 _ (by decide +kernel) (all_first n2_Y1 (n2_f 11) 4 n2_h2 (all_next n2_Y1 (n2_f 11) 4 2 n2_h3 n2_h4))
def n2_h0 : (n2_L).all (n2_f 12) = true := all_of_eq n2_e n2_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n2_c : checkNodeS 2356296615 67628437438 2356153254 65272284184 n2_m n2_g n2_b 12 n2_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n2_u : E 67628437438 2971 12 [] := prove_rootFreeF n2_c (sm t102 (sm t109 (sm t112 (sm t113 (sm t114 (sm t115 (sm t116 (sm t117 (sm t118 (sm t119 (sm t120 (sm t127 (sm t128 (sm t129 (sm t130 (sm t131 ee)))))))))))))))) (rootsQ_all n2_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c74 : X 67628437438 2971 12 := fin n2_u
def t132 : X 67628437438 3039 12 := tP 0x0 c74
def v2975 : XF 2975 := xx ee
def v3035 : XF 3035 := xx ee
def s3039 : XF 3039 := fin (sp LW6 v2975 (sp LW2 v3035 (zz (sm t132 ee))))
def t133 : X 67628433470 3055 11 := tP 0x540cd12015a35539542145b59f5d96e1723 c18
def v2991 : XF 2991 := xx ee
def v3051 : XF 3051 := xx ee
def v3053 : XF 3053 := xx ee
def s3055 : XF 3055 := fin (sp LW6 v2991 (sp LW2 v3051 (sp LW1 v3053 (zz (sm t133 ee)))))
def t134 : X 13581504 2278 8 := tP 0x704d0d31871cd2932cf30f3513d741545e4934d555659f5e17e1 c35
def t135 : X 11814043659 2273 7 := tP 0x0 c34
def t136 : X 45108166698 2273 7 := tP 0x54977a3 c34
def c75 : X 46182170667 2273 8 := xx (sm t135 (sm t136 ee))
def t137 : X 20406154432 2278 8 := tP 0x704d0d315f1871cd29331f3554174934d75565a15e27a18628a3 c75
def t138 : X 23997186048 1368 7 := tP 0x160540d34a24e051655f6606a271f79f7e2822862 c34
def c76 : X 9666072585 101 5 := xx ee
def t139 : X 24702091264 1368 5 := tP 0x140e03163e24934d452055f7a07e2822862 c76
def c77 : X 25087967232 1368 8 := xx (sm t138 (sm t139 ee))
def t140 : X 52626398272 2278 8 := tP 0x1932942d831941a45c4a34d751c5985df61e6636a371f7a27e2823 c77
def t141 : X 53700406400 2278 8 := tP 0xb0470ca1cb28b3113d04114975565977a38628a3 c35
def t142 : X 54774205632 2278 8 := tP 0x1941d82992da4944d951859a5dc61e66269f7238228a3 c77
def t143 : X 54774411264 2278 8 := tP 0xc04d0d0151556862 c75
def c78 : X 54774414528 2278 10 := xx (sm t134 (sm t137 (sm t140 (sm t141 (sm t142 (sm t143 ee))))))
def t144 : X 54774414528 3063 10 := tP 0x0 c78
def v2551 : XF 2551 := xx ee
def v2807 : XF 2807 := xx ee
def v3047 : XF 3047 := xx ee
def v3062 : XF 3062 := xx ee
def s3063 : XF 3063 := fin (sp LW9 v2551 (sp LW8 v2807 (sp LW4 v3047 (sp LW0 v3062 (zz (sm t144 ee))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c79 : X 460064475 730 9 := xx ee
def t145 : X 460064475 762 9 := tP 0x0 c79
def c80 : X 7079643 714 7 := xx ee
def t146 : X 7079643 746 7 := tP 0x0 c80
def c81 : X 11814044363 746 7 := xx ee
def c82 : X 20406076627 234 7 := xx ee
def t147 : X 20406076627 746 7 := tP 0x0 c82
def c83 : X 26850100825 618 7 := xx ee
def t148 : X 26850100825 746 7 := tP 0x0 c83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c84 : X 28998108891 746 9 := xx (sm t146 (sm c81 (sm t147 (sm t148 ee))))
def t149 : X 28998108891 762 9 := tP 0x0 c84
def t150 : X 460062747 760 7 := tP 0x0 c26
def c85 : X 52626197617 2154 7 := xx ee
def t151 : X 20724842515 760 7 := tP 0x4519e2a22df4de5de62265f71e7a27e3 c85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c86 : X 29451091995 760 9 := xx (sm t150 (sm t151 ee))
def t152 : X 29451091995 762 9 := tP 0x0 c86
def c87 : X 11998593739 762 8 := xx ee
def c88 : X 20724843731 250 8 := xx ee
def t153 : X 20724843731 762 8 := tP 0x0 c88
def c89 : X 27269531225 634 8 := xx ee
def t154 : X 27269531225 762 8 := tP 0x0 c89
def c90 : X 29444015835 754 8 := xx ee
def t155 : X 29444015835 762 8 := tP 0x0 c90
def t156 : X 7079643 762 7 := tP 0x0 c80
def t157 : X 187433675 762 7 := tP 0x20440870d31191591991ce24f3993d24184594984d951859b5d965b c24
def t158 : X 323749075 762 7 := tP 0x451cb4d761e6627238a3 c85
def c91 : X 425985625 602 7 := xx ee
def t159 : X 425985625 762 7 := tP 0x0 c91
def t160 : X 443025050 762 7 := tP 0x0 c58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c92 : X 29451093723 762 11 := xx (sm t145 (sm t149 (sm t152 (sm c87 (sm t153 (sm t154 (sm t155 (sm t156 (sm t157 (sm t158 (sm t159 (sm t160 ee))))))))))))
def t161 : X 25088062912 3067 11 := tP 0xc04d0ce11020c24c30d34e39051569b821 c92
def v1019 : XF 1019 := xx ee
def v2555 : XF 2555 := xx ee
def v3066 : XF 3066 := xx ee
def s3067 : XF 3067 := fin (sp LW11 v1019 (sp LW9 v2555 (sp LW0 v3066 (zz (sm t161 ee)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c93 : X 7079643 713 8 := xx ee
def t162 : X 7079643 2761 8 := tP 0x0 c93
def t163 : X 14945913 2761 8 := tP 0x451cb4d7 c93
def c94 : X 15470331 2761 9 := xx (sm t162 (sm t163 ee))
def t164 : X 15470331 2793 9 := tP 0x0 c94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c95 : X 24702091287 488 8 := xx ee
def t165 : X 954437120 3130 8 := tP 0x1b05508910f25b2952db41245349d4d751b55b5975de6df7207627a07e0 c95
def c96 : X 22554170688 1130 7 := xx ee
def t166 : X 61083975680 3130 7 := tP 0x19d21b29c31138f3dd45b49751555c5db6dd71d7a3821863 c96
def c97 : X 61083979264 3130 9 := xx (sm t165 (sm t166 ee))
def t167 : X 63366237888 2793 9 := tP 0x18f1d02a12d53e14224564964db56259f5db6e27237627a37e28a3 c97
def t168 : X 7079643 745 8 := tP 0x0 c93
def t169 : X 4981971 745 6 := tP 0x160430c410a1921c92562924934d5 c27
def c98 : X 28998108891 745 9 := xx (sm t168 (sm t169 ee))
def t170 : X 28998108891 2793 9 := tP 0x0 c98
def c99 : X 54774411264 2284 7 := xx ee
def t171 : X 20406076627 1251 7 := tP 0xc04d1101911d72a331741345f4a35e279f7e28a3 c99
def t172 : X 52626197617 1251 7 := tP 0x810c14e18a20b2d03163974124965177a2823 c96
def t173 : X 53700201650 1251 7 := tP 0x50c41051cc28d2cf30f34f4d85995db61b65b7a38628a3 c23
def t174 : X 54774205632 1251 7 := tP 0xb0470ca10618b4984d959b5dc61c7a38628a3 c62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c100 : X 54774205683 1251 9 := xx (sm t171 (sm t172 (sm t173 (sm t174 ee))))
def t175 : X 54774205683 2793 9 := tP 0x1f1131471a32974a2 c100
def t176 : X 14945913 2665 8 := tP 0x451cb4d7 c93
def t177 : X 52626197617 2665 7 := tP 0xb0450d71231972982d949b59c5df6636dc72279f7e38628a3 c62
def c101 : X 61218229881 2665 9 := xx (sm t176 (sm t177 ee))
def t178 : X 61218229881 2793 9 := tP 0x0 c101
def t179 : X 62292233856 2729 8 := tP 0xb04708910a1cb24b28b4975155577a3821863 c95
def t180 : X 53700198450 2729 6 := tP 0x4e1101513934174564d469f7237628a3 c6
def c102 : X 62292233914 2729 9 := xx (sm t179 (sm t180 ee))
def t181 : X 62292233914 2793 9 := tP 0x0 c102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c103 : X 63366237947 2793 11 := xx (sm t164 (sm t167 (sm t170 (sm t175 (sm t178 (sm t181 ee))))))
def t182 : X 63366237947 3069 11 := tP 0x0 c103
def v2813 : XF 2813 := xx ee
def v3065 : XF 3065 := xx ee
def s3069 : XF 3069 := fin (sp LW8 v2813 (sp LW4 v3053 (sp LW2 v3065 (zz (sm t182 ee)))))
def t183 : X 24702091287 2536 8 := tP 0x0 c95
def t184 : X 57996214326 2536 8 := tP 0x54977a3 c95
def c104 : X 59070218295 2536 9 := xx (sm t183 (sm t184 ee))
def t185 : X 59070218295 2538 9 := tP 0x0 c104
def t186 : X 24702091287 490 8 := tP 0x0 c95
def c105 : X 6030807 458 7 := xx ee
def t187 : X 6030807 490 7 := tP 0x0 c105
def c106 : X 24702092759 490 9 := xx (sm t186 (sm t187 ee))
def t188 : X 24702092759 2538 9 := tP 0x0 c106
def c107 : X 13372659 2250 7 := xx ee
def t189 : X 13372659 2282 7 := tP 0x0 c107
def t190 : X 20406076627 2282 7 := tP 0x0 c82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c108 : X 54774205683 2282 9 := xx (sm t189 (sm t190 ee))
def t191 : X 54774205683 2538 9 := tP 0x0 c108
def t192 : X 24702091287 2538 8 := tP 0x0 c95
def t193 : X 57996214326 2538 8 := tP 0x54977a3 c95
def c109 : X 14421495 2506 8 := xx ee
def t194 : X 14421495 2538 8 := tP 0x0 c109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c110 : X 59070221760 2538 8 := xx ee
def c111 : X 56922213749 2410 8 := xx ee
def t195 : X 56922213749 2538 8 := tP 0x0 c111
def t196 : X 6030807 2538 7 := tP 0x0 c105
def t197 : X 13372659 2538 7 := tP 0x0 c107
def t198 : X 13897077 2538 7 := tP 0x451cb4d7 c105
def t199 : X 20406076627 2538 7 := tP 0x0 c82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c112 : X 59070221815 2538 11 := xx (sm t185 (sm t188 (sm t191 (sm t192 (sm t193 (sm t194 (sm c110 (sm t195 (sm t196 (sm t197 (sm t198 (sm t199 ee))))))))))))
def t200 : X 59070221815 3070 11 := tP 0x0 c112
def v2558 : XF 2558 := xx ee
def v3054 : XF 3054 := xx ee
def s3070 : XF 3070 := fin (sp LW9 v2558 (sp LW4 v3054 (sp LW2 v3066 (zz (sm t200 ee)))))
def t201 : X 57996214326 2488 8 := tP 0x54977a3 c95
def t202 : X 54539059250 2488 7 := tP 0x50451a32a22df4974e35e366271f7637a37e38a3 c85
def c113 : X 58902183990 2488 9 := xx (sm t201 (sm t202 ee))
def t203 : X 58902183990 3000 9 := tP 0x0 c113
def t204 : X 63265308730 3000 9 := tP 0x549761d7a3 c86
def t205 : X 57996214326 3000 8 := tP 0x54977a3 c95
def c114 : X 1056440382 2968 8 := xx ee
def t206 : X 1056440382 3000 8 := tP 0x0 c114
def c115 : X 39738300736 334 6 := xx ee
def t207 : X 32715571230 2992 6 := tP 0x460880cb10c1a021a2da31f3994604a151b5da6a06e17217a27e08218628a3 c115
def c116 : X 50163875886 2992 6 := xx ee
def c117 : X 58888028214 2480 6 := xx ee
def t208 : X 58888028214 2992 6 := tP 0x0 c117
def c118 : X 52626398272 1102 6 := xx ee
def t209 : X 63250104378 2992 6 := tP 0x460ca10b14c1a329d2cc31f4194634a159b5dd6e37217637a27e3862 c118
def c119 : X 67612180542 2992 8 := xx (sm t207 (sm c116 (sm t208 (sm t209 ee))))
def t210 : X 67612180542 3000 8 := tP 0x0 c119
def c120 : X 32723435550 952 8 := xx ee
def t211 : X 32723435550 3000 8 := tP 0x0 c120
def c121 : X 65446871100 2872 8 := xx ee
def t212 : X 65446871100 3000 8 := tP 0x0 c121
def c122 : X 511180830 920 7 := xx ee
def t213 : X 511180830 3000 7 := tP 0x0 c122
def t214 : X 988282938 3000 7 := tP 0x10454934d761965d c26
def t215 : X 1022361660 3000 7 := tP 0x454d765d c122
abbrev n3_m : ℕ := 0x7ffffffffffffffffffffffffffffffffffffffff
abbrev n3_g : ℕ := 585610922974906400
abbrev n3_b : ℕ := 640511877193541729
abbrev n3_ln : List (ℕ × ℕ) := [(58902183990,10),(63265308730,10),(57996214326,9),(1056440382,9),(67612180542,9),(32723435550,9),(65446871100,9),(511180830,8),(988282938,8),(1022361660,8)]
abbrev n3_f (k : ℕ) (s : St) : Bool := !noptF 67628433470 2356150310 65272283160 n3_m n3_g k s.ls s.pz s.ws
abbrev n3_k := kidsL 67628433470 n3_m n3_g
abbrev n3_L : List St := ((rootsQ n3_m (mkInpwF 67628433470 2356150310 n3_ln (inpA 3000)) (fun l => reqIn 67628433470 [] l && okRoot n3_m n3_g n3_b 11 l)).map (fun l => (⟨0, Nat.sub n3_b (sumC l), l⟩ : St)))
abbrev n3_I : List W := mkInpwF 67628433470 2356150310 n3_ln (inpA 3000)
abbrev n3_R : List St := [127].map (rootM n3_b n3_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n3_e : n3_L = n3_R := by decide +kernel
abbrev n3_Y1 : List St := (n3_R).flatMap (n3_k 10)
def n3_h2 : (n3_Y1.take 7).all (n3_f 10) = true := by decide +kernel
def n3_h3 : (n3_Y1.drop 7).all (n3_f 10) = true := by decide +kernel
def n3_h1 : (n3_R).all (n3_f 11) = true := expand_refute _ _ _ _ _ 8 _ (by decide +kernel) (all_first n3_Y1 (n3_f 10) 7 n3_h2 n3_h3)
def n3_h0 : (n3_L).all (n3_f 11) = true := all_of_eq n3_e n3_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n3_c : checkNodeS 2356296615 67628433470 2356150310 65272283160 n3_m n3_g n3_b 11 n3_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n3_u : E 67628433470 3000 11 [] := prove_rootFreeF n3_c (sm t203 (sm t204 (sm t205 (sm t206 (sm t210 (sm t211 (sm t212 (sm t213 (sm t214 (sm t215 ee)))))))))) (rootsQ_all n3_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c123 : X 67628433470 3000 11 := fin n3_u
def t216 : X 63265549952 3551 11 := tP 0x550890cf12115b1d528f2e135b3d441a46051555b59f5d96a16e0723 c123
def v3295 : XF 3295 := xx ee
def v3487 : XF 3487 := xx ee
def v3550 : XF 3550 := xx ee
def s3551 : XF 3551 := fin (sp LW8 v3295 (sp LW6 v3487 (sp LW0 v3550 (zz (sm t216 ee)))))
def t217 : X 16357847055 3567 10 := tP 0x4984d951a55b c42
def v1519 : XF 1519 := xx ee
def v2543 : XF 2543 := xx ee
def v3559 : XF 3559 := xx ee
def v3565 : XF 3565 := xx ee
def s3567 : XF 3567 := fin (sp LW11 v1519 (sp LW10 v2543 (sp LW3 v3559 (sp LW1 v3565 (zz (sm t217 ee))))))
def t218 : X 16110120975 3575 10 := tP 0x0 c42
def v1527 : XF 1527 := xx ee
def v3573 : XF 3573 := xx ee
def s3575 : XF 3575 := fin (sp LW11 v1527 (sp LW10 v2551 (sp LW4 v3559 (sp LW1 v3573 (zz (sm t218 ee))))))
def t219 : X 1864128 1226 7 := tP 0x0 c19
def c124 : X 20406075411 232 6 := xx ee
def t220 : X 5592384 1226 6 := tP 0x805410e18821428e31339e41f4944d45225a27e2 c124
def c125 : X 6124992 1226 8 := xx (sm t219 (sm t220 ee))
def t221 : X 6124992 1242 8 := tP 0x0 c125
def t222 : X 119304640 1242 8 := tP 0x0 c32
def t223 : X 374957440 1242 8 := tP 0x1a05408810e1da21429434e39241e49951a59965f6a07227a2 c95
def t224 : X 385971648 1242 8 := tP 0x0 c21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c126 : X 392000960 1242 10 := xx (sm t221 (sm t222 (sm t223 (sm t224 ee))))
def t225 : X 460175040 3579 10 := tP 0x20938f51569b c126
def v1531 : XF 1531 := xx ee
def v3323 : XF 3323 := xx ee
def v3547 : XF 3547 := xx ee
def v3578 : XF 3578 := xx ee
def s3579 : XF 3579 := fin (sp LW11 v1531 (sp LW8 v3323 (sp LW5 v3547 (sp LW0 v3578 (zz (sm t225 ee))))))
def t226 : X 7518056896 2284 8 := tP 0xd31121541931d22142522932d43123533944954d65175566df71e76079f c50
def t227 : X 40812306432 2220 6 := tP 0x3503934174544d651759769f723760823 c6
def c127 : X 681577000 537 5 := xx ee
def t228 : X 6444048768 2220 5 := tP 0xd31541d32142532d43533944d55176df760 c127
def c128 : X 3705 1601 5 := xx ee
def t229 : X 38664292608 2220 5 := tP 0x110d712314b18e2112542a02d1397463523823 c128
def c129 : X 11717376 780 5 := xx ee
def t230 : X 10119552 2220 5 := tP 0x1c920924b34f3933d74544d5517557 c129
def c130 : X 443025024 1170 5 := xx ee
def t231 : X 40812153216 2220 5 := tP 0x1df20925f2932d34e051555f59f5df6636e071f7e3 c130
def c131 : X 10488360 521 4 := xx ee
def t232 : X 1597824 2220 4 := tP 0xd31541d32142532d43533944d5517 c131
def c132 : X 40812308864 2220 8 := xx (sm t227 (sm t228 (sm t229 (sm t230 (sm t231 (sm t232 ee))))))
def t233 : X 40812308864 2284 8 := tP 0x0 c132
def c133 : X 15978240 1804 7 := xx ee
def t234 : X 10385856 2284 7 := tP 0x1891ca20a24b28b30f3503933d74124544954d6515597 c133
def c134 : X 28998108864 1250 7 := xx ee
def t235 : X 39738300736 2284 7 := tP 0x1a31d121124b2973173934554a05165df8218638a3 c134
def t236 : X 41886314496 2284 7 := tP 0x390516822 c99
def t237 : X 1864128 2284 6 := tP 0xd31121541931d22142522932d43123533944954d6517556 c55
def t238 : X 9853248 2284 6 := tP 0xd711215419721224b2972d2314392457495516557 c55
def t239 : X 7518056448 2284 6 := tP 0x3103513934124544964d769f71e76079f c6
def t240 : X 40812306432 2284 6 := tP 0x3503934174544d651759769f723760823 c6
def c135 : X 7518028231 331 6 := xx ee
def t241 : X 41876093376 2284 6 := tP 0x1f04708d1a31cb2112df31f39245349e4e351f7a07e3 c135
def c136 : X 46182173376 2664 6 := xx ee
def t242 : X 41886157248 2284 6 := tP 0x1c820949e4e051555f5e3821 c136
def c137 : X 15732480 1800 5 := xx ee
def t243 : X 162240 2284 5 := tP 0x1891ca20a24b28b314355396457515557597 c137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c138 : X 41886316992 2284 10 := xx (sm t226 (sm t233 (sm t234 (sm t235 (sm t236 (sm t237 (sm t238 (sm t239 (sm t240 (sm t241 (sm t242 (sm t243 ee))))))))))))
def t244 : X 46182173419 3581 10 := tP 0x804c0cd14e209251311351391515821 c138
def v2557 : XF 2557 := xx ee
def v3325 : XF 3325 := xx ee
def v3577 : XF 3577 := xx ee
def s3581 : XF 3581 := fin (sp LW10 v2557 (sp LW8 v3325 (sp LW4 v3565 (sp LW2 v3577 (zz (sm t244 ee))))))
def t245 : X 460064475 3582 10 := tP 0x804c0cd10e20925031035039051569b c126
def v1534 : XF 1534 := xx ee
def v3326 : XF 3326 := xx ee
def s3582 : XF 3582 := fin (sp LW11 v1534 (sp LW8 v3326 (sp LW5 v3550 (sp LW2 v3578 (zz (sm t245 ee))))))
def t246 : X 25088061463 3807 11 := tP 0x30540ce12015a31a35539741b49d59f5d962165d69d6dd71e7617a3 c123
def v1759 : XF 1759 := xx ee
def v3805 : XF 3805 := xx ee
def s3807 : XF 3807 := fin (sp LW11 v1759 (sp LW9 v3295 (sp LW1 v3805 (zz (sm t246 ee)))))
def t247 : X 16357847055 3823 10 := tP 0x404d0850ce10f14c1cd24c28e2cf30d4d955a59b5d861965a69b7a28238638a3 c56
def v1775 : XF 1775 := xx ee
def v2799 : XF 2799 := xx ee
def v3815 : XF 3815 := xx ee
def v3821 : XF 3821 := xx ee
def s3823 : XF 3823 := fin (sp LW11 v1775 (sp LW10 v2799 (sp LW3 v3815 (sp LW1 v3821 (zz (sm t247 ee))))))
def t248 : X 11814044363 2275 8 := tP 0x1f0870d31871d42604a1520 c37
def t249 : X 45108169386 2275 8 := tP 0x0 c49
def t250 : X 46182170667 2275 8 := tP 0x0 c75
def t251 : X 11814043659 2275 7 := tP 0x0 c34
def t252 : X 45108166698 2275 7 := tP 0x54977a3 c34
def c139 : X 11274987 2243 7 := xx ee
def t253 : X 11274987 2275 7 := tP 0x0 c139
def c140 : X 44034165353 2147 7 := xx ee
def t254 : X 44034165353 2275 7 := tP 0x0 c140
def c141 : X 46182173376 2274 7 := xx ee
def t255 : X 46182173376 2275 7 := tP 0x0 c141
def t256 : X 2884299 2275 6 := tP 0x20870d31941df2604a1520 c36
def t257 : X 10750569 2275 6 := tP 0x104508b0d714b1932542df4a04d75e1821 c36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c142 : X 46182173419 2275 10 := xx (sm t248 (sm t249 (sm t250 (sm t251 (sm t252 (sm t253 (sm t254 (sm t255 (sm t256 (sm t257 ee))))))))))
def t258 : X 41886316992 3831 10 := tP 0xc04d0ce15120c24c30d34e391515821 c142
def v3319 : XF 3319 := xx ee
def v3830 : XF 3830 := xx ee
def s3831 : XF 3831 := fin (sp LW10 v2807 (sp LW9 v3319 (sp LW4 v3815 (sp LW0 v3830 (zz (sm t258 ee))))))
def t259 : X 392000960 3835 10 := tP 0x0 c126
def v1787 : XF 1787 := xx ee
def v3803 : XF 3803 := xx ee
def v3834 : XF 3834 := xx ee
def s3835 : XF 3835 := fin (sp LW11 v1787 (sp LW9 v3323 (sp LW5 v3803 (sp LW0 v3834 (zz (sm t259 ee))))))
def t260 : X 41886316992 3837 10 := tP 0x0 c138
def v3836 : XF 3836 := xx ee
def s3837 : XF 3837 := fin (sp LW10 v2813 (sp LW9 v3325 (sp LW4 v3821 (sp LW0 v3836 (zz (sm t260 ee))))))
def t261 : X 7604061 3658 8 := tP 0x708b0cd10e1911d420b25329735539545349f4df5605a35df7e3 c132
def t262 : X 11799405 3658 7 := tP 0xe08b0d718f25438f3d2452 c43
def c143 : X 15994749 3658 9 := xx (sm t261 (sm t262 ee))
def t263 : X 15994749 3674 9 := tP 0x0 c143
def t264 : X 40812308864 2236 8 := tP 0x0 c132
def t265 : X 41439881600 2236 8 := tP 0x4d951a5dd c132
def c144 : X 41449843072 2236 9 := xx (sm t264 (sm t265 ee))
def t266 : X 1039401021 3674 9 := tP 0x70880cb10d14e1d42da35539a45b49b4db55b5995d861f65f6e0723 c144
def t267 : X 7604061 1626 8 := tP 0x708b0cd10e1911d420b25329735539545349f4df5605a35df7e3 c132
def t268 : X 494141469 1626 8 := tP 0x70880cb10d1d42da35539a45b49a4da55b59a5d869f6e0723 c132
def c145 : X 494143325 1626 9 := xx (sm t267 (sm t268 ee))
def t269 : X 494143325 3674 9 := tP 0x0 c145
def c146 : X 7079643 1731 7 := xx ee
def t270 : X 7079643 1763 7 := tP 0x0 c146
def t271 : X 11814044363 1763 7 := tP 0x20490870c41061941d625949a4d451955c66169f71e7a07e0821862 c14
def t272 : X 20406076627 1763 7 := tP 0xc04d1101911d72a331741345f4a35e279f7e28a3 c99
def t273 : X 27924104858 1763 7 := tP 0x420891211551d524e28f38f3e14224564e251556159f5e2 c24
def c147 : X 954433592 1565 7 := xx ee
def t274 : X 28998107163 1763 7 := tP 0x504f1211553e14224564a24d656159f5df6e171e76279f7e1 c147
def c148 : X 120669 1861 7 := xx ee
def t275 : X 28998108864 1763 7 := tP 0x70890ca10619321525629231f3a13e241e4964d655679f7e1862 c148
def c149 : X 28998108891 1763 9 := xx (sm t270 (sm t271 (sm t272 (sm t273 (sm t274 (sm t275 ee))))))
def t276 : X 971247225 3674 9 := tP 0x160550d711215518a1c924b4d761e6df7217627a1862 c149
def t277 : X 45108169386 2473 8 := tP 0x480cd14e209251351391515821 c132
def t278 : X 1331525 398 5 := tP 0x30850ce14c18920b24c2ce31539749b51d5576dd c127
def c150 : X 11537196 777 5 := xx ee
def t279 : X 29127 398 5 := tP 0x304508d0ce14c1891cb20c24d2ce314355397517557 c150
def c151 : X 1864135 398 7 := xx (sm t278 (sm t279 ee))
def t280 : X 15036056462 2473 7 := tP 0x90480870c91893153543934a14e051f c151
def c152 : X 49404185518 2473 9 := xx (sm t277 (sm t280 ee))
def t281 : X 1022365500 3674 9 := tP 0x5508911515b1d42942da4d751a55b5975dd69f6e07217637e3823863 c152
def t282 : X 7604061 3674 8 := tP 0x708b0cd10e1911d420b25329735539545349f4df5605a35df7e3 c132
def t283 : X 494141469 3674 8 := tP 0x70880cb10d1d42da35539a45b49a4da55b59a5d869f6e0723 c132
def t284 : X 1022361660 3674 8 := tP 0x870c810b14d1d42142da35539445b4d751559b5dd69d6df720763823 c132
def c153 : X 253821 1861 8 := xx ee
def t285 : X 1023414141 3674 8 := tP 0x908b0c610a14831b39d3d841c45a61b69d c153
def c154 : X 766774125 2650 8 := xx ee
def t286 : X 766774125 3674 8 := tP 0x0 c154
def c155 : X 45108169386 2601 7 := xx ee
def t287 : X 13897077 3162 7 := tP 0x10450830d710714b1891d72132542952d349f4d75215565a35e37e3863 c155
def c156 : X 357827925 1114 6 := xx ee
def t288 : X 357827925 3162 6 := tP 0x0 c156
def c157 : X 903089525 3162 8 := xx (sm t287 (sm t288 ee))
def t289 : X 903089525 3674 8 := tP 0x0 c157
def t290 : X 11799405 3674 7 := tP 0xe08b0d718f25438f3d2452 c43
def t291 : X 13897077 3674 7 := tP 0x10450830d710714b1891d72132542952d349f4d75215565a35e37e3863 c155
def t292 : X 14945913 3674 7 := tP 0x160550d711215518a1c924b4d7 c146
def t293 : X 15732540 3674 7 := tP 0x20480940d41081461941c921528c2cd3143974954d4516557597 c151
def t294 : X 425985625 3674 7 := tP 0xc0cd11019125329731335541545b49b4db55e59b5d861f6e272379f7e2 c99
def t295 : X 698616425 3674 7 := tP 0x208b0d711d19d24e2cf39d3d241845249851d59b6dd c24
def t296 : X 754977645 3674 7 := tP 0xe08b0dd18f25a38f3d845851a55b5dd c43
def t297 : X 954207800 3674 7 := tP 0x4b0890cb10a1492532942d94d751555a5df65d69b6e0762822 c14
def t298 : X 956305017 3674 7 := tP 0x908b0c610a14b20b31b39d3d841c61b6dd71d c148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c158 : X 1039404925 3674 11 := xx (sm t263 (sm t266 (sm t269 (sm t276 (sm t281 (sm t282 (sm t283 (sm t284 (sm t285 (sm t286 (sm t289 (sm t290 (sm t291 (sm t292 (sm t293 (sm t294 (sm t295 (sm t296 (sm t297 (sm t298 ee))))))))))))))))))))
def t299 : X 1039404925 3838 11 := tP 0x0 c158
def v3710 : XF 3710 := xx ee
def v3806 : XF 3806 := xx ee
def s3838 : XF 3838 := fin (sp LW7 v3710 (sp LW5 v3806 (sp LW2 v3834 (zz (sm t299 ee)))))
def t300 : X 32723435550 3935 10 := tP 0x1a0540e011a31b3553a03e149955f59b65f6a06e171f79f7e1862 c42
def v1887 : XF 1887 := xx ee
def v3871 : XF 3871 := xx ee
def v3931 : XF 3931 := xx ee
def v3933 : XF 3933 := xx ee
def s3935 : XF 3935 := fin (sp LW11 v1887 (sp LW6 v3871 (sp LW2 v3931 (sp LW1 v3933 (zz (sm t300 ee))))))
def t301 : X 511303710 3951 10 := tP 0x1a0540ce11a31b35541b4d851e55f5a061969e6df7217a17e0821 c28
def v1903 : XF 1903 := xx ee
def v3887 : XF 3887 := xx ee
def v3919 : XF 3919 := xx ee
def v3949 : XF 3949 := xx ee
def s3951 : XF 3951 := fin (sp LW11 v1903 (sp LW6 v3887 (sp LW5 v3919 (sp LW1 v3949 (zz (sm t301 ee))))))
def t302 : X 32220120990 3959 10 := tP 0x451cb3a03e142245f4e05e07e1822 c33
def v3895 : XF 3895 := xx ee
def v3943 : XF 3943 := xx ee
def v3955 : XF 3955 := xx ee
def s3959 : XF 3959 := fin (sp LW11 v1911 (sp LW6 v3895 (sp LW4 v3943 (sp LW2 v3955 (zz (sm t302 ee))))))
def t303 : X 511303710 3963 10 := tP 0x1a0540ce11a31b35541b49959965e69f6e07217a17e1821 c42
def v3899 : XF 3899 := xx ee
def v3961 : XF 3961 := xx ee
def s3963 : XF 3963 := fin (sp LW11 v1915 (sp LW6 v3899 (sp LW5 v3931 (sp LW1 v3961 (zz (sm t303 ee))))))
def t304 : X 3994575 3965 10 := tP 0x451cb3514d7 c47
def v2941 : XF 2941 := xx ee
def s3965 : XF 3965 := fin (sp LW11 v1917 (sp LW10 v2941 (sp LW5 v3933 (sp LW4 v3949 (zz (sm t304 ee))))))
def t305 : X 511303710 3966 10 := tP 0x5508510f15b1d425b28e2da35439b3db41a5175975d965f6a16e2723862 c56
def v3902 : XF 3902 := xx ee
def v3934 : XF 3934 := xx ee
def v3964 : XF 3964 := xx ee
def s3966 : XF 3966 := fin (sp LW11 v1918 (sp LW6 v3902 (sp LW5 v3934 (sp LW1 v3964 (zz (sm t305 ee))))))
def t306 : X 15974460 1821 7 := tP 0x0 c24
def c159 : X 749912108 797 7 := xx ee
def t307 : X 749912108 1821 7 := tP 0x0 c159
def t308 : X 886259764 1821 7 := tP 0x0 c13
def t309 : X 954433592 1821 7 := tP 0x0 c147
def c160 : X 1006878780 1813 7 := xx ee
def t310 : X 1006878780 1821 7 := tP 0x0 c160
def t311 : X 1022361660 1821 7 := tP 0x0 c39
def t312 : X 1022607360 1821 7 := tP 0x0 c53
def t313 : X 11714604 1821 6 := tP 0x0 c2
def t314 : X 13844532 1821 6 := tP 0xc43d0556 c2
def t315 : X 738377772 1821 6 := tP 0x51a55b5dd c2
def t316 : X 886259712 1821 6 := tP 0x0 c6
def t317 : X 954204216 1821 6 := tP 0xce11015151569b c6
def t318 : X 954433536 1821 6 := tP 0x38f51569b c6
def c161 : X 15728700 1801 5 := xx ee
def t319 : X 15728700 1821 5 := tP 0x0 c161
def c162 : X 15974400 1804 5 := xx ee
def t320 : X 15974400 1821 5 := tP 0x0 c162
def c163 : X 13897024 1354 5 := xx ee
def t321 : X 1006633020 1821 5 := tP 0x860c810a14b18a20a49c51a59b5dd69c6dc c163
abbrev n4_m : ℕ := 0xffffffffffffffff
abbrev n4_g : ℕ := 40242876197721568301482641440
abbrev n4_b : ℕ := 45273230925112083258924476578
abbrev n4_ln : List (ℕ × ℕ) := [(15974460,8),(749912108,8),(886259764,8),(954433592,8),(1006878780,8),(1022361660,8),(1022607360,8),(11714604,7),(13844532,7),(738377772,7),(886259712,7),(954204216,7),(954433536,7),(15728700,6),(15974400,6),(1006633020,6)]
abbrev n4_f (k : ℕ) (s : St) : Bool := !noptF 1022607420 208797732 813809688 n4_m n4_g k s.ls s.pz s.ws
abbrev n4_k := kidsL 1022607420 n4_m n4_g
abbrev n4_L : List St := ((rootsQ n4_m (mkInpwF 1022607420 208797732 n4_ln (inpA 1821)) (fun l => reqIn 1022607420 [] l && okRoot n4_m n4_g n4_b 10 l)).map (fun l => (⟨0, Nat.sub n4_b (sumC l), l⟩ : St)))
abbrev n4_I : List W := mkInpwF 1022607420 208797732 n4_ln (inpA 1821)
abbrev n4_R : List St := [119,123,125,126,127].map (rootM n4_b n4_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n4_e : n4_L = n4_R := by decide +kernel
abbrev n4_Y1 : List St := (n4_R).flatMap (n4_k 9)
def n4_h2 : (n4_Y1.take 39).all (n4_f 9) = true := by decide +kernel
def n4_h3 : ((n4_Y1.drop 39).take 67).all (n4_f 9) = true := by decide +kernel
def n4_h4 : ((n4_Y1.drop 106).take 40).all (n4_f 9) = true := by decide +kernel
def n4_h5 : (n4_Y1.drop 146).all (n4_f 9) = true := by decide +kernel
def n4_h1 : (n4_R).all (n4_f 10) = true := expand_refute _ _ _ _ _ 7 _ (by decide +kernel) (all_first n4_Y1 (n4_f 9) 39 n4_h2 (all_next n4_Y1 (n4_f 9) 39 67 n4_h3 (all_next n4_Y1 (n4_f 9) 106 40 n4_h4 n4_h5)))
def n4_h0 : (n4_L).all (n4_f 10) = true := all_of_eq n4_e n4_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n4_c : checkNodeS 2356296615 1022607420 208797732 813809688 n4_m n4_g n4_b 10 n4_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n4_u : E 1022607420 1821 10 [] := prove_rootFreeF n4_c (sm t306 (sm t307 (sm t308 (sm t309 (sm t310 (sm t311 (sm t312 (sm t313 (sm t314 (sm t315 (sm t316 (sm t317 (sm t318 (sm t319 (sm t320 (sm t321 ee)))))))))))))))) (rootsQ_all n4_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c164 : X 1022607420 1821 10 := fin n4_u
def t322 : X 7722845 1935 10 := tP 0x519121725a29b31c45c49d5dd69d6dd71d c164
def c165 : X 15732540 1803 7 := xx ee
def t323 : X 738380588 2887 7 := tP 0x8910f15b28e2da38f45451a55b59a5dd69b c165
def t324 : X 755159085 2887 7 := tP 0x140ce15a31545b5d8 c159
def t325 : X 218157069 2887 6 := tP 0x50ce15a31145b51a55b5d861a69b c2
def t326 : X 738377772 2887 6 := tP 0xce15a45b51a55b5dd c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c166 : X 755161965 2887 9 := xx (sm t323 (sm t324 (sm t325 (sm t326 ee))))
def t327 : X 3994575 1935 9 := tP 0x140450ce1481931cb24d3153514984da51b55d69b6dd c166
def c167 : X 8255455 1935 11 := xx (sm t322 (sm t327 ee))
def t328 : X 3994575 911 9 := tP 0x140450ce1481931cb24d3153514984da51b55d69b6dd c166
def t329 : X 16110120975 911 9 := tP 0x40c51053103d14114965575977a28638a3 c5
def c168 : X 16110121935 911 10 := xx (sm t328 (sm t329 ee))
def t330 : X 16110121935 1935 10 := tP 0x0 c168
def t331 : X 5592405 1423 7 := tP 0x519121729a31c45c49d5dd69d71d c13
def c169 : X 14945913 2635 7 := xx ee
def t332 : X 6124992 1423 7 := tP 0x160d311215418a1d62132562d33123543964134934d5517557597 c169
def t333 : X 5591061 1423 6 := tP 0x30c410530f3d0411495556597 c2
def t334 : X 5592384 1423 6 := tP 0x19121729a31c45c49d5dd69d71d c6
def c170 : X 1006636860 1811 6 := xx ee
def t335 : X 95703 1423 6 := tP 0x304508d0ce11014c1891cb20c24d2902ce31a35b39c41d69c6dc71d c170
def c171 : X 754977645 2883 6 := xx ee
def t336 : X 1864135 1423 6 := tP 0x140430ce1481931c820e24d2ce30d34e39849a4db51d61a69d6dd c171
def c172 : X 7518056455 461 6 := xx ee
def t337 : X 6030807 1423 6 := tP 0x804209410c18d1ce21e29f30e35439349f5165a07a07e0 c172
def t338 : X 95680 1423 5 := tP 0x1901cb20d28e2cc312354396417496516 c163
def c173 : X 11537196 779 5 := xx ee
def t339 : X 29127 1423 5 := tP 0x304508d0ce14c1891cb20c24d2ce314355397517557 c173
def c174 : X 872628276 1301 5 := xx ee
def t340 : X 87381 1423 5 := tP 0x519121a29c31d45d c174
def c175 : X 23628087318 1417 5 := xx ee
def t341 : X 1864128 1423 5 := tP 0x4d08711318d21331635f3a04a24e05205a07e0 c175
def c176 : X 20406075411 1225 5 := xx ee
def t342 : X 4981971 1423 5 := tP 0x711319e1df2a24a2 c176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c177 : X 6125015 1423 9 := xx (sm t331 (sm t332 (sm t333 (sm t334 (sm t335 (sm t336 (sm t337 (sm t338 (sm t339 (sm t340 (sm t341 (sm t342 ee))))))))))))
def t343 : X 24702185495 1423 9 := tP 0x53114977a3 c5
def c178 : X 24702186967 1423 10 := xx (sm c177 (sm t343 ee))
def t344 : X 24702186967 1935 10 := tP 0x0 c178
def c179 : X 15994749 2891 8 := xx ee
def t345 : X 8128479 1931 8 := tP 0x160450940d311215518a1cb24b4d7 c179
def c180 : X 24702092759 1419 8 := xx ee
def t346 : X 24702092759 1931 8 := tP 0x0 c180
def c181 : X 903306560 2382 8 := xx ee
def t347 : X 28998108891 1931 8 := tP 0x804b0cc10e18a1d02102512d13163934124554934d451555759762269f71e7617a2862 c181
def c182 : X 65446871100 1817 8 := xx ee
def t348 : X 31146116957 1931 8 := tP 0x519721a25b29c49d5dd7a3 c182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c183 : X 33294125023 1931 10 := xx (sm t345 (sm t346 (sm t347 (sm t348 ee))))
def t349 : X 33294125023 1935 10 := tP 0x0 c183
def t350 : X 511303710 941 9 := tP 0x540c510e15a35539a3d141145b5575975d965f6a06e2723 c5
def t351 : X 32723435550 941 9 := tP 0x540c512015a35539a42145b59f5d965a6a1721863 c5
def c184 : X 32723558430 941 10 := xx (sm t350 (sm t351 ee))
def t352 : X 33294250015 1935 10 := tP 0x190540ce12031a35542149b59f65b69b71e c184
def t353 : X 6125015 1935 9 := tP 0x0 c177
def t354 : X 16110120975 1935 9 := tP 0x40c51053103d14114965575977a28638a3 c5
def t355 : X 24702185495 1935 9 := tP 0x53114977a3 c5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c185 : X 28998219483 1679 9 := xx ee
def t356 : X 28998219483 1935 9 := tP 0x0 c185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c186 : X 47983020844 2855 8 := xx ee
def t357 : X 128991 1927 8 := tP 0x504b0ce11114819a1db20b24d29d2db32036142346169b6e0760821863 c186
def t358 : X 62415 903 7 := tP 0x404508d0ce10f14c18a1cb20c24d28e2cf3143553963d7517557597 c165
def t359 : X 13958697805 903 7 := tP 0x51912142553174577a3 c1
def c187 : X 16106189775 903 8 := xx (sm t358 (sm t359 ee))
def t360 : X 16106189775 1927 8 := tP 0x0 c187
def c188 : X 33286125535 1927 9 := xx (sm t357 (sm t360 ee))
def t361 : X 33286125535 1935 9 := tP 0x0 c188
def c189 : X 937393600 2510 9 := xx ee
def t362 : X 33294251968 1935 9 := tP 0x18a1c824b3163543933d141245555762266069f71e7617a27e0862 c189
def t363 : X 128991 1935 8 := tP 0x504b0ce11114819a1db20b24d29d2db32036142346169b6e0760821863 c186
def t364 : X 8128479 1935 8 := tP 0x160450940d311215518a1cb24b4d7 c179
def c190 : X 14646720 2510 8 := xx ee
def t365 : X 8255424 1935 8 := tP 0x18a1c824b3163543933d1412455557 c190
def c191 : X 47994552364 797 8 := xx ee
def t366 : X 13962105677 1935 8 := tP 0x519121725a31b45b49d51755a5db69b7a3 c191
def t367 : X 22554170709 1935 8 := tP 0x519121729a31c45c49d5dd69d71d7a3 c10
def t368 : X 6657625 1679 7 := tP 0x519125729b31c45c49d5dd6dd71d c147
def t369 : X 7079643 1679 7 := tP 0x160450d311215518a1cb24b4d7 c169
def c192 : X 7190235 1679 8 := xx (sm t368 (sm t369 ee))
def t370 : X 7190235 1935 8 := tP 0x0 c192
def t371 : X 16106189775 1935 8 := tP 0x0 c187
def t372 : X 24702092759 1935 8 := tP 0x0 c180
def t373 : X 24702186944 1935 8 := tP 0x18a1cb20b3163513934124544d762269f71e7607a2822 c181
def t374 : X 28998108891 1935 8 := tP 0x804b0cc10e18a1d02102512d13163934124554934d451555759762269f71e7617a2862 c181
def t375 : X 28998219456 1935 8 := tP 0x18a1c824b31634e3933d14124554d455762269f71e7617a2862 c181
abbrev n5_m : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev n5_g : ℕ := 11327362640523491119510206106742024891926560
abbrev n5_b : ℕ := 12389302888072568411959490604568078201526368
abbrev n5_ln : List (ℕ × ℕ) := [(8255455,12),(7722845,11),(16110121935,11),(24702186967,11),(33294125023,11),(33294250015,11),(3994575,10),(6125015,10),(16110120975,10),(24702185495,10),(28998219483,10),(33286125535,10),(33294251968,10),(128991,9),(8128479,9),(8255424,9),(13962105677,9),(22554170709,9),(7190235,9),(16106189775,9),(24702092759,9),(24702186944,9),(28998108891,9),(28998219456,9)]
abbrev n5_f (k : ℕ) (s : St) : Bool := !noptF 33294251999 2154836871 31139415128 n5_m n5_g k s.ls s.pz s.ws
abbrev n5_k := kidsL 33294251999 n5_m n5_g
abbrev n5_L : List St := ((rootsQ n5_m (mkInpwF 33294251999 2154836871 n5_ln (inpA 1935)) (fun l => reqIn 33294251999 [] l && okRoot n5_m n5_g n5_b 12 l)).map (fun l => (⟨0, Nat.sub n5_b (sumC l), l⟩ : St)))
abbrev n5_I : List W := mkInpwF 33294251999 2154836871 n5_ln (inpA 1935)
abbrev n5_R : List St := [255].map (rootM n5_b n5_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n5_e : n5_L = n5_R := by decide +kernel
abbrev n5_Y1 : List St := (n5_R).flatMap (n5_k 11)
def n5_h2 : (n5_Y1.take 6).all (n5_f 11) = true := by decide +kernel
def n5_h3 : ((n5_Y1.drop 6).take 8).all (n5_f 11) = true := by decide +kernel
def n5_h4 : (n5_Y1.drop 14).all (n5_f 11) = true := by decide +kernel
def n5_h1 : (n5_R).all (n5_f 12) = true := expand_refute _ _ _ _ _ 9 _ (by decide +kernel) (all_first n5_Y1 (n5_f 11) 6 n5_h2 (all_next n5_Y1 (n5_f 11) 6 8 n5_h3 n5_h4))
def n5_h0 : (n5_L).all (n5_f 12) = true := all_of_eq n5_e n5_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n5_c : checkNodeS 2356296615 33294251999 2154836871 31139415128 n5_m n5_g n5_b 12 n5_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n5_u : E 33294251999 1935 12 [] := prove_rootFreeF n5_c (sm c167 (sm t322 (sm t330 (sm t344 (sm t349 (sm t352 (sm t327 (sm t353 (sm t354 (sm t355 (sm t356 (sm t361 (sm t362 (sm t363 (sm t364 (sm t365 (sm t366 (sm t367 (sm t370 (sm t371 (sm t372 (sm t373 (sm t374 (sm t375 ee)))))))))))))))))))))))) (rootsQ_all n5_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c193 : X 33294251999 1935 12 := fin n5_u
def t376 : X 33294251999 3999 12 := tP 0x0 c193
def v3983 : XF 3983 := xx ee
def s3999 : XF 3999 := fin (sp LW11 v1951 (sp LW4 v3983 (zz (sm t376 ee))))
def t377 : X 16357847055 4015 10 := tP 0x0 c28
def v4007 : XF 4007 := xx ee
def v4013 : XF 4013 := xx ee
def s4015 : XF 4015 := fin (sp LW11 v1967 (sp LW10 v2991 (sp LW3 v4007 (sp LW1 v4013 (zz (sm t377 ee))))))
def t378 : X 16110120975 4023 10 := tP 0x4984d951a55b c28
def v2999 : XF 2999 := xx ee
def v4021 : XF 4021 := xx ee
def s4023 : XF 4023 := fin (sp LW11 v1975 (sp LW10 v2999 (sp LW4 v4007 (sp LW1 v4021 (zz (sm t378 ee))))))
def t379 : X 7722845 4027 10 := tP 0x80540ce11418d21325e29f31e3554204954d551555e5a179f7e1821 c42
def v3995 : XF 3995 := xx ee
def v4011 : XF 4011 := xx ee
def s4027 : XF 4027 := fin (sp LW11 v1979 (sp LW7 v3899 (sp LW5 v3995 (sp LW4 v4011 (zz (sm t379 ee))))))
def t380 : X 7722845 4029 10 := tP 0x80540ce11418d21825929a31935541b49e51f5605a162065e6a06de7a07e1821 c28
def v1981 : XF 1981 := xx ee
def v3901 : XF 3901 := xx ee
def v3997 : XF 3997 := xx ee
def s4029 : XF 4029 := fin (sp LW11 v1981 (sp LW7 v3901 (sp LW5 v3997 (sp LW4 v4013 (zz (sm t380 ee))))))
def t381 : X 494260253 4030 10 := tP 0x105508510f15b1d425b28e2da31439b3db41a4935175975d861f6a16e2723862 c56
def v3998 : XF 3998 := xx ee
def v4028 : XF 4028 := xx ee
def s4030 : XF 4030 := fin (sp LW11 v1982 (sp LW7 v3902 (sp LW5 v3998 (sp LW1 v4028 (zz (sm t381 ee))))))
def c194 : XT 70371100474279 387029032501304 1553 7 := xx ee
def c195 : XT 351846077184935 387028107660800 1546 7 := xx ee
def c196 : XT 316661705096103 316659363479608 1545 5 := xx ee
def t382 : XT 316661705096103 316659363479608 1561 5 := tP 0x0 c196
def t383 : XT 316661705096103 316660030373928 1561 5 := tP 0x26d2f0 c127
def c197 : XT 316661705096103 316660288323640 1553 5 := xx ee
def t384 : XT 316661705096103 316660288323640 1561 5 := tP 0x0 c197
def t385 : XT 316661705096103 316659359285288 1561 4 := tP 0x26d2f0 c131
def t386 : XT 316661705096103 316660019888168 1561 4 := tP 0x26d2f055b5dd6ed770 c131
def c198 : XT 281477333007271 281475794599984 1049 4 := xx ee
def t387 : XT 316661705096103 281475794599984 1561 4 := tP 0x0 c198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c199 : XT 316661705096103 316660303003704 1561 8 := xx (sm t382 (sm t383 (sm t384 (sm t385 (sm t386 (sm t387 ee))))))
def c200 : X 47256357676 783 8 := xx ee
def t388 : X 334251546561324 1807 8 := tP 0x82c86d8f0 c200
def t389 : X 55848419380 1295 7 := tP 0xc43d0556862 c1
def t390 : X 55848422656 1295 7 := tP 0x880ca14b3d0556862 c1
def c201 : X 55848422708 1295 8 := xx (sm t389 (sm t390 ee))
def t391 : X 369435920780596 1807 8 := tP 0x82c8ae8f0 c201
def t392 : X 60144225848 1551 7 := tP 0x890ca10914b24e28f2d138f515556821862 c1
def t393 : X 60144455168 1551 7 := tP 0x890ca14b38f3d0515556821862 c1
def c202 : X 60144455224 1551 8 := xx (sm t392 (sm t393 ee))
def t394 : X 387028107890232 1807 8 := tP 0x86d8ae8f0 c202
def c203 : X 64440241980 1803 8 := xx ee
def t395 : X 404620294754108 1807 8 := tP 0x82c86d8ae8f0 c203
def c204 : X 64440483900 1805 8 := xx ee
def t396 : X 404620294996028 1807 8 := tP 0x82c86d8ae8f0 c204
def c205 : X 64440487680 1806 8 := xx ee
def t397 : X 404620294999808 1807 8 := tP 0x82c86d8ae8f0 c205
def c206 : X 404620294999868 1807 10 := xx (sm t388 (sm t391 (sm t394 (sm t395 (sm t396 (sm t397 ee))))))
def t398 : XT 17594542341031 334251546561280 1806 7 := tP 0x5108b0d713021124b2d73b03d34564f05165565ac5d96706b06ec72db30b70 c122
def t399 : XT 17594542341031 369435920780544 1806 7 := tP 0x2c0540880ce22c2942ec41845951a59b5de63065e6ac6de7ae7ee82c870b2e c25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c207 : XT 17594542341031 404620294999808 1806 9 := xx (sm t398 (sm t399 ee))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x2047 : E 68719476735 2047 14 [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184] := extRoot 2047 6 14 68719476735 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,1116964193296] (fun w : ℕ => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 8726282760 then 558482096648 else if w = 17452565520 then 1116964193296 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(3849230221368,1099645845536,7),(3848305380864,3298541177344,7),(3848290700856,1649267444256,7),(3849244901376,2199163764736,7),(3023657156652,824633851940,7),(2749733273656,2748919578656,8),(4123184578620,549763285028,9),(4123184582460,7473956,10),(4123184582400,274885380864,9)]) (by decide +kernel) (bc (tV 0x9eda2ea70 c194) (bc (tV 0x9eda2ea70 c195) (bc (tV 0xc610714818a1c920b24c28d2ce3283673a94a84e75299e8 c19) (bc (tV 0x160550d74a84e75695e96e97287677a87e98679e8a29 c34) (bc (tV 0x860c71481873273663a93e74664a74e95269a79e9 c19) (bc (tV 0x9eda70 c199) (bc (tV 0x110450910d712918e1d12542a63d14144664a64d75265a76266696e77289e9a29 c79) (bc (tV 0x9ac9eda2ea70 c206) (bc (tV 0x9ac9eda2ea70 c207) ball_nil))))))))))
def v1023 : XF 1023 := xx ee
def v1535 : XF 1535 := xx ee
def v1791 : XF 1791 := xx ee
def v1919 : XF 1919 := xx ee
def v1983 : XF 1983 := xx ee
def s2047 : XF 2047 := fin (sp LW10 v1023 (sp LW9 v1535 (sp LW8 v1791 (sp LW7 v1919 (sp LW6 v1983 (sp LW5 s2015 (sp LW4 s2031 (sp LW3 s2039 (sp LW2 s2043 (sp LW1 s2045 (sp LW0 s2046 x2047)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c208 : XT 281477333007271 290271438921750 405 8 := xx ee
def c209 : X 42530404800 2534 8 := xx ee
def t400 : X 58888252800 2534 8 := tP 0x880ce12015a1c820e2a02da35439541645751559f5d965b7237e1 c182
def t401 : X 7633662400 2534 7 := tP 0x480871061883133543964d661c66069f71e7a2 c14
def t402 : X 41439881600 2534 7 := tP 0x880ce12015a1c820e2e035a39445555a59f5d965f6a06e0723 c39
def c210 : X 922975680 2502 7 := xx ee
def t403 : X 922975680 2534 7 := tP 0x0 c210
def c211 : X 20724921536 238 7 := xx ee
def t404 : X 59978772480 2534 7 := tP 0x19e1cc29831f39e41945f4a04de59a6226a27607a38238a3 c211
def c212 : X 57797729600 2406 7 := xx ee
def t405 : X 57797729600 2534 7 := tP 0x0 c212
def t406 : X 7633661952 2534 6 := tP 0x31035142045a51a59f5d961a65f6a071e76079f c6
def t407 : X 41439879168 2534 6 := tP 0x35042045a52059f5d9660723 c6
def c213 : X 889412928 2374 6 := xx ee
def t408 : X 385971648 2534 6 := tP 0x1cb35165d c213
def t409 : X 889412928 2534 6 := tP 0x0 c213
def c214 : X 24702092736 490 6 := xx ee
def t410 : X 40349358400 2534 6 := tP 0x1a31d120b29d2d131d3924534a04e052059a62075f8238a3 c214
def c215 : X 56720621620 1305 6 := xx ee
def t411 : X 58888031616 2534 6 := tP 0x8812015a1c822029a2d452059f5d965f6a0723 c215
def c216 : X 55616683200 2278 6 := xx ee
def t412 : X 55616683200 2534 6 := tP 0x0 c216
def t413 : X 6543139200 2534 5 := tP 0x880ce12015a1c820e36039a51a56059f5d965a6a0 c161
def t414 : X 39258835200 2534 5 := tP 0x1a028e2da3a04604a351a5a05dd6a3763 c163
abbrev n6_m : ℕ := 0xffffffffffffffffffffffffffffffffffffffff
abbrev n6_g : ℕ := 40242876197721568301482641440
abbrev n6_b : ℕ := 45272928693657179601630799969
abbrev n6_ln : List (ℕ × ℕ) := [(42530404800,9),(58888252800,9),(7633662400,8),(41439881600,8),(922975680,8),(59978772480,8),(57797729600,8),(7633661952,7),(41439879168,7),(385971648,7),(889412928,7),(40349358400,7),(58888031616,7),(55616683200,7),(6543139200,6),(39258835200,6)]
abbrev n6_f (k : ℕ) (s : St) : Bool := !noptF 59978776000 2214738304 57764037696 n6_m n6_g k s.ls s.pz s.ws
abbrev n6_k := kidsL 59978776000 n6_m n6_g
abbrev n6_L : List St := ((rootsQ n6_m (mkInpwF 59978776000 2214738304 n6_ln (inpA 2534)) (fun l => reqIn 59978776000 [] l && okRoot n6_m n6_g n6_b 10 l)).map (fun l => (⟨0, Nat.sub n6_b (sumC l), l⟩ : St)))
abbrev n6_I : List W := mkInpwF 59978776000 2214738304 n6_ln (inpA 2534)
abbrev n6_R : List St := [127].map (rootM n6_b n6_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n6_e : n6_L = n6_R := by decide +kernel
abbrev n6_Y1 : List St := (n6_R).flatMap (n6_k 9)
def n6_h2 : (n6_Y1.take 12).all (n6_f 9) = true := by decide +kernel
def n6_h3 : ((n6_Y1.drop 12).take 16).all (n6_f 9) = true := by decide +kernel
def n6_h4 : (n6_Y1.drop 28).all (n6_f 9) = true := by decide +kernel
def n6_h1 : (n6_R).all (n6_f 10) = true := expand_refute _ _ _ _ _ 7 _ (by decide +kernel) (all_first n6_Y1 (n6_f 9) 12 n6_h2 (all_next n6_Y1 (n6_f 9) 12 16 n6_h3 n6_h4))
def n6_h0 : (n6_L).all (n6_f 10) = true := all_of_eq n6_e n6_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n6_c : checkNodeS 2356296615 59978776000 2214738304 57764037696 n6_m n6_g n6_b 10 n6_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n6_u : E 59978776000 2534 10 [] := prove_rootFreeF n6_c (sm c209 (sm t400 (sm t401 (sm t402 (sm t403 (sm t404 (sm t405 (sm t406 (sm t407 (sm t408 (sm t409 (sm t410 (sm t411 (sm t412 (sm t413 (sm t414 ee)))))))))))))))) (rootsQ_all n6_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c217 : X 59978776000 2534 10 := fin n6_u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x3071 : E 68719476735 3071 14 [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,140772393486368] := extRoot 3071 6 14 68719476735 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,1134416758816] (fun w : ℕ => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 8726282760 then 558482096648 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(3489674035200,1101663305728,7),(3367267208256,68723673088,7),(2954944577563,687201058819,8),(3768847958016,1513981214720,8),(3769753927680,1239170416640,9),(2336467190995,2336466403459,8),(3985745096320,137445386880,9),(2336831397910,2199090372614,8),(3768848179200,277030772736,9),(2704761685463,2152726919,10)]) (by decide +kernel) (bc (tV 0xd31171565976df7237628a396da2ea70 c194) (bc (tV 0xd71121561972922d649b59c5dd6dc71d92da2ea70b6e c194) (bc (tV 0x1a41e52672a9 c93) (bc (tV 0x280650a61294975e87a38e59669a9 c95) (bc (tV 0x280650e61294975285685e561d6a66e67697a38258658e8969 c86) (bc (tV 0x30450d31121561951d729b49c4dd55659d5dc6dc71d96da70 c199) (bc (tV 0xb04708910a1cb24b28b31138f3d14975155577a87e58278a99689e8 c59) (bc (tV 0x96ba70 c208) (bc (tV 0x35439341745666069f7237627e68258a88e9a29 c9) (bc (tV 0xb04c08d10e1a01cd2142a62d431f35f39342545f4a54df51859962265f69f7297667e28258a48e5969 c217) ball_nil)))))))))))
def v2559 : XF 2559 := xx ee
def v2815 : XF 2815 := xx ee
def v2943 : XF 2943 := xx ee
def v3007 : XF 3007 := xx ee
def s3071 : XF 3071 := fin (sp LW11 v1023 (sp LW9 v2559 (sp LW8 v2815 (sp LW7 v2943 (sp LW6 v3007 (sp LW5 s3039 (sp LW4 s3055 (sp LW3 s3063 (sp LW2 s3067 (sp LW1 s3069 (sp LW0 s3070 x3071)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c218 : XT 8798449318823 290271512757888 1178 8 := xx ee
def t415 : X 294669303722688 1246 8 := tP 0xd31121551931d22522932d23153533d941845b4d85585985d961b65b86b8aa8f0aab c202
def t416 : X 360640257042048 1246 8 := tP 0x550890cf13015b1d528f3703db41a4dd55f5a065d69f6f072b7e08308708ae8ebaf0 c119
def c219 : X 56922430784 1358 8 := xx ee
def t417 : X 365037867611840 1246 8 := tP 0x18a1c824b31634e3933d14124554d45577ae82b8aa8f0aae c219
def c220 : X 65431388220 1813 8 := xx ee
def t418 : X 365038313518784 1246 8 := tP 0x870c610a14918724a30e3513993d841c45b61a65d69b6dd82b86a8ae8f0aab c220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c221 : X 365038320596672 1246 10 := xx (sm t415 (sm t416 (sm t417 (sm t418 ee))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x3583 : E 68719476735 3583 14 [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,70386196743184,140772393486368] := extRoot 3583 6 14 68719476735 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,567208379408,1134416758816] (fun w : ℕ => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2405181686475,2267742732931,7),(2817498650176,549755818496,7),(2416995729408,70869057536,7),(2416992845835,2201170739203,7),(2336905234048,137579463296,8),(2381570375722,2338611789858,8),(2955397674688,140522112,10)]) (by decide +kernel) (bc (tV 0xa04b0d51961d72572962d755792d96ea70b6e c195) (bc (tV 0xc610a14924a31b3dc41d71d92d9eea70 c194) (bc (tV 0xd31121554936df71e76179f92d96ea70b6e c194) (bc (tV 0x4a44e5569 c34) (bc (tV 0x96ba70 c218) (bc (tV 0x440d31171554d65575976df72376186396da70 c199) (bc (tV 0x92a96b9eea70 c221) ball_nil))))))))
def v3327 : XF 3327 := xx ee
def v3455 : XF 3455 := xx ee
def v3519 : XF 3519 := xx ee
def s3583 : XF 3583 := fin (sp LW11 v1535 (sp LW10 v2559 (sp LW8 v3327 (sp LW7 v3455 (sp LW6 v3519 (sp LW5 s3551 (sp LW4 s3567 (sp LW3 s3575 (sp LW2 s3579 (sp LW1 s3581 (sp LW0 s3582 x3583)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x3839 : E 68719476735 3839 14 [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,35193098371592,70386196743184,140772393486368] := extRoot 3839 6 14 68719476735 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,283604189704,567208379408,1134416758816] (fun w : ℕ => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 8726282760 then 283604189704 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2817498633536,549755818240,7),(2412699713536,70868008960,7),(2405181714880,2267742744960,7),(2412697907200,2201170751488,7),(2377274515456,2338610880512,8),(2336837074966,137511305222,8),(2955329500608,72364416,10)]) (by decide +kernel) (bc (tV 0xc610a14820a31b39c41d71d92d9eea70 c194) (bc (tV 0xd31121544936df71e76079f92d96ea70b6e c194) (bc (tV 0x1891ca20b24a31535639755692d96ea70b6e c195) (bc (tV 0xc04d0ce4a44e5569824864925969 c34) (bc (tV 0xd31171543533974544d55166df72376082396da70 c199) (bc (tV 0x4708910a51569b96ba70 c218) (bc (tV 0x20938f51569b92a96b9eea70 c221) ball_nil))))))))
def v3711 : XF 3711 := xx ee
def v3775 : XF 3775 := xx ee
def s3839 : XF 3839 := fin (sp LW11 v1791 (sp LW10 v2815 (sp LW9 v3327 (sp LW7 v3711 (sp LW6 v3775 (sp LW5 s3807 (sp LW4 s3823 (sp LW3 s3831 (sp LW2 s3835 (sp LW1 s3837 (sp LW0 s3838 x3839)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x3967 : E 68719476735 3967 14 [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,17596549185796,35193098371592,70386196743184,140772393486368] := extRoot 3967 6 14 68719476735 [63,4032,258048,16515072,1056964608,67645734912,69810262081,141802094852,283604189704,567208379408,1134416758816] (fun w : ℕ => if w = 1090785345 then 69810262081 else if w = 4363141380 then 141802094852 else if w = 8726282760 then 283604189704 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(3024093184026,549890031618,7),(2611343785998,2473904308230,7),(3023663793792,2748785361536,7),(3024099999744,2199163764736,7),(2360459395072,2338682044416,8),(2485712323275,277025391235,8),(2343978430912,139586449792,8),(3161103919006,7349126,10)]) (by decide +kernel) (bc (tV 0x4565d9ad9eea70 c194) (bc (tV 0x4908a0cb24a28b4d651755759796d9aea70 c195) (bc (tV 0x1cb4d79ad9eea70 c195) (bc (tV 0x160550d34a74e65696696e67277a77e68699a7 c34) (bc (tV 0xe012215f4e05225625e065f6a26e275f7e082296da70 c199) (bc (tV 0xa0530d51961c92964d56616df71e7a19aba70 c218) (bc (tV 0x1891c820a24a3133553964d66606df71e7a096ba70 c218) (bc (tV 0x451cb3514d796c9ad9eea70 c206) ball_nil)))))))))
def v3903 : XF 3903 := xx ee
def s3967 : XF 3967 := fin (sp LW11 v1919 (sp LW10 v2943 (sp LW9 v3455 (sp LW8 v3711 (sp LW6 v3903 (sp LW5 s3935 (sp LW4 s3951 (sp LW3 s3959 (sp LW2 s3963 (sp LW1 s3965 (sp LW0 s3966 x3967)))))))))))
def t419 : X 334251756408845 1821 8 := tP 0x531149761d82c86d8f0 c191
def t420 : X 369436264845333 1821 8 := tP 0x531149761d82c8ae8f0 c10
def t421 : X 404620286742557 1821 8 := tP 0x531149782c86d8ae8f0 c204
def t422 : X 404620765679645 1821 8 := tP 0x531161d82c86d8ae8f0 c220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c222 : X 404620773281821 1821 10 := xx (sm t419 (sm t420 (sm t421 (sm t422 ee))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4031 : E 68719476735 4031 14 [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] := extRoot 4031 6 14 68719476735 [63,4032,258048,16515072,1056964608,67645734912,70901047426,141802094852,283604189704,567208379408,1134416758816] (fun w : ℕ => if w = 2181570690 then 70901047426 else if w = 4363141380 then 141802094852 else if w = 8726282760 then 283604189704 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2611340116813,2473901163269,7),(2611340169229,412316864517,7),(2886570430464,549822926848,7),(3024082960384,2199163764736,7),(2886223527957,2748784312325,7),(3161103650845,274885251077,9),(3710863724544,1236953862144,8),(3161590190109,208670725,10),(2336467801408,2336467456256,8),(3710863727424,137442237184,9)]) (by decide +kernel) (bc (tV 0xa08b0d519621724b2952d555759796d9aea70 c195) (bc (tV 0x60870c81883263653a93e54a54e95269a9 c19) (bc (tV 0xce11014c30e39061b69d6dd96d9eea70 c194) (bc (tV 0x160550d24a74e65696296e77267a67e7869 c34) (bc (tV 0x908a10b24a28b49551755796d9eea70 c195) (bc (tV 0xc04c08c0d212918e1cc2542a530e3d44254944d45a66256696e67279a99e9 c79) (bc (tV 0x150540d71121a61e52682a93153943d74524974d45265575975e59689a9a29 c93) (bc (tV 0x96c9ad9eea70 c222) (bc (tV 0xce11014c18e21028c31539741b49c51d55d5dc71d96da70 c199) (bc (tV 0x904808b10618924b3153543973d44124524944d75575977a67e58288a9966 c59) ball_nil)))))))))))
def s4031 : XF 4031 := fin (sp LW11 v1983 (sp LW10 v3007 (sp LW9 v3519 (sp LW8 v3775 (sp LW7 v3903 (sp LW5 s3999 (sp LW4 s4015 (sp LW3 s4023 (sp LW2 s4027 (sp LW1 s4029 (sp LW0 s4030 x4031)))))))))))
def t423 : X 25087967255 2521 9 := tP 0x0 c63
def t424 : X 58902183990 2521 9 := tP 0x549761d7a3 c63
def c223 : X 59992965175 2521 10 := xx (sm t423 (sm t424 ee))
def c224 : XT 139795250087 282230896985559 1483 8 := xx ee
def c225 : XT 139795250087 282238408982983 459 8 := xx ee
def t425 : XT 139795250087 282238408982983 1483 8 := tP 0x0 c225
def c226 : XT 139795250087 282253445039445 1355 8 := xx ee
def t426 : XT 139795250087 282253445039445 1483 8 := tP 0x0 c226
def t427 : XT 139795250087 282254519043478 1483 8 := tP 0x2504708810a1a44a77b0925 c180
def c227 : XT 139795250087 282230895936723 1227 7 := xx ee
def t428 : XT 139795250087 282230895936723 1483 7 := tP 0x0 c227
def c228 : XT 139795250087 282230896461141 1355 7 := xx ee
def t429 : XT 139795250087 282230896461141 1483 7 := tP 0x0 c228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c229 : XT 139795250087 282255593047511 1483 10 := xx (sm c224 (sm t425 (sm t426 (sm t427 (sm t428 (sm t429 ee))))))
def c230 : X 22554169365 1357 6 := xx ee
def t430 : X 120669 2887 6 := tP 0x80d210e19421625e2a031e3923e242249451659e7a0 c230
def c231 : X 1864135 463 6 := xx ee
def t431 : X 187245 2887 6 := tP 0x1104508b0c514718e1cb24d2d23513d3454493 c231
def c232 : X 253821 2887 7 := xx (sm t430 (sm t431 ee))
def t432 : X 47256357676 2831 7 := tP 0x140ce1201481972512a3315421560823863 c232
def t433 : X 55848422708 2831 7 := tP 0x8610714c18e1ce2142a02d43113513974234545985d96236a3722760823 c210
def c233 : X 60144455224 2575 7 := xx ee
def t434 : X 60144455224 2831 7 := tP 0x0 c233
def c234 : X 15978300 2831 7 := xx ee
def t435 : X 64440241980 2831 7 := tP 0x20940d41201481942152542a12d43153974234545155575a36206a3722761863 c69
def c235 : X 64440487680 2830 7 := xx ee
def t436 : X 64440487680 2831 7 := tP 0x0 c235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c236 : X 64440487740 2831 9 := xx (sm t432 (sm t433 (sm t434 (sm c234 (sm t435 (sm t436 ee))))))
def t437 : X 282263111075742 3979 9 := tP 0x450891211551cb2a02d43a03e14224564e059f5e07e18258648b08e79309709f0 c236
def t438 : X 282280295140270 3979 9 := tP 0x440891211551ca2a02d44d652056159f5df6a06e172375f7e08258648b08e7967 c72
def c237 : X 282297479204798 3979 10 := xx (sm t437 (sm t438 ee))
def t439 : X 282297479204798 3995 10 := tP 0x0 c237
def c238 : X 283225687064606 1945 9 := xx ee
def t440 : X 283225687064606 3993 9 := tP 0x0 c238
def t441 : X 282151448215606 3481 7 := tP 0x140541201461972172a33163a04224934d759f5e37a78248b08e49309f0 c67
def c239 : X 312286004379671 489 7 := xx ee
def t442 : X 283216960815126 3481 7 := tP 0x1a05412049959f65a71e92a9eba2caac c239
def c240 : X 283251865813046 3481 9 := xx (sm t441 (sm t442 ee))
def t443 : X 283251865813046 3993 9 := tP 0x0 c240
def c241 : X 283260592062526 3993 10 := xx (sm t440 (sm t443 ee))
def t444 : X 283260592062526 3995 10 := tP 0x0 c241
def t445 : X 283320585293184 3994 9 := tP 0x4708810a14b925 c240
def t446 : X 283324948418176 3994 9 := tP 0x4708910a14b51569b821925 c240
def c242 : X 283329311543168 3994 10 := xx (sm t445 (sm t446 ee))
def t447 : X 283329311543168 3995 10 := tP 0x0 c242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c243 : X 283363126019998 1947 10 := xx ee
def t448 : X 283363126019998 3995 10 := tP 0x0 c243
def t449 : X 282280295140270 2971 9 := tP 0x440891211551ca2a02d44d652056159f5df6a06e172375f7e08258648b08e7967 c72
def t450 : X 282830810647470 2971 9 := tP 0x4408912115b1ca2a02da52056159f5d96607237e18258648b08e8 c72
def c244 : X 283380578519982 2971 10 := xx (sm t449 (sm t450 ee))
def t451 : X 283380578519982 3995 10 := tP 0x0 c244
def t452 : X 283251865813046 3483 9 := tP 0x0 c240
def t453 : X 283320585293184 3483 9 := tP 0x4708810a14b925 c240
def c245 : X 283389304769974 3483 10 := xx (sm t452 (sm t453 ee))
def t454 : X 283389304769974 3995 10 := tP 0x0 c245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c246 : X 283393667894970 3739 10 := xx ee
def t455 : X 283393667894970 3995 10 := tP 0x0 c246
def t456 : X 282263111075742 3995 9 := tP 0x450891211551cb2a02d43a03e14224564e059f5e07e18258648b08e79309709f0 c236
def t457 : X 282280295140270 3995 9 := tP 0x440891211551ca2a02d44d652056159f5df6a06e172375f7e08258648b08e7967 c72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c247 : X 24702185495 1485 8 := xx ee
def t458 : X 494260253 861 8 := tP 0x1a0540d410e31b3553943d54154984d851a55859b61e69f6e07227a27e0 c247
def c248 : X 6123543 1485 6 := xx ee
def t459 : X 3461965 847 6 := tP 0x80540d410e18e20d2503103553943d34134944d4515556 c248
def t460 : X 13958697805 847 6 := tP 0xc41902122543d6416496516862 c230
def c249 : X 13962105677 847 7 := xx (sm t459 (sm t460 ee))
def t461 : X 14180208653 861 7 := tP 0x19221425549851a55b c249
def t462 : X 22906490901 861 7 := tP 0x19821a29c c67
def t463 : X 31632654365 861 7 := tP 0x105508512115b1d425b2a02da49451b56059a61965b69d6e071e76079f7e0823 c70
def t464 : X 221564941 861 6 := tP 0x1405a0da10e31535b39a3da41a4d855b59b61a c248
def c250 : X 24702091287 1481 6 := xx ee
def t465 : X 357912597 861 6 := tP 0x1a05410e31439341e4984d851a59a61f6a07227a27e0 c250
def c251 : X 24702185472 1484 6 := xx ee
def t466 : X 426086425 861 6 := tP 0xd0ce11331b3553d44144984d851555e59b61f6e07227a27e0 c251
def t467 : X 486658077 861 6 := tP 0x1a0d210e31b3923d441449851a59b61b69e6e07227a2 c230
def t468 : X 494141469 861 6 := tP 0x1a0540d410c31b3553944984d851a59a69e6df7207a07e0 c172
def c252 : X 20406153235 1229 6 := xx ee
def t469 : X 494260224 861 6 := tP 0x1a05410e31b35539a3d44144984d851a59b69e6df7227a2 c252
def t470 : X 13962104845 861 6 := tP 0xc43d0556862 c230
def t471 : X 14176800781 861 6 := tP 0xc43d049851a59b862 c230
def t472 : X 22554169365 861 6 := tP 0x608810a18e2142a02d439241e45249459861e69e722760822 c213
def t473 : X 22906404885 861 6 := tP 0x509411215649761d71d7a38a3 c215
def c253 : X 5857302 1421 5 := xx ee
def t474 : X 3461133 861 5 := tP 0x10c430d3d0493556 c253
def t475 : X 5591061 861 5 := tP 0x105410e31339f4204a24e25a27e2822 c175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c254 : X 31632773149 861 9 := xx (sm t458 (sm t461 (sm t462 (sm t463 (sm t464 (sm t465 (sm t466 (sm t467 (sm t468 (sm t469 (sm t470 (sm t471 (sm t472 (sm t473 (sm t474 (sm t475 ee))))))))))))))))
def t476 : X 282293183188666 3995 9 := tP 0x150550891211491cc24e28f2d031638f3e142249351659f5df61f6a26e17237a78258648b08f0970 c254
def t477 : X 282830810647470 3995 9 := tP 0x4408912115b1ca2a02da52056159f5d96607237e18258648b08e8 c72
def t478 : X 283225687064606 3995 9 := tP 0x0 c238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c255 : X 283398031019966 3995 12 := xx (sm t439 (sm t444 (sm t447 (sm t448 (sm t451 (sm t454 (sm t455 (sm t456 (sm t457 (sm t476 (sm t477 (sm t478 ee))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4063 : E 68719476735 4063 14 [68719476799,137438957504,274878164992,549772328960,1100568592384,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] := extRoot 4063 6 14 68719476735 [68719476799,137438957504,274878164992,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : ℕ => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 16515072 then 549772328960 else if w = 1056964608 then 1100568592384 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(3867924758528,1101663305728,7),(3936644235282,1720138596354,8),(3937735016467,1651419119619,9),(3927917985802,620759089154,8),(3945370484762,71007469570,9),(3959550640167,551971455015,10),(2772776255488,2750998904832,8),(2796035244076,2199026401316,8),(2979639592407,139591680391,10),(4122077564862,2356153254,12)]) (by decide +kernel) (bc (tV 0xdc1191684dc5996686e87677e88a79eda2ea70 c194) (bc (tV 0x280670a412949952759f6687247a4829928 c95) (bc (tV 0x280670e412949956759f6e871e869 c86) (bc (tV 0x1b0551211a81e72642a949959f65b6e17e88679e9a29 c93) (bc (tV 0x4d0ce1104645155645e769b6e47688218678e99e8 c9) (bc (tV 0x1245a77288a9 c223) (bc (tV 0xd311915f51955959a5e065f69f6df7627e09eda70 c199) (bc (tV 0x540d41201603553944215155e16616a07238219eba70 c208) (bc (tV 0xa70 c229) (bc (tV 0xa70 c255) ball_nil)))))))))))
def v4047 : XF 4047 := xx ee
def v4055 : XF 4055 := xx ee
def v4059 : XF 4059 := xx ee
def v4061 : XF 4061 := xx ee
def v4062 : XF 4062 := xx ee
def s4063 : XF 4063 := fin (sp LW11 s2015 (sp LW10 s3039 (sp LW9 s3551 (sp LW8 s3807 (sp LW7 s3935 (sp LW6 s3999 (sp LW4 v4047 (sp LW3 v4055 (sp LW2 v4059 (sp LW1 v4061 (sp LW0 v4062 x4063)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4079 : E 68719476735 4079 14 [68719476799,137438957504,274878164992,549772328960,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] := extRoot 4079 6 14 68719476735 [68719476799,137438957504,274878164992,549772328960,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : ℕ => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 16515072 then 549772328960 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2542704545797,2473968275461,7),(3410875121704,1099645845536,7),(2542822014988,343798710276,7),(3610490576896,2201170878464,7),(3373797474310,3300749475846,7),(3657399590926,277226725382,9),(3692296331310,2348949542,10),(2279738441739,2270024433667,8),(2680210625097,206292652545,8),(2680747629161,68853832225,9)]) (by decide +kernel) (bc (tV 0x908a24c28e2e63263955665a65e46266a492d9aea70b6e c195) (bc (tV 0xe31211686e872376492da2ea70 c194) (bc (tV 0x860c718722431b35a3a93e44a44e952669b9a9 c19) (bc (tV 0x1104d0e635149d4d95696667a38688e69a9a29 c34) (bc (tV 0x4908a25f2a02e855f5a05e466869f7e082492da2ea70b6e c195) (bc (tV 0x1b05a09b0d91291991db25a2a43693993db49b4d95695a66216606df7287e4824864929a29 c79) (bc (tV 0x1a05a0ce12016031b35b42146149951a55b59f61d6a06e17237607e182192c9ada2ea70 c222) (bc (tV 0x404512115b55b59f5d961b65f6e171e76179f92da70 c199) (bc (tV 0xc04c0c61181a61e42652a93d84984e656559b6246e9966 c93) (bc (tV 0x1104508b0c511d14b19d24d2ce35139d3d04184524984dd51859b61d6dd7a67e48258a9926966 c59) ball_nil)))))))))))
def v4071 : XF 4071 := xx ee
def v4075 : XF 4075 := xx ee
def v4077 : XF 4077 := xx ee
def v4078 : XF 4078 := xx ee
def s4079 : XF 4079 := fin (sp LW11 s2031 (sp LW10 s3055 (sp LW9 s3567 (sp LW8 s3823 (sp LW7 s3951 (sp LW6 s4015 (sp LW5 v4047 (sp LW3 v4071 (sp LW2 v4075 (sp LW1 v4077 (sp LW0 v4078 x4079)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4087 : E 68719476735 4087 14 [68719476799,137438957504,274878164992,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] := extRoot 4087 6 14 68719476735 [68719476799,137438957504,274878164992,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : ℕ => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2542621970437,2473902215173,7),(2405187978776,206164722176,7),(3487526030336,1099515824128,7),(3609929064448,2201170878464,7),(3373698383878,3300683415558,7),(2405186143313,137443147777,7),(2887035915264,549760010240,7),(2279556775947,2269892313091,8),(2680066250329,68725772801,9),(4147165880320,277097750528,9),(2680067581854,7349126,10)]) (by decide +kernel) (bc (tV 0x908a24c28e2e63263954965175665a65e492d9aea70b6e c195) (bc (tV 0xc610718a1c922526528c3163553a94a54d65245a9925969 c19) (bc (tV 0xe31221682a32e25a85db6e27237658a38e596da2ea70 c194) (bc (tV 0x1104d0e63514975695e67a38688e69a9a29 c34) (bc (tV 0x4908a25f2a02e84e851555f5a05e47e082492da2ea70b6e c195) (bc (tV 0x30c610a1651a529b49c59d6e572576492d96ea70b6e c194) (bc (tV 0xdd11c16729d2dc5a75db6dc71d76596d9eea70 c194) (bc (tV 0x40451211554964d759f6e171e75f7a17e192da70 c199) (bc (tV 0x160550d21291952532983193db41c4a94e95565a461c65b7267a67e98648a5926969 c86) (bc (tV 0x160540d31293563944134934d45295565a66226606a96df7287a87e98268668a79a79e9 c86) (bc (tV 0x4508910f1551cb28e2d43514564d792c96d9aea70b2d c206) ball_nil))))))))))))
def v4083 : XF 4083 := xx ee
def v4085 : XF 4085 := xx ee
def v4086 : XF 4086 := xx ee
def s4087 : XF 4087 := fin (sp LW11 s2039 (sp LW10 s3063 (sp LW9 s3575 (sp LW8 s3831 (sp LW7 s3959 (sp LW6 s4023 (sp LW5 v4055 (sp LW4 v4071 (sp LW2 v4083 (sp LW1 v4085 (sp LW0 v4086 x4087)))))))))))
def t479 : X 5592405 1355 7 := tP 0x119321929a31c39f4204a24e26626a27227e2822 c14
def c256 : X 15732540 1801 7 := xx ee
def t480 : X 9853285 1355 7 := tP 0x30830c611214c19220c24b2972d1311397455496516 c256
def c257 : X 23628088726 1291 7 := xx ee
def t481 : X 13847860 1355 7 := tP 0x451cb39341f4604d75e27e0822 c257
def c258 : X 7079643 1219 7 := xx ee
def t482 : X 14114112 1355 7 := tP 0x160540d711218a1c821624b2d43173924164544964d6516556597 c258
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c259 : X 14114165 1355 9 := xx (sm t479 (sm t480 (sm t481 (sm t482 ee))))
def c260 : X 282162177603008 1482 8 := xx ee
def t483 : X 282162177603008 1498 8 := tP 0x0 c260
def t484 : X 283261802410432 1498 8 := tP 0x870d311914d1871d321930d34f3933d24184524984d851955959a5d861965a8258678a88f0 c204
def t485 : X 282162173342144 1498 7 := tP 0x870d314d1871d320d30f3513933d24524954d75158258678f0 c1
def t486 : X 282712044761536 1498 7 := tP 0x870d914d1871d920d30f3513993d845851855a5d965a8258688f0 c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c261 : X 283262075106752 1498 10 := xx (sm t483 (sm t484 (sm t485 (sm t486 ee))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4091 : E 68719476735 4091 14 [68719476799,137438957504,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] := extRoot 4091 6 14 68719476735 [68719476799,137438957504,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : ℕ => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 16515072 then 274894422016 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2818102673444,2748846309412,7),(2611344643136,137443151872,7),(3441342566720,1099511632128,7),(2611340914880,412316872832,7),(3023997845504,2199095607296,7),(3023946715136,549760012288,7),(2474787422208,2473973645312,8),(3718369800640,277026451840,9),(3093262712884,2817571029028,9),(3161487930816,72364416,10)]) (by decide +kernel) (bc (tV 0x8914a25a29d2e73a745555a59d5e469d76492d9eea70b6e c195) (bc (tV 0xca10616518a32541b49c59d6dd76696d9aea70b6e c194) (bc (tV 0xe011e1681a021e32839b6de7207657a082596da2ea70 c194) (bc (tV 0x2253a95269a9 c19) (bc (tV 0x160540e63964144944d65265695a66a67297a97e68679a99e9 c34) (bc (tV 0xdc11816731c4184a759b61d7277669ad9eea70 c194) (bc (tV 0xd711d15139741d51559a69b9ada70 c199) (bc (tV 0xc04d0ce12920c24c2a530d34e3a95295695a68258658a8969a29 c84) (bc (tV 0x516419d21a29c2e73114694975e66a471d7649a79e9 c259) (bc (tV 0x9a89e8a70 c261) ball_nil)))))))))))
def v4089 : XF 4089 := xx ee
def v4090 : XF 4090 := xx ee
def s4091 : XF 4091 := fin (sp LW11 s2043 (sp LW10 s3067 (sp LW9 s3579 (sp LW8 s3835 (sp LW7 s3963 (sp LW6 s4027 (sp LW5 v4059 (sp LW4 v4075 (sp LW3 v4083 (sp LW1 v4089 (sp LW0 v4090 x4091)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c262 : X 14945913 1609 8 := xx ee
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c263 : X 49404182574 2825 8 := xx ee
def t487 : XT 284019953646503 281818574148429 869 7 := tP 0x50ce14818b2242662f03114665245665f0 c43
def c264 : X 16106128335 865 7 := xx ee
def t488 : XT 284019953646503 283756678087501 869 7 := tP 0x641f07e9a70 c264
def c265 : X 41449687424 2232 6 := xx ee
def t489 : XT 284019953646503 283962836570944 869 6 := tP 0x1871e623024b2e93133943d74d45305e06606a97617a07f08268698e69a9a70 c265
def c266 : XT 284019953646503 284022966079813 357 6 := xx ee
def t490 : XT 284019953646503 284022966079813 869 6 := tP 0x0 c266
def c267 : XT 284019953646503 284031556047693 869 9 := xx (sm t487 (sm t488 (sm t489 (sm t490 ee))))
def c268 : X 11717420 783 7 := xx ee
def t491 : X 11717420 847 7 := tP 0x0 c268
def t492 : X 11714604 847 6 := tP 0x0 c2
def c269 : X 187245 839 6 := xx ee
def t493 : X 187245 847 6 := tP 0x0 c269
def c270 : X 9853285 335 6 := xx ee
def t494 : X 9853285 847 6 := tP 0x0 c270
def c271 : X 10918505 591 6 := xx ee
def t495 : X 10918505 847 6 := tP 0x0 c271
def c272 : X 11799405 843 6 := xx ee
def t496 : X 11799405 847 6 := tP 0x0 c272
def c273 : X 11983680 846 6 := xx ee
def t497 : X 11983680 847 6 := tP 0x0 c273
def t498 : X 54093 847 5 := tP 0x10c418d2102533143543d64164d4516 c253
def t499 : X 3461133 847 5 := tP 0x10c430d3d0493556 c253
def c274 : X 9853248 334 5 := xx ee
def t500 : X 9853248 847 5 := tP 0x0 c274
def t501 : X 10750569 847 5 := tP 0x80cc14e209251311391515 c274
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c275 : X 11983725 847 9 := xx (sm t491 (sm t492 (sm t493 (sm t459 (sm t494 (sm t495 (sm t496 (sm t497 (sm t498 (sm t499 (sm t500 (sm t501 ee))))))))))))
def t502 : X 47256357676 847 8 := tP 0x0 c200
def t503 : X 47256354860 847 7 := tP 0x0 c1
def c276 : X 39738300773 335 7 := xx ee
def t504 : X 39738300773 847 7 := tP 0x0 c276
def c277 : X 44034333289 591 7 := xx ee
def t505 : X 44034333289 847 7 := tP 0x0 c277
def c278 : X 48318569325 839 7 := xx ee
def t506 : X 48318569325 847 7 := tP 0x0 c278
def c279 : X 48330181485 843 7 := xx ee
def t507 : X 48330181485 847 7 := tP 0x0 c279
def c280 : X 48330365760 846 7 := xx ee
def t508 : X 48330365760 847 7 := tP 0x0 c280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c281 : X 48330365805 847 10 := xx (sm c275 (sm t502 (sm t491 (sm t503 (sm c249 (sm t504 (sm t505 (sm t506 (sm t507 (sm t508 ee))))))))))
def c282 : X 15994749 3657 8 := xx ee
def t509 : XT 282301966728103 282299616556480 1516 8 := tP 0xc0a60ce11014d1cc2302702cc32634e3904f05275675f0 c282
def c283 : XT 282301966728103 284519039841472 1260 8 := xx ee
def t510 : XT 282301966728103 284519039841472 1516 8 := tP 0x0 c283
def t511 : X 13847808 3597 6 := tP 0x18a20b316397416454496 c46
def c284 : X 11717420 2573 6 := xx ee
def t512 : X 11717420 3597 6 := tP 0x0 c284
def c285 : X 15978300 3597 8 := xx (sm t511 (sm t512 ee))
def t513 : XT 282301966728103 284522261865856 1516 8 := tP 0xa60ce11014d1e62302702e634e3a93e042245f4e25275675e27e98308a69b09e9 c285
def c286 : XT 282301966728103 284519039840256 1260 7 := xx ee
def t514 : XT 282301966728103 284506151743488 1516 7 := tP 0x390516822 c286
def t515 : XT 282301966728103 284519039840256 1516 7 := tP 0x0 c286
def c287 : XT 282301966728103 284523335872512 1516 8 := xx (sm t514 (sm t515 ee))
def c288 : X 956305017 1617 7 := xx ee
def t516 : XT 282301966728103 284244161856704 1516 7 := tP 0x160d311216718a1d62562f04935a76226df71e7697a77f09f0a70 c288
def c289 : XT 282301966728103 284522261864448 1452 7 := xx ee
def t517 : XT 282301966728103 284522261864448 1516 7 := tP 0x0 c289
def c290 : XT 281752210914215 283973574030784 1508 7 := xx ee
def t518 : XT 282301966728103 283973574030784 1516 7 := tP 0x0 c290
def c291 : XT 282301966728103 284521187857728 1388 7 := xx ee
def t519 : XT 282301966728103 284521187857728 1516 7 := tP 0x0 c291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c292 : XT 282301966728103 284523335873984 1516 10 := xx (sm t509 (sm t510 (sm t513 (sm c287 (sm t516 (sm t514 (sm t515 (sm t517 (sm t518 (sm t519 ee))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4093 : E 68719476735 4093 14 [68719476799,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] := extRoot 4093 6 14 68719476735 [68719476799,137439211520,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : ℕ => if w = 63 then 68719476799 else if w = 258048 then 137439211520 else if w = 16515072 then 274894422016 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2405181706565,2336462213381,7),(2611345175744,2473905369216,8),(2542627194457,2267749024257,8),(2514713315712,277026441600,8),(2680060924229,2199024308485,8),(2542635322936,68725770784,8),(2611353963776,137444329728,8),(3518652011341,3504693318405,9),(2680071576429,3283749,10),(3735553930688,2613492855168,10)]) (by decide +kernel) (bc (tV 0x908a18b21524c28e2e53163975565975e492d96ea70b6e c195) (bc (tV 0x160d311216618a1d62562e93133524264a64d65665e5969 c262) (bc (tV 0x1642e95e69a9 c262) (bc (tV 0x1d42092a02e051559f5df65f6e07239aba70 c218) (bc (tV 0x10480ce15418e2143133954974d57e98248658e69299699a9 c263) (bc (tV 0x160550d712615618a1c924b2a92d54a64d75565a45e9 c93) (bc (tV 0x160540d712618a1c821624b2a92d43974264694a64d75165695a55e5966 c93) (bc (tV 0x966a30a70 c267) (bc (tV 0x140ce1481972513157a68248658e9926966 c281) (bc (tV 0x9679a7a30a70 c292) ball_nil)))))))))))
def v4092 : XF 4092 := xx ee
def s4093 : XF 4093 := fin (sp LW11 s2045 (sp LW10 s3069 (sp LW9 s3581 (sp LW8 s3837 (sp LW7 s3965 (sp LW6 s4029 (sp LW5 v4061 (sp LW4 v4077 (sp LW3 v4085 (sp LW2 v4089 (sp LW0 v4092 x4093)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4094 : E 68719476735 4094 14 [137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] := extRoot 4094 6 14 68719476735 [68719480768,137439211520,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : ℕ => if w = 4032 then 68719480768 else if w = 258048 then 137439211520 else if w = 16515072 then 274894422016 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(3023946645521,549760008193,7),(2818169637416,2748913289760,7),(3024065921048,2199163764736,7),(2542625096785,68723671041,7),(2481419190279,277026439175,8),(2474855366712,2474041671712,8),(3093330660920,2817639057952,9),(3092836517595,140509827,10)]) (by decide +kernel) (bc (tV 0x30dc1181674a759b61d7277669ad9eea70 c194) (bc (tV 0xca15525b29d2e755b5a75e46e776492d9eea70 c195) (bc (tV 0x160550e61164964e65695a96e97267a67e98679e9 c34) (bc (tV 0x30ca1061641a429b49c59d6dd76692d9aea70 c194) (bc (tV 0x704908a1d424a2a049551656059f6606df71e7a09aba70 c218) (bc (tV 0xd711d59b9ada70 c199) (bc (tV 0xb0890cb10a16419d21b29c2e73243a741c46949751555d5e67247679a99e9 c259) (bc (tV 0x804c0cd10e20925031035039051569b9259a89e8a70 c261) ball_nil)))))))))
def s4094 : XF 4094 := fin (sp LW11 s2046 (sp LW10 s3070 (sp LW9 s3582 (sp LW8 s3838 (sp LW7 s3966 (sp LW6 s4030 (sp LW5 v4062 (sp LW4 v4078 (sp LW3 v4086 (sp LW2 v4090 (sp LW1 v4092 x4094)))))))))))
def c293 : XT 281477333007271 285941742718981 325 6 := xx ee
def c294 : XT 70508539427751 351981159912512 1094 6 := xx ee
def c295 : XT 35255447862183 176265457991720 2565 6 := xx ee
def c296 : XT 286974891146151 287041304658115 211 7 := xx ee
def c297 : XT 620831587239 35940296821288 2571 7 := xx ee
def c298 : XT 145137891163047 461794894416448 2634 7 := xx ee
def c299 : XT 71075773351 18210668676892 1803 8 := xx ee
def c300 : XT 139795250087 18348101599557 331 6 := xx ee
def t520 : XT 139795250087 18348101599557 1355 6 := tP 0x0 c300
def t521 : XT 139795250087 18348105532692 1355 6 := tP 0x1609411618a496927 c300
def c301 : XT 139795250087 18348105794901 1355 8 := xx (sm t520 (sm t521 ee))
def c302 : XT 281477333007271 387028501921792 1560 4 := xx ee
def t522 : XT 281477333007271 281818574114821 333 4 := tP 0x1509631b39c59b92d9ae c302
def t523 : XT 281477333007271 282093453312005 333 4 := tP 0x1509649b51c55659c6dc92d9ee c302
def c303 : XT 281477333007271 282368331239429 333 7 := xx (sm t522 (sm t523 ee))
def c304 : XT 143488623721383 213908711800832 3240 7 := xx ee
def c305 : XT 26390635363239 383454686310400 1484 8 := xx ee
def c306 : XT 689551063975 282162184326208 3146 6 := xx ee
def t524 : XT 1789062691751 282162184326208 3162 6 := tP 0x0 c306
def c307 : XT 1720343215015 283193270337554 1177 6 := xx ee
def t525 : XT 1789062691751 283262500998144 3162 6 := tP 0x4b10a28b4d765d925 c307
def c308 : XT 1651623738279 283124567900160 1240 5 := xx ee
def t526 : XT 1789062691751 282712749378624 3162 5 := tP 0x1922932d665c71d967 c308
def t527 : XT 1789062691751 283125079080960 3162 5 := tP 0x4d765d c308
def c309 : XT 1789062691751 283261972776000 1114 5 := xx ee
def t528 : XT 1789062691751 283261972776000 3162 5 := tP 0x0 c309
def t529 : XT 1789062691751 283262245406784 3162 5 := tP 0x1922972d759771d967 c309
def c310 : XT 1789062691751 283262518037568 3162 8 := xx (sm t524 (sm t525 (sm t526 (sm t527 (sm t528 (sm t529 ee))))))
def c311 : XT 39584774896551 321616817160201 617 6 := xx ee
def t530 : XT 39584774896551 321616817160201 1641 6 := tP 0x0 c311
def c312 : XT 39584774896551 391975901855769 1609 6 := xx ee
def t531 : XT 39584774896551 391975901855769 1641 6 := tP 0x0 c312
def c313 : XT 39584774896551 392002745401344 1640 6 := xx ee
def t532 : XT 39584774896551 392002745401344 1641 6 := tP 0x0 c313
def c314 : XT 105555472563111 387028092978712 1539 4 := xx ee
def t533 : XT 39584774896551 321067058987017 1641 4 := tP 0x40de12126129e7a1aaeb6e c314
def c315 : XT 39584774896551 392002745401369 1641 8 := xx (sm t530 (sm t531 (sm t532 (sm t533 ee))))
def c316 : X 10226151 2250 5 := xx ee
def t534 : XT 511618860596135 370879351570452 3349 5 := tP 0x260640b012616818e1f022c2da3a44284a84e652e5dc6a473092c9ac c316
def t535 : XT 511618860596135 494025123758128 3349 5 := tP 0x280640b012816619d1e622f2d142447049c4e852e5e471d76692f9b0a30bb0bf0 c316
def c317 : XT 511550141119399 511548657451008 3348 5 := xx ee
def t536 : XT 511618860596135 511548657451008 3349 5 := tP 0x0 c317
def c318 : X 183084 773 4 := xx ee
def t537 : XT 511618860596135 369779504398356 3349 4 := tP 0xc416422c26e2f03d042446692c9aeb30bb0 c318
def c319 : XT 511618860596135 511617376927796 3349 7 := xx (sm t534 (sm t535 (sm t536 (sm t537 ee))))
def t538 : XT 513817883851687 511617376927796 3381 7 := tP 0x0 c319
def c320 : X 630458725 2138 5 := xx ee
def t539 : XT 512718372223911 372000002490388 3365 5 := tP 0x2e0b012e16c1ae2242f03ac42e4ae5265ec6226a97608248b092ea6cb30bb0 c320
def t540 : XT 512718372223911 495175369687088 3365 5 := tP 0x290640b01291661a31e622f2d14244704a24e952e5e48a38e692f9b0a70bb0bf0 c316
def t541 : XT 512718372223911 512496972595252 3365 5 := tP 0x2e06c0b012e16f1ae1f02242ef4a24e05295e382c8ae8f0a6fb2e c316
def t542 : XT 512718372223911 512703131238400 3365 5 := tP 0x290b01661a322f2d13a94304664a052c5e96226ae7708238af8e6a6cbaf c320
def c321 : XT 512718372223911 512771850715188 3365 7 := xx (sm t539 (sm t540 (sm t541 (sm t542 ee))))
def t543 : XT 513817883851687 512771850715188 3381 7 := tP 0x0 c321
def t544 : XT 513817883851687 513597356638260 3381 7 := tP 0x8539d41c45a69d8239a8b2f c321
def c322 : XT 513749164374951 513803515281408 3380 7 := xx ee
def t545 : XT 513817883851687 513803515281408 3381 7 := tP 0x0 c322
def c323 : XT 373080395496359 373099849662484 1333 6 := xx ee
def t546 : XT 513817883851687 373099849662484 3381 6 := tP 0x0 c323
def t547 : XT 513817883851687 496275686621232 3381 6 := tP 0x8539d41c45d69d8239a8b2f c323
def t548 : XT 513817883851687 370879351570452 3381 5 := tP 0x260640b012616818e1f022c2da3a44284a84e652e5dc6a473092c9ac c316
def t549 : XT 513817883851687 372000002490388 3381 5 := tP 0x2e0b012e16c1ae2242f03ac42e4ae5265ec6226a97608248b092ea6cb30bb0 c320
def t550 : XT 513817883851687 372824971673620 3381 5 := tP 0x290640b01291681a01f022c2da4a24e952e5dc6a47288b092ca2ca70b30 c316
def t551 : XT 513817883851687 373031130185728 3381 5 := tP 0x2e0b016c19c2282da3ae4304b05265ee6226a972c76082c8a89a9a30b2ebb0 c320
def t552 : XT 513817883851687 443417322733568 3381 5 := tP 0x42045a7239aca2fa6e c317
def t553 : XT 513817883851687 494025123758128 3381 5 := tP 0x280640b012816619d1e622f2d142447049c4e852e5e471d76692f9b0a30bb0bf0 c316
def c324 : XT 513817883851687 513872234758196 3381 9 := xx (sm t538 (sm t543 (sm t544 (sm t545 (sm t546 (sm t547 (sm t548 (sm t549 (sm t550 (sm t551 (sm t552 (sm t553 ee))))))))))))
def c325 : X 282230897772186 1675 6 := xx ee
def t554 : X 282230897772186 1931 6 := tP 0x0 c325
def c326 : X 282230894625678 907 5 := xx ee
def t555 : X 282230894625678 1931 5 := tP 0x0 c326
def c327 : X 282230898821022 1931 7 := xx (sm t554 (sm t555 ee))
def t556 : X 282230906687292 3851 7 := tP 0x451cb4d7 c327
def t557 : X 282230905638456 3851 6 := tP 0x451cb4d7 c325
def t558 : X 282260963067676 3851 6 := tP 0x860c710b18a1c820c24d2a52cd3163544274555275986226607307617a77e58708a48e4930967 c216
def c328 : X 56908537205 2375 6 := xx ee
def t559 : X 282278147132204 3851 6 := tP 0x908b0c91251481892652a43153974274545255645e47a18238648b0927 c328
def t560 : X 282230902491948 3851 5 := tP 0x451cb4d7 c326
def c329 : X 282157892239420 3849 5 := xx ee
def t561 : X 282157892239420 3851 5 := tP 0x0 c329
def c330 : X 65498255229 2883 5 := xx ee
def t562 : X 282226611719936 3851 5 := tP 0xb0880ca1251491972142562a72d55155a75e57a38628b08f0967 c330
def c331 : X 282286739164468 3339 5 := xx ee
def t563 : X 282286739164468 3851 5 := tP 0x0 c331
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c332 : X 282295331196732 3851 8 := xx (sm t556 (sm t557 (sm t558 (sm t559 (sm t560 (sm t561 (sm t562 (sm t563 ee))))))))
def t564 : X 445233499625829 2895 8 := tP 0x30830c611214c19220c24b2972d13113974554965168248658a78e692a96f9aa9ecaaf c332
def t565 : X 476019827067692 2895 8 := tP 0x8910f15528e2d438f4568258648a68e792d96c9ac9efb2d c332
def t566 : X 479868106234733 2895 8 := tP 0x40910ce10f14c18a20c25128e2cf3143953d645751655659782f86c8ad8ea9269669af9efaacb2d c332
def t567 : X 480142995753837 2895 8 := tP 0x40940d711215518a24b49682c86f8aa8ed927aacb2fb6f c332
def c333 : X 339130617746253 839 6 := xx ee
def t568 : X 339130617746253 847 6 := tP 0x0 c333
def t569 : X 339542938013709 847 6 := tP 0x192214255967 c333
def c334 : X 339680376968013 847 7 := xx (sm t568 (sm t569 ee))
def t570 : X 339680376968013 2895 7 := tP 0x0 c334
def t571 : X 462825686735465 2895 7 := tP 0x908b0c614b20b3153973d24575179259a7aadb2f c334
def t572 : X 480280434888749 2895 7 := tP 0x140ce14619221424c31545449751755792c96a9ad9efaaf c334
def t573 : X 480349154368320 2895 7 := tP 0x1108b0d718e2542d13d292f96c9aa9ed c334
def t574 : X 339130617746253 2895 6 := tP 0x0 c333
def t575 : X 339542938013709 2895 6 := tP 0x192214255967 c333
def t576 : X 444683734112613 2895 6 := tP 0x1242a54267aa82c8b08efbf0 c328
def t577 : X 444958621567333 2895 6 := tP 0x708a14c1c820d2a530d3654244654a45255d862a66c73076f7a47e58a78ea92c9709efaacb30 c216
def t578 : X 445164780149056 2895 6 := tP 0x808b0c618e21124c2d13143973d24979259669a7aacb2fb6f c333
def t579 : X 462550808660585 2895 6 := tP 0x908b0c614b20b3153973d24955579259a7aadb2f c333
def t580 : X 462756967258688 2895 6 := tP 0x908b0c618f21124c2cc3153973d24559259669a7aadb2f c333
def t581 : X 475470059719468 2895 6 := tP 0x860c714a1871ca20c24d2a42e430d3643903d842546462d66f73076c7ad7e48a68e592f9709acb2db6f c216
def t582 : X 475744948980524 2895 6 := tP 0x908b0c91251481892652a43153974274545255645e47ad82f8b08ec967b2db6fbf0 c328
def t583 : X 475882388111404 2895 6 := tP 0x5197214255311457967aaf c333
def t584 : X 304496002748741 2895 5 := tP 0x30830c611214c19220c3153964975175978248658a78e692a96a9aa9ecaac c329
def t585 : X 440835452848420 2895 5 := tP 0x110850d712f14b18e20b2542ac39145752f7a68248678b08e592f96c9efb2fbf0 c330
def t586 : X 458427639958056 2895 5 := tP 0x8910f1552cf3d44568258648a68e792d9ad9ef c329
def t587 : X 479593228143469 2895 5 := tP 0x1242a57aa82c86d8b08efbf0 c330
def t588 : X 479799386757952 2895 5 := tP 0x910ce10f14c19120e24f2cc3143953d645782f86c8ad8ea92696f9ac9efaadb2d c329
def t589 : X 480005556797485 2895 5 := tP 0x40940d211715549655759782c86a8af8ed927aacb6f c329
def t590 : X 339405499007821 2895 5 := tP 0x40880c510614918a21424b2922d549655782c8aa8ed925967aac c331
def t591 : X 445096060669989 2895 5 := tP 0x408411214c20c2972d13974965168248a78e692a96f9aa9ecaac c331
def t592 : X 462275920173673 2895 5 := tP 0x20850c418821124a28f2cc3143d645782f8ad8ea9669af9efaad c331
def t593 : X 475951107590912 2895 5 := tP 0x8810e15420928f2d53d44545155568258a68e792c96d9ad9efb2db6f c331
def c335 : X 282116006084629 1353 4 := xx ee
def t594 : X 303946245624133 2895 4 := tP 0x810e18e2123143964965167a58248a692c9ac9eaaac c335
def c336 : X 20719940800 230 4 := xx ee
def t595 : X 304221124821317 2895 4 := tP 0x708a1c820c2a53654244a552462a66c7307a57e48a792a96c9f0aac c336
def t596 : X 304358563794949 2895 4 := tP 0xc08c1123123964965167a68248a792a9ec c335
def c337 : X 65446871040 1816 4 := xx ee
def t597 : X 335007452234508 2895 4 := tP 0x960d721a25b51a55a5ec69b72c76d8258678a48f092c96d9edb2d c337
def t598 : X 338855739786061 2895 4 := tP 0xc41922142567aa82c8ad96a9eaaacb2d c335
def t599 : X 339268060053517 2895 4 := tP 0xc45567aa82c8ad c335
def t600 : X 427091548051553 2895 4 := tP 0x141551962d731a45b51555b5975ef69b72f76a8248668a58f092f96a9afaaf c337
def t601 : X 440285687597348 2895 4 := tP 0x941552162d739a45b51555759b5ef6af72f76c8248658a68f092f96c9af c337
def t602 : X 440560574794020 2895 4 := tP 0x9515621a2db51555a59a5ec72c76f8248658a78f092c96f9ecb2f c337
def t603 : X 440698013892644 2895 4 := tP 0x110851171513974524975175977a68248a792f9ecb2f c335
def t604 : X 440766733371648 2895 4 := tP 0x1108b1172113974524975175977a68258a792f9669ec c335
def t605 : X 444408856054117 2895 4 := tP 0x1409515619721a2db5155565e472476582c86f8aa8f0aacb2f c337
def t606 : X 444546295156773 2895 4 := tP 0x1409515631739a45b5565e46a472476682a86f8ac8f0b2f c337
def t607 : X 444615014635840 2895 4 := tP 0x808b10618820b3123944564945167ac82f8aa92596c9af9ef c335
def t608 : X 444821182611493 2895 4 := tP 0x608714a1921d22aa31435242c4945ec6276647307ac7ea8af927ab0bf0 c336
def t609 : X 457877873658408 2895 4 := tP 0xc614724a2a42cc3243643e442546562d66f7307a47e58a692d96f9b0 c336
def t610 : X 458152761887272 2895 4 := tP 0x508b0c511714b2572d25175575977a48258a792f96f9edb6f c335
def t611 : X 458358920481280 2895 4 := tP 0x1108b1172513d74524975175575977a68258a792f9669ed c335
def t612 : X 462001042098793 2895 4 := tP 0x850c51051922542d65167aa82f8ad96a9eaaaf c335
def t613 : X 462207200696896 2895 4 := tP 0x908b10618924b3123d44564945167ad82f8aa92596d9af9ef c335
def t614 : X 475195181632300 2895 4 := tP 0x940d515621725a2db51755b59a5e56a56e572576482c86f8ad8f0925b6f c337
def t615 : X 475401340242688 2895 4 := tP 0x18e1c820e24e2ac2ec31136c3913ec42f46f6266657307ac7ef8ad966b30b70 c336
def t616 : X 475607510024236 2895 4 := tP 0x50c51054975575977af82c8adb2fb6f c335
def t617 : X 475676229503744 2895 4 := tP 0x21625a2db51655a59b5e569b72576782c86d8af8f0 c337
def c338 : X 322088189858377 591 4 := xx ee
def t618 : X 322088189858377 2895 4 := tP 0x0 c338
def t619 : X 480211715411968 2895 4 := tP 0xc0d218e2543113913d745249751792a96c9af9edaafb2f c338
def c339 : X 339611657491264 846 4 := xx ee
def t620 : X 339611657491264 2895 4 := tP 0x0 c339
def t621 : X 462688247779369 2895 4 := tP 0x60c81491883153923d74524975155579259a7aadb2db6f c339
def c340 : X 56720621568 1304 3 := xx ee
def t622 : X 303671367696709 2895 3 := tP 0x1409619721a5165e472476582c8aa8f0aac c340
def t623 : X 303808806670341 2895 3 := tP 0x1409631739a5e46a472476682a8ac8f0 c340
def t624 : X 304083685867525 2895 3 := tP 0x1609749a5175e46a472476782c8aa8f0aac c340
def t625 : X 334457693274892 2895 3 := tP 0x940d621725a51759a5e56a572576482c8ad8f0925 c340
def t626 : X 334870013280268 2895 3 := tP 0x960d755a59a5e772776482c8ad8f0927 c340
def t627 : X 426816670009441 2895 3 := tP 0x141561972da5165e472476582f8aa8f0aaf c340
def t628 : X 427022828574784 2895 3 := tP 0x1942d631745a51a5975e66a672676582f8aa8f0966aaf c340
def t629 : X 440148248641572 2895 3 := tP 0x9415639745a5165e472476682f8ac8f0b2f c340
abbrev n7_m : ℕ := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev n7_g : ℕ := 20013717433089259282427448939755486377183359629442766561497545856124811058538265707385024129465353976282731677616160
abbrev n7_b : ℕ := 23766289451793493175913605360201494678617262805554279218717326542783608756324102886497865191344982743900190228748385
abbrev n7_ln : List (ℕ × ℕ) := [(445233499625829,9),(476019827067692,9),(479868106234733,9),(480142995753837,9),(339680376968013,8),(462825686735465,8),(480280434888749,8),(480349154368320,8),(339130617746253,7),(339542938013709,7),(444683734112613,7),(444958621567333,7),(445164780149056,7),(462550808660585,7),(462756967258688,7),(475470059719468,7),(475744948980524,7),(475882388111404,7),(304496002748741,6),(440835452848420,6),(458427639958056,6),(479593228143469,6),(479799386757952,6),(480005556797485,6),(339405499007821,6),(445096060669989,6),(462275920173673,6),(475951107590912,6),(303946245624133,5),(304221124821317,5),(304358563794949,5),(335007452234508,5),(338855739786061,5),(339268060053517,5),(427091548051553,5),(440285687597348,5),(440560574794020,5),(440698013892644,5),(440766733371648,5),(444408856054117,5),(444546295156773,5),(444615014635840,5),(444821182611493,5),(457877873658408,5),(458152761887272,5),(458358920481280,5),(462001042098793,5),(462207200696896,5),(475195181632300,5),(475401340242688,5),(475607510024236,5),(475676229503744,5),(322088189858377,5),(480211715411968,5),(339611657491264,5),(462688247779369,5),(303671367696709,4),(303808806670341,4),(304083685867525,4),(334457693274892,4),(334870013280268,4),(426816670009441,4),(427022828574784,4),(440148248641572,4)]
abbrev n7_f (k : ℕ) (s : St) : Bool := !noptF 480417873845101 3283749 480417870561352 n7_m n7_g k s.ls s.pz s.ws
abbrev n7_k := kidsL 480417873845101 n7_m n7_g
abbrev n7_L : List St := ((rootsQ n7_m (mkInpwF 480417873845101 3283749 n7_ln (inpA 2895)) (fun l => reqIn 480417873845101 [] l && okRoot n7_m n7_g n7_b 10 l)).map (fun l => (⟨0, Nat.sub n7_b (sumC l), l⟩ : St)))
abbrev n7_I : List W := mkInpwF 480417873845101 3283749 n7_ln (inpA 2895)
abbrev n7_R : List St := [255].map (rootM n7_b n7_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n7_e : n7_L = n7_R := by decide +kernel
abbrev n7_Y1 : List St := (n7_R).flatMap (n7_k 9)
def n7_h2 : (n7_Y1.take 10).all (n7_f 9) = true := by decide +kernel
def n7_h3 : ((n7_Y1.drop 10).take 4).all (n7_f 9) = true := by decide +kernel
def n7_h4 : ((n7_Y1.drop 14).take 3).all (n7_f 9) = true := by decide +kernel
def n7_h5 : (n7_Y1.drop 17).all (n7_f 9) = true := by decide +kernel
def n7_h1 : (n7_R).all (n7_f 10) = true := expand_refute _ _ _ _ _ 7 _ (by decide +kernel) (all_first n7_Y1 (n7_f 9) 10 n7_h2 (all_next n7_Y1 (n7_f 9) 10 4 n7_h3 (all_next n7_Y1 (n7_f 9) 14 3 n7_h4 n7_h5)))
def n7_h0 : (n7_L).all (n7_f 10) = true := all_of_eq n7_e n7_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n7_c : checkNodeS 2356296615 480417873845101 3283749 480417870561352 n7_m n7_g n7_b 10 n7_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n7_u : E 480417873845101 2895 10 [] := prove_rootFreeF n7_c (sm t564 (sm t565 (sm t566 (sm t567 (sm t570 (sm t571 (sm t572 (sm t573 (sm t574 (sm t575 (sm t576 (sm t577 (sm t578 (sm t579 (sm t580 (sm t581 (sm t582 (sm t583 (sm t584 (sm t585 (sm t586 (sm t587 (sm t588 (sm t589 (sm t590 (sm t591 (sm t592 (sm t593 (sm t594 (sm t595 (sm t596 (sm t597 (sm t598 (sm t599 (sm t600 (sm t601 (sm t602 (sm t603 (sm t604 (sm t605 (sm t606 (sm t607 (sm t608 (sm t609 (sm t610 (sm t611 (sm t612 (sm t613 (sm t614 (sm t615 (sm t616 (sm t617 (sm t618 (sm t619 (sm t620 (sm t621 (sm t622 (sm t623 (sm t624 (sm t625 (sm t626 (sm t627 (sm t628 (sm t629 ee)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (rootsQ_all n7_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c341 : X 480417873845101 2895 10 := fin n7_u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4095 : E 68719476735 4095 14 [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] := extRoot 4095 13 14 68719476735 [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] (fun w : ℕ => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 16515072 then 549772328960 else if w = 1056964608 then 1100568592384 else if w = 67645734912 then 2266668990464 else if w = 1090785345 then 4399137296449 else if w = 2181570690 then 8798274592898 else if w = 4363141380 then 17596549185796 else if w = 8726282760 then 35193098371592 else if w = 17452565520 then 70386196743184 else if w = 34905131040 then 140772393486368 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(285941742718981,281474976714757,6),(351981159912512,70506183135232,6),(317209513558016,281475117219840,6),(291370888069120,9895608844288,6),(300166875709452,281475178037252,6),(422798737014784,141289391652864,6),(176265457991720,35253091696672,6),(287041304658115,286972534849667,7),(106171597848600,35253097857024,6),(45629902946304,9345985150976,6),(28868622704640,17869211443200,6),(423073615060992,422764368502784,7),(457671715242028,316934226837540,7),(53601195048960,17867067097088,6),(35940296821288,618477390368,7),(352462605123608,351912580874240,7),(163002598971712,21990232692992,7),(461794894416448,145135536966144,7),(318033939709964,316934428033028,7),(440905048784896,423312049045504,7),(18210668676892,68726817540,8),(321194840819264,286010468467200,7),(22058953867719,4398047560071,8),(356516645392405,352118598799365,7),(26497800888358,17594333667366,8),(18210663170503,549756862855,8),(363407925051392,290822977224704,6),(18348105794901,137444196613,8),(461794883668585,281474976713249,7),(213908711800832,143488419102720,7),(114486655059584,79164843491968,7),(338649581408269,52776558137349,7),(167235299049510,140739636887590,8),(282437050183872,687194779776,7),(61641374302222,43980468256774,7),(383454686310400,26388284321792,8),(282368339492900,281474977890340,7),(26566520367488,17594333669760,8),(415134870143006,8796301688838,9),(282230897247768,206164722176,7),(282918287097868,343798710276,7),(82483006144512,80266500505600,7),(44163001223850,35186519575202,8),(141149805398828,274878040868,8),(286010466632768,4535489658880,6),(283262518037568,1786710591488,8),(392002745401369,39582424891393,8),(501431841325056,219904477233152,8),(513872234758196,513815594795044,9),(480417873845101,3283749,10)]) (by decide +kernel) (bc (tV 0x0 c293) (bc (tV 0x0 c294) (bc (tV 0x1509631b39c927aad c293) (bc (tV 0x19c2993164134dc599968aee c294) (bc (tV 0x1a09b0da31b39a69b928aac c293) (bc (tV 0x19329731f423967baf c294) (bc (tV 0x0 c295) (bc (tV 0x0 c296) (bc (tV 0x1051553d545692d9ae9eebaf c295) (bc (tV 0xd31553d945b9279a8aefb6f c295) (bc (tV 0xce14d34e3e045f7e09269a9aedb2fb6f c295) (bc (tV 0x1104d1a31df3514e35df61f6639269e8aaf c296) (bc (tV 0x110450910c514618e1d13913d845992f9afa2daaf c296) (bc (tV 0xce15445592c9ad9ecb2f c295) (bc (tV 0x0 c297) (bc (tV 0x160550d611519c1db55c59b61c65b6dc9279e8aae c296) (bc (tV 0xce14818e25131139545755792c96f9ac9eaaafb2fb6f c297) (bc (tV 0x0 c298) (bc (tV 0x1b05a09b0da19a1db39a3db61b65a69b9289a8aad c296) (bc (tV 0x1a05419c1d651a59a5dc61d65c71d92ca2faaf c296) (bc (tV 0x0 c299) (bc (tV 0x905518a1d629549655859992d96da2aaad c296) (bc (tV 0x30440830c61121891ca21224a2934954d651692a9ecaac c299) (bc (tV 0xc04c08c10618e1cc39841961992a9aaa2e c296) (bc (tV 0x430ce1201602202512a336039146352356059f7e392c9eb c299) (bc (tV 0x30440940d31121891ca24a4954d6927 c299) (bc (tV 0x1ae22b2f03163934674a24ee51f5ab5e97f08ab9eea6ebb0 c46) (bc (tV 0x0 c301) (bc (tV 0x508b0cb14c18e2522d449492f9aa9edaafb6f c303) (bc (tV 0x0 c304) (bc (tV 0xca1561ca2962d54d555659792e96d9ebaee c297) (bc (tV 0x60890cb18b24b3123953d7497557aadb2f c298) (bc (tV 0x140541201601972202a34934d759f5e07e392c96f9ebaef c301) (bc (tV 0x1931c924d2cd30d3554d796a9ad9efaaf c298) (bc (tV 0x450891552d44d451792d96c9ebaec c297) (bc (tV 0x0 c305) (bc (tV 0x5311497 c303) (bc (tV 0x880ce1201c820b2512a32ce36039146352356059f7e392c96c9eb c299) (bc (tV 0x7eb82c86d8ae c238) (bc (tV 0xc610b2552922d549555659792a96d9efb6f c298) (bc (tV 0x860c918e25a2ce3d255b5da69b92a9ada2faadb6f c298) (bc (tV 0x59f5d97239eba2ba6eaef c304) (bc (tV 0x420891211611c820b2612a32e352356159f7e392d96d9ebb2d c299) (bc (tV 0x910ce10f14f20f25128e2ce3943d54569269669a7b2f c299) (bc (tV 0x18a316412496aae c294) (bc (tV 0x0 c310) (bc (tV 0x0 c315) (bc (tV 0x1992932df49c4d95e261d72276396b9eea2f c310) (bc (tV 0x0 c324) (bc (tV 0x0 c341) ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))))
def s4095 : XF 4095 := fin (sp LW11 s2047 (sp LW10 s3071 (sp LW9 s3583 (sp LW8 s3839 (sp LW7 s3967 (sp LW6 s4031 (sp LW5 s4063 (sp LW4 s4079 (sp LW3 s4087 (sp LW2 s4091 (sp LW1 s4093 (sp LW0 s4094 x4095))))))))))))
lemma main_refute : SubRefute CELL_FULL 14 := subRefute_of_all (subRefuteFrom_mono (by decide +kernel) s4095)
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (2356296615 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb
end CircP
section Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit :=
 ⟨[⟨GateOp.or, [1, 9]⟩,
 ⟨GateOp.or, [2, 6]⟩,
 ⟨GateOp.or, [12, 8]⟩,
 ⟨GateOp.or, [7, 3]⟩,
 ⟨GateOp.or, [0, 2]⟩,
 ⟨GateOp.and, [0, 9]⟩,
 ⟨GateOp.or, [14, 16]⟩,
 ⟨GateOp.or, [5, 17]⟩,
 ⟨GateOp.and, [14, 13]⟩,
 ⟨GateOp.or, [20, 10]⟩,
 ⟨GateOp.or, [19, 21]⟩,
 ⟨GateOp.not, [22]⟩,
 ⟨GateOp.or, [23, 15]⟩,
 ⟨GateOp.or, [22, 18]⟩,
 ⟨GateOp.and, [24, 25]⟩], 26⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
end Wit
theorem engine_credit_davidmacro_V_meta_125261_k14_Apache2 : True := trivial
end PEqualNP.Outside.V_meta_125273__k15_aux
theorem PEqualNP.Outside.V_meta_125273__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2356296615 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2356296615 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125273__k15_aux.wit, PEqualNP.Outside.V_meta_125273__k15_aux.legal, PEqualNP.Outside.V_meta_125273__k15_aux.earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_125273__k15_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
