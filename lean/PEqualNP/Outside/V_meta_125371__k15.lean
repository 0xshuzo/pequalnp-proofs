import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
namespace PEqualNP.Outside.V_meta_125371__k15_aux
abbrev pKz (a b : ℕ) : ℕ := (a <<< 64) + b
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
def TARGET_FULL : ℕ := 8847592269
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
lemma hGOAL_eq : enc (allCells.map (fun p => (8847592269 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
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

abbrev prN0 : ℕ := (pKz (pKz (pKz 0x1052094117167 0x1972132d64994d75) 0x175e56a57277647a) 0x57e58a38f0927967)
abbrev prN1 : ℕ := (pKz (pKz (pKz 0x520860d2 0x15e1921d520925e2) 0xe149552155866169) 0xe7607a47e78258f0)
abbrev prN2 : ℕ := (pKz (pKz 0x1981d22d83 0x1d35745849d4d75d) 0x861996a9eba2faaf)
abbrev prN3 : ℕ := (pKz (pKz 0xfffffffff 0xffffffffffffffff) 0xffffffffffffffff)
abbrev prN4 : ℕ := (pKz (pKz 0x20924a2952 0xe15155565e06a172) 0x7638258a78f09f0)
abbrev prN5 : ℕ := (pKz (pKz (pKz 0x6052 0x9815e1891d521b2) 0xe14955195df61b76) 0x7a57e78288658f0)
abbrev prN6 : ℕ := 1108359220045
abbrev prN7 : ℕ := (pKz (pKz 0x605209815e1891 0xd521b2e14955195d) 0xf65e7a57e78288f0)
abbrev prN8 : ℕ := 281483824302925
abbrev prN9 : ℕ := (pKz (pKz 0x8710814b1d72 0x162d435439641445) 0x74d75977e38228a3)
abbrev prN10 : ℕ := (pKz (pKz 0x1871dc29d2d83 0xd35d41845c4934d) 0x859c5dd61965c71d)
abbrev prN11 : ℕ := (pKz (pKz (pKz 0x52094117167192 0x2142d74a74e75975) 0xe562766771d7687a) 0x57e58a38f09679e8)
abbrev prN12 : ℕ := (pKz (pKz (pKz 0x21b29d2d831b 0x3dd45849451d5565) 0x985db61a6a16dc72) 0x375e7a08218628a3)
abbrev prN13 : ℕ := (pKz (pKz (pKz 0x21b2952e149b 0x4d55195615a15df6) 0x196616a16df71f75) 0xe7a18288a78f09e8)
abbrev prN14 : ℕ := (pKz (pKz (pKz 0x12053155196 0x1d72db31c3614624) 0x954db55d5a25e361) 0xd6626dd75e7e3862)
abbrev prN15 : ℕ := 68719476735
abbrev prN16 : ℕ := (pKz (pKz 0x20f24b2 0x8e2d03953d141445) 0x65576a1720762821)
abbrev prN17 : ℕ := (pKz (pKz 0x1d228c2 0xd83123553d241245) 0xb4984d65985dc61b)
abbrev prN18 : ℕ := (pKz (pKz (pKz 0xb057163189 0x1d520b2572e14955) 0x235575df62166376) 0x7a57e78278f0970)
abbrev prN19 : ℕ := (pKz (pKz (pKz 0x1ce210251 0x3954114614d65575) 0xa15e06a172075f7e) 0x18278678a58f0967)
abbrev prN20 : ℕ := 137438957504
abbrev prN21 : ℕ := (pKz (pKz (pKz 0x5211e14c 0x1d72a32d13123553) 0xde42145e4d75635d) 0xe65e71f7637a17e1)
abbrev prN22 : ℕ := (pKz (pKz (pKz 0x1505615b 0x19c1e12e24964d95) 0x615995df6216616d) 0xc72175e7a17e1862)
abbrev prN23 : ℕ := (pKz (pKz (pKz 0x4e0900d1 0x3954114614d65575) 0xa15e06a172075f7e) 0x18278678a48f0927)
abbrev prN24 : ℕ := (pKz (pKz (pKz 0x2045105 0x18e1d02913924134) 0x564944d75185995d) 0xc61a65d7a07e38a3)
abbrev prN25 : ℕ := (pKz (pKz (pKz 0x808a0cb 0x20b2952e14965155) 0x575975e06a172075) 0xe7a18248648a78f0)
abbrev prN26 : ℕ := (pKz (pKz (pKz 0x611215e 0x1891c92522952e14) 0xde59e5df62171f76) 0x37a57e58a78f09f0)
abbrev prN27 : ℕ := (pKz (pKz (pKz 0x605215e 0x1891d52092522e14) 0x9551e5615df62165) 0xe7607a57e78278f0)
abbrev prN28 : ℕ := (pKz (pKz (pKz 0x620e1 0x15e1dc25b2d83223) 0xe141e49c4d659b5d) 0xc65e6e17217627a1)
abbrev prN29 : ℕ := (pKz (pKz (pKz 0x86112 0x15e2092522952e14) 0x9e51e59e5e06a172) 0x7638258a78f09f0)
abbrev prN30 : ℕ := 68719476799
abbrev prN31 : ℕ := 140772393486368
abbrev prN32 : ℕ := (pKz (pKz 0x8208 0x2082082082082082) 0x820820820820820)
abbrev prN33 : ℕ := (pKz (pKz (pKz 0x1052 0x850d210715e1d52) 0x522e14d65215e266) 0x16de7607a2821862)
abbrev prN34 : ℕ := (pKz (pKz (pKz 0x4057 0xc71231d229e2e33) 0x5542145249e4e35e) 0x166371f7617e3863)
abbrev prN35 : ℕ := (pKz (pKz (pKz 0x18a 0x20924b2952e14965) 0x215575a15e06a072) 0x175e7a08258a78f0)
abbrev prN36 : ℕ := (pKz (pKz (pKz 0x19b 0x1d525b2db31d3574) 0x5b4dd5575db61965) 0xd6dd96a9eba2faaf)
abbrev prN37 : ℕ := (pKz (pKz (pKz 0x52098 0xc515e19e1d521b2) 0xe151955e5df6de76) 0x7a47e78288648f0)
abbrev prN38 : ℕ := 274878164992
abbrev prN39 : ℕ := (pKz (pKz (pKz 0x52 0xd815e1d525b2e14) 0xd651855c59e5e261) 0xc65c69b721760822)
abbrev prN40 : ℕ := (pKz (pKz (pKz 0x7 0x10d1531991cd2932) 0xcd31c35341345949) 0xd5995dc79f7e28a3)
abbrev prN41 : ℕ := (pKz (pKz (pKz 0x52 0x850c615e1d52e15) 0x155615df61e66176) 0x7a47e78278648f0)
abbrev prN42 : ℕ := (pKz (pKz (pKz 0x52 0x980d215e1921d52) 0x1b2e149e51e65e76) 0x7a47e78288f09e8)
abbrev prN43 : ℕ := 299076010347341
abbrev prN44 : ℕ := 1100568592384
abbrev prN45 : ℕ := 17596549185796
abbrev prN46 : ℕ := 35193098371592
abbrev prN47 : ℕ := 70386196743184
abbrev prN48 : ℕ := 549772328960
abbrev prN49 : ℕ := (pKz (pKz 0x1881cc21128d2d03 0xe35239741345649) 0x94da59c5dd65c71d)
abbrev prN50 : ℕ := (pKz (pKz 0x4908a10b25a29c2 0xd934f3913d441645) 0x34d551765b69d6dc)
abbrev prN51 : ℕ := (pKz (pKz 0x520d815e1d525b2 0xe14d655c5985e261) 0xe65e6de75f7e1862)
abbrev prN52 : ℕ := (pKz (pKz 0x8d10f1532152992 0xdb34e39c3d541445) 0xc4d451d5595d965c)
abbrev prN53 : ℕ := (pKz (pKz 0x880ca10b20f28e2 0xd03953d141445651) 0x55576a1720762821)
abbrev prN54 : ℕ := (pKz (pKz 0x1304d10714d1981 0xd929c2dd31235241) 0x845349759d61d65d)
abbrev prN55 : ℕ := (pKz (pKz 0x520980d815e1981 0xd521b2e151955e5d) 0xf65e7a47e78288f0)
abbrev prN56 : ℕ := (pKz (pKz 0xf0510951173123 0x5839b3d44164534d) 0xc51d55b5d861d71d)
abbrev prN57 : ℕ := 2266668990464
abbrev prN58 : ℕ := 4399137296449
abbrev prN59 : ℕ := 8798274592898
abbrev prN60 : ℕ := (pKz (pKz 0x1d72a32d13553 0xd74214574e35575e) 0x166371f7617e3863)
abbrev prN61 : ℕ := 282445896977229
abbrev prN62 : ℕ := (pKz (pKz 0x470c810b1dc2 0x192db35b39c4594d) 0x651655b59c5db6dc)
abbrev prN63 : ℕ := (pKz (pKz 0x1304d10d1471 0x871d129831235241) 0x34994dc59d61d65c)
abbrev prN64 : ℕ := (pKz (pKz 0x904a0cb24b3 0xdb41945849b4d959) 0x95db6e171f75e7a1)
abbrev prN65 : ℕ := (pKz (pKz 0x18a1cb28b3 0xdb41945849b4d959) 0x95db6e171f75e7a1)
abbrev prN66 : ℕ := (pKz (pKz 0x1881dd2182 0xd93573924534974d) 0x95185dd61d7a07e3)
abbrev prN67 : ℕ := (pKz (pKz 0x1dc29d2d83 0x1c41d4584934dd59) 0x85dc61979f7e28a3)
abbrev prN68 : ℕ := (pKz (pKz 0x441641e42 0x162574da59a5e76e) 0x77247657e78a78f0)
abbrev prN69 : ℕ := (pKz (pKz 0x704a14b1 0xcc28d2d131335645) 0x74d85995dd61c65c)
abbrev prN70 : ℕ := 438507828644685
abbrev prN71 : ℕ := (pKz (pKz 0x1d724a2 0xa33554214634d556) 0x15e366171f7637e1)
abbrev prN72 : ℕ := (pKz (pKz 0x130571 0x521991dd2d831735) 0x245361965d79f7e3)
abbrev XF (a : ℕ) : Prop := X prN15 a 14
abbrev LW0 : ℕ := prN30
abbrev LW1 : ℕ := prN20
abbrev LW2 : ℕ := prN38
abbrev LW3 : ℕ := prN48
abbrev LW4 : ℕ := prN44
abbrev LW5 : ℕ := prN57
abbrev LW6 : ℕ := prN58
abbrev LW7 : ℕ := prN59
abbrev LW8 : ℕ := prN45
abbrev LW9 : ℕ := prN46
abbrev LW10 : ℕ := prN47
abbrev LW11 : ℕ := prN31
def c1 : X 40812308864 398 7 := xx ee
def t1 : X 40812308864 910 7 := tP 0x0 c1
def c2 : X 10119552 398 6 := xx ee
def t2 : X 10119552 910 6 := tP 0x0 c2
def c3 : X 45108341376 654 6 := xx ee
def t3 : X 45108341376 910 6 := tP 0x0 c3
def c4 : X 47256357632 782 6 := xx ee
def t4 : X 47256357632 910 6 := tP 0x0 c4
def c5 : X 49404185472 906 6 := xx ee
def t5 : X 49404185472 910 6 := tP 0x0 c5
def c6 : X 49404370944 908 6 := xx ee
def t6 : X 49404370944 910 6 := tP 0x0 c6
def c7 : X 3728256 910 5 := xx ee
def c8 : X 15036056448 906 5 := xx ee
def t7 : X 15036056448 910 5 := tP 0x0 c8
def c9 : X 45108169344 650 5 := xx ee
def t8 : X 45108169344 910 5 := tP 0x0 c9
def t9 : X 45108338688 910 5 := tP 0x1cd24f2d1 c9
def t10 : X 47256354816 910 5 := tP 0x1ce24f2d14d47e0 c9
def c10 : X 49392315264 902 5 := xx ee
def t11 : X 49392315264 910 5 := tP 0x0 c10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c11 : X 49404373888 910 9 := xx (sm t1 (sm t2 (sm t3 (sm t4 (sm t5 (sm t6 (sm c7 (sm t7 (sm t8 (sm t9 (sm t10 (sm t11 ee))))))))))))
def t12 : X 49404373888 1934 9 := tP 0x0 c11
def t13 : X 10119552 1422 6 := tP 0x0 c2
def t14 : X 13315200 1422 6 := tP 0x1cd2102902d1390516 c2
def c12 : X 14159232 1418 5 := xx ee
def t15 : X 14159232 1422 5 := tP 0x0 c12
def t16 : X 14376960 1422 5 := tP 0x1cd21028e2d1390516 c12
def c13 : X 13847808 1294 5 := xx ee
def t17 : X 13847808 1422 5 := tP 0x0 c13
def c14 : X 9586944 270 4 := xx ee
def t18 : X 9586944 1422 4 := tP 0x0 c14
def c15 : X 14380416 1422 8 := xx (sm t13 (sm t14 (sm t15 (sm t16 (sm t17 (sm t18 ee))))))
def t19 : X 40812308864 1422 7 := tP 0x0 c1
def t20 : X 53700406400 1422 7 := tP (pKz 0x1cd21 0x2902d1390516822) c1
def c16 : X 55848422656 1294 7 := xx ee
def t21 : X 55848422656 1422 7 := tP 0x0 c16
def c17 : X 57996438912 1422 9 := xx (sm c15 (sm t19 (sm t20 (sm t21 ee))))
def t22 : X 57996438912 1934 9 := tP 0x0 c17
def t23 : X 62292471424 1934 9 := tP (pKz 0x1cd21024 0xf2902d1390516822) c11
def c18 : X 7456512 1806 5 := xx ee
def t24 : X 30072112896 1806 5 := tP 0x1ca4d67e2 c8
def c19 : X 30072227584 1806 7 := xx (sm c18 (sm t24 ee))
def t25 : X 55848422656 1806 7 := tP 0x0 c16
def t26 : X 47256357632 1806 6 := tP 0x0 c4
def t27 : X 60144455168 1806 6 := tP (pKz 0x21024 0xf2902d1390516822) c4
def t28 : X 64440241920 1806 6 := tP 0x1ca4d67e2 c5
def t29 : X 64440483840 1806 6 := tP (pKz 0x1ce21024f2d 0x13d04d45167e0822) c5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c20 : X 64440487680 1806 9 := xx (sm c19 (sm t25 (sm t26 (sm t27 (sm t28 (sm t29 ee))))))
def t30 : X 64440487680 1934 9 := tP 0x0 c20
def t31 : X 14380416 1934 8 := tP 0x0 c15
def t32 : X 30072227584 1934 7 := tP 0x0 c19
def t33 : X 40812308864 1934 7 := tP 0x0 c1
def t34 : X 53700406400 1934 7 := tP (pKz 0x1cd21 0x2902d1390516822) c1
def t35 : X 55848422656 1934 7 := tP 0x0 c16
def c21 : X 57982283136 1414 6 := xx ee
def t36 : X 57982283136 1926 6 := tP 0x0 c21
def t37 : X 49392315264 1926 5 := tP 0x0 c10
def c22 : X 66572251008 1926 7 := xx (sm t36 (sm t37 ee))
def t38 : X 66572251008 1934 7 := tP 0x0 c22
def c23 : X 66588249984 1930 7 := xx ee
def t39 : X 66588249984 1934 7 := tP 0x0 c23
def t40 : X 66588499968 1934 7 := tP (pKz 0x1cd21024 0xf28e2d1390516822) c23
def t41 : X 10119552 1934 6 := tP 0x0 c2
def t42 : X 13315200 1934 6 := tP 0x1cd2102902d1390516 c2
def c24 : X 7989120 1934 6 := xx ee
def t43 : X 45108341376 1934 6 := tP 0x0 c3
def t44 : X 47256357632 1934 6 := tP 0x0 c4
def t45 : X 49404185472 1934 6 := tP 0x0 c5
def t46 : X 49404370944 1934 6 := tP 0x0 c6
def t47 : X 57982283136 1934 6 := tP 0x0 c21
def t48 : X 60144455168 1934 6 := tP (pKz 0x21024 0xf2902d1390516822) c4
def t49 : X 62292233856 1934 6 := tP (pKz 0x1cd24 0xe28f2d138f516822) c6
def t50 : X 62292467712 1934 6 := tP (pKz 0x1cd21 0x24f2d13d0516822) c5
def t51 : X 64440241920 1934 6 := tP 0x1ca4d67e2 c5
abbrev n0_m : ℕ := prN3
abbrev n0_g : ℕ := prN32
abbrev n0_b : ℕ := (pKz (pKz 0x9249 0x249249249249248e) 0x38e38e38e2861861)
abbrev n0_ln : List (ℕ × ℕ) := [(49404373888,10),(57996438912,10),(62292471424,10),(64440487680,10),(14380416,9),(30072227584,8),(40812308864,8),(53700406400,8),(55848422656,8),(66572251008,8),(66588249984,8),(66588499968,8),(10119552,7),(13315200,7),(7989120,7),(45108341376,7),(47256357632,7),(49404185472,7),(49404370944,7),(57982283136,7),(60144455168,7),(62292233856,7),(62292467712,7),(64440241920,7)]
abbrev n0_f (k : ℕ) (s : St) : Bool := !noptF 66588503936 8595933952 57992569984 n0_m n0_g k s.ls s.pz s.ws
abbrev n0_k := kidsL 66588503936 n0_m n0_g
abbrev n0_L : List St := ((rootsQ n0_m (mkInpwF 66588503936 8595933952 n0_ln (inpA 1934)) (fun l => reqIn 66588503936 [] l && okRoot n0_m n0_g n0_b 11 l)).map (fun l => (⟨0, Nat.sub n0_b (sumC l), l⟩ : St)))
abbrev n0_I : List W := mkInpwF 66588503936 8595933952 n0_ln (inpA 1934)
abbrev n0_R : List St := [127].map (rootM n0_b n0_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n0_e : n0_L = n0_R := by decide +kernel
abbrev n0_Y1 : List St := (n0_R).flatMap (n0_k 10)
def n0_h2 : (n0_Y1.take 7).all (n0_f 10) = true := by decide +kernel
def n0_h3 : ((n0_Y1.drop 7).take 7).all (n0_f 10) = true := by decide +kernel
def n0_h4 : (n0_Y1.drop 14).all (n0_f 10) = true := by decide +kernel
def n0_h1 : (n0_R).all (n0_f 11) = true := expand_refute _ _ _ _ _ 8 _ (by decide +kernel) (all_first n0_Y1 (n0_f 10) 7 n0_h2 (all_next n0_Y1 (n0_f 10) 7 7 n0_h3 n0_h4))
def n0_h0 : (n0_L).all (n0_f 11) = true := all_of_eq n0_e n0_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n0_c : checkNodeS 8847592269 66588503936 8595933952 57992569984 n0_m n0_g n0_b 11 n0_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n0_u : E 66588503936 1934 11 [] := prove_rootFreeF n0_c (sm t12 (sm t22 (sm t23 (sm t30 (sm t31 (sm t32 (sm t33 (sm t34 (sm t35 (sm t38 (sm t39 (sm t40 (sm t41 (sm t42 (sm c24 (sm t43 (sm t44 (sm t45 (sm t46 (sm t47 (sm t48 (sm t49 (sm t50 (sm t51 ee)))))))))))))))))))))))) (rootsQ_all n0_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c25 : X 66588503936 1934 11 := fin n0_u
def t52 : X 66588503936 2015 11 := tP 0x0 c25
def v1951 : XF 1951 := xx ee
def v1999 : XF 1999 := xx ee
def v2014 : XF 2014 := xx ee
def s2015 : XF 2015 := fin (sp LW6 v1951 (sp LW4 v1999 (sp LW0 v2014 (zz (sm t52 ee)))))
def c26 : X 289738752 76 4 := xx ee
def t53 : X 289738752 204 4 := tP 0x0 c26
def c27 : X 306782208 140 4 := xx ee
def t54 : X 306782208 204 4 := tP 0x0 c27
def c28 : X 323825664 204 7 := xx (sm t53 (sm t54 ee))
def t55 : X 323825664 206 7 := tP 0x0 c28
def c29 : X 318846144 198 6 := xx ee
def t56 : X 318846144 206 6 := tP 0x0 c29
def c30 : X 323826880 206 8 := xx (sm t55 (sm t56 ee))
def t57 : X 323826880 2254 8 := tP 0x0 c30
def c31 : X 839068800 2182 6 := xx ee
def t58 : X 839068800 2190 6 := tP 0x0 c31
def c32 : X 306783360 142 5 := xx ee
def t59 : X 306783360 2190 5 := tP 0x0 c32
def c33 : X 852176000 2190 8 := xx (sm t58 (sm t59 ee))
def t60 : X 852176000 2254 8 := tP 0x0 c33
def t61 : X 869010624 2254 8 := tP (pKz 0x18d1d729 0xd352418452498599) c33
def t62 : X 869216256 2254 8 := tP 0x1911d729d352418599 c30
def t63 : X 323825664 2254 7 := tP 0x0 c28
def t64 : X 637692288 1430 6 := tP 0x4d951a5dd c2
def c34 : X 905973120 1426 5 := xx ee
def t65 : X 905973120 1430 5 := tP 0x0 c34
def c35 : X 906194304 1430 7 := xx (sm t64 (sm t65 ee))
def t66 : X 13581504 2254 7 := tP prN49 c35
def t67 : X 596523200 2254 7 := tP (pKz (pKz 0x1 0x881cc2922d831239) 0x24134595da61c69c) c35
def c36 : X 835132480 2126 7 := xx ee
def t68 : X 835132480 2254 7 := tP 0x0 c36
def t69 : X 855850176 2254 7 := tP (pKz 0x1911d229 0xd3564184965995d9) c36
def t70 : X 13048896 2254 6 := tP (pKz (pKz 0x1871cc2 0x112912d030d35239) 0x7417456493517597) c2
def c37 : X 869219520 2254 10 := xx (sm t57 (sm t60 (sm t61 (sm t62 (sm t63 (sm t66 (sm t67 (sm t68 (sm t69 (sm t70 ee))))))))))
def t71 : X 869219520 2031 10 := tP (pKz 0x1931d229 0x72d630d41161971d) c37
def v1519 : XF 1519 := xx ee
def v1775 : XF 1775 := xx ee
def v2030 : XF 2030 := xx ee
def s2031 : XF 2031 := fin (sp LW9 v1519 (sp LW8 v1775 (sp LW5 v1999 (sp LW0 v2030 (zz (sm t71 ee))))))
def t72 : X 869219520 2039 10 := tP (pKz (pKz 0x1991 0xdc29d2d831c35d41) 0x845949d4d85995dc) c37
def v1527 : XF 1527 := xx ee
def v1783 : XF 1783 := xx ee
def v2007 : XF 2007 := xx ee
def v2038 : XF 2038 := xx ee
def s2039 : XF 2039 := fin (sp LW9 v1527 (sp LW8 v1783 (sp LW5 v2007 (sp LW0 v2038 (zz (sm t72 ee))))))
def c38 : X 13110400 1160 4 := xx ee
def t73 : X 13110400 1176 4 := tP 0x0 c38
def t74 : X 579340416 1176 4 := tP 0x1d729d59965d c38
def c39 : X 851971200 1176 7 := xx (sm t73 (sm t74 ee))
def t75 : X 834931776 2642 7 := tP (pKz 0x1871d 0x22972d649361971d) c39
def t76 : X 954207744 2642 7 := tP (pKz 0x1d525 0x52972d64d565b71d) c39
def c40 : X 971247168 2642 8 := xx (sm t75 (sm t76 ee))
def t77 : X 2929355 2631 8 := tP (pKz (pKz (pKz 0xa 0x4b0d61961d72952) 0xcf31835b3dc49c4d) 0xd55759d5db61b6dd) c40
def t78 : X 5058579 3212 7 := tP (pKz 0x704a10b1cb31735 0x941c49d4d65dd65c) c39
def t79 : X 13045809 3212 7 := tP (pKz (pKz 0x710a1 0x4b1ca28b31341945) 0xc49d4d959c5d965c) c39
def c41 : X 13578291 3212 8 := xx (sm t78 (sm t79 ee))
def t80 : X 9320675 2631 8 := tP (pKz 0x1310714 0xd1871d02d6317416) c41
def t81 : X 11184810 2631 8 := tP (pKz (pKz (pKz 0x46 0xca1521891d624f2) 0x952d53583db45c49) 0x64dd55859d5db6dc) c40
def t82 : X 11274987 2631 8 := tP (pKz 0xa0560d815b1dc29 0xc4dd59d61c6dc71d) c40
def t83 : X 11448363 2631 8 := tP (pKz 0x130570c411515231 0x73523d0415453556) c41
def t84 : X 11451072 2631 8 := tP (pKz (pKz 0x1891ca2 0x4b3163583db45c49) 0x54dd55759d61b6dc) c40
def c42 : X 11451115 2631 10 := xx (sm t77 (sm t80 (sm t81 (sm t82 (sm t83 (sm t84 ee))))))
def t85 : X 664694823 2043 10 := tP (pKz (pKz 0x450831981dd2 0x5a2d93123573983d) 0x445351d55861a69d) c42
def v1019 : XF 1019 := xx ee
def v1531 : XF 1531 := xx ee
def v2011 : XF 2011 := xx ee
def v2041 : XF 2041 := xx ee
def s2043 : XF 2043 := fin (sp LW10 v1019 (sp LW9 v1531 (sp LW5 v2011 (sp LW1 v2041 (zz (sm t85 ee))))))
def c43 : X 10119552 396 6 := xx ee
def t86 : X 637692288 1428 6 := tP 0x4d951a5dd c43
def c44 : X 872631552 1300 6 := xx ee
def t87 : X 872631552 1428 6 := tP 0x0 c44
def c45 : X 906194304 1428 8 := xx (sm t86 (sm t87 ee))
def t88 : X 835132480 1244 8 := tP (pKz (pKz 0x1871 0xd721129d31135239) 0x14184575975d961a) c45
def t89 : X 851971200 1180 7 := tP 0x0 c39
def c46 : X 13315200 1164 6 := xx ee
def t90 : X 13315200 1180 6 := tP 0x0 c46
def c47 : X 852176000 1180 8 := xx (sm t89 (sm t90 ee))
def t91 : X 852176000 1244 8 := tP 0x0 c47
def t92 : X 855850176 1244 8 := tP 0x18830e61a c45
def t93 : X 869010624 1244 8 := tP (pKz 0x18d1d729 0xd352418452498599) c47
def t94 : X 851971200 1244 7 := tP 0x0 c39
def c48 : X 13581504 1228 7 := xx ee
def t95 : X 13581504 1244 7 := tP 0x0 c48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c49 : X 869219520 1244 10 := xx (sm t88 (sm t91 (sm t92 (sm t93 (sm t94 (sm t95 ee))))))
def t96 : X 869219520 2045 10 := tP 0x0 c49
def v1533 : XF 1533 := xx ee
def v1789 : XF 1789 := xx ee
def v2013 : XF 2013 := xx ee
def v2044 : XF 2044 := xx ee
def s2045 : XF 2045 := fin (sp LW9 v1533 (sp LW8 v1789 (sp LW5 v2013 (sp LW0 v2044 (zz (sm t96 ee))))))
def c50 : X 9318435 204 7 := xx ee
def t97 : X 9318435 460 7 := tP 0x0 c50
def t98 : X 9850917 460 6 := tP (pKz (pKz 0x60 0x8714a1941d229730) 0xe34e4114985195dc) c29
def c51 : X 10383399 460 8 := xx (sm t97 (sm t98 ee))
def t99 : X 10383399 972 8 := tP 0x0 c51
def t100 : X 9318435 716 7 := tP 0x0 c50
def t101 : X 176171 716 5 := tP (pKz (pKz 0x70 0x4a0d01531cd31635) 0x63d941645c4d965c) c32
def c52 : X 11448363 716 8 := xx (sm t100 (sm t101 ee))
def t102 : X 11448363 972 8 := tP 0x0 c52
def t103 : X 27269529600 744 6 := tP (pKz (pKz 0x1a11de2a23 0x153524164a155e5a) 0x261b65b6de7a1862) c29
def c53 : X 460062720 712 5 := xx ee
def t104 : X 460062720 744 5 := tP 0x0 c53
def c54 : X 29451091968 744 8 := xx (sm t103 (sm t104 ee))
def t105 : X 11980845 972 8 := tP (pKz (pKz (pKz 0x130960d8 0x15931b39c3de45f4) 0x9b4de52155c59f5e) 0x261e65e6df71e79f) c54
def t106 : X 12247086 972 8 := tP (pKz (pKz (pKz 0x4708a 0xcb1501cd28d2d33) 0x4e3963d94164544d) 0x951c55d5995dd65c) c33
def t107 : X 9318435 972 7 := tP 0x0 c50
def t108 : X 9850917 972 6 := tP (pKz (pKz 0x60 0x8714a1941d229730) 0xe34e4114985195dc) c29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c55 : X 12513327 972 10 := xx (sm t99 (sm t102 (sm t105 (sm t106 (sm t107 (sm t108 ee))))))
def t109 : X 12513327 2046 10 := tP 0x0 c55
def v1022 : XF 1022 := xx ee
def s2046 : XF 2046 := fin (sp LW10 v1022 (sp LW5 v2014 (sp LW4 v2030 (sp LW1 v2044 (zz (sm t109 ee))))))
def t110 : X 7722816 2894 8 := tP (pKz (pKz 0x1871cc20f2 0x4b28e2d030d35239) 0x53d1414456493557) c15
def t111 : X 14114112 2894 8 := tP (pKz (pKz 0x1 0x871cc21128e2d030) 0xd352397414456493) c15
def c56 : X 16244544 2894 9 := xx (sm t110 (sm t111 ee))
def t112 : X 988520448 3612 8 := tP (pKz (pKz 0x1d72162952d335d3 0x9c3d741b4594d951) 0xb5565975dd65d6dd) c15
def c57 : X 886263040 2318 7 := xx ee
def t113 : X 28360417280 3612 7 := tP (pKz (pKz 0x20f28d2 0xd034f39541345651) 0xb5995dc6a171f762) c57
def c58 : X 45812812416 2586 7 := xx ee
def t114 : X 45812981760 3612 7 := tP 0x1cd24f2d1 c58
def t115 : X 54539264000 3612 7 := tP (pKz (pKz 0x1d72 0x162d335d39c41745) 0x94d95175dd7e3822) c1
def c59 : X 63265546240 3612 9 := xx (sm t112 (sm t113 (sm t114 (sm t115 ee))))
def t116 : X 31146235712 2894 9 := tP (pKz (pKz (pKz (pKz 0x18 0xd211253297319357) 0x39b3d341145749c4) 0xd651d59d5dc65c6d) 0xd71d79f7e28238a3) c59
def t117 : X 56922430784 2894 9 := tP (pKz (pKz 0x1871cc2112 0x8e2d030d35239741) 0x445649379f8238a3) c17
def t118 : X 587348160 470 6 := tP 0x18830e4d95185dd619 c2
def t119 : X 637692288 470 6 := tP 0x4d951a5dd c2
def c60 : X 654473664 470 7 := xx (sm t118 (sm t119 ee))
def t120 : X 732695232 2650 7 := tP (pKz (pKz 0x1 0x981dd21b25b2d931) 0x23573954534d769b) c60
def c61 : X 954437120 2574 7 := xx ee
def t121 : X 11998593728 2650 7 := tP prN65 c61
def t122 : X 38177343680 2650 7 := tP prN66 c1
def t123 : X 45812812416 2650 7 := tP 0x0 c58
def c62 : X 46903593664 2650 9 := xx (sm t120 (sm t121 (sm t122 (sm t123 ee))))
def t124 : X 61218463296 2894 9 := tP (pKz (pKz 0x18b1 0xca3133d841945b49) 0x74d659d61b7a37e2) c62
def t125 : X 30072227584 3598 7 := tP prN16 c57
def t126 : X 47256357632 3598 7 := tP (pKz 0x20a24f28e2d139 0x5166e1720763821) c61
def t127 : X 55848422656 3598 7 := tP 0x20b397416454823 c16
def c63 : X 62292467712 3596 7 := xx ee
def t128 : X 64440483840 3598 7 := tP 0x34e4d47e0 c63
def c64 : X 64440487680 3598 9 := xx (sm t125 (sm t126 (sm t127 (sm t128 ee))))
def t129 : X 64440487680 2894 9 := tP 0x21024f28e2d1516822 c64
def c65 : X 50478189504 2890 8 := xx ee
def t130 : X 65514245952 2894 8 := tP 0x1ca4d67e2 c65
def t131 : X 15179328 2894 7 := tP (pKz (pKz (pKz 0x18f1cc 0x21124c2912d03153) 0x523973d241745649) 0x855959a5dd61969d) c60
def t132 : X 22554170688 2894 7 := tP (pKz (pKz 0x1 0x871d221428b2d630) 0xd41149359779f8a3) c1
def t133 : X 26850203200 2894 7 := tP (pKz (pKz 0x1871ca2 0x8b3133d741949b4d) 0x659d5db79f7e28a3) c58
def t134 : X 30072227584 2894 7 := tP (pKz (pKz 0x2092 0x4b3953d141645455) 0x76a1722760821862) c57
def t135 : X 31146116928 2894 7 := tP (pKz (pKz 0x18d20f2502 0x913513d04934d651) 0x759779f7e28238a3) c63
def t136 : X 52626398272 2894 7 := tP (pKz (pKz 0x1871cc2112912d03 0xd35239741745649) 0x351759779f8238a3) c1
def t137 : X 55848422656 2894 7 := tP (pKz 0x21128e2d 0x3974144568238a3) c16
def t138 : X 60144455168 2894 7 := tP 0x6e1722763 c61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c66 : X 65514495808 2894 11 := xx (sm c56 (sm t116 (sm t117 (sm t124 (sm t129 (sm t110 (sm t111 (sm t130 (sm t131 (sm t132 (sm t133 (sm t134 (sm t135 (sm t136 (sm t137 (sm t138 ee))))))))))))))))
def t139 : X 65514495808 3039 11 := tP 0x0 c66
def v2911 : XF 2911 := xx ee
def v3023 : XF 3023 := xx ee
def v3038 : XF 3038 := xx ee
def s3039 : XF 3039 := fin (sp LW7 v2911 (sp LW4 v3023 (sp LW0 v3038 (zz (sm t139 ee)))))
def t140 : X 869219520 3055 10 := tP 0x0 c37
def v2543 : XF 2543 := xx ee
def v2799 : XF 2799 := xx ee
def v3054 : XF 3054 := xx ee
def s3055 : XF 3055 := fin (sp LW9 v2543 (sp LW8 v2799 (sp LW5 v3023 (sp LW0 v3054 (zz (sm t140 ee))))))
def t141 : X 971247168 2674 8 := tP 0x0 c40
def t142 : X 27269531200 2674 8 := tP (pKz (pKz 0x1 0x8925b2952e149555) 0xc5e261b75e7a1862) c40
def t143 : X 851971200 1208 7 := tP 0x0 c39
def c67 : X 579340450 153 5 := xx ee
def t144 : X 37086562432 1208 5 := tP 0x5f163 c67
def c68 : X 54539062400 1208 8 := xx (sm t143 (sm t144 ee))
def t145 : X 53448281152 2674 8 := tP (pKz 0x1871d22972d 0x649361971d79f8a3) c68
def t146 : X 954207744 2610 7 := tP (pKz 0x1d525 0x52972d64d565b71d) c39
def t147 : X 60144225792 2610 7 := tP (pKz 0x1d52552972d 0x64d56617237628a3) c39
def c69 : X 61083749888 2610 8 := xx (sm t146 (sm t147 ee))
def t148 : X 61083749888 2674 8 := tP 0x0 c69
def t149 : X 61218229824 2674 8 := tP 0x19b2952e149c5e275e c69
def t150 : X 62174527488 2674 8 := tP (pKz (pKz 0x1dc2a22d649c4 0xdb5625a15e262166) 0x171e75e7a17e18a3) c68
def c70 : X 62174531136 2674 10 := xx (sm t141 (sm t142 (sm t145 (sm t148 (sm t149 (sm t150 ee))))))
def t151 : X 62174531136 3063 10 := tP 0x0 c70
def v2807 : XF 2807 := xx ee
def v2935 : XF 2935 := xx ee
def v3059 : XF 3059 := xx ee
def v3062 : XF 3062 := xx ee
def s3063 : XF 3063 := fin (sp LW8 v2807 (sp LW7 v2935 (sp LW2 v3059 (sp LW0 v3062 (zz (sm t151 ee))))))
def c71 : X 13847808 1292 7 := xx ee
def t152 : X 7454748 775 7 := tP (pKz 0x880ca10b21429 0x52d63d1411557597) c71
def t153 : X 7456512 775 7 := tP (pKz 0x21424 0xb2952d63d1411557) c71
def c72 : X 7456540 775 8 := xx (sm t152 (sm t153 ee))
def t154 : X 7456540 2823 8 := tP 0x0 c72
def t155 : X 13847808 1308 7 := tP 0x0 c71
def t156 : X 872631552 1308 6 := tP 0x0 c44
def c73 : X 886263040 1308 8 := xx (sm t155 (sm t156 ee))
def t157 : X 13847860 2823 8 := tP (pKz 0x9a11c15 0xd2142972d641171d) c73
def t158 : X 851971200 1432 7 := tP 0x0 c39
def c74 : X 14159232 1416 5 := xx ee
def t159 : X 14159232 1432 5 := tP 0x0 c74
def c75 : X 920128896 1432 8 := xx (sm t158 (sm t159 ee))
def t160 : X 14913080 2823 8 := tP (pKz (pKz (pKz 0xc7108 0x1531ca2102542902) 0xd63d941a45c4d451) 0x955d59a5dd65a69c) c75
def t161 : X 15732540 2823 8 := tP (pKz (pKz 0x870d31191 0x5a1d521425c2972d) 0x64dc55d65c69d71d) c75
def t162 : X 15974460 2823 8 := tP (pKz (pKz 0x880ca1 0xb15a21028b2d63d) 0xc45451c55d5dd69c) c73
def t163 : X 15978240 2823 8 := tP (pKz 0x8f0c911521124 0xb2972cf3d1414557) c72
def c76 : X 15978300 2823 10 := xx (sm t154 (sm t157 (sm t160 (sm t161 (sm t162 (sm t163 ee))))))
def t164 : X 511303710 3067 10 := tP (pKz (pKz 0x4508321b25a29c2 0xd935b3953d441645) 0x34da5db65c69c6dc) c76
def v3003 : XF 3003 := xx ee
def v3035 : XF 3035 := xx ee
def v3065 : XF 3065 := xx ee
def s3067 : XF 3067 := fin (sp LW11 v1019 (sp LW6 v3003 (sp LW5 v3035 (sp LW1 v3065 (zz (sm t164 ee))))))
def t165 : X 869219520 3069 10 := tP (pKz 0x1981dd29 0xc2d9312357416453) c37
def v2557 : XF 2557 := xx ee
def v2813 : XF 2813 := xx ee
def v3037 : XF 3037 := xx ee
def v3068 : XF 3068 := xx ee
def s3069 : XF 3069 := fin (sp LW9 v2557 (sp LW8 v2813 (sp LW5 v3037 (sp LW0 v3068 (zz (sm t165 ee))))))
def t166 : X 426086400 2636 7 := tP 0x3123553d54164d565b c28
def t167 : X 835129344 2636 6 := tP (pKz 0x1911d729 0xd35241849759d65d) c29
def c77 : X 971476992 2636 8 := xx (sm t166 (sm t167 ee))
def t168 : X 6123543 2508 8 := tP prN56 c77
def t169 : X 5058579 2252 6 := tP (pKz (pKz 0x60471 0xa1931cd28d31235) 0x24134984d959c61c) c29
def t170 : X 13045809 2252 6 := tP (pKz 0x610714a1911d735 0x24114524985995dc) c29
def c78 : X 13578291 2252 8 := xx (sm t169 (sm t170 ee))
def t171 : X 13578291 2508 8 := tP 0x0 c78
def c79 : X 14643255 2508 9 := xx (sm t168 (sm t171 ee))
def t172 : X 14643255 2524 9 := tP 0x0 c79
def t173 : X 971476992 2638 8 := tP 0x0 c77
def t174 : X 426086400 2638 7 := tP 0x3123553d54164d565b c28
def c80 : X 971480640 2638 9 := xx (sm t173 (sm t174 ee))
def t175 : X 391999511 2524 9 := tP (pKz (pKz (pKz 0x604908a 0x10b19825a29c2d93) 0x1234f3913d441645) 0x34d551765b69d6dc) c80
def t176 : X 13578291 2268 8 := tP 0x0 c78
def t177 : X 323825683 2268 7 := tP (pKz (pKz 0x604a1 0xb19829c2d931235) 0x14164534d765d71d) c36
def c81 : X 869216307 2268 9 := xx (sm t176 (sm t177 ee))
def t178 : X 869216307 2524 9 := tP 0x0 c81
def t179 : X 6123543 2524 8 := tP prN56 c77
def t180 : X 13578291 2524 8 := tP 0x0 c78
def t181 : X 14110773 2524 8 := tP (pKz (pKz (pKz 0x6 0x8710a14d1911d72) 0x8d35239341145849) 0x34d45195975dc65c) c30
def t182 : X 7190208 2766 7 := tP (pKz (pKz (pKz 0x188 0x1cc20f24b28d2d03) 0xe3523953d141345) 0x64994da55c59d65d) c35
def t183 : X 13581504 2766 7 := tP prN49 c35
def c82 : X 15711936 2766 8 := xx (sm t182 (sm t183 ee))
def t184 : X 937390080 2524 8 := tP (pKz (pKz (pKz 0x1981dd 0x25929c2da3123573) 0x983d34164544d451) 0xd5575d861965c71d) c82
def t185 : X 374956054 2460 7 := tP prN50 c61
def t186 : X 369188886 2460 6 := tP (pKz (pKz 0x4708a1 0xb1cd28d2d934e39) 0x141145a65a69d71d) c31
def c83 : X 920346678 2460 8 := xx (sm t185 (sm t186 ee))
def t187 : X 920346678 2524 8 := tP 0x0 c83
def t188 : X 5591061 2524 7 := tP (pKz 0xd09311834 0xe3994d451c61965c) c28
def t189 : X 323825683 2524 7 := tP (pKz (pKz 0x604a1 0xb19829c2d931235) 0x14164534d765d71d) c36
def t190 : X 374956054 2524 7 := tP prN50 c61
def c84 : X 971247168 2634 7 := xx ee
def t191 : X 385970199 2524 7 := tP (pKz (pKz (pKz 0x6 0x4908a10b19825a2) 0x9c2d931235539641) 0x755659765b69d6dc) c84
def t192 : X 391999488 2524 7 := tP (pKz (pKz 0x1 0x931d22142d630d41) 0x34534d451661971d) c60
def t193 : X 869216256 2524 7 := tP (pKz (pKz 0x1d22132 0x972d631235239241) 0x14934d761a65a71d) c35
def t194 : X 903303168 2524 7 := tP (pKz (pKz 0x1 0xd22142972d631235) 0x241149451761971d) c35
def c85 : X 937164855 2520 7 := xx ee
def t195 : X 937164855 2524 7 := tP 0x0 c85
def c86 : X 11451115 719 7 := xx ee
def t196 : X 664694823 2524 7 := tP (pKz (pKz (pKz 0x13 0x4d0830d914d1941) 0xce25a2d931235239) 0x43d845349755d61a) c86
def t197 : X 5058579 2524 6 := tP (pKz (pKz 0x60471 0xa1931cd28d31235) 0x24134984d959c61c) c29
def t198 : X 13045809 2524 6 := tP (pKz 0x610714a1911d735 0x24114524985995dc) c29
def t199 : X 318844947 2524 6 := tP (pKz (pKz 0x70 0x4a10b1cd2d931135) 0x141145861d65d71d) c31
def t200 : X 323825664 2524 6 := tP (pKz (pKz 0x1d22 0x132d631235239241) 0x34534964d85195dc) c2
def t201 : X 357912576 2524 6 := tP (pKz (pKz 0x1d22 0x142d631235241445) 0x44964d851a5dc61a) c2
def t202 : X 369188886 2524 6 := tP (pKz (pKz 0x4708a1 0xb1cd28d2d934e39) 0x141145a65a69d71d) c31
def c87 : X 989859520 1746 6 := xx ee
def t203 : X 937164800 2524 6 := tP (pKz 0x1931d22542972d 0x649359761969b71d) c87
abbrev n1_m : ℕ := prN3
abbrev n1_g : ℕ := prN32
abbrev n1_b : ℕ := (pKz (pKz 0x9249 0x249249238e38e38e) 0x38e38a28a28a1861)
abbrev n1_ln : List (ℕ × ℕ) := [(14643255,10),(391999511,10),(869216307,10),(6123543,9),(13578291,9),(14110773,9),(937390080,9),(920346678,9),(5591061,8),(323825683,8),(374956054,8),(385970199,8),(391999488,8),(869216256,8),(903303168,8),(937164855,8),(664694823,8),(5058579,7),(13045809,7),(318844947,7),(323825664,7),(357912576,7),(369188886,7),(937164800,7)]
abbrev n1_f (k : ℕ) (s : St) : Bool := !noptF 937390135 123404293 813985842 n1_m n1_g k s.ls s.pz s.ws
abbrev n1_k := kidsL 937390135 n1_m n1_g
abbrev n1_L : List St := ((rootsQ n1_m (mkInpwF 937390135 123404293 n1_ln (inpA 2524)) (fun l => reqIn 937390135 [] l && okRoot n1_m n1_g n1_b 11 l)).map (fun l => (⟨0, Nat.sub n1_b (sumC l), l⟩ : St)))
abbrev n1_I : List W := mkInpwF 937390135 123404293 n1_ln (inpA 2524)
abbrev n1_R : List St := [127].map (rootM n1_b n1_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n1_e : n1_L = n1_R := by decide +kernel
abbrev n1_Y1 : List St := (n1_R).flatMap (n1_k 10)
def n1_h2 : (n1_Y1.take 9).all (n1_f 10) = true := by decide +kernel
def n1_h3 : (n1_Y1.drop 9).all (n1_f 10) = true := by decide +kernel
def n1_h1 : (n1_R).all (n1_f 11) = true := expand_refute _ _ _ _ _ 8 _ (by decide +kernel) (all_first n1_Y1 (n1_f 10) 9 n1_h2 n1_h3)
def n1_h0 : (n1_L).all (n1_f 11) = true := all_of_eq n1_e n1_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n1_c : checkNodeS 8847592269 937390135 123404293 813985842 n1_m n1_g n1_b 11 n1_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n1_u : E 937390135 2524 11 [] := prove_rootFreeF n1_c (sm t172 (sm t175 (sm t178 (sm t179 (sm t180 (sm t181 (sm t184 (sm t187 (sm t188 (sm t189 (sm t190 (sm t191 (sm t192 (sm t193 (sm t194 (sm t195 (sm t196 (sm t197 (sm t198 (sm t199 (sm t200 (sm t201 (sm t202 (sm t203 ee)))))))))))))))))))))))) (rootsQ_all n1_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c88 : X 937390135 2524 11 := fin n1_u
def t204 : X 937390135 3070 11 := tP 0x0 c88
def v2558 : XF 2558 := xx ee
def s3070 : XF 3070 := fin (sp LW9 v2558 (sp LW5 v3038 (sp LW1 v3068 (zz (sm t204 ee)))))
def t205 : X 715655808 665 6 := tP (pKz 0x1d724a29d35 0x541b45d59965b6dd) c46
def t206 : X 579340450 665 5 := tP 0x0 c67
def c89 : X 715655850 665 8 := xx (sm t205 (sm t206 ee))
def t207 : X 16110059535 1481 8 := tP (pKz (pKz (pKz 0x5052 0x870c515e1d525e2) 0xe149e52155e5df66) 0x16de76079f7e1821) c89
def t208 : X 31146115101 1481 8 := tP prN33 c89
def c90 : X 33294123039 1481 9 := xx (sm t207 (sm t208 ee))
def t209 : X 33294123039 1497 9 := tP 0x0 c90
def t210 : X 29451091968 1496 8 := tP prN51 c89
def t211 : X 31632654336 1496 8 := tP prN39 c89
def c91 : X 33814216704 1496 9 := xx (sm t210 (sm t211 ee))
def t212 : X 33814216704 1497 9 := tP 0x0 c91
def t213 : X 715655850 921 8 := tP 0x0 c89
def c92 : X 783813504 920 7 := xx ee
def t214 : X 783813504 921 7 := tP 0x0 c92
def c93 : X 783813550 921 9 := xx (sm t213 (sm t214 ee))
def t215 : X 16361717775 1497 9 := tP (pKz (pKz 0x50520980c515e1 0xd521b25e2e149551) 0x95df61b7607e1821) c93
def t216 : X 29451091968 1241 8 := tP prN51 c89
def t217 : X 443023386 1241 6 := tP prN62 c2
def c94 : X 29451091995 1241 9 := xx (sm t216 (sm t217 ee))
def t218 : X 29451091995 1497 9 := tP 0x0 c94
def t219 : X 31146115101 1369 8 := tP prN33 c89
def t220 : X 31632654336 1369 8 := tP prN39 c89
def c95 : X 31632654365 1369 9 := xx (sm t219 (sm t220 ee))
def t221 : X 31632654365 1497 9 := tP 0x0 c95
def t222 : X 587348160 726 6 := tP 0x18830e4d95185dd619 c2
def c96 : X 654313920 466 5 := xx ee
def t223 : X 721423040 726 5 := tP 0x20969b c96
def c97 : X 721599168 726 7 := xx (sm t222 (sm t223 ee))
def t224 : X 511180830 1433 7 := tP (pKz (pKz (pKz 0x460870c9 0x10b1991dc25a2db3) 0x1935b3dc45a4d951) 0xb55c59a61965a71d) c97
def t225 : X 15270936590 1433 7 := tP (pKz 0x470880c91d521b2e 0x15195df7607e1821) c92
def c98 : X 732695232 728 7 := xx ee
def t226 : X 30541873180 1433 7 := tP (pKz (pKz (pKz 0x860c7109 0x1871d525b2e149b4) 0xd652155c59b5e261) 0xc66169b722760822) c98
def c99 : X 32220119070 1417 7 := xx ee
def t227 : X 32220119070 1433 7 := tP 0x0 c99
def c100 : X 15179328 2630 7 := xx ee
def t228 : X 32723435520 1433 7 := tP (pKz (pKz (pKz 0x1962532952d4 0x31c3d941b45a4a24) 0xd651655f5a15e065) 0xf6a16dc71f821862) c100
def t229 : X 443023386 1433 6 := tP prN62 c2
def c101 : X 32723435550 1433 9 := xx (sm t224 (sm t225 (sm t226 (sm t227 (sm t228 (sm t229 ee))))))
def t230 : X 32723435550 1497 9 := tP 0x0 c101
def c102 : X 33814216735 1497 11 := xx (sm t209 (sm t212 (sm t215 (sm t218 (sm t221 (sm t230 ee))))))
def t231 : X 33814216735 3551 11 := tP 0x0 c102
def v1503 : XF 1503 := xx ee
def v3547 : XF 3547 := xx ee
def v3549 : XF 3549 := xx ee
def s3551 : XF 3551 := fin (sp LW11 v1503 (sp LW2 v3547 (sp LW1 v3549 (zz (sm t231 ee)))))
def t232 : X 443129856 916 7 := tP (pKz (pKz 0x2132952d63 0x533933d54154554d) 0x651955659b5dc65b) c71
def t233 : X 477216768 916 7 := tP (pKz 0x2142952d63d441 0x445451a59b5dc69b) c71
def c103 : X 511303680 916 8 := xx (sm t232 (sm t233 ee))
def t234 : X 477218560 3354 8 := tP (pKz 0x20d25 0x329935939c3d651b) c103
def t235 : X 886263040 3354 8 := tP (pKz (pKz 0x1 0xdd20b2972d135c39) 0x74164564da51669d) c15
def t236 : X 13847808 1356 7 := tP 0x0 c71
def t237 : X 5592384 1356 6 := tP (pKz (pKz 0x1871 0xce21428b2d430d39) 0x2411452493516597) c2
def c104 : X 14114112 1356 8 := xx (sm t236 (sm t237 ee))
def t238 : X 1022607360 3354 8 := tP (pKz (pKz 0x19121028e2cf3 0x1d39c3d141a45b49) 0x751655a5da69c71d) c104
def t239 : X 7456512 3354 7 := tP (pKz 0x21024 0xb28e2cf3d1516557) c71
def t240 : X 477216768 3354 7 := tP (pKz 0x21028e2cf39c3d 0x41a45b51655c5dc) c71
def c105 : X 771943296 916 7 := xx ee
def t241 : X 749914880 3354 7 := tP (pKz 0x1d521b2c 0xf35739d5155575d9) c105
def c106 : X 954437120 3098 7 := xx ee
def t242 : X 954437120 3354 7 := tP 0x0 c106
def c107 : X 1006882560 3346 7 := xx ee
def t243 : X 1006882560 3354 7 := tP 0x0 c107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c108 : X 1022611200 3354 10 := xx (sm t234 (sm t235 (sm t238 (sm t239 (sm t240 (sm t241 (sm t242 (sm t243 ee))))))))
def t244 : X 511303710 3567 10 := tP (pKz (pKz (pKz 0x480890ca10b 0x21425a28e2da3513) 0x953db41b4554d751) 0x655c59b5da65d6dd) c108
def v3503 : XF 3503 := xx ee
def v3535 : XF 3535 := xx ee
def v3565 : XF 3565 := xx ee
def s3567 : XF 3567 := fin (sp LW11 v1519 (sp LW6 v3503 (sp LW5 v3535 (sp LW1 v3565 (zz (sm t244 ee))))))
def t245 : X 357912576 844 7 := tP 0x34e4d465a c28
def t246 : X 426086400 844 7 := tP 0x3123553d54164d565b c28
def c109 : X 494260224 844 8 := xx (sm t245 (sm t246 ee))
def t247 : X 7987230 1445 8 := tP (pKz (pKz 0x4c0920d811a35b3 0x9a3d241849b4dc51) 0x855a59b61c69b6dc) c109
def t248 : X 3727374 421 7 := tP (pKz (pKz 0x4c0 0x900d230d34e3963d) 0x84184964d851955c) c28
def t249 : X 15036055566 421 7 := tP (pKz (pKz 0x4c08d0d031f3 0x6042149f4e051f55) 0x65a162065f7217e0) c28
def c110 : X 15036112910 421 8 := xx (sm t248 (sm t249 ee))
def t250 : X 15036112910 1445 8 := tP 0x0 c110
def t251 : X 27924209690 1445 8 := tP 0x4d0900cf110390516822 c110
def t252 : X 30072225820 1445 8 := tP (pKz (pKz 0x8c0d21183223983 0xd04164a05225585a) 0x26216a06e2721862) c109
def t253 : X 32220119070 1445 8 := tP (pKz 0x600d410d35f3a03d 0x34e15a07e2822862) c110
def t254 : X 32220241920 1445 8 := tP (pKz 0x620900d635f39f3d 0x34224e15215a27e0) c110
def c111 : X 32220241950 1445 10 := xx (sm t247 (sm t250 (sm t251 (sm t252 (sm t253 (sm t254 ee))))))
def t255 : X 32220241950 3575 10 := tP 0x0 c111
def v3511 : XF 3511 := xx ee
def v3559 : XF 3559 := xx ee
def v3573 : XF 3573 := xx ee
def s3575 : XF 3575 := fin (sp LW11 v1527 (sp LW6 v3511 (sp LW4 v3559 (sp LW1 v3573 (zz (sm t255 ee))))))
def t256 : X 7987230 917 8 := tP (pKz (pKz 0x460880ca1 0xb1932142952d630) 0xd3d1411493557597) c104
def c112 : X 851971200 1178 6 := xx ee
def t257 : X 630607872 348 6 := tP (pKz (pKz 0x1 0xce28c2d130e4934d) 0xa5165985dd61969c) c112
def c113 : X 224640 1412 5 := xx ee
def t258 : X 562436160 348 5 := tP (pKz (pKz 0x1871 0xd721129d31135239) 0x141845749d5dd61d) c113
def c114 : X 613566720 284 5 := xx ee
def t259 : X 613566720 348 5 := tP 0x0 c114
def c115 : X 9853248 332 5 := xx ee
def t260 : X 9853248 348 5 := tP 0x0 c115
def c116 : X 620910912 340 5 := xx ee
def t261 : X 620910912 348 5 := tP 0x0 c116
def c117 : X 216320 1284 4 := xx ee
def t262 : X 9586944 348 4 := tP 0x211297414517 c117
def c118 : X 630610240 348 8 := xx (sm t257 (sm t258 (sm t259 (sm t260 (sm t261 (sm t262 ee))))))
def t263 : X 374956054 917 8 := tP (pKz (pKz 0x460 0x8810b1932142d630) 0xd41149359761971d) c118
def t264 : X 13847808 1420 7 := tP 0x0 c71
def t265 : X 10119552 1420 6 := tP 0x0 c43
def c119 : X 14380416 1420 8 := xx (sm t264 (sm t265 ee))
def t266 : X 443129882 917 8 := tP (pKz (pKz (pKz 0x47 0xc810a1ca21029c2) 0xd635c39c3d641945) 0x34d951655c59b5dc) c119
def t267 : X 477216796 917 8 := tP 0x21a25b29c c72
def t268 : X 511303680 917 8 := tP 0x0 c103
def t269 : X 7454748 917 7 := tP (pKz 0x880ca10b21429 0x52d63d1411557597) c71
def c120 : X 511303710 917 10 := xx (sm t256 (sm t263 (sm t266 (sm t267 (sm t268 (sm t269 ee))))))
def t270 : X 511303710 3579 10 := tP 0x990d310d39c3d651b c120
def v3515 : XF 3515 := xx ee
def v3577 : XF 3577 := xx ee
def s3579 : XF 3579 := fin (sp LW11 v1531 (sp LW6 v3515 (sp LW5 v3547 (sp LW1 v3577 (zz (sm t270 ee))))))
def t271 : X 7987230 1449 8 := tP (pKz (pKz 0x470 0x880ca10b1cd21028) 0xe2cf38f3d1516557) c119
def t272 : X 30072225820 1449 8 := tP (pKz (pKz 0x860c810a1a12952 0xcf3223954164564a) 0x5215625a15e2821) c104
def t273 : X 7454748 1449 7 := tP (pKz 0x880ca10b21028 0xe2cf38f3d1516557) c71
def c121 : X 323749075 1163 7 := xx ee
def t274 : X 27924209690 1449 7 := tP (pKz (pKz 0x30441a11e22 0x9f3613e241f4954d) 0x662265f7217e2862) c121
def t275 : X 15036055566 1449 6 := tP (pKz 0x470880cb35f3a 0x46155f5df7e0821) c2
def t276 : X 30072111132 1449 6 := tP (pKz (pKz 0x870c81 0xb1cb20b3623a046) 0x14d65625a05e2821) c2
def c122 : X 32220119070 1449 7 := xx (sm t275 (sm t276 ee))
def c123 : X 32220241920 1448 7 := xx ee
def t277 : X 32220241920 1449 7 := tP 0x0 c123
def t278 : X 3727374 1449 6 := tP (pKz 0x4708a0cb1cd28 0xe2cf3903d1516557) c46
def t279 : X 6922266 1449 6 := tP (pKz 0x470c810b1cd2102c 0xf38f411516556597) c43
def t280 : X 27924209664 1449 6 := tP (pKz (pKz 0x1cd2102 0xcf35f3a23df46151) 0x655f5a25df7e1862) c43
def t281 : X 30072225792 1449 6 := tP (pKz (pKz 0x1ce2102 0xcf3603a23e24614d) 0x45165625a05e2821) c43
def c124 : X 855641331 3203 6 := xx ee
def t282 : X 32212377630 1449 6 := tP (pKz (pKz (pKz 0x210620a10c5 0x11f1601a01df2a22) 0xe136039f3e242162) 0x266172075f7e2821) c124
def t283 : X 122910 1449 5 := tP (pKz 0x470880ca10b1c 0xd21028e2cf38f3d1) c113
def t284 : X 7864350 1449 5 := tP 0x470880ca10b28b557 c12
def t285 : X 7987200 1449 5 := tP (pKz 0x1cd21028 0xe2cf3903d0516557) c74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c125 : X 32220241950 1449 10 := xx (sm t271 (sm t272 (sm t273 (sm t274 (sm c122 (sm t277 (sm t278 (sm t279 (sm t275 (sm t280 (sm t276 (sm t281 (sm t282 (sm t283 (sm t284 (sm t285 ee))))))))))))))))
def t286 : X 32220243840 3581 10 := tP (pKz 0x4d0900cf10e1c 0xd21024f28e516822) c125
def v3517 : XF 3517 := xx ee
def v3580 : XF 3580 := xx ee
def s3581 : XF 3581 := fin (sp LW11 v1533 (sp LW6 v3517 (sp LW4 v3565 (sp LW0 v3580 (zz (sm t286 ee))))))
def t287 : X 7720989 2885 8 := tP (pKz (pKz 0x70880ca1 0xb1d22142952d630) 0xd3d1411493557597) c119
def t288 : X 14110773 2885 8 := tP (pKz (pKz 0x708810a1 0x4b1d22142972d630) 0xd41149951a59c5dd) c45
def t289 : X 15175737 2885 8 := tP (pKz (pKz (pKz 0x1 0x450d11071572502) 0xd63103d641345949) 0xb4d755759d5db6dd) c89
def t290 : X 15974460 2885 8 := tP (pKz (pKz 0x880ca1 0xb15a21028b2d63d) 0xc45451c55d5dd69c) c73
def t291 : X 7454748 2885 7 := tP (pKz 0x880ca10b21429 0x52d63d1411557597) c71
def t292 : X 5591061 2885 6 := tP (pKz 0x708810b1d221 0x42d630d411493597) c43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c126 : X 16240701 2885 10 := xx (sm t287 (sm t288 (sm t289 (sm t290 (sm t291 (sm t292 ee))))))
def t293 : X 16506942 3582 10 := tP (pKz 0x130530940d 0x611515730d3d0493) c126
def v3518 : XF 3518 := xx ee
def v3550 : XF 3550 := xx ee
def v3566 : XF 3566 := xx ee
def s3582 : XF 3582 := fin (sp LW6 v3518 (sp LW5 v3550 (sp LW4 v3566 (sp LW1 v3580 (zz (sm t293 ee))))))
def t294 : X 715825152 3736 6 := tP (pKz 0x1d521b2cf35739 0xd3d551955b65b6dd) c2
def t295 : X 852172800 3736 6 := tP (pKz (pKz 0x1 0xdc2162d035d39741) 0xc4d95195dd65c71d) c2
def t296 : X 443129856 3736 5 := tP (pKz (pKz 0x21629c2 0xd03563953dc41b45) 0xc4db51b5995d965c) c13
def t297 : X 6922240 3736 4 := tP (pKz 0x2162d03563953d 0x4154554d5515597) c14
def t298 : X 13312000 3736 4 := tP (pKz 0x2162d 0x3563974d7517597) c14
def c127 : X 9963904 394 4 := xx ee
def t299 : X 170434560 3736 4 := tP (pKz 0x1d521b2c 0xf3553db51955b5db) c127
def t300 : X 306782208 3736 4 := tP (pKz 0x1dc2162d 0x35c4164d95195dc) c127
def t301 : X 436314112 3736 4 := tP (pKz 0x21b2cf35b39c41 0xc45c5195db65c6dc) c14
def c128 : X 988520448 3736 8 := xx (sm t294 (sm t295 (sm t296 (sm t297 (sm t298 (sm t299 (sm t300 (sm t301 ee))))))))
def t302 : X 13847860 3087 8 := tP prN52 c128
def t303 : X 55834791220 3087 7 := tP (pKz (pKz 0x871 0xd1531ca20b29439) 0x34174544d77e2823) c1
def t304 : X 55848419380 3087 7 := tP prN9 c1
def t305 : X 55848422656 3087 7 := tP 0x20b397416454823 c16
def t306 : X 216372 3087 6 := tP (pKz 0x8710d1531ca20 0xb2943934174544d7) c2
def t307 : X 13844532 3087 6 := tP (pKz (pKz 0x871 0x814b1d72162d435) 0x43964144574d7597) c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c129 : X 55848422708 3087 9 := xx (sm t302 (sm t303 (sm t304 (sm t305 (sm t306 (sm t307 ee))))))
def t308 : X 55848422708 3599 9 := tP 0x0 c129
def t309 : X 13847860 3599 8 := tP prN52 c128
def t310 : X 15974460 3599 8 := tP (pKz (pKz 0x870c81 0xa14b1cb3573953d) 0x74164544d4517557) c15
def c130 : X 15978300 3599 9 := xx (sm t309 (sm t310 ee))
def c131 : X 3728270 651 6 := xx ee
def t311 : X 732695232 746 6 := tP (pKz (pKz 0x520980c61 0x921d521b2d835739) 0xd3d85195db61b65d) c131
def c132 : X 11998593728 746 6 := xx ee
def c133 : X 20724843712 234 6 := xx ee
def t312 : X 38177343680 746 6 := tP (pKz 0x1931d22972d 0x759761971d79f8a3) c133
def c134 : X 14377014 2444 6 := xx ee
def t313 : X 45812812416 746 6 := tP (pKz (pKz (pKz 0x6308b11d 0x1571e324b2dd35f3) 0xa34194534e151d55) 0x759b65f6e375f7e1) c134
def c135 : X 64424759040 3618 6 := xx ee
def t314 : X 46892321472 746 6 := tP (pKz (pKz 0x1881 0xca20b39d3db41945) 0x861d65b7a07e2823) c135
def c136 : X 46903590912 744 6 := xx ee
def t315 : X 46903590912 746 6 := tP 0x0 c136
def c137 : X 391905280 456 5 := xx ee
def t316 : X 721423040 746 5 := tP (pKz 0x1921d325 0x42d649361969b71d) c137
def c138 : X 323749056 202 5 := xx ee
def t317 : X 596379840 746 5 := tP (pKz 0x1931d 0x22972d759761971d) c138
def t318 : X 715655808 746 5 := tP (pKz 0x1931d52532972d 0x749559761965b71d) c138
def c139 : X 369190272 1430 5 := xx ee
def t319 : X 11814044352 746 5 := tP (pKz (pKz 0x1881de2 0x2124a29f35239541) 0x34d566169f71e7a1) c139
def c140 : X 20724842496 232 5 := xx ee
def t320 : X 38168168640 746 5 := tP (pKz 0x1921d32d 0x649361971d79f8a3) c140
def c141 : X 9177315 203 5 := xx ee
def t321 : X 45108169344 746 5 := tP (pKz 0x2105f16 0x318926149555f7e3) c141
def c142 : X 954433536 2572 5 := xx ee
def t322 : X 45801802368 746 5 := tP (pKz (pKz 0x1cf2502d13 0xd041b46155b5995d) 0xf65b6e171d7637e1) c142
def t323 : X 44722031168 746 5 := tP (pKz (pKz (pKz 0x187 0x1d52212db35239e3) 0xd54584a15615de62) 0x16e175f7a07e0823) c10
def t324 : X 587204800 746 4 := tP (pKz 0x18d1d02d 0x33504194d959871d) c27
def t325 : X 704645760 746 4 := tP (pKz 0x1cd25 0x2d34194d959b71d) c27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c143 : X 46903593664 746 9 := xx (sm t311 (sm c132 (sm t312 (sm t313 (sm t314 (sm t315 (sm t316 (sm t317 (sm t318 (sm t319 (sm t320 (sm t321 (sm t322 (sm t323 (sm t324 (sm t325 ee))))))))))))))))
def t326 : X 64440241980 3599 9 := tP (pKz (pKz (pKz 0x860c7112 0x1531871d52182992) 0xe14d651b55959d5e) 0x261965b7607a07e2) c143
def t327 : X 64440483900 3599 9 := tP (pKz 0x8d0d311915b34e39 0xc4d451d65c6dd7e0) c59
def t328 : X 64440487680 3599 9 := tP 0x0 c64
def t329 : X 30072225820 1551 7 := tP prN53 c57
def t330 : X 30072227584 1551 7 := tP prN16 c57
def c144 : X 30072227612 1551 8 := xx (sm t329 (sm t330 ee))
def t331 : X 30072227612 3599 8 := tP 0x0 c144
def c145 : X 47256357676 2575 8 := xx ee
def t332 : X 47256357676 3599 8 := tP 0x0 c145
def t333 : X 38168312000 726 7 := tP (pKz 0x18830 0xe4d95185dd6197a0) c1
def c146 : X 46892497600 726 8 := xx (sm c97 (sm t333 ee))
def t334 : X 64424759100 3599 8 := tP (pKz (pKz (pKz 0x860c710c 0x14d18b1ca2182992) 0xd830d39b3d941d45) 0x865d6dd7a37e2823) c146
def t335 : X 249660 3599 7 := tP (pKz (pKz 0x860c710c14d18b1 0xca2182992d830d39) 0xb3d941d45865d6dd) c97
def t336 : X 587348160 2758 6 := tP (pKz 0x1881cc2d830 0xe4594d95185dd619) c2
def c147 : X 688036416 598 5 := xx ee
def t337 : X 688036416 2758 5 := tP 0x18f2db458 c147
def c148 : X 721599168 2758 7 := xx (sm t336 (sm t337 ee))
def t338 : X 11717420 3599 7 := tP (pKz (pKz 0x860c714c1 0x871d520d2cf35739) 0x851955b5dd61b6dd) c148
def t339 : X 30072225820 3599 7 := tP prN53 c57
def t340 : X 30072227584 3599 7 := tP prN16 c57
def t341 : X 47256354860 3599 7 := tP (pKz (pKz 0x870c914b1 0xce24f2d13933d945) 0xb4d451d65d6dd7e0) c58
def t342 : X 47256357632 3599 7 := tP (pKz 0x20a24f28e2d139 0x5166e1720763821) c61
def t343 : X 55834791220 3599 7 := tP (pKz (pKz 0x871 0xd1531ca20b29439) 0x34174544d77e2823) c1
def t344 : X 55848419380 3599 7 := tP prN9 c1
def t345 : X 55848422656 3599 7 := tP 0x20b397416454823 c16
def t346 : X 64440483840 3599 7 := tP 0x34e4d47e0 c63
abbrev n2_m : ℕ := (pKz (pKz 0x7ffffffff 0xffffffffffffffff) 0xffffffffffffffff)
abbrev n2_g : ℕ := (pKz 0x82082082082082 0x820820820820820)
abbrev n2_b : ℕ := (pKz 0x8e38e38e38e38e 0x38a28a28a1861861)
abbrev n2_ln : List (ℕ × ℕ) := [(55848422708,10),(15978300,10),(64440241980,10),(64440483900,10),(64440487680,10),(13847860,9),(15974460,9),(30072227612,9),(47256357676,9),(64424759100,9),(249660,8),(11717420,8),(30072225820,8),(30072227584,8),(47256354860,8),(47256357632,8),(55834791220,8),(55848419380,8),(55848422656,8),(64440483840,8)]
abbrev n2_f (k : ℕ) (s : St) : Bool := !noptF 64440487740 8595409676 55845078064 n2_m n2_g k s.ls s.pz s.ws
abbrev n2_k := kidsL 64440487740 n2_m n2_g
abbrev n2_L : List St := ((rootsQ n2_m (mkInpwF 64440487740 8595409676 n2_ln (inpA 3599)) (fun l => reqIn 64440487740 [] l && okRoot n2_m n2_g n2_b 11 l)).map (fun l => (⟨0, Nat.sub n2_b (sumC l), l⟩ : St)))
abbrev n2_I : List W := mkInpwF 64440487740 8595409676 n2_ln (inpA 3599)
abbrev n2_R : List St := [127].map (rootM n2_b n2_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n2_e : n2_L = n2_R := by decide +kernel
abbrev n2_Y1 : List St := (n2_R).flatMap (n2_k 10)
def n2_h2 : (n2_Y1.take 5).all (n2_f 10) = true := by decide +kernel
def n2_h3 : ((n2_Y1.drop 5).take 3).all (n2_f 10) = true := by decide +kernel
def n2_h4 : (n2_Y1.drop 8).all (n2_f 10) = true := by decide +kernel
def n2_h1 : (n2_R).all (n2_f 11) = true := expand_refute _ _ _ _ _ 8 _ (by decide +kernel) (all_first n2_Y1 (n2_f 10) 5 n2_h2 (all_next n2_Y1 (n2_f 10) 5 3 n2_h3 n2_h4))
def n2_h0 : (n2_L).all (n2_f 11) = true := all_of_eq n2_e n2_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n2_c : checkNodeS 8847592269 64440487740 8595409676 55845078064 n2_m n2_g n2_b 11 n2_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n2_u : E 64440487740 3599 11 [] := prove_rootFreeF n2_c (sm t308 (sm c130 (sm t326 (sm t327 (sm t328 (sm t309 (sm t310 (sm t331 (sm t332 (sm t334 (sm t335 (sm t338 (sm t339 (sm t340 (sm t341 (sm t342 (sm t343 (sm t344 (sm t345 (sm t346 ee)))))))))))))))))))) (rootsQ_all n2_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c149 : X 64440487740 3599 11 := fin n2_u
def t347 : X 64440487740 3807 11 := tP 0x0 c149
def v3679 : XF 3679 := xx ee
def v3743 : XF 3743 := xx ee
def v3791 : XF 3791 := xx ee
def s3807 : XF 3807 := fin (sp LW7 v3679 (sp LW6 v3743 (sp LW4 v3791 (zz (sm t347 ee)))))
def t348 : X 14114112 1484 8 := tP 0x0 c104
def t349 : X 14380416 1484 8 := tP 0x0 c119
def t350 : X 13847808 1484 7 := tP 0x0 c71
def t351 : X 587345955 215 6 := tP prN69 c112
def t352 : X 587348160 215 6 := tP 0x18830e4d95185dd619 c2
def c150 : X 587348195 215 7 := xx (sm t351 (sm t352 ee))
def t353 : X 6124992 1484 7 := tP (pKz (pKz (pKz 0x1304d 0x1471941ce21328d2) 0xd331235241345449) 0x44d851959d61d65d) c150
def c151 : X 10385856 460 7 := xx ee
def t354 : X 10385856 1484 7 := tP 0x0 c151
def t355 : X 13581504 1484 7 := tP 0x0 c48
def t356 : X 5059776 1484 6 := tP (pKz 0x18b1d228c31735 0x941c49d4d659c65c) c112
def t357 : X 5592384 1484 6 := tP (pKz (pKz 0x1871 0xce21428b2d430d39) 0x2411452493516597) c2
def t358 : X 10119552 1484 6 := tP 0x0 c43
def t359 : X 13048896 1484 6 := tP (pKz (pKz 0x1871 0xd721129130d35239) 0x24124574934d6516) c43
def t360 : X 13315200 1484 6 := tP 0x0 c46
def c152 : X 228800 1476 6 := xx ee
def t361 : X 228800 1484 6 := tP 0x0 c152
def c153 : X 192559 965 6 := xx ee
def t362 : X 14643200 1484 6 := tP (pKz 0x130520940d615730 0xd3d04134d4516597) c153
def t363 : X 212160 1484 5 := tP 0x18830e c113
def c154 : X 220480 1348 5 := xx ee
def t364 : X 220480 1484 5 := tP 0x0 c154
def t365 : X 224640 1484 5 := tP 0x0 c113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c155 : X 14646720 1484 10 := xx (sm t348 (sm t349 (sm t350 (sm t353 (sm t354 (sm t355 (sm t356 (sm t357 (sm t358 (sm t359 (sm t360 (sm t361 (sm t362 (sm t363 (sm t364 (sm t365 ee))))))))))))))))
def t366 : X 1039650816 3823 10 := tP (pKz (pKz (pKz 0x1981dd21b 0x29c2da3123573953) 0xd84164544d451855) 0xd5dd61b69c6dc71d) c155
def v3695 : XF 3695 := xx ee
def v3821 : XF 3821 := xx ee
def v3822 : XF 3822 := xx ee
def s3823 : XF 3823 := fin (sp LW7 v3695 (sp LW5 v3791 (sp LW1 v3821 (sp LW0 v3822 (zz (sm t366 ee))))))
def t367 : X 16240701 3831 10 := tP 0x110900cf10e14c497516 c126
def v3703 : XF 3703 := xx ee
def v3799 : XF 3799 := xx ee
def v3815 : XF 3815 := xx ee
def v3829 : XF 3829 := xx ee
def s3831 : XF 3831 := fin (sp LW7 v3703 (sp LW5 v3799 (sp LW4 v3815 (sp LW1 v3829 (zz (sm t367 ee))))))
def t368 : X 28360310810 1265 8 := tP (pKz (pKz 0x5c0990 0xdb11935939c3db4d) 0x651659965c7e2822) c110
def t369 : X 29451091968 1265 8 := tP (pKz (pKz 0x31c3d941b4584 0xa24dc55f5a15de62) 0x16dc71f76279f7e1) c77
def t370 : X 443023386 1265 7 := tP (pKz 0x4c0cd11031035 0x49c4d955c59b61b) c28
def t371 : X 28360310784 1265 7 := tP (pKz (pKz 0x3223 0x5f42149c4d956259) 0xb61b6df7227e1862) c28
def c156 : X 453097152 710 7 := xx ee
def t372 : X 11998593035 1265 7 := tP (pKz (pKz 0x60470c91de2582 0x9231e35f3d94134d) 0xe55f66171f7a17e1) c156
def t373 : X 587348160 2278 6 := tP (pKz 0x1881cc2d830 0xe4594d95185dd619) c2
def t374 : X 35987265600 2278 5 := tP (pKz 0x1871cc20c29e2d 0x845e61965e69e723) c34
def c157 : X 38168312000 2278 7 := xx (sm t373 (sm t374 ee))
def t375 : X 20724842515 1265 7 := tP (pKz (pKz 0x604710b1991dc2 0xd831c35845949c4d) 0x859971d79f7e28a3) c157
def c158 : X 385971648 454 7 := xx ee
def t376 : X 27269529625 1265 7 := tP (pKz (pKz (pKz 0x60c7 0x1081de2182923183) 0x6239c4165585a261) 0xe66169b6dc71e7a2) c158
def c159 : X 15208122 3203 7 := xx ee
def t377 : X 28998107163 1265 7 := tP (pKz (pKz 0x505f0 0xe112215e1df2612a) 0x22de49f5df7a17e2) c159
def t378 : X 323747859 1265 6 := tP (pKz (pKz 0x704810b1c82192 0xd335339c4564934d) 0x951859c5d961c65c) c2
def t379 : X 11814043659 1265 6 := tP (pKz (pKz 0x60470ca1de2 0x9231e35f41349e4d) 0xf55f61e66171f7e1) c29
def t380 : X 26850099225 1265 6 := tP (pKz (pKz 0x60 0xc710a1de29231236) 0x241656261e661722) c29
def t381 : X 27269529600 1265 6 := tP (pKz (pKz 0x1981de29231c3 0x6241649855e59861) 0xb6616dc71e7a2862) c29
def c160 : X 29451091995 1265 10 := xx (sm t368 (sm t369 (sm t370 (sm t371 (sm t372 (sm t375 (sm t376 (sm t377 (sm t378 (sm t379 (sm t380 (sm t381 ee))))))))))))
def t382 : X 920346678 3835 10 := tP (pKz (pKz (pKz (pKz 0x1 0x905c0990da11d15a) 0x35239541845b4d85) 0x1e59b5df65b6a16d) 0xe71f76279f7e2862) c160
def v3323 : XF 3323 := xx ee
def v3771 : XF 3771 := xx ee
def v3803 : XF 3803 := xx ee
def v3833 : XF 3833 := xx ee
def s3835 : XF 3835 := fin (sp LW9 v3323 (sp LW6 v3771 (sp LW5 v3803 (sp LW1 v3833 (zz (sm t382 ee))))))
def t383 : X 15978240 3628 8 := tP (pKz (pKz 0x20d2532992 0xda3553973d641445) 0xb51a5595995dc69b) c103
def t384 : X 30072227584 3628 8 := tP (pKz (pKz 0x2092 0x4b3953d141645455) 0x76a1722760821862) c73
def t385 : X 47256357632 3628 8 := tP (pKz (pKz 0x18b20924b3173 0x953d74544a352156) 0x35e06216a0763821) c118
def t386 : X 13847808 2342 7 := tP 0x2142972d6411 c71
def t387 : X 21480162560 2342 5 := tP 0x1e22102d6360454522 c113
def c161 : X 55848422656 2342 8 := xx (sm t386 (sm t387 ee))
def t388 : X 55848422656 3628 8 := tP (pKz 0x21128e2d 0x3974144568238a3) c161
def t389 : X 7456512 3628 7 := tP (pKz 0x20924 0xb3953d1416454557) c71
def t390 : X 13847808 3628 7 := tP 0x20b397416454 c71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c162 : X 64440487680 3628 10 := xx (sm t383 (sm t384 (sm t385 (sm t388 (sm t389 (sm t390 ee))))))
def t391 : X 64440487680 3837 10 := tP 0x0 c162
def v3709 : XF 3709 := xx ee
def v3773 : XF 3773 := xx ee
def v3836 : XF 3836 := xx ee
def s3837 : XF 3837 := fin (sp LW7 v3709 (sp LW6 v3773 (sp LW4 v3821 (sp LW0 v3836 (zz (sm t391 ee))))))
def t392 : X 16240701 3838 10 := tP (pKz (pKz 0x60870c810a1 0x4b1cb3123573953d) 0x74164544d4517557) c155
def v3710 : XF 3710 := xx ee
def v3806 : XF 3806 := xx ee
def s3838 : XF 3838 := fin (sp LW7 v3710 (sp LW5 v3806 (sp LW4 v3822 (sp LW1 v3836 (zz (sm t392 ee))))))
def t393 : X 587345955 469 6 := tP prN69 c112
def t394 : X 637689894 469 6 := tP (pKz (pKz 0x4708a14b1 0xce28d2d135339645) 0x74da5995dd65a69c) c112
def c163 : X 654471207 469 7 := xx (sm t393 (sm t394 ee))
def t395 : X 11451072 2638 7 := tP (pKz (pKz (pKz 0xf04c09114d 0x18f1cc2512cd3153) 0x523973d74534984d) 0x955a5dd61965d69d) c163
def c164 : X 45108341376 2574 7 := xx ee
def t396 : X 45108341376 2638 7 := tP 0x0 c164
def c165 : X 46182173376 2634 7 := xx ee
def t397 : X 46182173376 2638 7 := tP 0x0 c165
def c166 : X 839068850 2183 7 := xx ee
def t398 : X 46182346752 2638 7 := tP prN21 c166
def t399 : X 2929344 2638 6 := tP (pKz (pKz 0x18a1 0xd524b2922d331635) 0x73d949c55d59c5dd) c112
def t400 : X 9320640 2638 6 := tP (pKz (pKz 0x1 0x8a1d72922d331635) 0x945c49d59d65c71d) c112
def t401 : X 11814044352 2638 6 := tP (pKz (pKz 0x18a1d224b29e2 0xde35542145e4954e) 0x155e66171f75e7a1) c31
def t402 : X 45108169344 2638 6 := tP prN71 c31
def c167 : X 46182349504 2638 9 := xx (sm t395 (sm t396 (sm t397 (sm t398 (sm t399 (sm t400 (sm t401 (sm t402 ee))))))))
def t403 : X 46182173419 2651 9 := tP (pKz 0xc04d0c 0xf15118b3114977a3) c167
def t404 : X 46903593664 2651 9 := tP 0x0 c62
def t405 : X 11814044363 603 7 := tP (pKz 0xb04d0c 0xf1911cd24f4977a3) c164
def t406 : X 11998593035 603 7 := tP prN64 c61
def c168 : X 11998593739 603 8 := xx (sm t405 (sm t406 ee))
def t407 : X 11998593739 2651 8 := tP 0x0 c168
def c169 : X 38168312035 215 8 := xx ee
def t408 : X 38177343715 2651 8 := tP (pKz 0x451981dd2d 0x93123574534d77e3) c169
def t409 : X 587348195 471 7 := tP 0x0 c150
def t410 : X 637692326 471 7 := tP 0x218830e61a c150
def c170 : X 654473703 471 8 := xx (sm t409 (sm t410 ee))
def t411 : X 732695275 2651 8 := tP (pKz (pKz 0x450831 0x981dd21b25b2d931) 0x23573954534d769b) c170
def c171 : X 46903590955 2649 8 := xx ee
def t412 : X 46903590955 2651 8 := tP 0x0 c171
def t413 : X 11274987 2651 7 := tP (pKz (pKz 0x4508318c1 0xcd24e2d131235739) 0x54534984d955a5dd) c163
def t414 : X 596379875 2651 7 := tP (pKz 0x451981d 0xd2d93123574534d7) c150
def t415 : X 715655850 2651 7 := tP (pKz (pKz 0x30 0x4519b1dd25b2d931) 0x53574534d555761b) c150
def t416 : X 732695232 2651 7 := tP (pKz (pKz 0x1 0x981dd21b25b2d931) 0x23573954534d769b) c60
def t417 : X 11814044363 2651 7 := tP (pKz 0xb04d0c 0xf1911cd24f4977a3) c164
def t418 : X 11998593035 2651 7 := tP prN64 c61
def t419 : X 11998593728 2651 7 := tP prN65 c61
def t420 : X 38177343680 2651 7 := tP prN66 c1
def t421 : X 45812812416 2651 7 := tP 0x0 c58
def t422 : X 46182170667 2651 7 := tP prN34 c166
def t423 : X 46182173376 2651 7 := tP 0x0 c165
def c172 : X 49085156160 858 7 := xx ee
def t424 : X 46892321515 2651 7 := tP (pKz (pKz (pKz 0x80520d4 0x1551941d720925b2) 0xe149552155d5e361) 0xb65a6a175e7e0823) c172
def t425 : X 9177315 2651 6 := tP (pKz (pKz 0xa0561 0x5919c1d22972d349) 0xd4dc59c5dd65d71d) c112
def t426 : X 11012778 2651 6 := tP (pKz (pKz 0x4a0 0xd61591d525c2972d) 0x34dc55d59c5dd65c) c112
abbrev n3_m : ℕ := prN3
abbrev n3_g : ℕ := (pKz 0x82082082082082 0x820820820820820)
abbrev n3_b : ℕ := (pKz 0x9248e38e38e38e 0x38e38e38a28a2861)
abbrev n3_ln : List (ℕ × ℕ) := [(46182173419,10),(46903593664,10),(11998593739,9),(38177343715,9),(732695275,9),(46903590955,9),(11274987,8),(596379875,8),(715655850,8),(732695232,8),(11814044363,8),(11998593035,8),(11998593728,8),(38177343680,8),(45812812416,8),(46182170667,8),(46182173376,8),(46892321515,8),(9177315,7),(11012778,7)]
abbrev n3_f (k : ℕ) (s : St) : Bool := !noptF 46903593707 8775010889 38128582818 n3_m n3_g k s.ls s.pz s.ws
abbrev n3_k := kidsL 46903593707 n3_m n3_g
abbrev n3_L : List St := ((rootsQ n3_m (mkInpwF 46903593707 8775010889 n3_ln (inpA 2651)) (fun l => reqIn 46903593707 [] l && okRoot n3_m n3_g n3_b 11 l)).map (fun l => (⟨0, Nat.sub n3_b (sumC l), l⟩ : St)))
abbrev n3_I : List W := mkInpwF 46903593707 8775010889 n3_ln (inpA 2651)
abbrev n3_R : List St := [127].map (rootM n3_b n3_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n3_e : n3_L = n3_R := by decide +kernel
abbrev n3_Y1 : List St := (n3_R).flatMap (n3_k 10)
def n3_h2 : (n3_Y1.take 2).all (n3_f 10) = true := by decide +kernel
def n3_h3 : ((n3_Y1.drop 2).take 4).all (n3_f 10) = true := by decide +kernel
def n3_h4 : ((n3_Y1.drop 6).take 3).all (n3_f 10) = true := by decide +kernel
def n3_h5 : ((n3_Y1.drop 9).take 3).all (n3_f 10) = true := by decide +kernel
def n3_h6 : ((n3_Y1.drop 12).take 2).all (n3_f 10) = true := by decide +kernel
def n3_h7 : ((n3_Y1.drop 14).take 4).all (n3_f 10) = true := by decide +kernel
def n3_h8 : ((n3_Y1.drop 18).take 1).all (n3_f 10) = true := by decide +kernel
def n3_h9 : ((n3_Y1.drop 19).take 4).all (n3_f 10) = true := by decide +kernel
def n3_h10 : (n3_Y1.drop 23).all (n3_f 10) = true := by decide +kernel
def n3_h1 : (n3_R).all (n3_f 11) = true := expand_refute _ _ _ _ _ 8 _ (by decide +kernel) (all_first n3_Y1 (n3_f 10) 2 n3_h2 (all_next n3_Y1 (n3_f 10) 2 4 n3_h3 (all_next n3_Y1 (n3_f 10) 6 3 n3_h4 (all_next n3_Y1 (n3_f 10) 9 3 n3_h5 (all_next n3_Y1 (n3_f 10) 12 2 n3_h6 (all_next n3_Y1 (n3_f 10) 14 4 n3_h7 (all_next n3_Y1 (n3_f 10) 18 1 n3_h8 (all_next n3_Y1 (n3_f 10) 19 4 n3_h9 n3_h10))))))))
def n3_h0 : (n3_L).all (n3_f 11) = true := all_of_eq n3_e n3_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n3_c : checkNodeS 8847592269 46903593707 8775010889 38128582818 n3_m n3_g n3_b 11 n3_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n3_u : E 46903593707 2651 11 [] := prove_rootFreeF n3_c (sm t403 (sm t404 (sm t407 (sm t408 (sm t411 (sm t412 (sm t413 (sm t414 (sm t415 (sm t416 (sm t417 (sm t418 (sm t419 (sm t420 (sm t421 (sm t422 (sm t423 (sm t424 (sm t425 (sm t426 ee)))))))))))))))))))) (rootsQ_all n3_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c173 : X 46903593707 2651 11 := fin n3_u
def t427 : X 46903593707 3935 11 := tP 0x0 c173
def v3931 : XF 3931 := xx ee
def s3935 : XF 3935 := fin (sp LW10 v2911 (sp LW8 v3679 (sp LW2 v3931 (zz (sm t427 ee)))))
def t428 : X 14380416 1436 8 := tP 0x0 c119
def t429 : X 852176000 1436 8 := tP 0x0 c47
def t430 : X 886263040 1436 8 := tP 0x0 c73
def t431 : X 906194304 1436 8 := tP 0x0 c45
def t432 : X 920128896 1436 8 := tP 0x0 c75
def t433 : X 13847808 1436 7 := tP 0x0 c71
def c174 : X 920350080 1436 10 := xx (sm t428 (sm t429 (sm t430 (sm t431 (sm t432 (sm t433 ee))))))
def t434 : X 988524160 3951 10 := tP (pKz (pKz 0x1dd2 0x1b25b29c2d935739) 0x53d541645351569b) c174
def v3887 : XF 3887 := xx ee
def v3919 : XF 3919 := xx ee
def v3950 : XF 3950 := xx ee
def s3951 : XF 3951 := fin (sp LW8 v3695 (sp LW6 v3887 (sp LW5 v3919 (sp LW0 v3950 (zz (sm t434 ee))))))
def t435 : X 11451115 3959 10 := tP 0x0 c42
def v3927 : XF 3927 := xx ee
def v3943 : XF 3943 := xx ee
def s3959 : XF 3959 := fin (sp LW10 v2935 (sp LW8 v3703 (sp LW5 v3927 (sp LW4 v3943 (zz (sm t435 ee))))))
def t436 : X 869219520 3963 10 := tP (pKz 0x18b1ca31 0xd35c4194584974d6) c37
def v3451 : XF 3451 := xx ee
def v3707 : XF 3707 := xx ee
def v3962 : XF 3962 := xx ee
def s3963 : XF 3963 := fin (sp LW9 v3451 (sp LW8 v3707 (sp LW5 v3931 (sp LW0 v3962 (zz (sm t436 ee))))))
def t437 : X 869219520 3965 10 := tP (pKz (pKz 0x1911 0xcc28d2d031735241) 0x345649d4d85995dc) c37
def v3453 : XF 3453 := xx ee
def v3933 : XF 3933 := xx ee
def v3964 : XF 3964 := xx ee
def s3965 : XF 3965 := fin (sp LW9 v3453 (sp LW8 v3709 (sp LW5 v3933 (sp LW0 v3964 (zz (sm t437 ee))))))
def t438 : X 12513327 3966 10 := tP 0x450833123573953d4453 c55
def v2942 : XF 2942 := xx ee
def v3934 : XF 3934 := xx ee
def s3966 : XF 3966 := fin (sp LW10 v2942 (sp LW5 v3934 (sp LW4 v3950 (sp LW1 v3964 (zz (sm t438 ee))))))
def t439 : X 13581504 1246 7 := tP (pKz (pKz 0x1881 0xcd21028c2d130e49) 0x94da59c5dd65a69c) c35
def t440 : X 5059776 1246 5 := tP (pKz 0x1881cd21028c30 0xe4994da59c65a69c) c139
def t441 : X 318846144 1246 5 := tP 0x18830e61a c139
def t442 : X 323749056 1246 5 := tP (pKz (pKz 0x1881dc2192582 0x9835839c3d94984d) 0x651655859c61965c) c7
def t443 : X 323825664 1246 5 := tP (pKz (pKz 0x1d22 0x132563123523923d) 0x4134964d851955c) c7
def c175 : X 323826880 1246 7 := xx (sm t440 (sm t441 (sm t442 (sm t443 ee))))
def c176 : X 852176000 1182 7 := xx ee
def t444 : X 596523200 1246 7 := tP (pKz 0x18a1cd28c2d131 0x4964d95985dd61c) c176
def c177 : X 872631552 1302 5 := xx ee
def t445 : X 13048896 1118 5 := tP (pKz 0x18821028c2d 0x130e49a59c5dd69c) c177
def t446 : X 822287424 1118 5 := tP 0x18830e61a c177
def c178 : X 835132480 1118 7 := xx (sm t445 (sm t446 ee))
def t447 : X 835132480 1246 7 := tP 0x0 c178
def t448 : X 852176000 1246 7 := tP 0x0 c176
def t449 : X 855850176 1246 7 := tP 0x18830e61a c35
def t450 : X 851971200 1242 6 := tP 0x0 c112
def t451 : X 855641280 1242 5 := tP 0x18861a c34
def c179 : X 869010624 1242 7 := xx (sm t450 (sm t451 ee))
def t452 : X 869010624 1246 7 := tP 0x0 c179
def t453 : X 869216256 1246 7 := tP (pKz 0x1901cd28c2d 0x131049c4d95985dd) c179
def t454 : X 13315200 1246 6 := tP 0x1cd2102902d1390516 c2
def t455 : X 587348160 1246 6 := tP 0x18830e4d95185dd619 c2
def t456 : X 596520960 1246 6 := tP (pKz 0x1cd28c2d130 0xd4964d95985dd61c) c112
def t457 : X 851971200 1246 6 := tP 0x0 c112
def t458 : X 13578240 1246 5 := tP (pKz (pKz 0x1cd2 0x1028c2d130d35049) 0x94da59c5dd65a69c) c34
def t459 : X 855641280 1246 5 := tP 0x18861a c34
def c180 : X 839068800 1174 5 := xx ee
def t460 : X 9320640 1246 5 := tP (pKz 0x18a1cd28c2d 0x13104994dc5dd65c) c180
abbrev n4_m : ℕ := 0xffffffffffffffff
abbrev n4_g : ℕ := (pKz 0x82082082 0x820820820820820)
abbrev n4_b : ℕ := (pKz 0x9249248e 0x38e38a28a28a28a2)
abbrev n4_ln : List (ℕ × ℕ) := [(13581504,8),(323826880,8),(596523200,8),(835132480,8),(852176000,8),(855850176,8),(869010624,8),(869216256,8),(13315200,7),(587348160,7),(596520960,7),(851971200,7),(13578240,6),(855641280,6),(5059776,6),(9320640,6)]
abbrev n4_f (k : ℕ) (s : St) : Bool := !noptF 869219520 55248960 813970560 n4_m n4_g k s.ls s.pz s.ws
abbrev n4_k := kidsL 869219520 n4_m n4_g
abbrev n4_L : List St := ((rootsQ n4_m (mkInpwF 869219520 55248960 n4_ln (inpA 1246)) (fun l => reqIn 869219520 [] l && okRoot n4_m n4_g n4_b 10 l)).map (fun l => (⟨0, Nat.sub n4_b (sumC l), l⟩ : St)))
abbrev n4_I : List W := mkInpwF 869219520 55248960 n4_ln (inpA 1246)
abbrev n4_R : List St := [119,123,125,126,127].map (rootM n4_b n4_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n4_e : n4_L = n4_R := by decide +kernel
abbrev n4_Y1 : List St := (n4_R).flatMap (n4_k 9)
def n4_h2 : (n4_Y1.take 13).all (n4_f 9) = true := by decide +kernel
def n4_h3 : ((n4_Y1.drop 13).take 29).all (n4_f 9) = true := by decide +kernel
def n4_h4 : ((n4_Y1.drop 42).take 19).all (n4_f 9) = true := by decide +kernel
def n4_h5 : ((n4_Y1.drop 61).take 22).all (n4_f 9) = true := by decide +kernel
def n4_h6 : ((n4_Y1.drop 83).take 21).all (n4_f 9) = true := by decide +kernel
def n4_h7 : ((n4_Y1.drop 104).take 21).all (n4_f 9) = true := by decide +kernel
def n4_h8 : ((n4_Y1.drop 125).take 25).all (n4_f 9) = true := by decide +kernel
def n4_h9 : ((n4_Y1.drop 150).take 10).all (n4_f 9) = true := by decide +kernel
def n4_h10 : ((n4_Y1.drop 160).take 14).all (n4_f 9) = true := by decide +kernel
def n4_h11 : ((n4_Y1.drop 174).take 12).all (n4_f 9) = true := by decide +kernel
def n4_h12 : ((n4_Y1.drop 186).take 21).all (n4_f 9) = true := by decide +kernel
def n4_h13 : (n4_Y1.drop 207).all (n4_f 9) = true := by decide +kernel
def n4_h1 : (n4_R).all (n4_f 10) = true := expand_refute _ _ _ _ _ 7 _ (by decide +kernel) (all_first n4_Y1 (n4_f 9) 13 n4_h2 (all_next n4_Y1 (n4_f 9) 13 29 n4_h3 (all_next n4_Y1 (n4_f 9) 42 19 n4_h4 (all_next n4_Y1 (n4_f 9) 61 22 n4_h5 (all_next n4_Y1 (n4_f 9) 83 21 n4_h6 (all_next n4_Y1 (n4_f 9) 104 21 n4_h7 (all_next n4_Y1 (n4_f 9) 125 25 n4_h8 (all_next n4_Y1 (n4_f 9) 150 10 n4_h9 (all_next n4_Y1 (n4_f 9) 160 14 n4_h10 (all_next n4_Y1 (n4_f 9) 174 12 n4_h11 (all_next n4_Y1 (n4_f 9) 186 21 n4_h12 n4_h13)))))))))))
def n4_h0 : (n4_L).all (n4_f 10) = true := all_of_eq n4_e n4_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n4_c : checkNodeS 8847592269 869219520 55248960 813970560 n4_m n4_g n4_b 10 n4_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n4_u : E 869219520 1246 10 [] := prove_rootFreeF n4_c (sm t439 (sm c175 (sm t444 (sm t447 (sm t448 (sm t449 (sm t452 (sm t453 (sm t454 (sm t455 (sm t456 (sm t457 (sm t458 (sm t459 (sm t440 (sm t460 ee)))))))))))))))) (rootsQ_all n4_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c181 : X 869219520 1246 10 := fin n4_u
def t461 : X 869219520 3231 10 := tP (pKz 0x18b1ca31 0xd35c4194584974d6) c181
def c182 : X 9320675 207 6 := xx ee
def c183 : X 37581109475 199 6 := xx ee
def t462 : X 37581109475 207 6 := tP 0x0 c183
def c184 : X 37590284515 207 8 := xx (sm c182 (sm t462 ee))
def t463 : X 37590284515 2207 8 := tP 0x1104d14c18b4977a3 c184
def c185 : X 3994560 972 6 := xx ee
def t464 : X 29451091968 1768 6 := tP (pKz (pKz 0x1981dc2192 0x5b31e36239f3e14d) 0x651659861c71e7a2) c185
def t465 : X 46903590912 1768 6 := tP 0x0 c136
def c186 : X 64356089856 1768 8 := xx (sm t464 (sm t465 ee))
def t466 : X 38168312035 2207 8 := tP prN14 c186
def t467 : X 38177343715 2207 8 := tP prN22 c186
def t468 : X 38177484835 2207 8 := tP prN72 c184
def c187 : X 53448481856 1118 8 := xx ee
def t469 : X 38177487040 2207 8 := tP (pKz (pKz 0x1 0x8b1ca31d35041945) 0x84974d665c7a37e2) c187
def t470 : X 596523200 2207 7 := tP (pKz 0x18b1ca31d35 0x4194584974d665c) c178
def t471 : X 9320675 2207 6 := tP 0x1104d14c18b497 c182
def t472 : X 587348195 2207 6 := tP (pKz (pKz 0x804914e1881 0xcc2582cf3183983d) 0x94524984d851955d) c185
def t473 : X 596379875 2207 6 := tP (pKz (pKz 0x804914c1881d22 0x182582cd35739d3d) 0x74985195585dd61d) c185
def t474 : X 596520995 2207 6 := tP (pKz 0x130571521991dd2d 0x831735245361965d) c182
def t475 : X 37581109475 2207 6 := tP 0x1104d14c18b7a3 c183
def c188 : X 54526160000 1174 6 := xx ee
def t476 : X 37590141155 2207 6 := tP (pKz (pKz 0xa04d1501 0x911cd2902d04994d) 0xc5dd65c71d7a28a3) c188
def c189 : X 37590282275 205 6 := xx ee
def t477 : X 37590282275 2207 6 := tP 0x1104d14c4977a3 c189
def t478 : X 38168168675 2207 6 := tP (pKz (pKz (pKz 0x12 0x531551971db2e14) 0x954e155d5e361d66) 0x36dd75e7a17e1863) c136
def t479 : X 38168309795 2207 6 := tP (pKz (pKz 0x704a14b1 0xcb31035d41945861) 0xc65c71d7a27e38a3) c188
def c190 : X 56707206400 1302 6 := xx ee
def t480 : X 38168312000 2207 6 := tP (pKz (pKz 0x1881ca2 0xb30e35039d41945) 0x861a65c7a07e2823) c190
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c191 : X 38177487075 2207 10 := xx (sm t463 (sm t466 (sm t467 (sm t468 (sm t469 (sm t470 (sm t471 (sm t472 (sm t473 (sm t474 (sm t475 (sm t476 (sm t477 (sm t478 (sm t479 (sm t480 ee))))))))))))))))
def t481 : X 38177487075 3231 10 := tP 0x0 c191
def t482 : X 9850917 461 6 := tP (pKz (pKz 0x708a1 0x4b1ce28c2d131339) 0x645949c51d5d965d) c112
def t483 : X 10117158 461 6 := tP (pKz (pKz 0x4708a14b1 0xce28d2d135639945) 0xc4d451d59d65d71d) c112
def c192 : X 159783 453 5 := xx ee
def t484 : X 159783 461 5 := tP 0x0 c192
def t485 : X 10383360 461 5 := tP 0x1305209415730d493 c192
def c193 : X 9318435 205 5 := xx ee
def t486 : X 9318435 461 5 := tP 0x0 c193
def c194 : X 838864000 1170 4 := xx ee
def t487 : X 143395 461 4 := tP (pKz 0x704a14b1c 0xc28d2d131935c45d) c194
def c195 : X 10383399 461 8 := xx (sm t482 (sm t483 (sm t484 (sm t485 (sm t486 (sm t487 ee))))))
def t488 : X 596520995 3289 8 := tP 0x5209814c35739d51965d c195
def t489 : X 323825683 3289 7 := tP (pKz 0x604710a1961dc2d 0x31035741d4d85dd) c179
def t490 : X 852172850 3289 7 := tP (pKz (pKz (pKz 0x46 0x10714b1961d72d33) 0x1c35d41c4594d859) 0xe5df61c72379f7e3) c157
def t491 : X 318844947 3281 6 := tP (pKz (pKz 0x704a10b1 0xdc28b2d031335641) 0x74d859c5d861d71d) c112
def t492 : X 587345955 3281 6 := tP (pKz (pKz 0x704a1 0x4b1dd28b2d131335) 0x64574d859d5d861c) c112
def c196 : X 855846963 3281 7 := xx (sm t491 (sm t492 ee))
def t493 : X 855846963 3289 7 := tP 0x0 c196
def c197 : X 869216307 3289 9 := xx (sm t488 (sm t489 (sm t490 (sm t493 ee))))
def t494 : X 13581555 3215 9 := tP prN54 c197
def t495 : X 13578291 3215 8 := tP (pKz 0x1104d09 0x11014c390497516) c195
def t496 : X 37590284515 3215 8 := tP 0x1104d14c18b4977a3 c184
def c198 : X 54539267200 1182 8 := xx ee
def t497 : X 52626398321 3215 8 := tP prN40 c198
def c199 : X 57982283190 3207 8 := xx ee
def t498 : X 54761045235 3215 8 := tP 0x218830e7a0 c199
def t499 : X 212211 3215 7 := tP (pKz (pKz 0x1805911d15e18b1 0xde29f2d131f35d42) 0x346362366375f7e3) c157
def t500 : X 5059795 3215 7 := tP prN63 c196
def t501 : X 13048945 3215 7 := tP (pKz (pKz 0x710d1531 0x991cd2932cd31c35) 0x341345949d5995dc) c176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c200 : X 54774414579 3215 10 := xx (sm t494 (sm t495 (sm t496 (sm t497 (sm t498 (sm t499 (sm t500 (sm t501 ee))))))))
def t502 : X 54774414579 3231 10 := tP 0x0 c200
def t503 : X 41439881638 3223 8 := tP (pKz (pKz (pKz (pKz 0x5209 0x31551d62172d835b) 0x39c45e4954d855d5) 0x9e5e36636a16e176) 0x7a07e08228638a3) c186
def t504 : X 55848419380 3101 7 := tP prN9 c1
def t505 : X 56720834560 3101 7 := tP (pKz (pKz 0x1d72162d435d3 0x9c41745a4da5175d) 0xc69c71d7e38228a3) c1
def c201 : X 56720834612 3101 8 := xx (sm t504 (sm t505 ee))
def t506 : X 56707206452 3223 8 := tP (pKz 0x10521429 0x62d741159771d8a3) c201
def t507 : X 224694 3223 7 := tP (pKz (pKz (pKz 0x4608c 0x11815918b1d921d2) 0x9e2d131e35839f42) 0x346361d65e75f7e3) c157
def t508 : X 906194304 3223 7 := tP 0x1ca20b35c39d41945a c35
def c202 : X 906194358 3223 8 := xx (sm t507 (sm t508 ee))
def t509 : X 57982283190 3223 8 := tP 0x0 c199
def c203 : X 23628177430 1445 6 := xx ee
def t510 : X 905973174 3219 6 := tP (pKz (pKz (pKz 0x4508b 0x11d14d1ce2102932) 0xd44194d451959a65) 0xa69f7207627e2822) c203
def t511 : X 41439725990 3219 6 := tP (pKz (pKz (pKz 0x52093 0x1551d72182db4954) 0xdb55d5e361b65b69) 0xe6de7607a07e3821) c136
def t512 : X 58888031616 3219 6 := tP (pKz 0x1ca20b35c39d41 0x945a65c69d7e2823) c21
def c204 : X 41876093376 2404 5 := xx ee
def t513 : X 23991420310 3219 5 := tP (pKz (pKz (pKz 0x4608b 0x10c18b1e028d2da3) 0x1a35f3a04596606a) 0x71e7a07e28228a3) c204
def t514 : X 56706993460 3219 5 := tP (pKz (pKz 0x8610714c1e02 0x1a28d2da36339d45) 0xa69d71d75e7a07e2) c204
def c205 : X 57982062006 3203 5 := xx ee
def t515 : X 57982062006 3219 5 := tP 0x0 c205
def c206 : X 58888031670 3219 8 := xx (sm t510 (sm t511 (sm t512 (sm t513 (sm t514 (sm t515 ee))))))
def t516 : X 58888031670 3223 8 := tP 0x0 c206
def c207 : X 58888252800 1430 8 := xx ee
def t517 : X 58888252800 3223 8 := tP (pKz 0x1ca20b35 0xc39d41945a7e2823) c207
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c208 : X 58888252854 3223 10 := xx (sm t503 (sm t506 (sm c202 (sm t509 (sm t516 (sm t517 ee))))))
def t518 : X 55616683251 3231 10 := tP 0x218830e61a7a0 c208
def t519 : X 55629843699 3231 10 := tP (pKz (pKz 0x20451881dd2182 0x9c2d935739241645) 0x34974d761a7a07e3) c208
def t520 : X 55630049331 3231 10 := tP (pKz 0x451981dd29c2d931 0x235741645365d7e3) c200
def t521 : X 13581555 3231 9 := tP prN54 c197
def t522 : X 869216307 3231 9 := tP 0x1105711d352418599 c197
def t523 : X 5059795 1183 7 := tP prN63 c196
def t524 : X 323825683 1183 7 := tP (pKz 0x704a10b1cb31135 0xc4194584974d661d) c176
def c209 : X 323826899 1183 8 := xx (sm t523 (sm t524 ee))
def t525 : X 20724843731 1183 8 := tP prN24 c201
def c210 : X 20724921555 1183 9 := xx (sm c209 (sm t525 ee))
def t526 : X 20724921555 3231 9 := tP 0x0 c210
def t527 : X 53448481905 3231 9 := tP (pKz (pKz 0x451 0x981dd29c2dd31235) 0x74164574d765d7e3) c210
def t528 : X 13578291 3231 8 := tP (pKz 0x1104d09 0x11014c390497516) c195
def t529 : X 323826899 3231 8 := tP 0x0 c209
def t530 : X 835132529 3231 8 := tP (pKz 0x451981dd29c2dd31 0x23574164574d765d) c209
def t531 : X 20724843731 3231 8 := tP prN24 c201
def t532 : X 20724920339 3231 8 := tP (pKz (pKz 0x704a1 0xb1cb31135c41945) 0x84974d661d7a37e2) c198
def t533 : X 20724921536 3231 8 := tP (pKz (pKz 0x1 0x8b1ca31135c41945) 0x84974d661d7a37e2) c198
def t534 : X 37590284515 3231 8 := tP 0x1104d14c18b4977a3 c184
def t535 : X 38168312035 3231 8 := tP prN14 c186
def t536 : X 38177343715 3231 8 := tP prN22 c186
def t537 : X 38177484835 3231 8 := tP prN72 c184
def t538 : X 38177487040 3231 8 := tP (pKz (pKz 0x1 0x8b1ca31d35041945) 0x84974d665c7a37e2) c187
def t539 : X 52626398321 3231 8 := tP prN40 c198
def t540 : X 53435636849 3231 8 := tP (pKz (pKz 0x21051 0x8e2942d631739741) 0x151761a71d7a08a3) c201
def t541 : X 53448481856 3231 8 := tP (pKz (pKz (pKz 0x1871dc 0x29d2d830d35d4184) 0x5c4934d859c5dd61) 0x965c71d79f7e28a3) c198
abbrev n5_m : ℕ := (pKz (pKz (pKz 0x7f 0xffffffffffffffff) 0xffffffffffffffff) 0xffffffffffffffff)
abbrev n5_g : ℕ := prN32
abbrev n5_b : ℕ := (pKz (pKz 0x8e38 0xe38e38e38e38e38e) 0x38a28a2861861861)
abbrev n5_ln : List (ℕ × ℕ) := [(869219520,11),(38177487075,11),(54774414579,11),(55616683251,11),(55629843699,11),(55630049331,11),(13581555,10),(869216307,10),(20724921555,10),(53448481905,10),(13578291,9),(323826899,9),(835132529,9),(20724843731,9),(20724920339,9),(20724921536,9),(37590284515,9),(38168312035,9),(38177343715,9),(38177484835,9),(38177487040,9),(52626398321,9),(53435636849,9),(53448481856,9)]
abbrev n5_f (k : ℕ) (s : St) : Bool := !noptF 55630052595 55248961 55574803634 n5_m n5_g k s.ls s.pz s.ws
abbrev n5_k := kidsL 55630052595 n5_m n5_g
abbrev n5_L : List St := ((rootsQ n5_m (mkInpwF 55630052595 55248961 n5_ln (inpA 3231)) (fun l => reqIn 55630052595 [] l && okRoot n5_m n5_g n5_b 12 l)).map (fun l => (⟨0, Nat.sub n5_b (sumC l), l⟩ : St)))
abbrev n5_I : List W := mkInpwF 55630052595 55248961 n5_ln (inpA 3231)
abbrev n5_R : List St := [255].map (rootM n5_b n5_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n5_e : n5_L = n5_R := by decide +kernel
abbrev n5_Y1 : List St := (n5_R).flatMap (n5_k 11)
def n5_h2 : (n5_Y1.take 4).all (n5_f 11) = true := by decide +kernel
def n5_h3 : (n5_Y1.drop 4).all (n5_f 11) = true := by decide +kernel
def n5_h1 : (n5_R).all (n5_f 12) = true := expand_refute _ _ _ _ _ 9 _ (by decide +kernel) (all_first n5_Y1 (n5_f 11) 4 n5_h2 n5_h3)
def n5_h0 : (n5_L).all (n5_f 12) = true := all_of_eq n5_e n5_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n5_c : checkNodeS 8847592269 55630052595 55248961 55574803634 n5_m n5_g n5_b 12 n5_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n5_u : E 55630052595 3231 12 [] := prove_rootFreeF n5_c (sm t461 (sm t481 (sm t502 (sm t518 (sm t519 (sm t520 (sm t521 (sm t522 (sm t526 (sm t527 (sm t528 (sm t529 (sm t530 (sm t531 (sm t532 (sm t533 (sm t534 (sm t535 (sm t536 (sm t537 (sm t538 (sm t539 (sm t540 (sm t541 ee)))))))))))))))))))))))) (rootsQ_all n5_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c211 : X 55630052595 3231 12 := fin n5_u
def t542 : X 55630052595 3999 12 := tP 0x0 c211
def v3487 : XF 3487 := xx ee
def s3999 : XF 3999 := fin (sp LW9 v3487 (sp LW8 v3743 (zz (sm t542 ee))))
def t543 : X 869219520 4015 10 := tP (pKz (pKz 0x1991 0xdc29d2d831c35d41) 0x845949d4d85995dc) c49
def v3759 : XF 3759 := xx ee
def v3983 : XF 3983 := xx ee
def v4014 : XF 4014 := xx ee
def s4015 : XF 4015 := fin (sp LW9 v3503 (sp LW8 v3759 (sp LW5 v3983 (sp LW0 v4014 (zz (sm t543 ee))))))
def t544 : X 869219520 4023 10 := tP (pKz 0x1901cd28 0xc2d149c4d95985dd) c37
def v3767 : XF 3767 := xx ee
def v3991 : XF 3991 := xx ee
def v4022 : XF 4022 := xx ee
def s4023 : XF 4023 := fin (sp LW9 v3511 (sp LW8 v3767 (sp LW5 v3991 (sp LW0 v4022 (zz (sm t544 ee))))))
def t545 : X 869219520 4027 10 := tP (pKz 0x1961d729 0x22d331c35d418459) c37
def v3995 : XF 3995 := xx ee
def v4026 : XF 4026 := xx ee
def s4027 : XF 4027 := fin (sp LW9 v3515 (sp LW8 v3771 (sp LW5 v3995 (sp LW0 v4026 (zz (sm t545 ee))))))
def t546 : X 869219520 4029 10 := tP (pKz 0x18b1ca31 0xd35c4194584974d6) c49
def v3997 : XF 3997 := xx ee
def v4028 : XF 4028 := xx ee
def s4029 : XF 4029 := fin (sp LW9 v3517 (sp LW8 v3773 (sp LW5 v3997 (sp LW0 v4028 (zz (sm t546 ee))))))
def t547 : X 835132480 3118 8 := tP prN10 c47
def t548 : X 53448478720 3118 8 := tP prN67 c68
def c212 : X 53448481856 3118 9 := xx (sm t547 (sm t548 ee))
def t549 : X 53448481856 3630 9 := tP 0x0 c212
def t550 : X 835132480 3598 8 := tP prN10 c47
def t551 : X 835129344 3596 7 := tP (pKz (pKz 0x1 0xdc29d2d831c41d45) 0x84934dd5985dc619) c39
def t552 : X 426086400 3596 6 := tP prN17 c46
def c213 : X 971476992 3596 8 := xx (sm t551 (sm t552 ee))
def t553 : X 971476992 3598 8 := tP 0x0 c213
def c214 : X 971480640 3598 9 := xx (sm t550 (sm t553 ee))
def t554 : X 971480640 3630 9 := tP 0x0 c214
def t555 : X 971476992 3628 8 := tP 0x0 c213
def t556 : X 27269632000 3628 8 := tP prN28 c89
def c215 : X 62174760960 3628 9 := xx (sm t555 (sm t556 ee))
def t557 : X 62174760960 3630 9 := tP 0x0 c215
def t558 : X 835132480 3630 8 := tP prN10 c47
def t559 : X 971476992 3630 8 := tP 0x0 c213
def t560 : X 27269632000 3630 8 := tP prN28 c89
def t561 : X 53448478720 3630 8 := tP prN67 c68
def c216 : X 56720624896 1336 7 := xx ee
def t562 : X 44722196480 2606 7 := tP prN12 c216
def c217 : X 35995916352 2094 6 := xx ee
def t563 : X 35995916352 2606 6 := tP 0x0 c217
def c218 : X 44722199104 2606 8 := xx (sm t562 (sm t563 ee))
def t564 : X 44722199104 3630 8 := tP 0x0 c218
def c219 : X 374957440 1438 6 := xx ee
def t565 : X 1022365440 3866 6 := tP (pKz (pKz 0x1dd20b25d2972cd3 0x5c3974164da51c55) 0x759c5dc65b69d6dd) c219
def c220 : X 732695232 730 6 := xx ee
def t566 : X 30541874944 3866 6 := tP (pKz (pKz (pKz 0x1891d5209 0x25b2952e14954d65) 0x2155c59c5e261b66) 0x169c6dc722760822) c220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c221 : X 65446874880 3866 8 := xx (sm t565 (sm t566 ee))
def t567 : X 61218463296 3630 8 := tP (pKz (pKz (pKz 0x18820f295 0x2e13143da41b45c4) 0x9d51b5e269c6e172) 0x27637a08218628a3) c221
def c222 : X 956538432 3590 7 := xx ee
def t568 : X 956538432 3622 7 := tP 0x0 c222
def c223 : X 53435636800 3110 7 := xx ee
def t569 : X 53435636800 3622 7 := tP 0x0 c223
def c224 : X 62159822400 3622 8 := xx (sm t568 (sm t569 ee))
def t570 : X 62159822400 3630 8 := tP 0x0 c224
def c225 : X 53448281152 3114 6 := xx ee
def t571 : X 53448281152 3626 6 := tP 0x0 c225
def t572 : X 62174527488 3626 6 := tP (pKz 0x19b29 0x52e149c55b5e275e) c225
def c226 : X 62174531136 3626 8 := xx (sm t571 (sm t572 ee))
def t573 : X 62174531136 3630 8 := tP 0x0 c226
def t574 : X 835129344 3630 7 := tP (pKz (pKz 0x1 0xdc29d2d831c41d45) 0x84934dd5985dc619) c39
def t575 : X 956538432 3630 7 := tP 0x0 c222
def t576 : X 44722196480 3630 7 := tP prN12 c216
def t577 : X 53435636800 3630 7 := tP 0x0 c223
def t578 : X 426086400 3630 6 := tP prN17 c46
abbrev n6_m : ℕ := prN3
abbrev n6_g : ℕ := (pKz 0x82082082 0x820820820820820)
abbrev n6_b : ℕ := (pKz 0x9238e38e 0x28a28a28a28a1861)
abbrev n6_ln : List (ℕ × ℕ) := [(53448481856,10),(971480640,10),(62174760960,10),(835132480,9),(971476992,9),(27269632000,9),(53448478720,9),(44722199104,9),(61218463296,9),(62159822400,9),(62174531136,9),(835129344,8),(956538432,8),(44722196480,8),(53435636800,8),(426086400,7)]
abbrev n6_f (k : ℕ) (s : St) : Bool := !noptF 62174764608 8745355840 53429408768 n6_m n6_g k s.ls s.pz s.ws
abbrev n6_k := kidsL 62174764608 n6_m n6_g
abbrev n6_L : List St := ((rootsQ n6_m (mkInpwF 62174764608 8745355840 n6_ln (inpA 3630)) (fun l => reqIn 62174764608 [] l && okRoot n6_m n6_g n6_b 11 l)).map (fun l => (⟨0, Nat.sub n6_b (sumC l), l⟩ : St)))
abbrev n6_I : List W := mkInpwF 62174764608 8745355840 n6_ln (inpA 3630)
abbrev n6_R : List St := [127].map (rootM n6_b n6_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n6_e : n6_L = n6_R := by decide +kernel
abbrev n6_Y1 : List St := (n6_R).flatMap (n6_k 10)
def n6_h2 : (n6_Y1.take 2).all (n6_f 10) = true := by decide +kernel
def n6_h3 : ((n6_Y1.drop 2).take 3).all (n6_f 10) = true := by decide +kernel
def n6_h4 : ((n6_Y1.drop 5).take 6).all (n6_f 10) = true := by decide +kernel
def n6_h5 : ((n6_Y1.drop 11).take 7).all (n6_f 10) = true := by decide +kernel
def n6_h6 : (n6_Y1.drop 18).all (n6_f 10) = true := by decide +kernel
def n6_h1 : (n6_R).all (n6_f 11) = true := expand_refute _ _ _ _ _ 8 _ (by decide +kernel) (all_first n6_Y1 (n6_f 10) 2 n6_h2 (all_next n6_Y1 (n6_f 10) 2 3 n6_h3 (all_next n6_Y1 (n6_f 10) 5 6 n6_h4 (all_next n6_Y1 (n6_f 10) 11 7 n6_h5 n6_h6))))
def n6_h0 : (n6_L).all (n6_f 11) = true := all_of_eq n6_e n6_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n6_c : checkNodeS 8847592269 62174764608 8745355840 53429408768 n6_m n6_g n6_b 11 n6_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n6_u : E 62174764608 3630 11 [] := prove_rootFreeF n6_c (sm t549 (sm t554 (sm t557 (sm t558 (sm t559 (sm t560 (sm t561 (sm t564 (sm t567 (sm t570 (sm t573 (sm t574 (sm t575 (sm t576 (sm t577 (sm t578 ee)))))))))))))))) (rootsQ_all n6_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c227 : X 62174764608 3630 11 := fin n6_u
def t579 : X 61218463353 4030 11 := tP 0x180db11c15d c227
def v3774 : XF 3774 := xx ee
def v3902 : XF 3902 := xx ee
def s4030 : XF 4030 := fin (sp LW8 v3774 (sp LW7 v3902 (sp LW4 v4014 (zz (sm t579 ee)))))
def t580 : X 11448363 2637 8 := tP (pKz 0x4508331 0x23573953d5453515) c195
def t581 : X 46182170667 2637 7 := tP prN34 c166
def t582 : X 46182346752 2637 7 := tP prN21 c166
def t583 : X 2928651 2637 6 := tP (pKz (pKz 0x704a0cb1 0xd52922d33163573d) 0x949c55d59d5dc71d) c112
def t584 : X 11182122 2637 6 := tP (pKz (pKz 0x470ca14b1 0xd52972d33563d945) 0xc4d955d59c5dc65c) c112
def t585 : X 11814043659 2637 6 := tP (pKz (pKz 0x704a0cb1d22 0x9e2d235542145249) 0x54e166171f75e7a1) c31
def t586 : X 45108338688 2637 6 := tP prN60 c31
def t587 : X 37590282275 2637 6 := tP 0x453123574537e3 c189
def c228 : X 46182346795 2637 9 := xx (sm t580 (sm t581 (sm t582 (sm t583 (sm t584 (sm t585 (sm t586 (sm t587 ee))))))))
def c229 : XT prN43 299067172605952 332 5 := xx ee
def t588 : XT prN43 299067172605952 348 5 := tP 0x0 c229
def t589 : XT prN43 299067776319488 348 5 := tP 0x22c2f0 c114
def c230 : XT prN43 299067783663616 340 5 := xx ee
def t590 : XT prN43 299067783663616 348 5 := tP 0x0 c230
def t591 : XT prN43 299067172339712 348 4 := tP (pKz 0x21129 0x72f041446c52cb30) c117
def t592 : XT prN43 299067766882304 348 4 := tP (pKz 0x21129 0xd2f041a46c6acb30) c117
def c231 : XT prN8 281475539144704 92 4 := xx ee
def t593 : XT prN43 281475539144704 348 4 := tP 0x0 c231
def c232 : XT prN43 299067793211392 344 4 := xx ee
def t594 : XT prN43 299067793211392 348 4 := tP 0x0 c232
def c233 : XT prN8 281475530493952 84 3 := xx ee
def t595 : XT prN43 281475530493952 348 3 := tP 0x0 c233
def c234 : XT prN8 281475539009536 88 3 := xx ee
def t596 : XT prN43 281475539009536 348 3 := tP 0x0 c234
def c235 : X 613419264 280 2 := xx ee
def t597 : XT prN43 299067776172032 348 2 := tP 0x22c2f0 c235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c236 : XT prN43 299067793362944 348 8 := xx (sm t588 (sm t589 (sm t590 (sm t591 (sm t592 (sm t593 (sm t594 (sm t595 (sm t596 (sm t597 ee))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x2047 : E prN15 2047 14 [prN30,prN20,prN38,prN48,prN44,prN57,prN58,prN59,prN45,prN46,prN47] := extRoot 2047 6 14 prN15 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,1116964193296] (fun w : ℕ => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 8726282760 then 558482096648 else if w = 17452565520 then 1116964193296 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(3436812700800,1099545184256,7),(2405181829155,137439084545,7),(2405181831360,206158563392,7),(2405191004160,68720132096,7),(2611350079872,2336463784192,7),(2611350077478,2199024828420,7),(2680069976103,274879610885,9),(3710866124160,5966080,9),(2474531770368,2473986228224,8)]) (by decide +kernel) (bc (tV (pKz (pKz 0x280651691e82a52 0xe932536846949c4d) 0x95dd665728769968) c50) (bc (tV 0x2506416930d4a44e55e9 c50) (bc (tV (pKz (pKz 0x1 0x901d22d330d41145) 0x64d6625664729925) c28) (bc (tV 0x24065169 c50) (bc (tV (pKz (pKz 0x1 0xca2252a62e93a642) 0x54694e65265a69a9) c71) (bc (tV (pKz 0x4708a14b1e62a52e 0x94d4516665726769) c39) (bc (tV (pKz (pKz 0x450833 0x1235738f3d445351) 0x57a47e98668e5969) c228) (bc (tV 0x7e58268a88e9 c17) (bc (tV 0x9aca70 c236) ball_nil))))))))))
def v1023 : XF 1023 := xx ee
def v1535 : XF 1535 := xx ee
def v1791 : XF 1791 := xx ee
def v1919 : XF 1919 := xx ee
def v1983 : XF 1983 := xx ee
def s2047 : XF 2047 := fin (sp LW10 v1023 (sp LW9 v1535 (sp LW8 v1791 (sp LW7 v1919 (sp LW6 v1983 (sp LW5 s2015 (sp LW4 s2031 (sp LW3 s2039 (sp LW2 s2043 (sp LW1 s2045 (sp LW0 s2046 x2047)))))))))))
def t598 : X 294669440070848 2270 8 := tP (pKz (pKz (pKz 0x18b1cc 0x28d2d03113524134) 0x564974d85995dc61) 0xd65d71d7ea8ab8f0) c198
def t599 : X 426611346709568 2270 8 := tP (pKz (pKz 0x1871 0xd22972d630d41149) 0x361971d7ea8af8f0) c198
def t600 : X 431009410264192 2270 8 := tP (pKz (pKz 0x1931 0xd32972d630d41149) 0x361971d7ab8af8f0) c187
def t601 : X 435406618180800 2270 8 := tP (pKz (pKz (pKz 0x1881cc21128d2d0 0x30e3523974134564) 0x994da59c5dd65c71) 0xd7ea82f8ab8f0aef) c207
def t602 : X 435407473815552 2270 8 := tP (pKz (pKz (pKz 0x1d2 0x2132972d63123523) 0x924114934d761a65) 0xa71d7ea82b8af8f0) c207
def t603 : X 294669440069632 2270 7 := tP (pKz (pKz 0x1d22132d63123 0x523924134534964d) 0x85195dc7ea82b8f0) c1
def t604 : X 426610524625984 2270 7 := tP (pKz (pKz 0x1871cc2112912d03 0xd35239741745649) 0x35175977ea82f8f0) c1
def c237 : X 435407191947456 2262 6 := xx ee
def t605 : X 435407191947456 2270 6 := tP 0x0 c237
def t606 : X 435407200979136 2270 6 := tP (pKz 0x1981dd2d 0x93123574534d7aef) c237
def c238 : X 435407201122496 2270 7 := xx (sm t605 (sm t606 ee))
def c239 : X 435407460449472 2262 7 := xx ee
def t607 : X 435407460449472 2270 7 := tP 0x0 c239
def t608 : X 435407473609920 2270 7 := tP (pKz 0x1981dd29c2d931 0x23574164534d7aef) c239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c240 : X 435407473818816 2270 10 := xx (sm t598 (sm t599 (sm t600 (sm t601 (sm t602 (sm t603 (sm t604 (sm c238 (sm t607 (sm t608 ee))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x3071 : E prN15 3071 14 [prN30,prN20,prN38,prN48,prN44,prN57,prN58,prN59,prN45,prN46,prN31] := extRoot 3071 6 14 prN15 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,1134416758816] (fun w : ℕ => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 8726282760 then 558482096648 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2817498648601,2267742830601,7),(3368089288704,1099532599296,7),(2844348645376,77313605632,7),(2817505202176,618479583232,7),(2844342091801,2207613190153,7),(2405181763603,137439019009,7),(3505562533056,55248960,10),(2748793753144,2748783266312,8)]) (by decide +kernel) (bc (tV (pKz (pKz 0x80 0xca10b2242a72e930) 0xe3d14115245a75e9) c71) (bc (tV (pKz (pKz 0x280641693 0x1735245649d4d85a) 0x85dc624729769929) c50) (bc (tV (pKz (pKz 0x240671693123554 0x5649e4e15645a75e) 0x27a98698a49279e9) c50) (bc (tV (pKz 0x3123553d 0x54164d5624667729) c28) (bc (tV (pKz (pKz 0x70ca10b1e72a42 0xe94e45a75e966171) 0xe7627a48678a9927) c39) (bc (tV (pKz 0x2506410516 0x930d4114a44e55e9) c50) (bc (tV 0x92a96ba2fa70 c240) (bc (tV (pKz (pKz (pKz 0xcc 0x10e1512522942d83) 0x1739545649651755) 0xa59d5da69d9eca70) c236) ball_nil)))))))))
def v2559 : XF 2559 := xx ee
def v2815 : XF 2815 := xx ee
def v2943 : XF 2943 := xx ee
def v3007 : XF 3007 := xx ee
def s3071 : XF 3071 := fin (sp LW11 v1023 (sp LW9 v2559 (sp LW8 v2815 (sp LW7 v2943 (sp LW6 v3007 (sp LW5 s3039 (sp LW4 s3055 (sp LW3 s3063 (sp LW2 s3067 (sp LW1 s3069 (sp LW0 s3070 x3071)))))))))))
def t609 : X 323825664 1676 6 := tP 0x1cc2922d84134595dc c46
def t610 : X 426086400 1676 6 := tP prN17 c46
def c241 : X 460173312 1676 8 := xx (sm t609 (sm t610 ee))
def t611 : XT 378240847547213 307863259504654 1421 7 := tP (pKz (pKz (pKz 0x480890ca 0x21426c28e2ec36c3) 0x953f04304554f051) 0x555a6b06eb72c770) c107
def t612 : XT 378240847547213 360639820832794 1421 7 := tP (pKz (pKz (pKz 0x480c910a 0x21626e2d03503953) 0xf042e4704d557059) 0xa6b06eb73076ebb0) c107
def c242 : X 183084 773 5 := xx ee
def t613 : XT 369444754525005 369435914272796 1293 5 := tP (pKz (pKz 0x960d41051 0x5522e26c2f03953d) 0x645452e56c5b0bb0) c242
def t614 : XT 369444754525005 369435914387456 1293 5 := tP (pKz (pKz 0x940d61 0x5522c26e2f03d041) 0x44545165acb2ebb0) c242
def c243 : XT 369444754525005 369435914387484 1293 7 := xx (sm t613 (sm t614 ee))
def t615 : XT 378240847547213 369435914387484 1421 7 := tP 0x0 c243
def c244 : X 755161920 852 6 := xx ee
def t616 : XT 378240847547213 378232007819294 1421 6 := tP (pKz (pKz (pKz 0x460880c910b1ab 0x22e26c2f032b3b03) 0xee46c4eb53056e5a) 0xc62b6ac6f076ebb0) c244
def c245 : XT 378240847547213 378232007942174 1421 9 := xx (sm t611 (sm t612 (sm t615 (sm t616 ee))))
def c246 : XT 8804940614477 290271069735594 2179 6 := xx ee
def t617 : XT 8804940614477 290271069735594 2195 6 := tP 0x0 c246
def t618 : XT 8804940614477 290271237505674 2195 5 := tP (pKz 0x520d31d52564d 0x95ab61965b6eb730) c53
def c247 : XT 8804940614477 290271774375978 2193 5 := xx ee
def t619 : XT 8804940614477 290271774375978 2195 5 := tP 0x0 c247
def c248 : XT 8804940614477 290271774378624 2194 5 := xx ee
def t620 : XT 8804940614477 290271774378624 2195 5 := tP 0x0 c248
def c249 : XT 8804940614477 290271774378666 2195 8 := xx (sm t617 (sm t618 (sm t619 (sm t620 ee))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x3583 : E prN15 3583 14 [prN30,prN20,prN38,prN48,prN44,prN57,prN58,prN59,prN45,prN47,prN31] := extRoot 3583 6 14 prN15 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,567208379408,1134416758816] (fun w : ℕ => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2886661046272,2748951560192,7),(2611343785998,2336463781900,7),(3023664431104,2473906503680,7),(2886661152768,2199195844608,8),(3161103917086,3161101795340,9),(2337166854826,137606728200,8),(2775622717465,558345846793,8),(2504435810304,283669266432,8),(3161103917086,5865484,9)]) (by decide +kernel) (bc (tV (pKz (pKz 0x2272a52e939c4 0x1945b4e75165655a) 0x75e56696dc729969) c71) (bc (tV (pKz (pKz 0x4808a0cb2252a62 0xe93a54264694e552) 0x55665a55e69699a9) c71) (bc (tV (pKz 0x2262a72e93e 0x64665675e79a99e9) c71) (bc (tV 0x3253d94134a755c629 c241) (bc (tV 0x96b9ac9eea70 c245) (bc (tV 0x96ba70 c249) (bc (tV (pKz (pKz (pKz 0x1 0x620e110515e1de2) 0x612e231e3e142266) 0x26e175e7a29eba70) c249) (bc (tV (pKz (pKz (pKz 0x60 0xe11621ce24f2d03) 0xa03e142265a6a072) 0x17618228629aba70) c249) (bc (tV (pKz 0x470880ca10b28b3d 0x15577e58268a78e9) c17) ball_nil))))))))))
def v3327 : XF 3327 := xx ee
def v3455 : XF 3455 := xx ee
def v3519 : XF 3519 := xx ee
def s3583 : XF 3583 := fin (sp LW11 v1535 (sp LW10 v2559 (sp LW8 v3327 (sp LW7 v3455 (sp LW6 v3519 (sp LW5 s3551 (sp LW4 s3567 (sp LW3 s3575 (sp LW2 s3579 (sp LW1 s3581 (sp LW0 s3582 x3583)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x3839 : E prN15 3839 14 [prN30,prN20,prN38,prN48,prN44,prN57,prN58,prN59,prN46,prN47,prN31] := extRoot 3839 6 14 prN15 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,283604189704,567208379408,1134416758816] (fun w : ℕ => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 8726282760 then 283604189704 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(3620668964864,1108102610944,7),(3024126853120,2748980494336,7),(3574162522112,1374591909888,7),(3053721862144,2207613288448,7),(2521157517312,2482492309504,8),(2748792704308,549761059076,8),(3849176960256,72550656,9)]) (by decide +kernel) (bc (tV (pKz (pKz 0x280661693173 0x554544a34e152856) 0x65e08298698e69a8) c50) (bc (tV (pKz (pKz 0x2272a62e93 0x9c3e741b45a51b5a) 0x75dc6a66e97269a9) c71) (bc (tV (pKz (pKz 0x3173 0x5541449d4db51759) 0xa62866669d7299a8) c28) (bc (tV (pKz (pKz (pKz 0x1e6 0x2a72e93a63e74294) 0xe75a95e666172276) 0x8278698a69a99e9) c39) (bc (tV (pKz (pKz 0x3173953d74 0x544a35215635e062) 0x16a07638219aca70) c236) (bc (tV (pKz (pKz 0x440 0x840c41ca20a24a51) 0x959b5dd65b9eba70) c249) (bc (tV (pKz 0x9a11c15 0xd8298a78e89e9a29) c129) ball_nil))))))))
def v3711 : XF 3711 := xx ee
def v3775 : XF 3775 := xx ee
def s3839 : XF 3839 := fin (sp LW11 v1791 (sp LW10 v2815 (sp LW9 v3327 (sp LW7 v3711 (sp LW6 v3775 (sp LW5 s3807 (sp LW4 s3823 (sp LW3 s3831 (sp LW2 s3835 (sp LW1 s3837 (sp LW0 s3838 x3839)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x3967 : E prN15 3967 14 [prN30,prN20,prN38,prN48,prN44,prN57,prN58,prN45,prN46,prN47,prN31] := extRoot 3967 6 14 prN15 [63,4032,258048,16515072,1056964608,67645734912,69810262081,141802094852,283604189704,567208379408,1134416758816] (fun w : ℕ => if w = 1090785345 then 69810262081 else if w = 4363141380 then 141802094852 else if w = 8726282760 then 283604189704 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(3618520956928,1108102086656,7),(3849129561216,549789370368,7),(3574128443392,1374557831168,7),(3367263678464,68720132096,7),(3574117436032,3298702658048,7),(3618509949568,2207613192704,7),(3917879393472,55248960,10),(2473904091147,2473901719561,8)]) (by decide +kernel) (bc (tV (pKz (pKz 0x280661693173 0x554534a34e15685d) 0xf7e68698e69a8a29) c50) (bc (tV (pKz (pKz 0x270681691e72a82 0xe931c35d4594a84e) 0x95e765c71d9e8a29) c50) (bc (tV (pKz 0x31735541349d4d 0xb557599628666729) c28) (bc (tV 0x24068169312357453 c50) (bc (tV (pKz (pKz 0x1c822824a2 0xa62e939d41b45952) 0x95a65e865d9a9a29) c71) (bc (tV (pKz (pKz 0x1e624a2a82e94 0xe85a95e666172375) 0xf7e88698e69a9a29) c39) (bc (tV (pKz (pKz 0x18b1ca3 0x1d35c4194584974d) 0x692a9eba2fa70aaf) c240) (bc (tV (pKz (pKz 0xe0510d43123 0x573953d84534da51) 0x855d61d69d9aca70) c236) ball_nil)))))))))
def v3903 : XF 3903 := xx ee
def s3967 : XF 3967 := fin (sp LW11 v1919 (sp LW10 v2943 (sp LW9 v3455 (sp LW8 v3711 (sp LW6 v3903 (sp LW5 s3935 (sp LW4 s3951 (sp LW3 s3959 (sp LW2 s3963 (sp LW1 s3965 (sp LW0 s3966 x3967)))))))))))
def c250 : XT 149542428969805 149533581520931 2181 5 := xx ee
def t621 : XT 149542428969805 149533581520931 2189 5 := tP 0x0 c250
def t622 : XT 149542428969805 149533590552611 2189 5 := tP 0x453123574534d7aef c250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c251 : XT 149542428969805 149533590695971 2189 8 := xx (sm t621 (sm t622 ee))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4031 : E prN15 4031 14 [prN30,prN20,prN38,prN48,prN44,prN57,prN59,prN45,prN46,prN47,prN31] := extRoot 4031 6 14 prN15 [63,4032,258048,16515072,1056964608,67645734912,70901047426,141802094852,283604189704,567208379408,1134416758816] (fun w : ℕ => if w = 2181570690 then 70901047426 else if w = 4363141380 then 141802094852 else if w = 8726282760 then 283604189704 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(3367263535139,1099512152065,7),(2817498624019,68719542273,7),(2817817313299,618525622273,7),(3848303742976,2199027646464,7),(2817822294016,2748834119680,7),(2817503604736,2199028039680,7),(3917865815232,549806147648,8),(3848290901056,2748779268160,7),(1168240422947,1168231759873,8),(3917879390259,55246849,10)]) (by decide +kernel) (bc (tV (pKz 0x2806416932 0x9364468497929a29) c50) (bc (tV (pKz (pKz 0x240671 0x516932736941146) 0x44a94e45e79299e9) c50) (bc (tV (pKz (pKz 0xc0 0x4d11031049c4d959) 0x86276647299299e9) c28) (bc (tV (pKz (pKz 0x1e72a82e93274 0x284694934e85a95e) 0x76697277689e9a29) c39) (bc (tV (pKz (pKz 0x2272a42e939c4 0x194584a74e45165a) 0x45e762965c9299e9) c71) (bc (tV (pKz (pKz 0x1e72a42 0xe93273644294974d) 0x66697247679299e9) c39) (bc (tV (pKz (pKz (pKz (pKz 0x2 0x70641291681a71e4) 0x2a92e83293644274) 0x6849c4d95985dd62) 0x9664727768927a29) c78) (bc (tV (pKz (pKz 0x1882272 0xa82e930e3a842946) 0x75295a75e89e9a29) c71) (bc (tV 0x92ba2f c251) (bc (tV (pKz (pKz 0x451981dd29c2d93 0x1235741645365d7a) 0x97e88a78e49299e8) c200) ball_nil)))))))))))
def s4031 : XF 4031 := fin (sp LW11 v1983 (sp LW10 v3007 (sp LW9 v3519 (sp LW8 v3775 (sp LW7 v3903 (sp LW5 s3999 (sp LW4 s4015 (sp LW3 s4023 (sp LW2 s4027 (sp LW1 s4029 (sp LW0 s4030 x4031)))))))))))
def t623 : X 45108341376 3598 7 := tP 0x0 c164
def t624 : X 62292467712 3598 7 := tP 0x0 c63
def t625 : X 45108169344 3598 6 := tP prN71 c31
def t626 : X 45108338688 3598 6 := tP prN60 c31
def c252 : X 920346624 1436 6 := xx ee
def t627 : X 15445632 3598 6 := tP (pKz (pKz 0x1ce2542992 0xda3553973dc41645) 0x34dc51c55d5dd65c) c252
def c253 : X 56720834560 1308 6 := xx ee
def t628 : X 53700406400 3598 6 := tP (pKz (pKz 0x1ce2942 0xda35c3974164534d) 0xd51d5dc71d7e0823) c253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c254 : X 62292471424 3598 9 := xx (sm t623 (sm t624 (sm t625 (sm t626 (sm t627 (sm t628 ee))))))
def t629 : X 851971200 1434 6 := tP 0x0 c112
def t630 : X 14159232 1434 5 := tP 0x0 c12
def c255 : X 920128896 1434 7 := xx (sm t629 (sm t630 ee))
def t631 : X 920128896 1946 7 := tP 0x0 c255
def t632 : X 988286592 1946 7 := tP 0x18949561b c179
def c256 : X 1056444288 1946 8 := xx (sm t631 (sm t632 ee))
def c257 : X 58902187392 1434 8 := xx ee
def t633 : X 58902187392 1946 8 := tP 0x0 c257
def c258 : X 63265312384 1690 8 := xx ee
def t634 : X 63265312384 1946 8 := tP 0x0 c258
def c259 : X 46903593664 730 8 := xx ee
def t635 : X 65446874880 1946 8 := tP (pKz (pKz 0x19b1d521b2 0x952e149c4d651c5e) 0x261a65c7607a07e2) c259
def t636 : X 66588249984 1946 7 := tP 0x0 c23
def c260 : X 67628433408 1944 7 := xx ee
def t637 : X 67628433408 1946 7 := tP 0x0 c260
def c261 : X 32723437440 1946 7 := xx ee
def c262 : X 50175937408 922 7 := xx ee
def t638 : X 50175937408 1946 7 := tP 0x0 c262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c263 : X 67628437376 1946 10 := xx (sm c256 (sm t633 (sm t634 (sm t635 (sm t631 (sm t632 (sm t636 (sm t637 (sm c261 (sm t638 ee))))))))))
def c264 : XT prN8 282031176548736 394 6 := xx ee
def t639 : XT prN8 282031176548736 2442 6 := tP 0x0 c264
def c265 : XT prN8 282061248661632 2186 5 := xx ee
def t640 : XT prN8 282061248661632 2442 5 := tP 0x0 c265
def c266 : XT prN8 282063396669696 2314 5 := xx ee
def t641 : XT prN8 282063396669696 2442 5 := tP 0x0 c266
def t642 : XT prN8 282065544675328 2442 5 := tP (pKz (pKz 0x571 0x631e72f05175df65) 0xf7607e38278f09f0) c67
def c267 : XT prN8 282065544677760 2442 8 := xx (sm t639 (sm t640 (sm t641 (sm t642 ee))))
def c268 : XT prN6 283262500998144 3098 6 := xx ee
def t643 : XT prN6 283262500998144 3354 6 := tP 0x0 c268
def c269 : XT 146286545741 282712296392064 1426 5 := xx ee
def t644 : XT prN6 282712799710464 3354 5 := tP 0x1dd21a29c2dd65d968 c269
def c270 : XT prN6 283262569155840 3354 7 := xx (sm t643 (sm t644 ee))
def t645 : XT prN6 283262569155840 3866 7 := tP 0x0 c270
def t646 : XT prN6 283262500998144 3610 6 := tP 0x0 c268
def t647 : XT prN6 282712866819584 3610 5 := tP (pKz 0x1dd21b25 0xd29c2db65b69d968) c269
def c271 : XT prN6 283262637313536 3610 7 := xx (sm t646 (sm t647 ee))
def t648 : XT prN6 283262637313536 3866 7 := tP 0x0 c271
def c272 : XT prN6 283262705471232 3866 8 := xx (sm t645 (sm t648 ee))
def t649 : XT prN6 283292224980736 3866 8 := tP (pKz (pKz (pKz (pKz 0x1891d520925b29 0x52e14954d652155c) 0x59c5e261b66169c6) 0xdc7227607a57e782) 0x28688a88f09689e8) c259
def c273 : X 56720624896 1306 6 := xx ee
def t650 : XT prN6 282209427655424 2842 6 := tP prN4 c273
def t651 : XT prN6 283300951230720 2842 6 := tP (pKz (pKz 0x21a2 0x9d2e851a5a85e572) 0x57678a38f09679e8) c273
def c274 : XT prN6 283309677480704 2842 8 := xx (sm t650 (sm t651 ee))
def t652 : XT prN6 283309677480704 3866 8 := tP 0x0 c274
def c275 : XT prN6 283318403730688 3354 8 := xx ee
def t653 : XT prN6 283318403730688 3866 8 := tP 0x0 c275
def c276 : X 38177343715 219 7 := xx ee
def t654 : XT prN6 282226611719936 3866 7 := tP (pKz (pKz (pKz (pKz 0xb05 0x71631891d520b257) 0x2a32e14a34d65175) 0xa35e26216627607a) 0x57e78238f09709f0) c276
def c277 : X 63366475776 1740 7 := xx ee
def t655 : XT prN6 283189691023360 3866 7 := tP (pKz (pKz (pKz 0x31d35c3db 0x41a4684974d651d5) 0x9d5e769c7687a37e) 0x28278a78f09e8a30) c277
def t656 : XT prN6 283262500998144 3866 6 := tP 0x0 c268
def c278 : XT 146286545741 282712430610304 1938 6 := xx ee
def t657 : XT prN6 282712933928704 3866 6 := tP (pKz 0x1dd21 0xa25b29c2dd65d968) c278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c279 : XT prN6 283327129980672 3866 10 := xx (sm c272 (sm t649 (sm t652 (sm t653 (sm t645 (sm t648 (sm t654 (sm t655 (sm t656 (sm t657 ee))))))))))
def c280 : X 681577000 537 4 := xx ee
def t658 : X 39268124928 824 4 := tP (pKz 0xd415721425 0x45175605e36a36e3) c280
def t659 : X 43631249920 824 4 := tP 0xdb15d6e1763 c280
def c281 : X 47994374912 824 7 := xx (sm t658 (sm t659 ee))
def t660 : XT prN61 281943128362240 3342 7 := tP (pKz (pKz (pKz 0x2252662a6 0x2f03944154575255) 0x655e06b06e076382) 0x68658b08f09669b0) c281
def t661 : XT prN61 282218019687680 3342 7 := tP (pKz (pKz 0x2252672a72f05305 0x575975e36a56f076) 0x8278638a58e5970) c281
def t662 : XT prN61 282355458850816 3342 7 := tP (pKz (pKz (pKz 0x226 0x2672f03a64274705) 0x305575975e36a76e) 0x37628268708a78e6) c281
def c282 : XT prN61 282458529547520 1294 5 := xx ee
def t663 : XT prN61 282458529547520 3342 5 := tP 0x0 c282
def t664 : XT prN61 282475713677568 3342 5 := tP (pKz (pKz 0x2112 0x8e2ce39741445451) 0x75978238a39669a7) c282
def t665 : XT prN61 282488601775104 3342 5 := tP (pKz 0x20b39 0x74164575178239a7) c282
def c283 : XT prN61 282437063232768 3342 5 := xx ee
def t666 : XT prN61 281668250242304 3342 4 := tP (pKz (pKz 0xc81602 0x652a02f05605e26f) 0x7638258a58e5970) c280
def t667 : XT prN61 281805689405440 3342 4 := tP (pKz (pKz 0xd01622 0x662f039042246656) 0x25e06e67638308f0) c280
def t668 : XT prN61 282080580730880 3342 4 := tP (pKz 0xd41602672f05575a 0x5e36e07628278b0) c280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c284 : XT prN61 282492897807616 3342 9 := xx (sm t660 (sm t661 (sm t662 (sm t663 (sm t664 (sm t665 (sm c283 (sm t666 (sm t667 (sm t668 ee))))))))))
def c285 : X 56720624948 1307 7 := xx ee
def t669 : X 282210501659456 2891 7 := tP prN29 c285
def c286 : X 42530245095 467 7 := xx ee
def t670 : X 282244853007181 2891 7 := tP prN1 c286
def c287 : X 282278147132204 2827 7 := xx ee
def t671 : X 282278147132204 2891 7 := tP 0x0 c287
def t672 : X 282107414052877 2891 6 := tP prN25 c273
def t673 : X 282176133530432 2891 6 := tP prN35 c273
def t674 : X 282209427655424 2891 6 := tP prN4 c273
def c288 : X 58902183990 1433 6 := xx ee
def t675 : X 282270629103973 2891 6 := tP prN0 c288
def c289 : X 282274925120105 2635 6 := xx ee
def t676 : X 282274925120105 2891 6 := tP 0x0 c289
def c290 : X 282243779003148 779 5 := xx ee
def t677 : X 282243779003148 2891 5 := tP 0x0 c290
def c291 : X 50465868783 2883 5 := xx ee
def t678 : X 281729453525869 2891 5 := tP 0x641e57f0 c291
def c292 : X 282230902754157 2891 5 := xx ee
def c293 : X 283135151964160 664 4 := xx ee
def t679 : X 282106340048908 2891 4 := tP 0x930d94d451b65b7e0928 c293
def t680 : X 282175059526400 2891 4 := tP (pKz 0x21325 0x94d451b65b7e0968) c293
def c294 : X 58902183936 1432 4 := xx ee
def t681 : X 281720863590757 2891 4 := tP (pKz (pKz (pKz 0x13094 0x1561972192da4d75) 0x1959a5e56656a572) 0x57647a57e58a38f0) c294
def c295 : X 281934538394368 2822 4 := xx ee
def t682 : X 281725158558313 2891 4 := tP (pKz 0x80ce14f19120 0xb2d138f7a0823926) c295
def t683 : X 281728379783980 2891 4 := tP 0x8e0cf15120b391823926 c295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c296 : X 282279221136237 2891 9 := xx (sm t669 (sm t670 (sm t671 (sm t672 (sm t673 (sm t674 (sm t675 (sm t676 (sm t677 (sm t678 (sm c292 (sm t679 (sm t680 (sm t681 (sm t682 (sm t683 ee))))))))))))))))
def t684 : X 282279221136237 3019 9 := tP 0x0 c296
def t685 : X 282211575663488 2955 7 := tP prN18 c276
def c297 : X 65446871100 1817 7 := xx ee
def t686 : X 282245927011214 2955 7 := tP prN68 c297
def t687 : X 282278147132204 2955 7 := tP 0x0 c287
def t688 : X 282108488056846 2955 6 := tP prN23 c253
def t689 : X 282177207534464 2955 6 := tP prN19 c253
def t690 : X 282209427655424 2955 6 := tP prN4 c273
def c298 : X 282230903016366 2955 6 := xx ee
def c299 : X 282271703108006 2443 6 := xx ee
def t691 : X 282271703108006 2955 6 := tP 0x0 c299
def c300 : X 282222315703808 3594 5 := xx ee
def t692 : X 282207279647360 2955 5 := tP 0x1ca4d67e2 c300
def t693 : X 282243779003148 2955 5 := tP 0x0 c290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c301 : X 282280295140270 2955 9 := xx (sm t685 (sm t686 (sm t687 (sm t688 (sm t689 (sm t690 (sm c298 (sm t691 (sm t692 (sm t693 ee))))))))))
def t694 : X 282280295140270 3019 9 := tP 0x0 c301
def c302 : X 282281369144303 3019 10 := xx (sm t684 (sm t694 ee))
def t695 : X 282281369144303 3035 10 := tP 0x0 c302
def t696 : X 38177343715 475 7 := tP 0x0 c276
def c303 : X 41449687462 411 7 := xx ee
def t697 : X 41449687462 475 7 := tP 0x0 c303
def c304 : X 664537575 475 7 := xx ee
def c305 : X 41886157287 459 7 := xx ee
def t698 : X 41886157287 475 7 := tP 0x0 c305
def t699 : X 42530245095 475 7 := tP 0x0 c286
def c306 : X 42540468672 474 7 := xx ee
def t700 : X 42540468672 475 7 := tP 0x0 c306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c307 : X 42540468711 475 9 := xx (sm t696 (sm t697 (sm c304 (sm t698 (sm t699 (sm t700 ee))))))
def t701 : X 283278044824512 3034 9 := tP prN5 c307
def t702 : X 283262279485632 2778 6 := tP prN2 c237
def t703 : X 283262398761600 2778 6 := tP prN36 c237
def c308 : X 283262415801024 2778 7 := xx (sm t702 (sm t703 ee))
def t704 : X 283273681699520 2778 7 := tP prN7 c305
def t705 : X 283136242745344 2778 6 := tP prN13 c273
def c309 : X 53448281201 1115 6 := xx ee
def t706 : X 282208353651392 2778 6 := tP prN26 c309
def t707 : X 283306405136960 2778 6 := tP 0x180db15d928 c289
def t708 : X 282173985522368 2778 5 := tP (pKz 0x18a1cb28b49 0x64d75977a27e38a3) c300
def t709 : X 282207279647360 2778 5 := tP 0x1ca4d67e2 c300
def c310 : X 283261870539456 730 5 := xx ee
def t710 : X 283261870539456 2778 5 := tP 0x0 c310
def c311 : X 282758819613376 2770 5 := xx ee
def t711 : X 282758819613376 2778 5 := tP 0x0 c311
def t712 : X 283135151964160 2778 4 := tP 0x0 c293
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c312 : X 283308586699456 2778 9 := xx (sm c308 (sm t704 (sm t705 (sm t702 (sm t703 (sm t706 (sm t707 (sm t708 (sm t709 (sm t710 (sm t711 (sm t712 ee))))))))))))
def t713 : X 283308586699456 3034 9 := tP 0x0 c312
def c313 : X 283312949824448 3034 10 := xx (sm t701 (sm t713 ee))
def t714 : X 283312949824448 3035 10 := tP 0x0 c313
def t715 : X 283209325346831 987 9 := tP prN37 c307
def t716 : X 283278044824512 987 9 := tP prN5 c307
def c314 : X 283346764301263 987 10 := xx (sm t715 (sm t716 ee))
def t717 : X 283346764301263 3035 10 := tP 0x0 c314
def t718 : X 283308586699456 2779 9 := tP 0x0 c312
def c315 : X 282277073128171 2763 8 := xx ee
def t719 : X 282277073128171 2779 8 := tP 0x0 c315
def c316 : X 283377306176235 2779 10 := xx (sm t718 (sm t719 ee))
def t720 : X 283377306176235 3035 10 := tP 0x0 c316
def t721 : X 282279221136237 2907 9 := tP 0x0 c296
def t722 : X 283310768261952 2907 9 := tP 0x1809a0db15d928 c296
def c317 : X 283379487738733 2907 10 := xx (sm t721 (sm t722 ee))
def t723 : X 283379487738733 3035 10 := tP 0x0 c317
def t724 : X 282280295140270 2971 9 := tP 0x0 c301
def c318 : X 283311859043200 2970 8 := xx ee
def t725 : X 283311859043200 2971 8 := tP 0x0 c318
def c319 : X 283380578519982 2971 10 := xx (sm t724 (sm t725 ee))
def t726 : X 283380578519982 3035 10 := tP 0x0 c319
def t727 : X 282279221136237 3035 9 := tP 0x0 c296
def t728 : X 282280295140270 3035 9 := tP 0x0 c301
def t729 : X 283209325346831 3035 9 := tP prN37 c307
def t730 : X 283278044824512 3035 9 := tP prN5 c307
def t731 : X 283308586699456 3035 9 := tP 0x0 c312
def t732 : X 283310768261952 3035 9 := tP 0x1809a0db15d928 c296
def t733 : X 283262279485632 2522 6 := tP prN2 c237
def c320 : X 283261802381760 474 5 := xx ee
def t734 : X 283261802381760 2522 5 := tP 0x0 c320
def c321 : X 283262347643328 2522 7 := xx (sm t733 (sm t734 ee))
def c322 : X 42540466215 473 6 := xx ee
def t735 : X 283269318574528 2522 6 := tP 0x60470881655e77688f0 c322
def t736 : X 283302042011968 2522 6 := tP prN11 c288
def c323 : X 282204057635264 2506 5 := xx ee
def t737 : X 282204057635264 2522 5 := tP 0x0 c323
def c324 : X 282754457536960 2514 5 := xx ee
def t738 : X 282754457536960 2522 5 := tP 0x0 c324
def c325 : X 282238408982983 459 5 := xx ee
def t739 : X 283303132793216 2522 5 := tP (pKz (pKz 0x130570941991 0xdd21a2d349d51a65) 0xa79f7e39279689e8) c325
def c326 : X 283261734224064 218 4 := xx ee
def t740 : X 283261734224064 2522 4 := tP 0x0 c326
def c327 : X 282162187210496 3850 4 := xx ee
def t741 : X 282162181704128 2522 4 := tP 0x1891ca4954d6 c327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c328 : X 283304223574464 2522 8 := xx (sm c321 (sm t733 (sm t735 (sm t736 (sm t734 (sm t737 (sm t738 (sm t739 (sm t740 (sm t741 ee))))))))))
def t742 : X 283304223574464 2523 8 := tP 0x0 c328
def t743 : X 283262347643328 2523 7 := tP 0x0 c321
def c329 : X 283372943051239 2523 9 := xx (sm t742 (sm t743 ee))
def t744 : X 283372943051239 3035 9 := tP 0x0 c329
def c330 : X 282212649667520 3018 8 := xx ee
def t745 : X 282212649667520 3035 8 := tP 0x0 c330
def t746 : X 283262347643328 3034 7 := tP 0x0 c321
def t747 : X 283262415801024 3034 7 := tP 0x0 c308
def c331 : X 283262483958720 3034 8 := xx (sm t746 (sm t747 ee))
def t748 : X 283262483958720 3035 8 := tP 0x0 c331
def t749 : X 282109562060815 971 7 := tP prN41 c276
def t750 : X 282178281538496 971 7 := tP prN27 c276
def c332 : X 282247001015247 971 8 := xx (sm t749 (sm t750 ee))
def t751 : X 282247001015247 3035 8 := tP 0x0 c332
def t752 : X 282277073128171 3035 8 := tP 0x0 c315
def t753 : X 283304223574464 3035 8 := tP 0x0 c328
def t754 : X 283311859043200 3035 8 := tP 0x0 c318
def t755 : X 283204962222091 731 7 := tP prN55 c305
def t756 : X 283273681699520 731 7 := tP prN7 c305
def c333 : X 283342401176267 731 8 := xx (sm t755 (sm t756 ee))
def t757 : X 283342401176267 3035 8 := tP 0x0 c333
def t758 : X 282244853007181 859 7 := tP prN1 c286
def t759 : X 283207143784461 859 7 := tP prN42 c286
def c334 : X 283344582738765 859 8 := xx (sm t758 (sm t759 ee))
def t760 : X 283344582738765 3035 8 := tP 0x0 c334
def c335 : X 283345673520014 923 8 := xx ee
def t761 : X 283345673520014 3035 8 := tP 0x0 c335
def t762 : X 282278147132204 2843 7 := tP 0x0 c287
def t763 : X 283309677480704 2843 7 := tP 0x9a0db15d928 c287
def c336 : X 283378396957484 2843 8 := xx (sm t762 (sm t763 ee))
def t764 : X 283378396957484 3035 8 := tP 0x0 c336
def t765 : X 282818814937315 2515 6 := tP (pKz 0x21884d 0x95185dd6197a09e8) c299
def t766 : X 282822086494630 2515 6 := tP 0x4d951a5dd9e8 c299
def c337 : X 282823177013735 2515 7 := xx (sm t765 (sm t766 ee))
def t767 : X 282823177013735 3027 7 := tP 0x0 c337
def t768 : X 282818814937315 2771 6 := tP (pKz 0x21884d 0x95185dd6197a09e8) c299
def t769 : X 282758819613376 2771 5 := tP 0x0 c311
def c338 : X 282827539090155 2771 7 := xx (sm t768 (sm t769 ee))
def t770 : X 282827539090155 3027 7 := tP 0x0 c338
def c339 : X 282831901166575 3027 8 := xx (sm t767 (sm t770 ee))
def t771 : X 282831901166575 3035 8 := tP 0x0 c339
def t772 : X 282109562060815 3035 7 := tP prN41 c276
def t773 : X 282178281538496 3035 7 := tP prN27 c276
def t774 : X 282210501659456 3035 7 := tP prN29 c285
def t775 : X 282211575663488 3035 7 := tP prN18 c276
def t776 : X 283140605870080 3035 7 := tP (pKz (pKz 0x5209815e1d52 0x1b2e15195585df61) 0xe6de7607e78288f0) c303
def t777 : X 282244853007181 3035 7 := tP prN1 c286
def t778 : X 282245927011214 3035 7 := tP prN68 c297
def t779 : X 282278147132204 3035 7 := tP 0x0 c287
def t780 : X 283204962222091 3035 7 := tP prN55 c305
def t781 : X 283207143784461 3035 7 := tP prN42 c286
def t782 : X 283208234565646 3035 7 := tP (pKz (pKz (pKz 0x460870c8188 0x1d521b2e149b5195) 0x615df6217607a47e) 0x78288678f09279e8) c306
def t783 : X 283262347643328 3035 7 := tP 0x0 c321
def t784 : X 283262415801024 3035 7 := tP 0x0 c308
def t785 : X 283262466919296 3035 7 := tP 0x18949561b c321
def t786 : X 283273681699520 3035 7 := tP prN7 c305
def t787 : X 283275863262016 3035 7 := tP (pKz (pKz (pKz 0x6052098 0x15e1891d521b2e15) 0x1855e61b65b6de76) 0x7a57e78288f09e8) c286
def t788 : X 283276954043264 3035 7 := tP (pKz (pKz (pKz 0x1891d5 0x21b2e14955195615) 0xdf61b6e17607a57e) 0x78288678f09679e8) c306
def t789 : X 283309677480704 3035 7 := tP 0x9a0db15d928 c287
def c340 : X 282230903278575 3019 7 := xx ee
def t790 : X 282230903278575 3035 7 := tP 0x0 c340
def t791 : X 282230901180903 2507 6 := tP 0x3189495 c298
def t792 : X 282270629103973 2507 6 := tP prN0 c288
def c341 : X 282272777112039 2507 7 := xx (sm t791 (sm t792 ee))
def t793 : X 282272777112039 3035 7 := tP 0x0 c341
def t794 : X 282823177013735 3035 7 := tP 0x0 c337
def t795 : X 282827539090155 3035 7 := tP 0x0 c338
def t796 : X 282830810647470 3035 7 := tP 0x218861a7a0 c338
def t797 : X 283200599097351 475 6 := tP 0x1645e77688f0 c322
def t798 : X 283269318574528 475 6 := tP 0x60470881655e77688f0 c322
def c342 : X 283338038051271 475 7 := xx (sm t797 (sm t798 ee))
def t799 : X 283338038051271 3035 7 := tP 0x0 c342
def t800 : X 283262279485632 2267 6 := tP prN2 c237
def t801 : X 282818814937315 2267 6 := tP (pKz 0x21884d 0x95185dd6197a09e8) c299
def c343 : X 283368579926243 2267 7 := xx (sm t800 (sm t801 ee))
def t802 : X 283368579926243 3035 7 := tP 0x0 c343
def t803 : X 282270629103973 2395 6 := tP prN0 c288
def t804 : X 283302042011968 2395 6 := tP prN11 c288
def c344 : X 283370761488741 2395 7 := xx (sm t803 (sm t804 ee))
def t805 : X 283370761488741 3035 7 := tP 0x0 c344
def t806 : X 282271703108006 2459 6 := tP 0x0 c299
def t807 : X 282822086494630 2459 6 := tP 0x4d951a5dd9e8 c299
def c345 : X 283371852269990 2459 7 := xx (sm t806 (sm t807 ee))
def t808 : X 283371852269990 3035 7 := tP 0x0 c345
def c346 : X 283375124613737 2651 7 := xx ee
def t809 : X 283375124613737 3035 7 := tP 0x0 c346
def t810 : X 282107414052877 3035 6 := tP prN25 c273
def t811 : X 282108488056846 3035 6 := tP prN23 c253
def t812 : X 282176133530432 3035 6 := tP prN35 c273
def t813 : X 282177207534464 3035 6 := tP prN19 c253
def t814 : X 282209427655424 3035 6 := tP prN4 c273
def t815 : X 283136242745344 3035 6 := tP prN13 c273
def t816 : X 283138424307712 3035 6 := tP (pKz (pKz (pKz 0x21b 0x2952e149b51a59a5) 0xe06216a16e172175) 0xe7a08288a78f09e8) c273
def t817 : X 283262279485632 3035 6 := tP prN2 c237
def t818 : X 283262398761600 3035 6 := tP prN36 c237
def t819 : X 282208353651392 3035 6 := tP prN26 c309
def c347 : X 283343491957516 795 6 := xx ee
def t820 : X 283343491957516 3035 6 := tP 0x0 c347
def t821 : X 282230901180903 3035 6 := tP 0x3189495 c298
abbrev n7_m : ℕ := (pKz (pKz (pKz (pKz 0xffffffff 0xffffffffffffffff) 0xffffffffffffffff) 0xffffffffffffffff) 0xffffffffffffffff)
abbrev n7_g : ℕ := (pKz (pKz (pKz (pKz (pKz 0x8208208208208208 0x2082082082082082) 0x820820820820820) 0x8208208208208208) 0x2082082082082082) 0x820820820820820)
abbrev n7_b : ℕ := (pKz (pKz (pKz (pKz (pKz 0x9659659659659659 0x6592492492492492) 0x4924924924924924) 0x9249249249248e38) 0xe38e38e38e38e28a) 0x28a28a2861861861)
abbrev n7_ln : List (ℕ × ℕ) := [(282281369144303,11),(283312949824448,11),(283346764301263,11),(283377306176235,11),(283379487738733,11),(283380578519982,11),(282279221136237,10),(282280295140270,10),(283209325346831,10),(283278044824512,10),(283308586699456,10),(283310768261952,10),(283372943051239,10),(282212649667520,9),(283262483958720,9),(282247001015247,9),(282277073128171,9),(283304223574464,9),(283311859043200,9),(283342401176267,9),(283344582738765,9),(283345673520014,9),(283378396957484,9),(282831901166575,9),(282109562060815,8),(282178281538496,8),(282210501659456,8),(282211575663488,8),(283140605870080,8),(282244853007181,8),(282245927011214,8),(282278147132204,8),(283204962222091,8),(283207143784461,8),(283208234565646,8),(283262347643328,8),(283262415801024,8),(283262466919296,8),(283273681699520,8),(283275863262016,8),(283276954043264,8),(283309677480704,8),(282230903278575,8),(282272777112039,8),(282823177013735,8),(282827539090155,8),(282830810647470,8),(283338038051271,8),(283368579926243,8),(283370761488741,8),(283371852269990,8),(283375124613737,8),(282107414052877,7),(282108488056846,7),(282176133530432,7),(282177207534464,7),(282209427655424,7),(283136242745344,7),(283138424307712,7),(283262279485632,7),(283262398761600,7),(282208353651392,7),(283343491957516,7),(282230901180903,7)]
abbrev n7_f (k : ℕ) (s : St) : Bool := !noptF 283381669301231 8843168589 283372826132642 n7_m n7_g k s.ls s.pz s.ws
abbrev n7_k := kidsL 283381669301231 n7_m n7_g
abbrev n7_L : List St := ((rootsQ n7_m (mkInpwF 283381669301231 8843168589 n7_ln (inpA 3035)) (fun l => reqIn 283381669301231 [] l && okRoot n7_m n7_g n7_b 12 l)).map (fun l => (⟨0, Nat.sub n7_b (sumC l), l⟩ : St)))
abbrev n7_I : List W := mkInpwF 283381669301231 8843168589 n7_ln (inpA 3035)
abbrev n7_R : List St := [511].map (rootM n7_b n7_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n7_e : n7_L = n7_R := by decide +kernel
abbrev n7_Y1 : List St := (n7_R).flatMap (n7_k 11)
def n7_b0 : (n7_Y1.take 5).all (n7_f 11) = true := by decide +kernel
abbrev n7_p1 : List St := (n7_Y1.drop 5).take 1
abbrev n7_z1 : List St := n7_p1.flatMap (n7_k 10)
def n7_s1_0 : (n7_z1.take 10).all (n7_f 10) = true := by decide +kernel
def n7_s1_1 : (n7_z1.drop 10).all (n7_f 10) = true := by decide +kernel
def n7_b1 : n7_p1.all (n7_f 11) = true := expand_refute _ _ _ _ _ 8 _ (by decide +kernel) (all_first n7_z1 (n7_f 10) 10 n7_s1_0 n7_s1_1)
def n7_b2 : ((n7_Y1.drop 6).take 6).all (n7_f 11) = true := by decide +kernel
def n7_b3 : ((n7_Y1.drop 12).take 4).all (n7_f 11) = true := by decide +kernel
abbrev n7_p4 : List St := (n7_Y1.drop 16).take 1
abbrev n7_z4 : List St := n7_p4.flatMap (n7_k 10)
def n7_s4_0 : (n7_z4.take 16).all (n7_f 10) = true := by decide +kernel
def n7_s4_1 : (n7_z4.drop 16).all (n7_f 10) = true := by decide +kernel
def n7_b4 : n7_p4.all (n7_f 11) = true := expand_refute _ _ _ _ _ 8 _ (by decide +kernel) (all_first n7_z4 (n7_f 10) 16 n7_s4_0 n7_s4_1)
def n7_b5 : (n7_Y1.drop 17).all (n7_f 11) = true := by decide +kernel
def n7_h1 : (n7_R).all (n7_f 12) = true := expand_refute _ _ _ _ _ 9 _ (by decide +kernel) (all_first n7_Y1 (n7_f 11) 5 n7_b0 (all_next n7_Y1 (n7_f 11) 5 1 n7_b1 (all_next n7_Y1 (n7_f 11) 6 6 n7_b2 (all_next n7_Y1 (n7_f 11) 12 4 n7_b3 (all_next n7_Y1 (n7_f 11) 16 1 n7_b4 n7_b5)))))
def n7_h0 : (n7_L).all (n7_f 12) = true := all_of_eq n7_e n7_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n7_c : checkNodeS 8847592269 283381669301231 8843168589 283372826132642 n7_m n7_g n7_b 12 n7_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n7_u : E 283381669301231 3035 12 [] := prove_rootFreeF n7_c (sm t695 (sm t714 (sm t717 (sm t720 (sm t723 (sm t726 (sm t727 (sm t728 (sm t729 (sm t730 (sm t731 (sm t732 (sm t744 (sm t745 (sm t748 (sm t751 (sm t752 (sm t753 (sm t754 (sm t757 (sm t760 (sm t761 (sm t764 (sm t771 (sm t772 (sm t773 (sm t774 (sm t775 (sm t776 (sm t777 (sm t778 (sm t779 (sm t780 (sm t781 (sm t782 (sm t783 (sm t784 (sm t785 (sm t786 (sm t787 (sm t788 (sm t789 (sm t790 (sm t793 (sm t794 (sm t795 (sm t796 (sm t799 (sm t802 (sm t805 (sm t808 (sm t809 (sm t810 (sm t811 (sm t812 (sm t813 (sm t814 (sm t815 (sm t816 (sm t817 (sm t818 (sm t819 (sm t820 (sm t821 ee)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (rootsQ_all n7_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c348 : X 283381669301231 3035 12 := fin n7_u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4063 : E prN15 4063 14 [prN30,prN20,prN38,prN48,prN44,prN58,prN59,prN45,prN46,prN47,prN31] := extRoot 4063 6 14 prN15 [prN30,prN20,prN38,prN48,prN44,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : ℕ => if w = 63 then prN30 else if w = 4032 then prN20 else if w = 258048 then prN38 else if w = 16515072 then prN48 else if w = 1056964608 then prN44 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2899106071296,2757370053376,7),(3049433169920,2757373296640,7),(3208352287488,558346963712,9),(3200834230592,824634902848,9),(3221240385024,695789128192,9),(4014089963136,1245713007104,9),(4018453088128,146269537024,10),(2789591222656,2199024830720,8),(4051176525568,1108308134656,10),(3172910019264,970663166528,9),(3216944352512,3161101371648,9),(3949733609502,77550059532,10),(4105715846127,8843168589,12)]) (by decide +kernel) (bc (tV (pKz (pKz 0x22124a2a02e93 0x954144675205695a) 0x15e58298699679e9) c71) (bc (tV (pKz (pKz 0x2212a22 0xe93953e141646752) 0x15625e68699a79e9) c71) (bc (tV (pKz (pKz 0x1e622624f28e2d13 0x654264e75255a57e) 0x98268a69679a79e9) c254) (bc (tV (pKz (pKz (pKz 0x1871cc21128e 0x2e630e3523974144) 0x674d75265a75e57a) 0x67e68238a38e99a7) c17) (bc (tV 0x2253a6527829 c64) (bc (tV (pKz (pKz (pKz 0x1dc21925b 0x2992e835939c3db4) 0x654d65165a85e76d) 0xc7e28228a58e9968) c11) (bc (tV 0x2e55e77688e9 c263) (bc (tV 0xa70 c267) (bc (tV 0xa70 c279) (bc (tV (pKz (pKz (pKz 0x18f1d5 0x2e13213573d84975) 0xdf6266676e57697a) 0x18668e69679a79e9) c143) (bc (tV 0xa70 c284) (bc (tV (pKz 0x470880c 0x910a2e45e77688e9) c263) (bc (tV 0xa70 c348) ball_nil))))))))))))))
def v4047 : XF 4047 := xx ee
def v4055 : XF 4055 := xx ee
def v4059 : XF 4059 := xx ee
def v4061 : XF 4061 := xx ee
def v4062 : XF 4062 := xx ee
def s4063 : XF 4063 := fin (sp LW11 s2015 (sp LW10 s3039 (sp LW9 s3551 (sp LW8 s3807 (sp LW7 s3935 (sp LW6 s3999 (sp LW4 v4047 (sp LW3 v4055 (sp LW2 v4059 (sp LW1 v4061 (sp LW0 v4062 x4063)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4079 : E prN15 4079 14 [prN30,prN20,prN38,prN48,prN57,prN58,prN59,prN45,prN46,prN47,prN31] := extRoot 4079 6 14 prN15 [prN30,prN20,prN38,prN48,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : ℕ => if w = 63 then prN30 else if w = 4032 then prN20 else if w = 258048 then prN38 else if w = 16515072 then prN48 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(3024219410432,549772722176,7),(3024066019328,2748917579776,7),(3024475062272,2199027646464,7),(2611642180736,137472573440,7),(2474740231296,2473934915584,8),(2474088640512,275063013376,8),(3161965149376,55248960,10)]) (by decide +kernel) (bc (tV (pKz 0x1805d16931235 0x74674e75e69a99e9) c50) (bc (tV (pKz (pKz 0x21b29c2 0xe93953db41646751) 0xb55c5e66e99a79e9) c71) (bc (tV (pKz (pKz 0x1dc29d2 0xe941c45d4dc59d5e) 0x665d7267679a99e9) c39) (bc (tV (pKz (pKz 0x1905c1691 0xd929c31935c42946) 0x549c4e95e67259a9) c50) (bc (tV (pKz (pKz 0x1cc28e2d23543 0x944174594945175d) 0xc61c65c69c9aca70) c236) (bc (tV (pKz (pKz 0x4c0d81521cd2 0x592d33583d24984d) 0x955961d65d9aba70) c249) (bc (tV (pKz (pKz (pKz 0x1901ca29c 0x2d630d35c4194534) 0x9c4d95985dc61971) 0xd96a9ab9efa70aab) c240) ball_nil))))))))
def v4071 : XF 4071 := xx ee
def v4075 : XF 4075 := xx ee
def v4077 : XF 4077 := xx ee
def v4078 : XF 4078 := xx ee
def s4079 : XF 4079 := fin (sp LW11 s2031 (sp LW10 s3055 (sp LW9 s3567 (sp LW8 s3823 (sp LW7 s3951 (sp LW6 s4015 (sp LW5 v4047 (sp LW3 v4071 (sp LW2 v4075 (sp LW1 v4077 (sp LW0 v4078 x4079)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4087 : E prN15 4087 14 [prN30,prN20,prN38,prN44,prN57,prN58,prN59,prN45,prN46,prN47,prN31] := extRoot 4087 6 14 prN15 [prN30,prN20,prN38,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : ℕ => if w = 63 then prN30 else if w = 4032 then prN20 else if w = 258048 then prN38 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2542627029016,2267747024904,7),(2542621437955,274878431233,7),(2542623834124,2473902243852,7),(2542623035401,2199023288329,7),(2542629691426,68720132096,7),(2887035915264,549760010240,7),(2886524732544,687233040384,7),(343606702115,343598039041,8),(3092819583002,172589064,9)]) (by decide +kernel) (bc (tV (pKz (pKz 0xc810a2 0x162952e93953e941) 0x64645165a95e69a9) c71) (bc (tV 0x1305216930d4665e4929 c50) (bc (tV (pKz (pKz 0x880ca2 0x142952e93e942946) 0x65695a95e49269a9) c71) (bc (tV (pKz (pKz 0x70ca1d52922e93 0x293d34964d655759) 0x75e46647297669a9) c39) (bc (tV (pKz 0x1305716931 0x73694644a94e45e6) c50) (bc (tV (pKz (pKz 0x160571692 0x962d731c35d46749) 0x64d75a95e59679e9) c50) (bc (tV (pKz 0x1cc28d30d42549 0xc4d95a76277299e9) c28) (bc (tV 0x1314d31792b9af c251) (bc (tV (pKz (pKz (pKz 0x470c810a1ca210 0x29c2d635c39c3d64) 0x194534d951655c59) 0xb5dc7e48268a78e9) c17) ball_nil))))))))))
def v4083 : XF 4083 := xx ee
def v4085 : XF 4085 := xx ee
def v4086 : XF 4086 := xx ee
def s4087 : XF 4087 := fin (sp LW11 s2039 (sp LW10 s3063 (sp LW9 s3575 (sp LW8 s3831 (sp LW7 s3959 (sp LW6 s4023 (sp LW5 v4055 (sp LW4 v4071 (sp LW2 v4083 (sp LW1 v4085 (sp LW0 v4086 x4087)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4091 : E prN15 4091 14 [prN30,prN20,prN48,prN44,prN57,prN58,prN59,prN45,prN46,prN47,prN31] := extRoot 4091 6 14 prN15 [prN30,prN20,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : ℕ => if w = 63 then prN30 else if w = 4032 then prN20 else if w = 16515072 then 274894422016 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2405181823073,2267742865473,7),(2542623834124,2473902243852,7),(2611345442048,2336467517696,7),(2542629425185,274878038017,7),(2542629691426,68720132096,7),(2542621970437,2199024304133,7),(2886520087680,137472573440,7),(2887023528960,687194966016,7),(343606702115,343598039041,8),(2680073440564,5441796,9)]) (by decide +kernel) (bc (tV (pKz (pKz 0x814a18e2112 0x8c2e931039041146) 0x45295a45e5929969) c71) (bc (tV (pKz (pKz 0x880ca20f2 0x8e2e93953e941446) 0x65155a95e49269a9) c71) (bc (tV (pKz 0x21028e2e 0x94655165e69699a9) c71) (bc (tV (pKz 0x1104c16931735 0x24664a94e65e49a9) c50) (bc (tV (pKz 0x1104d16 0x93294644975e69a9) c50) (bc (tV (pKz (pKz 0x708a1ce28c2e93 0x293934964e95175a) 0x95e46647297669a9) c39) (bc (tV (pKz (pKz 0x1004d1691d02 0x8d30d35042946549) 0xc4d95e76697259e9) c50) (bc (tV (pKz (pKz 0x28c2 0xcd31c35d42745249) 0xc4dd5a562765c729) c28) (bc (tV (pKz 0x1104515730 0xd35745349792b9af) c251) (bc (tV (pKz (pKz 0x8710d1531d32 0xb2972d139741645) 0x65167e48258a68e9) c17) ball_nil)))))))))))
def v4089 : XF 4089 := xx ee
def v4090 : XF 4090 := xx ee
def s4091 : XF 4091 := fin (sp LW11 s2043 (sp LW10 s3067 (sp LW9 s3579 (sp LW8 s3835 (sp LW7 s3963 (sp LW6 s4027 (sp LW5 v4059 (sp LW4 v4075 (sp LW3 v4083 (sp LW1 v4089 (sp LW0 v4090 x4091)))))))))))
def t822 : X 282299624279296 3372 7 := tP 0x2112974148268a78f0 c16
def t823 : X 284004712664320 3372 6 := tP (pKz (pKz (pKz 0x10 0x6214a1911e32102) 0xa230e3603a24117a) 0x67e98238f09b0a70) c183
def t824 : X 284279603989760 3372 6 := tP (pKz (pKz (pKz 0x1606214a194 0x1e02162a22d63173) 0x634565225a25e07a) 0x77e98a38f09f0a70) c183
def t825 : X 284537297979648 3372 6 := tP (pKz (pKz 0x1 0xe321129736041452) 0x37e98268a78f09f0) c21
def c349 : X 496980111396032 3154 5 := xx ee
def t826 : X 284520113849600 3372 5 := tP (pKz (pKz 0x1961ca2162a22 0xd03a251859972076) 0x29aa9eea6faaebaf) c349
def t827 : X 284550186077184 3372 5 := tP (pKz (pKz 0x1901ca2a22d64625 0x985d962266272376) 0x28a39aa9eea6fbaf) c349
def c350 : X 299067172342016 270 4 := xx ee
def t828 : X 281749854833920 3372 4 := tP 0x2112944175179ac c350
def t829 : X 282024746159360 3372 4 := tP (pKz 0x21428 0xe2d43974545169ec) c350
def t830 : X 282299615757568 3372 4 := tP (pKz (pKz 0x2132953 0x9941b4db51f5595a) 0x16616df7e19a89e8) c293
def c351 : X 55834791168 1286 4 := xx ee
def t831 : X 282299620018432 3372 4 := tP (pKz 0x21129 0x74145178268a78f0) c351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c352 : X 284554482109696 3372 9 := xx (sm t822 (sm t823 (sm t824 (sm t825 (sm t826 (sm t827 (sm t828 (sm t829 (sm t830 (sm t831 ee))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4093 : E prN15 4093 14 [prN30,prN38,prN48,prN44,prN57,prN58,prN59,prN45,prN46,prN47,prN31] := extRoot 4093 6 14 prN15 [prN30,137439211520,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : ℕ => if w = 63 then prN30 else if w = 258048 then 137439211520 else if w = 16515072 then 274894422016 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(3454227518528,1099511693376,7),(2611340914880,137439477824,7),(2611345442048,2336467517696,7),(2611344909440,2199028039680,7),(2474753133696,2473939437568,8),(2473904624448,274878989120,8),(3766700166400,5441792,9)]) (by decide +kernel) (bc (tV (pKz (pKz 0x604a1693 0x1e36242946849e4e) 0x95e57a28a8968a29) c50) (bc (tV 0x60471694655e69699a9 c50) (bc (tV 0x2e94655e69699a9 c71) (bc (tV (pKz (pKz 0x1 0xca2e93694174d65e) 0x66667297659669a9) c39) (bc (tV (pKz (pKz 0x1cc2 0x8e2d131d39749c4d) 0xc51661969c9aca70) c236) (bc (tV (pKz (pKz 0x520c614c1 0x921d52122cf39549) 0x951b55d65b9aba70) c249) (bc (tV 0x9679a7a30a70 c352) ball_nil))))))))
def v4092 : XF 4092 := xx ee
def s4093 : XF 4093 := fin (sp LW11 s2045 (sp LW10 s3069 (sp LW9 s3581 (sp LW8 s3837 (sp LW7 s3965 (sp LW6 s4029 (sp LW5 v4061 (sp LW4 v4077 (sp LW3 v4085 (sp LW2 v4089 (sp LW0 v4092 x4093)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4094 : E prN15 4094 14 [prN20,prN38,prN48,prN44,prN57,prN58,prN59,prN45,prN46,prN47,prN31] := extRoot 4094 6 14 prN15 [68719480768,137439211520,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : ℕ => if w = 4032 then 68719480768 else if w = 258048 then 137439211520 else if w = 16515072 then 274894422016 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2611348901921,274878038017,7),(2611345440788,2336467517444,7),(2611352895536,2199027646464,7),(2611340914691,137439477761,7),(2611346505752,2473905455112,7),(412326178851,412317515777,8),(2611347836957,5341197,9)]) (by decide +kernel) (bc (tV (pKz 0x4516931235 0x74664e65e59699a9) c50) (bc (tV 0x8810a2e94655e69699a9 c71) (bc (tV (pKz (pKz 0x10714a2 0xe94294534e95a95e) 0x56697257669699a9) c39) (bc (tV 0x1694655e69699a9 c50) (bc (tV (pKz 0xc810a2e93953e941 0x64665295e59669a9) c71) (bc (tV 0x4c15245396b9af c251) (bc (tV (pKz (pKz (pKz 0x50850c8 0x10c15221228e2d43) 0xe3d445649651655) 0x78298a58e69699a9) c129) ball_nil))))))))
def s4094 : XF 4094 := fin (sp LW11 s2046 (sp LW10 s3070 (sp LW9 s3582 (sp LW8 s3838 (sp LW7 s3966 (sp LW6 s4030 (sp LW5 v4062 (sp LW4 v4078 (sp LW3 v4086 (sp LW2 v4090 (sp LW1 v4092 x4094)))))))))))
def c353 : XT 4681772010317 286147901927424 204 6 := xx ee
def c354 : XT prN8 352118611574784 3084 6 := xx ee
def c355 : XT 290554795232077 291095705051142 397 7 := xx ee
def c356 : XT 35742975494989 176746504814592 2572 6 := xx ee
def t832 : XT 351990007434061 492719453506560 3218 5 := tP (pKz (pKz 0x28c2 0xce31c39c46e49d51) 0xc5ef72e96eb2ebaf) c229
def c357 : XT 351990007434061 351981461832832 1170 4 := xx ee
def t833 : XT 351990007434061 351981461832832 3218 4 := tP 0x0 c357
def c358 : XT 351990007434061 492719487061120 3218 7 := xx (sm t832 (sm t833 ee))
def c359 : XT 52785405725517 53326317142016 780 4 := xx ee
def t834 : XT 52785405725517 53326317142016 1804 4 := tP 0x0 c359
def c360 : XT 17601033636685 88510691360768 1292 4 := xx ee
def t835 : XT 52785405725517 88510691360768 1804 4 := tP 0x0 c360
def c361 : XT 52785405725517 123695065579520 1804 7 := xx (sm t834 (sm t835 ee))
def c362 : XT 146286545741 687501476992 1178 6 := xx ee
def t836 : XT 146286545741 687501476992 1434 6 := tP 0x0 c362
def c363 : XT 146286545741 18279386580352 1418 5 := xx ee
def t837 : XT 146286545741 18279386580352 1434 5 := tP 0x0 c363
def c364 : XT 146286545741 18279755679104 1434 8 := xx (sm t836 (sm t837 ee))
def c365 : XT prN6 19379233228032 1306 6 := xx ee
def t838 : XT prN6 19379233228032 3354 6 := tP 0x0 c365
def t839 : XT prN6 19379505858816 3354 6 := tP 0x2142972d759771d967 c365
def c366 : XT prN6 19379778489600 3354 8 := xx (sm t838 (sm t839 ee))
def c367 : XT 558603406157 282162181966336 2570 4 := xx ee
def t840 : XT 833481313101 281887293591872 334 4 := tP 0x18920b3153979a7 c367
def c368 : XT 558603406157 282162174624512 778 4 := xx ee
def t841 : XT 833481313101 282162172789056 334 4 := tP 0x189495 c368
def c369 : XT 833481313101 282437050716480 334 7 := xx (sm t840 (sm t841 ee))
def c370 : XT 146286545741 352256050531328 3086 6 := xx ee
def t842 : XT 17738472590157 352256050531328 3342 6 := tP 0x0 c370
def t843 : XT 17738472590157 369710798684160 3342 6 := tP 0x28e2d445696c9ae c370
def c371 : XT 17738472590157 369848224009472 3334 6 := xx ee
def t844 : XT 17738472590157 369848224009472 3342 6 := tP 0x0 c371
def t845 : XT 17738472590157 369848229119232 3342 6 := tP 0x28e2d445696c9ae c371
def c372 : XT 17738472590157 369848237640960 3342 8 := xx (sm t842 (sm t843 (sm t844 (sm t845 ee))))
def c373 : XT prN8 356241767470144 1094 4 := xx ee
def t846 : XT prN8 356241767470144 3142 4 := tP 0x0 c373
def c374 : XT prN8 426610511714368 2118 4 := xx ee
def t847 : XT prN8 426610511714368 3142 4 := tP 0x0 c374
def t848 : XT prN8 492581209443328 3142 4 := tP 0x1902902d1310aae c374
def c375 : XT prN8 496979255958592 3142 7 := xx (sm t846 (sm t847 (sm t848 ee)))
def c376 : XT 141296091761485 143529227583488 2600 5 := xx ee
def t849 : XT 141364811238221 143529227583488 2601 5 := tP 0x0 c376
def c377 : XT 141364811238221 141355974131752 2569 4 := xx ee
def t850 : XT 141364811238221 141355974131752 2601 4 := tP 0x0 c377
def c378 : XT 141364811238221 143597947060264 2601 7 := xx (sm t849 (sm t850 ee))
def c379 : XT 833481313101 282299620282368 2380 6 := xx ee
def t851 : XT 1314517650253 282712766155904 3219 6 := tP (pKz 0x1cc28e2d130e49 0xc5195dd65c9669e8) c379
def c380 : XT 970920266573 282437050183872 206 6 := xx ee
def t852 : XT 1314517650253 282781217196194 3219 6 := tP (pKz 0x4614c18b2c 0xd49d4d965d9269e8) c380
def c381 : XT 215006022477 281681135144114 3203 5 := xx ee
def t853 : XT 1314517650253 281681135144114 3219 5 := tP 0x0 c381
def t854 : XT 1314517650253 282644046676018 3219 5 := tP (pKz 0x441051d 0xc29d2d965c71d968) c381
def c382 : XT 1314517650253 282781485632690 3219 8 := xx (sm t851 (sm t852 (sm t853 (sm t854 ee))))
def c383 : XT 436308805389133 436299967115299 2253 7 := xx ee
def t855 : XT prN70 436299967115299 2285 7 := tP 0x0 c383
def c384 : XT 437958072830797 437986806345763 2277 7 := xx ee
def t856 : XT prN70 437986806345763 2285 7 := tP 0x0 c384
def t857 : XT prN70 438261693284387 2285 7 := tP (pKz 0x4531235 0x74534d77e39a7aef) c384
def t858 : XT prN70 438467851857920 2285 7 := tP (pKz (pKz 0x1104c14d3 0x173524534934d77a) 0x37e39269a7aafaef) c384
def c385 : XT 297770340289357 297764714721283 237 6 := xx ee
def t859 : XT prN70 297764714721283 2285 6 := tP 0x0 c385
def t860 : XT prN70 429738330296353 2285 6 := tP (pKz 0x4531235 0x74574d77e39a7aef) c385
def t861 : XT prN70 434137450815522 2285 6 := tP (pKz 0x1104d15 0x13114977a3926aaf) c385
def c386 : XT 295571317033805 295562470240259 205 5 := xx ee
def t862 : XT prN70 295562470240259 2285 5 := tP 0x0 c386
def c387 : X 48318569280 2404 5 := xx ee
def t863 : XT prN70 297214958120963 2285 5 := tP (pKz (pKz (pKz 0x60481a6 0x2292702e437039e3) 0xea4667b07e482486) 0xb8e99309aaa6aab0) c387
def t864 : XT prN70 297489836802051 2285 5 := tP 0x31e35f9a9 c386
def c388 : XT prN70 438536571334691 2285 9 := xx (sm t855 (sm t856 (sm t857 (sm t858 (sm t859 (sm t860 (sm t861 (sm t862 (sm t863 (sm t864 ee))))))))))
def t865 : X 345109450777472 2974 8 := tP (pKz (pKz (pKz 0x1891d521b2cf 0x34f3923d74955195) 0x5861b6dd7a57e782) 0x88e696d9ad9eba2c) c328
def t866 : X 477051357416192 2974 8 := tP (pKz (pKz (pKz 0x19a1ce25a2d4 0x3d245349d55861b6) 0x5d6dd7a87e68258e) 0x796c9a89efa2db2d) c328
def t867 : X 485297716652928 2974 8 := tP (pKz (pKz (pKz (pKz 0x19 0xa1dd21b25a2d9352) 0x3933d44574934d76) 0x1b7ac7ef82d8eb96) 0x89ac9ecaefb2db6f) c328
def t868 : X 485572606430080 2974 8 := tP (pKz 0x18949561b7a 0xd7eb82c8efaedb2d) c328
def c389 : X 344009704268672 910 6 := xx ee
def t869 : X 449562826926464 2462 6 := tP 0x24b3d1557b6f c389
def t870 : X 450113210313088 2462 6 := tP (pKz 0x24b3d 0x14d951a55d9e8b6f) c389
def c390 : X 450662976088448 2462 7 := xx (sm t869 (sm t870 ee))
def t871 : X 450662976088448 2974 7 := tP 0x0 c390
def t872 : X 468255230306944 2974 7 := tP (pKz (pKz (pKz 0x1dd21b 0x25b2d93573953d54) 0x534d951b55b5dd69) 0xb9689a79e8aefb2d) c390
def t873 : X 484747201145728 2974 7 := tP (pKz (pKz 0x1ce2592d43da4 0x534da51955d5dd65) 0xa96c9ab9eda2fb6f) c390
def t874 : X 485710045569024 2974 7 := tP (pKz (pKz 0x1d52 0x1b2cf35739d3d551) 0x955b96d9af9eba2c) c390
def t875 : X 344009704268672 2974 6 := tP 0x0 c389
def t876 : X 344559691293568 2974 6 := tP (pKz (pKz (pKz (pKz 0x4e08f10d16 0x61ce20f24d366393) 0x3d44da51b5995e86) 0x5b6a67267657ec82) 0xd8ab8f0968aecb2d) c288
def t877 : X 344834572813184 2974 6 := tP (pKz (pKz (pKz 0x9047088 0x1651c92094955655) 0xe761b6e57687ad7e) 0xb82c8f0967aedb2d) c322
def t878 : X 449562826926464 2974 6 := tP 0x24b3d1557b6f c389
def t879 : X 450113210313088 2974 6 := tP (pKz 0x24b3d 0x14d951a55d9e8b6f) c389
def t880 : X 467980352227968 2974 6 := tP (pKz (pKz (pKz 0x1dd 0x21b2592db3573953) 0xd34db51955d65d96) 0x89a79e8aefb2db6f) c389
def t881 : X 468117791350784 2974 6 := tP (pKz (pKz 0x1dd21b2593573953 0xd345d4dd51d5575d) 0xb9689a7aefb2db6f) c389
def t882 : X 476501590067968 2974 6 := tP (pKz (pKz (pKz (pKz 0x1104e08f16621 0x124e2cf3a63d2453) 0x49d4da51b5e861d6) 0x5a6a67657af7ec82) 0xd8f09689a8b2fb6f) c322
abbrev n8_m : ℕ := (pKz (pKz (pKz 0x3fffff 0xffffffffffffffff) 0xffffffffffffffff) 0xffffffffffffffff)
abbrev n8_g : ℕ := (pKz 0x82082082 0x820820820820820)
abbrev n8_b : ℕ := (pKz 0x8e38e38e 0x38e38a28a2861861)
abbrev n8_ln : List (ℕ × ℕ) := [(345109450777472,9),(477051357416192,9),(485297716652928,9),(485572606430080,9),(450662976088448,8),(468255230306944,8),(484747201145728,8),(485710045569024,8),(344009704268672,7),(344559691293568,7),(344834572813184,7),(449562826926464,7),(450113210313088,7),(467980352227968,7),(468117791350784,7),(476501590067968,7)]
abbrev n8_f (k : ℕ) (s : St) : Bool := !noptF 485847484525440 236620544 485847247904896 n8_m n8_g k s.ls s.pz s.ws
abbrev n8_k := kidsL 485847484525440 n8_m n8_g
abbrev n8_L : List St := ((rootsQ n8_m (mkInpwF 485847484525440 236620544 n8_ln (inpA 2974)) (fun l => reqIn 485847484525440 [] l && okRoot n8_m n8_g n8_b 10 l)).map (fun l => (⟨0, Nat.sub n8_b (sumC l), l⟩ : St)))
abbrev n8_I : List W := mkInpwF 485847484525440 236620544 n8_ln (inpA 2974)
abbrev n8_R : List St := [255].map (rootM n8_b n8_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n8_e : n8_L = n8_R := by decide +kernel
abbrev n8_Y1 : List St := (n8_R).flatMap (n8_k 9)
def n8_h2 : (n8_Y1.take 6).all (n8_f 9) = true := by decide +kernel
def n8_h3 : ((n8_Y1.drop 6).take 5).all (n8_f 9) = true := by decide +kernel
def n8_h4 : (n8_Y1.drop 11).all (n8_f 9) = true := by decide +kernel
def n8_h1 : (n8_R).all (n8_f 10) = true := expand_refute _ _ _ _ _ 7 _ (by decide +kernel) (all_first n8_Y1 (n8_f 9) 6 n8_h2 (all_next n8_Y1 (n8_f 9) 6 5 n8_h3 n8_h4))
def n8_h0 : (n8_L).all (n8_f 10) = true := all_of_eq n8_e n8_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n8_c : checkNodeS 8847592269 485847484525440 236620544 485847247904896 n8_m n8_g n8_b 10 n8_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n8_u : E 485847484525440 2974 10 [] := prove_rootFreeF n8_c (sm t865 (sm t866 (sm t867 (sm t868 (sm t871 (sm t872 (sm t873 (sm t874 (sm t875 (sm t876 (sm t877 (sm t878 (sm t879 (sm t880 (sm t881 (sm t882 ee)))))))))))))))) (rootsQ_all n8_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c391 : X 485847484525440 2974 10 := fin n8_u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4095 : E prN15 4095 14 [prN30,prN20,prN38,prN48,prN44,prN57,prN58,prN59,prN45,prN46,prN47,prN31] := extRoot 4095 13 14 prN15 [prN30,prN20,prN38,prN48,prN44,prN57,prN58,prN59,prN45,prN46,prN47,prN31] (fun w : ℕ => if w = 63 then prN30 else if w = 4032 then prN20 else if w = 258048 then prN38 else if w = 16515072 then prN48 else if w = 1056964608 then prN44 else if w = 67645734912 then prN57 else if w = 1090785345 then prN58 else if w = 2181570690 then prN59 else if w = 4363141380 then prN45 else if w = 8726282760 then prN46 else if w = 17452565520 then prN47 else if w = 34905131040 then prN31 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(286147901927424,4672924942336,6),(352118611574784,281474981101568,6),(351981461832832,70506216685568,6),(290821132255232,281475014983680,6),(423312794583040,141837004177408,6),(291095705051142,290545949212676,7),(431559029555200,422762389176320,7),(286491500908553,286422779068425,7),(176746504814592,35734128066560,6),(352187318471728,351912440563712,7),(22333829959685,17867063951365,6),(356516650364928,286147905912832,7),(492719487061120,351981193398272,7),(123695065579520,52776563474432,7),(18279755679104,137545384192,8),(19379778489600,1099583981824,8),(36146451154432,687199060480,7),(283262245406784,1649284220992,7),(52961241910016,17600776145664,8),(294737835722979,290339789211713,7),(18898493639078,68820142340,8),(88511060901910,70368850608132,8),(18485542436876,824634802188,7),(97306784915478,8796098854916,8),(369848237640960,17729630439680,8),(228835857747200,87960930420992,7),(496979255958592,281474976909376,7),(423587672686592,423311981084672,7),(466193645830144,175922028740608,7),(193698741619456,140746079341312,8),(6116084547587,618526146561,7),(18280011270464,549840750912,8),(162865169717568,4398047693120,8),(143597947060264,141364553580552,7),(155031726721216,149533631711296,7),(282781485632690,1305703614464,8),(282368335233044,281474982019076,7),(36558996561934,275112820748,8),(435444194738211,153931628412929,8),(438536571334691,438498981707777,9),(349163916886031,35184625319949,9),(485847484525440,236620544,10)]) (by decide +kernel) (bc (tV 0x0 c353) (bc (tV 0x0 c354) (bc (tV (pKz 0x1cc28d30 0xd49c4d965c966aae) c353) (bc (tV 0x4134565995dc9a7aee c354) (bc (tV (pKz 0x31d35c49 0x74d659d5dc9a8aaf) c353) (bc (tV 0x0 c355) (bc (tV (pKz 0x5509b35739d51 0x95db65b6dd9af9eb) c355) (bc (tV (pKz (pKz 0x104c0 0x8f0cf30d3523953d) 0x54935159269a7aab) c355) (bc (tV 0x0 c356) (bc (tV (pKz 0x4a08b10a14b28d2c 0xe4134549279a7aee) c355) (bc (tV (pKz 0xf0913153973d155 0x79279a7aadb2fb6f) c356) (bc (tV (pKz 0x4d09330d39241 0x35169aa9eeaaeaee) c355) (bc (tV 0x0 c358) (bc (tV 0x0 c361) (bc (tV 0x0 c364) (bc (tV 0x0 c366) (bc (tV (pKz 0x24e29 0x43943d696c9ae9ed) c361) (bc (tV (pKz 0x18b20b31739 0x249d51861d9a79e8) c369) (bc (tV (pKz (pKz 0x1ce24e2a02e03 0x933d44564d45a166) 0x16a072382196c9ed) c364) (bc (tV (pKz (pKz 0x20 0x4508b14d18e1d32d) 0x43934d49269ab9ea) c355) (bc (tV (pKz (pKz 0x4a0 0x941561d729751a59) 0x95dd65c71d9279e8) c366) (bc (tV (pKz 0x4708810 0xa1dc2164da96e9ec) c364) (bc (tV (pKz 0x900d639 0x541692d9ae9ecb6e) c361) (bc (tV (pKz (pKz (pKz 0x48 0x8a10b21628b2d03) 0x5739a41c4dd59c5d) 0xa69d96e9eca2baee) c366) (bc (tV 0x0 c372) (bc (tV (pKz (pKz 0x2 0xf2942d53d041145) 0x6516556967b6ebaf) c361) (bc (tV 0x0 c375) (bc (tV (pKz (pKz 0x5709635d3 0x9c4174564d651759) 0xd5dc71d9a89e8aef) c355) (bc (tV (pKz (pKz 0x1932193 0x1739d49551b55965) 0xd6dd96b9af9edb6f) c369) (bc (tV (pKz (pKz 0x20924a2952e15 0x155565e06a172076) 0x382196d9eca2fb2d) c366) (bc (tV (pKz (pKz 0xe04f38f3d34 0x194994d455959861) 0x992c9eaa2daaeb6e) c361) (bc (tV (pKz 0x1871d22142972d 0x749359761971d967) c364) (bc (tV (pKz (pKz 0x18a2 0x8e2d431639a45c49) 0xd59c96c9efa2aaaf) c366) (bc (tV 0x0 c378) (bc (tV (pKz (pKz 0x18e1cf2d038f3d05 0x1955d59861965d9e) 0x8aacaedb2db6fbaf) c361) (bc (tV 0x0 c382) (bc (tV (pKz 0x8610a28e2d430 0xe39445692a9ae9ef) c375) (bc (tV (pKz (pKz 0x470880ca1ce20f2 0x8d3533943d64da51) 0xb5996dc9669e8b2d) c364) (bc (tV (pKz (pKz (pKz 0x4045123 0x1571d729f2d34974) 0xdf5df66371e75f7a) 0x37e392f96ba2aaaf) c382) (bc (tV 0x0 c388) (bc (tV (pKz (pKz (pKz (pKz 0x5209 0x80c516a1aa1d521b) 0x2ed51956a5eb6ea7) 0x6c7a47e78288f092) 0xa9eda2baacaecb2d) c307) (bc (tV 0x0 c391) ball_nil)))))))))))))))))))))))))))))))))))))))))))
def s4095 : XF 4095 := fin (sp LW11 s2047 (sp LW10 s3071 (sp LW9 s3583 (sp LW8 s3839 (sp LW7 s3967 (sp LW6 s4031 (sp LW5 s4063 (sp LW4 s4079 (sp LW3 s4087 (sp LW2 s4091 (sp LW1 s4093 (sp LW0 s4094 x4095))))))))))))
lemma main_refute : SubRefute CELL_FULL 14 := subRefute_of_all (subRefuteFrom_mono (by decide +kernel) s4095)
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (8847592269 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
 ⟨[⟨GateOp.or, [2, 8]⟩,
 ⟨GateOp.or, [4, 9]⟩,
 ⟨GateOp.or, [1, 10]⟩,
 ⟨GateOp.or, [3, 11]⟩,
 ⟨GateOp.or, [12, 6]⟩,
 ⟨GateOp.or, [14, 0]⟩,
 ⟨GateOp.or, [15, 10]⟩,
 ⟨GateOp.or, [12, 14]⟩,
 ⟨GateOp.or, [19, 7]⟩,
 ⟨GateOp.not, [18]⟩,
 ⟨GateOp.and, [13, 21]⟩,
 ⟨GateOp.and, [16, 17]⟩,
 ⟨GateOp.and, [20, 15]⟩,
 ⟨GateOp.or, [22, 23]⟩,
 ⟨GateOp.or, [25, 24]⟩], 26⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
end Wit
theorem engine_credit_davidmacro_V_meta_125261_k14_Apache2 : True := trivial
end PEqualNP.Outside.V_meta_125371__k15_aux
theorem PEqualNP.Outside.V_meta_125371__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8847592269 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8847592269 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125371__k15_aux.wit, PEqualNP.Outside.V_meta_125371__k15_aux.legal, PEqualNP.Outside.V_meta_125371__k15_aux.earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_125371__k15_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
