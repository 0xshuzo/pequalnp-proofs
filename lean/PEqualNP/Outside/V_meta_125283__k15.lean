import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
namespace PEqualNP.Outside.V_meta_125283__k15_aux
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
def TARGET_FULL : ℕ := 3468820813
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
lemma hGOAL_eq : enc (allCells.map (fun p => (3468820813 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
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
def c1 : X 40349356032 340 7 := xx ee
def t1 : X 40802344998 391 7 := tP 0x4c09815a30d35d61d69d79f c1
def t2 : X 40802347392 391 7 := tP 0x1cc2182da30d35d61d69d79f c1
def c2 : X 40802347430 391 8 := xx (sm t1 (sm t2 ee))
def t3 : X 40802347430 903 8 := tP 0x0 c2
def t4 : X 45097328682 647 7 := tP 0x4c0ce15830d35a38f3dd61a69d79f821 c1
def c3 : X 10737459850 647 5 := xx ee
def c4 : X 45097331370 647 8 := xx (sm t4 (sm c3 ee))
def t5 : X 45097331370 903 8 := tP 0x0 c4
def t6 : X 49392312366 903 8 := tP 0x4e0c71601cf20f2e145f c2
def t7 : X 49392315264 903 8 := tP 0x4e0c81601cf20e2e145f c4
def t8 : X 40802344998 903 7 := tP 0x4c09815a30d35d61d69d79f c1
def t9 : X 40802347392 903 7 := tP 0x1cc2182da30d35d61d69d79f c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c5 : X 49392315310 903 10 := xx (sm t3 (sm t5 (sm t6 (sm t7 (sm t8 (sm t9 ee))))))
def t10 : X 49392315310 2015 10 := tP 0x0 c5
def v991 : XF 991 := xx ee
def v1951 : XF 1951 := xx ee
def v1999 : XF 1999 := xx ee
def v2007 : XF 2007 := xx ee
def s2015 : XF 2015 := fin (sp LW10 v991 (sp LW6 v1951 (sp LW4 v1999 (sp LW3 v2007 (zz (sm t10 ee))))))
def c6 : X 620908581 341 6 := xx ee
def t11 : X 620908581 469 6 := tP 0x0 c6
def t12 : X 637689894 469 6 := tP 0x1905909a15d30d619 c6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c7 : X 654471207 469 8 := xx (sm t11 (sm t12 ee))
def c8 : X 37581107235 197 6 := xx ee
def t13 : X 37581107235 213 6 := tP 0x0 c8
def t14 : X 38168309760 213 6 := tP 0x1905815d30d61979f c8
def c9 : X 38168309795 213 8 := xx (sm t13 (sm t14 ee))
def t15 : X 38168309795 469 8 := tP 0x0 c9
def c10 : X 40349356069 341 8 := xx ee
def t16 : X 40349356069 469 8 := tP 0x0 c10
def t17 : X 41439879206 469 8 := tP 0x1905909a15d30d61979f c10
def c11 : X 41876090919 453 8 := xx ee
def t18 : X 41876090919 469 8 := tP 0x0 c11
def t19 : X 42530402304 469 8 := tP 0x1905809a15d30d61979f c11
def c12 : X 42530402343 469 10 := xx (sm c7 (sm t15 (sm t16 (sm t17 (sm t18 (sm t19 ee))))))
def t20 : X 42530402343 2031 10 := tP 0x230e62065f69e763 c12
def v1007 : XF 1007 := xx ee
def v1519 : XF 1519 := xx ee
def v2023 : XF 2023 := xx ee
def v2029 : XF 2029 := xx ee
def s2031 : XF 2031 := fin (sp LW10 v1007 (sp LW9 v1519 (sp LW3 v2023 (sp LW1 v2029 (zz (sm t20 ee))))))
def c13 : X 15032386446 771 7 := xx ee
def t21 : X 6555225 835 7 := tP 0x10440841871ca20a49f5605a17e1821 c13
def t22 : X 7341852 835 7 := tP 0x441ca51f5605a17e1821 c13
def c14 : X 7604061 835 8 := xx (sm t21 (sm t22 ee))
def t23 : X 7604061 851 8 := tP 0x0 c14
def t24 : X 357827925 851 8 := tP 0x20880da11418825829249455c61a c14
def t25 : X 6555225 595 7 := tP 0x10440841871ca20a49f5605a17e1821 c13
def t26 : X 425984025 595 7 := tP 0x10440830c41dc21b25849c55b59861f6e0721 c13
def c15 : X 425985625 595 8 := xx (sm t25 (sm t26 ee))
def t27 : X 425985625 851 8 := tP 0x0 c15
def t28 : X 477103900 851 8 := tP 0x209a0c811418821b29549451c c14
def t29 : X 494141469 851 8 := tP 0x208319a21b25829c49451561a69b c14
def t30 : X 494143296 851 8 := tP 0x80da11425829251a55c c15
def c16 : X 494143325 851 10 := xx (sm t23 (sm t24 (sm t27 (sm t28 (sm t29 (sm t30 ee))))))
def t31 : X 766774125 2039 10 := tP 0x10528b59771d c16
def v1015 : XF 1015 := xx ee
def v1911 : XF 1911 := xx ee
def v2035 : XF 2035 := xx ee
def s2039 : XF 2039 := fin (sp LW10 v1015 (sp LW7 v1911 (sp LW5 v2007 (sp LW2 v2035 (zz (sm t31 ee))))))
def t32 : X 755161965 2043 10 := tP 0x10528b3123943d545671d c16
def v1019 : XF 1019 := xx ee
def v1915 : XF 1915 := xx ee
def v2011 : XF 2011 := xx ee
def s2043 : XF 2043 := fin (sp LW10 v1019 (sp LW7 v1915 (sp LW5 v2011 (sp LW3 v2035 (zz (sm t32 ee))))))
def t33 : X 42530404800 2045 10 := tP 0x1a05809915d19a1d82192dd30e34e62065e69f763 c12
def v1021 : XF 1021 := xx ee
def v1533 : XF 1533 := xx ee
def v2037 : XF 2037 := xx ee
def v2044 : XF 2044 := xx ee
def s2045 : XF 2045 := fin (sp LW10 v1021 (sp LW9 v1533 (sp LW3 v2037 (sp LW0 v2044 (zz (sm t33 ee))))))
def t34 : X 42530402343 2046 10 := tP 0x1a05809915d30e34e62065e69f763 c12
def v1022 : XF 1022 := xx ee
def v1534 : XF 1534 := xx ee
def v2038 : XF 2038 := xx ee
def s2046 : XF 2046 := fin (sp LW10 v1022 (sp LW9 v1534 (sp LW3 v2038 (sp LW1 v2044 (zz (sm t34 ee))))))
def t35 : X 32220120990 3039 10 := tP 0x10528b3533943d54568a3 c5
def v2975 : XF 2975 := xx ee
def v3023 : XF 3023 := xx ee
def v3035 : XF 3035 := xx ee
def s3039 : XF 3039 := fin (sp LW11 v991 (sp LW6 v2975 (sp LW4 v3023 (sp LW2 v3035 (zz (sm t35 ee))))))
def t36 : X 25087967255 3055 10 := tP 0x210531435339245649462065f69e71d7628a3 c12
def v2543 : XF 2543 := xx ee
def v3051 : XF 3051 := xx ee
def v3053 : XF 3053 := xx ee
def s3055 : XF 3055 := fin (sp LW11 v1007 (sp LW9 v2543 (sp LW2 v3051 (sp LW1 v3053 (zz (sm t36 ee))))))
def t37 : X 494143325 3063 10 := tP 0x0 c16
def v2935 : XF 2935 := xx ee
def v3031 : XF 3031 := xx ee
def v3059 : XF 3059 := xx ee
def s3063 : XF 3063 := fin (sp LW11 v1015 (sp LW7 v2935 (sp LW5 v3031 (sp LW2 v3059 (zz (sm t37 ee))))))
def t38 : X 13847808 3356 6 := tP 0x1109714b21129730e39441451859a5dd c6
def t39 : X 852172800 3356 6 := tP 0x1609715331c35639d41745959c5dd61d65d69d71d c6
def c17 : X 906194304 3348 6 := xx ee
def t40 : X 374957440 3356 6 := tP 0x21928d2d339c45651659d c17
def c18 : X 920128896 3352 6 := xx ee
def t41 : X 647653760 3356 6 := tP 0x21928d2d339645c51d59c c18
def t42 : X 906194304 3356 6 := tP 0x0 c17
def t43 : X 920128896 3356 6 := tP 0x0 c18
def c19 : X 637692288 2324 5 := xx ee
def t44 : X 374867328 3356 5 := tP 0x28b35339445671d c19
def t45 : X 637692288 3356 5 := tP 0x0 c19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c20 : X 920350080 3356 9 := xx (sm t38 (sm t39 (sm t40 (sm t41 (sm t42 (sm t43 (sm t44 (sm t45 ee))))))))
def t46 : X 15179385 2891 9 := tP 0x70c810d14e1931d021125428f2cc31934f3993da41445349c4da51955d59a5d965a71d c20
def t47 : X 15978300 2891 9 := tP 0x870cd1131591d021125a28f2ce34f3dc41a51955d59c5da65c71d c20
def c21 : X 16244605 2891 10 := xx (sm t46 (sm t47 ee))
def t48 : X 16244605 2907 10 := tP 0x0 c21
def t49 : X 698616425 2899 8 := tP 0x60580860d815224c2cd30d35d3924575575d961d65b69d6dd c7
def t50 : X 357827904 378 6 := tP 0x608814a31239445671d c6
def t51 : X 22554084672 378 6 := tP 0x808614a18831439245649462069e7627a0 c6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c22 : X 22906406208 378 8 := xx (sm t50 (sm t51 ee))
def t52 : X 766774080 2899 8 := tP 0x18821a24a2942d649651d55c5975de61d69b6e07627a0822 c22
def c23 : X 766774125 2899 9 := xx (sm t49 (sm t52 ee))
def t53 : X 494143325 859 9 := tP 0x80da10515425828b2d255c59771d c23
def t54 : X 425985625 859 8 := tP 0x80d411a19425e29a49551556061e6a06e27207a2822 c22
def t55 : X 494143296 859 8 := tP 0x604908814a20931235539445651565b71d c7
def c24 : X 630458725 2387 7 := xx ee
def t56 : X 7604061 859 7 := tP 0x60860c510b1521882572982d449855a59d5dd61d69d c24
def t57 : X 494141469 859 7 := tP 0x1a0c510615419b2142d549c51b55b59b5db71d c24
def c25 : X 253821 2883 7 := xx ee
def t58 : X 357913941 859 7 := tP 0x20880da10e15418825828c2d230e3dc45649a59861a69c c25
def t59 : X 477218588 859 7 := tP 0x209a0c810e15418821b28f2d530e39c45651a55a59b6dc c25
def t60 : X 6555225 859 6 := tP 0x308310518c24e29131539245649855a59d c6
def t61 : X 7341852 859 6 := tP 0x310520c24e29131539445651855a59d c6
def t62 : X 357826581 859 6 := tP 0x10531239445671d c6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c26 : X 494262109 859 10 := xx (sm t53 (sm t54 (sm t55 (sm t56 (sm t57 (sm t58 (sm t59 (sm t60 (sm t61 (sm t62 ee))))))))))
def t63 : X 494262109 2907 10 := tP 0x0 c26
def t64 : X 903306613 2907 10 := tP 0x20880da10e15418825828c2d230e3dc45649455d61a c21
def t65 : X 15179385 2651 9 := tP 0x70c810d14e1931d021125428f2cc31934f3993da41445349c4da51955d59a5d965a71d c20
def t66 : X 971477049 2651 9 := tP 0x70c810a14b1d021128c2cf30d35c39d3dd41845b4934dc51d55d5985db61969b c20
def c27 : X 971480697 2651 10 := xx (sm t65 (sm t66 ee))
def t67 : X 971480697 2907 10 := tP 0x0 c27
def t68 : X 1022611260 2907 10 := tP 0x209a0c810e15418821b28f2d530e39c45649451d c21
def t69 : X 1023663997 2907 10 := tP 0x80da10e15225828c2d43dc45549455d59d c26
def t70 : X 1039650877 2907 10 := tP 0x208319a21b25829c2dd30e38f49451561a69b c21
def t71 : X 1039654720 2907 10 := tP 0x80da10e15425828c2d239a3dc45651a55d c27
def t72 : X 15179385 2907 9 := tP 0x70c810d14e1931d021125428f2cc31934f3993da41445349c4da51955d59a5d965a71d c20
def t73 : X 15978300 2907 9 := tP 0x870cd1131591d021125a28f2ce34f3dc41a51955d59c5da65c71d c20
def c28 : X 1039654781 2907 12 := xx (sm t48 (sm t63 (sm t64 (sm t67 (sm t68 (sm t69 (sm t70 (sm t71 (sm t72 (sm t73 ee))))))))))
def t74 : X 1039654781 3067 12 := tP 0x0 c28
def v2939 : XF 2939 := xx ee
def s3067 : XF 3067 := fin (sp LW7 v2939 (sp LW5 v3035 (zz (sm t74 ee))))
def t75 : X 25087968704 3069 10 := tP 0x1a05809915c19a1d821929c3143523934564944d462065e69f71d7628a3 c12
def v2557 : XF 2557 := xx ee
def v3065 : XF 3065 := xx ee
def v3068 : XF 3068 := xx ee
def s3069 : XF 3069 := fin (sp LW11 v1021 (sp LW9 v2557 (sp LW2 v3065 (sp LW0 v3068 (zz (sm t75 ee))))))
def t76 : X 25087967255 3070 10 := tP 0x1a05809910515c3143523934564944d462065e69f71d7628a3 c12
def v2558 : XF 2558 := xx ee
def v3066 : XF 3066 := xx ee
def s3070 : XF 3070 := fin (sp LW11 v1022 (sp LW9 v2558 (sp LW2 v3066 (sp LW1 v3068 (zz (sm t76 ee))))))
def t77 : X 62292467770 3551 10 := tP 0x530970d61171551cd2112502cf3533953d74134564d65565978238628a3 c5
def v3295 : XF 3295 := xx ee
def v3487 : XF 3487 := xx ee
def v3535 : XF 3535 := xx ee
def v3549 : XF 3549 := xx ee
def s3551 : XF 3551 := fin (sp LW8 v3295 (sp LW6 v3487 (sp LW4 v3535 (sp LW1 v3549 (zz (sm t77 ee))))))
def c29 : X 191406 903 7 := xx ee
def t78 : X 835132480 3292 7 := tP 0x5d0970d114b19d1dc2162502972d73113583923d141745d49c c29
def t79 : X 13048896 3292 6 := tP 0x1109714b19129739241249859a5dd c6
def c30 : X 855846963 1237 6 := xx ee
def t80 : X 323826880 3292 6 := tP 0x1605c11014a1961dc2903123584124564d659d61d71d c30
def c31 : X 49392312366 933 6 := xx ee
def t81 : X 596523200 3292 6 := tP 0x5d0910d714b19d1d12d73173583973d245d4974d75df6206617637e1 c31
def c32 : X 23628177430 429 6 := xx ee
def t82 : X 855850176 3292 6 := tP 0x4d09910718d1d92992ce31335039c41945451859961965f720762822 c32
def c33 : X 27269531200 634 6 := xx ee
def t83 : X 869010624 3292 6 := tP 0x1961c925c2d54db5585de61b6616e1762862 c33
def t84 : X 51130560 3292 5 := tP 0x580d91981cc24d3193523d361f661 c3
def t85 : X 289739840 3292 5 := tP 0x520d61921cc2502963583dc49859c61f721 c3
def c34 : X 159783 453 5 := xx ee
def t86 : X 562436160 3292 5 := tP 0x1105d09714b1912dd3583924975dd c34
def c35 : X 587345955 213 5 := xx ee
def t87 : X 323749056 3292 5 := tP 0x1605c14a1961dc3123584564d871d c35
def t88 : X 587348160 3292 5 := tP 0x1105d14b1911dd358 c35
def t89 : X 596379840 3292 5 := tP 0x1705d14b1971dd3123584574d8 c35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c36 : X 869219520 3292 9 := xx (sm t78 (sm t79 (sm t80 (sm t81 (sm t82 (sm t83 (sm t84 (sm t85 (sm t86 (sm t87 (sm t88 (sm t89 ee))))))))))))
def t90 : X 13847808 3164 7 := tP 0x540970d61ce2112502942d739641645651f5a05e17e0821 c13
def t91 : X 835132480 3164 7 := tP 0x5d0970d114b19d1dc2162502972d73113583923d141745d49c c29
def c37 : X 903306560 3164 9 := xx (sm t90 (sm t91 ee))
def t92 : X 903306560 3292 9 := tP 0x0 c37
def c38 : X 937393600 3292 10 := xx (sm c36 (sm t92 ee))
def t93 : X 937393600 3324 10 := tP 0x0 c38
def c39 : X 7633633287 337 7 := xx ee
def t94 : X 7633633287 1361 7 := tP 0x0 c39
def c40 : X 5452615685 341 5 := xx ee
def t95 : X 385875991 1361 5 := tP 0x1a04c10e31c65e720 c40
def c41 : X 25081937943 1361 8 := xx (sm t94 (sm t95 ee))
def t96 : X 7633662400 252 8 := tP 0x1904709f10d19921f30d35c3a269e c41
def t97 : X 7635468736 252 8 := tP 0x1904709f11319921f4934dc52269e c41
def c42 : X 7635497408 252 9 := xx (sm t96 (sm t97 ee))
def t98 : X 7635497408 1276 9 := tP 0x0 c42
def t99 : X 7633662400 1268 8 := tP 0x1904709f10d19921f30d35c3a269e c41
def t100 : X 25081939392 1268 8 := tP 0x1e06009f12219e1e021f2a265a c41
def c43 : X 25082033600 1268 9 := xx (sm t99 (sm t100 ee))
def t101 : X 25082033600 1276 9 := tP 0x0 c43
def c44 : X 25088062912 1276 10 := xx (sm t98 (sm t101 ee))
def t102 : X 25088062912 3324 10 := tP 0x0 c44
def t103 : X 7635497408 2300 9 := tP 0x0 c42
def t104 : X 7633662400 2390 8 := tP 0x1a06008810e19a1e030e35c3a265e722 c41
def t105 : X 42530245056 2390 8 := tP 0x604708810b71d8a3 c41
def c45 : X 42530404800 2390 9 := xx (sm t104 (sm t105 ee))
def t106 : X 42530404800 2300 9 := tP 0x19e1e021f2e334e65a c45
def c46 : X 42540628416 2300 10 := xx (sm t103 (sm t106 ee))
def t107 : X 42540628416 3324 10 := tP 0x0 c46
def t108 : X 869219520 3324 9 := tP 0x0 c36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c47 : X 54774414528 3308 8 := xx ee
def t109 : X 54774414528 3324 8 := tP 0x0 c47
def c48 : X 55630052544 3324 10 := xx (sm t108 (sm t109 ee))
def t110 : X 57811623232 3324 10 := tP 0x19a1e028e2d431c36245649d4e365e7a08228a3 c38
def t111 : X 15032386446 1795 7 := tP 0x0 c13
def c49 : X 32212254750 1793 5 := xx ee
def t112 : X 32212254750 1795 5 := tP 0x0 c49
def c50 : X 32212256670 1795 8 := xx (sm t111 (sm t112 ee))
def t113 : X 20406153235 2277 8 := tP 0x205209e0de10c1d321f25228d31e35341f5a07a17e0822 c50
def t114 : X 20406075411 2277 7 := tP 0x206209e0df11f1df21e26249f4de5a27a07e2822862 c13
def c51 : X 54774411315 2277 9 := xx (sm t113 (sm t114 ee))
def t115 : X 920350080 3260 9 := tP 0x1605010a15c1d62102dc3133934164594945da65e69f72276379f c51
def t116 : X 14380416 3244 8 := tP 0x540970d61131ce21125028d2d43573964134534df5205a15e2862 c50
def t117 : X 55848422656 3244 8 := tP 0x4b0970d11231ca2162502a23974114635225a35df7e3822863 c50
def c52 : X 57996438912 3244 9 := xx (sm t116 (sm t117 ee))
def t118 : X 57996438912 3260 9 := tP 0x0 c52
def c53 : X 58902408576 3260 10 := xx (sm t115 (sm t118 ee))
def t119 : X 58902408576 3324 10 := tP 0x0 c53
def t120 : X 59070447040 3324 10 := tP 0x1991e028e2d431a36245649c4e365e69e71e75e c53
def t121 : X 59978776000 3324 10 := tP 0x19a1e028e2d231c36245349d4e351d5a365e c44
def t122 : X 59992968640 3324 10 := tP 0x19a1e028c2d431c36239c45649d4e35a265e c46
def t123 : X 59993190400 3324 10 := tP 0x19a1e028e2d431c36239a45649d4e352065e c48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c54 : X 59993193920 3324 12 := xx (sm t93 (sm t102 (sm t107 (sm c48 (sm t110 (sm t119 (sm t120 (sm t121 (sm t122 (sm t123 ee))))))))))
def t124 : X 64356331579 3567 12 := tP 0x60470c810a14b1991d821b29c2dd30d38f49351569b79f821 c54
def v3311 : XF 3311 := xx ee
def v3565 : XF 3565 := xx ee
def s3567 : XF 3567 := fin (sp LW8 v3311 (sp LW1 v3565 (zz (sm t124 ee))))
def t125 : X 29451091995 3575 10 := tP 0x5809e0de10515231235c3a24564dc56269f6df71d8218a3 c12
def v1527 : XF 1527 := xx ee
def v3319 : XF 3319 := xx ee
def v3571 : XF 3571 := xx ee
def v3573 : XF 3573 := xx ee
def s3575 : XF 3575 := fin (sp LW11 v1527 (sp LW8 v3319 (sp LW2 v3571 (sp LW1 v3573 (zz (sm t125 ee))))))
def t126 : X 46892494891 3579 10 := tP 0x5809e0de14c35d3a33e369f6df821 c12
def v2555 : XF 2555 := xx ee
def v3323 : XF 3323 := xx ee
def v3577 : XF 3577 := xx ee
def s3579 : XF 3579 := fin (sp LW10 v2555 (sp LW8 v3323 (sp LW3 v3571 (sp LW1 v3577 (zz (sm t126 ee))))))
def t127 : X 971480640 3581 10 := tP 0x520970d61551921cc2112502972cf31635839d3dc41545b49655b5985dd61f6e0721763821863 c5
def v3325 : XF 3325 := xx ee
def v3453 : XF 3453 := xx ee
def v3580 : XF 3580 := xx ee
def s3581 : XF 3581 := fin (sp LW8 v3325 (sp LW7 v3453 (sp LW5 v3549 (sp LW0 v3580 (zz (sm t127 ee))))))
def t128 : X 64356331579 3582 12 := tP 0x60470c810a14b38f51569b821 c54
def v3326 : XF 3326 := xx ee
def s3582 : XF 3582 := fin (sp LW8 v3326 (sp LW1 v3580 (zz (sm t128 ee))))
def t129 : X 57996435510 3807 10 := tP 0x530970d61161541cd2112502ce3533943d64134574d7517597823862 c5
def v3743 : XF 3743 := xx ee
def v3791 : XF 3791 := xx ee
def v3805 : XF 3805 := xx ee
def s3807 : XF 3807 := fin (sp LW9 v3295 (sp LW6 v3743 (sp LW4 v3791 (sp LW1 v3805 (zz (sm t129 ee))))))
def c55 : X 11995710155 690 8 := xx ee
def t130 : X 11995710155 946 8 := tP 0x0 c55
def t131 : X 7633633287 944 7 := tP 0x1a05809962065e69f c39
def t132 : X 11995709451 944 7 := tP 0x1b0580990d962165e69f6df821 c39
def c56 : X 16357785615 944 8 := xx (sm t131 (sm t132 ee))
def t133 : X 16357785615 946 8 := tP 0x0 c56
def c57 : X 11995710144 738 6 := xx ee
def t134 : X 184550091 739 6 := tP 0x1e05f0e11c965b7e1 c57
def t135 : X 11995710144 739 6 := tP 0x0 c57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c58 : X 11995710155 739 8 := xx (sm t134 (sm t135 ee))
def t136 : X 16357786560 946 8 := tP 0x190470df19b1c921926165b6a16de7a17e1821 c58
def t137 : X 7633633287 946 7 := tP 0x1a05809962065e69f c39
def t138 : X 11995709451 946 7 := tP 0x1b0580990d962165e69f6df821 c39
def c59 : X 251659215 914 7 := xx ee
def t139 : X 251659215 946 7 := tP 0x0 c59
def c60 : X 14176748365 818 7 := xx ee
def t140 : X 14176748365 946 7 := tP 0x0 c60
def c61 : X 16106128335 930 7 := xx ee
def t141 : X 16106128335 946 7 := tP 0x0 c61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c62 : X 16357786575 946 10 := xx (sm t130 (sm t133 (sm t136 (sm t137 (sm t138 (sm t139 (sm t140 (sm t141 ee))))))))
def t142 : X 16357786575 3823 10 := tP 0x1a0600c819b1e165e c62
def v1775 : XF 1775 := xx ee
def v2799 : XF 2799 := xx ee
def v3815 : XF 3815 := xx ee
def v3819 : XF 3819 := xx ee
def s3823 : XF 3823 := fin (sp LW11 v1775 (sp LW10 v2799 (sp LW3 v3815 (sp LW2 v3819 (zz (sm t142 ee))))))
def t143 : X 25087967255 3831 10 := tP 0x5809e10515231235c3a24564dc52269f71d8a3 c12
def v1783 : XF 1783 := xx ee
def v3827 : XF 3827 := xx ee
def v3829 : XF 3829 := xx ee
def s3831 : XF 3831 := fin (sp LW11 v1783 (sp LW9 v3319 (sp LW2 v3827 (sp LW1 v3829 (zz (sm t143 ee))))))
def t144 : X 42530402343 3835 10 := tP 0x5809e14c35d3a369f c12
def v2811 : XF 2811 := xx ee
def v3833 : XF 3833 := xx ee
def s3835 : XF 3835 := fin (sp LW10 v2811 (sp LW9 v3323 (sp LW3 v3827 (sp LW1 v3833 (zz (sm t144 ee))))))
def t145 : X 59993193920 3837 12 := tP 0x0 c54
def v3836 : XF 3836 := xx ee
def s3837 : XF 3837 := fin (sp LW9 v3325 (sp LW0 v3836 (zz (sm t145 ee))))
def t146 : X 59993190455 3838 12 := tP 0x604708810a14b c54
def s3838 : XF 3838 := fin (sp LW9 v3326 (sp LW1 v3836 (zz (sm t146 ee))))
def t147 : X 7633633287 339 7 := tP 0x0 c39
def t148 : X 7633633728 339 7 := tP 0x6047088 c39
def c63 : X 7633633735 339 8 := xx (sm t147 (sm t148 ee))
def t149 : X 7633633735 851 8 := tP 0x0 c63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c64 : X 11995710155 595 8 := xx ee
def t150 : X 11995710155 851 8 := tP 0x0 c64
def t151 : X 15032386446 787 7 := tP 0x0 c13
def c65 : X 6543114630 275 5 := xx ee
def t152 : X 6543114630 787 5 := tP 0x0 c65
def c66 : X 15267267470 787 8 := xx (sm t151 (sm t152 ee))
def t153 : X 15267267470 851 8 := tP 0x0 c66
def t154 : X 16106128335 851 8 := tP 0x190600c819a1e165e69e6de c66
def t155 : X 16357785615 851 8 := tP 0x1a0600c619b1e121b65e6e1 c63
def t156 : X 16357786560 851 8 := tP 0x1a0600c819b1e121a65e6a0 c64
def c67 : X 16357786575 851 10 := xx (sm t149 (sm t150 (sm t153 (sm t154 (sm t155 (sm t156 ee))))))
def t157 : X 16357786575 3935 10 := tP 0x0 c67
def v1887 : XF 1887 := xx ee
def v2911 : XF 2911 := xx ee
def v3927 : XF 3927 := xx ee
def v3931 : XF 3931 := xx ee
def s3935 : XF 3935 := fin (sp LW11 v1887 (sp LW10 v2911 (sp LW3 v3927 (sp LW2 v3931 (zz (sm t157 ee))))))
def t158 : X 7633633735 867 8 := tP 0x218862065f69e c63
def c68 : X 11995710155 611 8 := xx ee
def t159 : X 11995710155 867 8 := tP 0x0 c68
def t160 : X 15032386446 803 6 := tP 0x30430c51cc20e2513213a045f61f6a0761 c6
def c69 : X 3271557315 83 5 := xx ee
def t161 : X 6543114630 803 5 := tP 0x218862065f6a07a0 c69
def c70 : X 3271569600 86 5 := xx ee
def t162 : X 10905191050 803 5 := tP 0x460cc18c1cc24d30d62165f6e17a1 c70
def c71 : X 14176747533 816 5 := xx ee
def t163 : X 15267266574 803 5 := tP 0x1905909a0db61979f c71
def c72 : X 11811160779 674 5 := xx ee
def t164 : X 15267267456 803 5 := tP 0x190470df19b1c921926166169f79f7e1821 c72
def c73 : X 3271557123 81 4 := xx ee
def t165 : X 6543114246 803 4 := tP 0x262065f6a07a0 c73
def t166 : X 6543114624 803 4 := tP 0x80471c862065f6a07a0 c73
def t167 : X 10905190410 803 4 := tP 0x362165f6e17a1 c73
def c74 : X 15267267470 803 8 := xx (sm t160 (sm t161 (sm t162 (sm t163 (sm t164 (sm t165 (sm t166 (sm t167 ee))))))))
def t168 : X 15267267470 867 8 := tP 0x0 c74
def t169 : X 16357785615 867 8 := tP 0x1905809a0db79f c56
def c75 : X 16357786575 867 10 := xx (sm t158 (sm t159 (sm t168 (sm t169 ee))))
def t170 : X 16357786575 3951 10 := tP 0x0 c75
def v1903 : XF 1903 := xx ee
def v2927 : XF 2927 := xx ee
def v3943 : XF 3943 := xx ee
def v3947 : XF 3947 := xx ee
def s3951 : XF 3951 := fin (sp LW11 v1903 (sp LW10 v2927 (sp LW3 v3943 (sp LW2 v3947 (zz (sm t170 ee))))))
def t171 : X 32220120990 3959 10 := tP 0x441051ca28b3623a03e145f4e252056159f8a3 c5
def v3895 : XF 3895 := xx ee
def v3955 : XF 3955 := xx ee
def s3959 : XF 3959 := fin (sp LW11 v1911 (sp LW6 v3895 (sp LW4 v3943 (sp LW2 v3955 (zz (sm t171 ee))))))
def t172 : X 42530402343 3963 10 := tP 0x1a06014e31d36365e c12
def v3451 : XF 3451 := xx ee
def v3961 : XF 3961 := xx ee
def s3963 : XF 3963 := fin (sp LW10 v2939 (sp LW9 v3451 (sp LW3 v3955 (sp LW1 v3961 (zz (sm t172 ee))))))
def t173 : X 869219520 3965 10 := tP 0x520970d61531921cc2112502972cd31635839d3dc41345949959d5dc61f6607217637e0 c5
def v3709 : XF 3709 := xx ee
def v3933 : XF 3933 := xx ee
def v3964 : XF 3964 := xx ee
def s3965 : XF 3965 := fin (sp LW9 v3453 (sp LW8 v3709 (sp LW5 v3933 (sp LW0 v3964 (zz (sm t173 ee))))))
def t174 : X 869216307 3966 10 := tP 0x20520970d61161531cc2112502cd35839d3dc4114594994d859d5dc61f6607217637e1821863 c5
def v3454 : XF 3454 := xx ee
def v3710 : XF 3710 := xx ee
def v3934 : XF 3934 := xx ee
def s3966 : XF 3966 := fin (sp LW9 v3454 (sp LW8 v3710 (sp LW5 v3934 (sp LW1 v3964 (zz (sm t174 ee))))))
def t175 : X 16357786575 3999 10 := tP 0x1a0600c819b1e165e c75
def v3991 : XF 3991 := xx ee
def v3995 : XF 3995 := xx ee
def s3999 : XF 3999 := fin (sp LW11 v1951 (sp LW10 v2975 (sp LW3 v3991 (sp LW2 v3995 (zz (sm t175 ee))))))
def t176 : X 869216307 4015 10 := tP 0x20530970d61161521cd2112502cc30d3533923d641145749759761f6607217637e0823 c5
def v3503 : XF 3503 := xx ee
def v3759 : XF 3759 := xx ee
def v3983 : XF 3983 := xx ee
def v4013 : XF 4013 := xx ee
def s4015 : XF 4015 := fin (sp LW9 v3503 (sp LW8 v3759 (sp LW5 v3983 (sp LW1 v4013 (zz (sm t176 ee))))))
def t177 : X 25087967255 4023 10 := tP 0x206009a10515431436239c4564944e251c62065f69f71d76279f8a3 c12
def v1975 : XF 1975 := xx ee
def v3511 : XF 3511 := xx ee
def v4019 : XF 4019 := xx ee
def v4021 : XF 4021 := xx ee
def s4023 : XF 4023 := fin (sp LW11 v1975 (sp LW9 v3511 (sp LW2 v4019 (sp LW1 v4021 (zz (sm t177 ee))))))
def t178 : X 40349356032 348 7 := tP 0x0 c1
def t179 : X 40358903808 348 7 := tP 0x312394457 c1
def c76 : X 40359055360 348 8 := xx (sm t178 (sm t179 ee))
def t180 : X 460064448 746 8 := tP 0x18c1ce2512943134594954d751955a59d5db61a65e69b6e07237607a0 c76
def t181 : X 20724843712 746 8 := tP 0x1f09e16219f1de2a231339245649361e65a69f71d76279f7e08a3 c10
def t182 : X 27269531200 746 8 := tP 0x4908614a1891e121e2e23553924564a155e5a261e6e172279f7e18218a3 c2
def t183 : X 29451091968 746 8 := tP 0x1f06109e16231335539245649f4e155e5a262165e6df7228218a3 c11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c77 : X 29451093696 746 10 := xx (sm t180 (sm t181 (sm t182 (sm t183 ee))))
def t184 : X 49073544000 4027 10 := tP 0x19b1c920926128f2cf3123933d545649d4d556365b69b6de71d7e18218a3 c77
def v3003 : XF 3003 := xx ee
def v3899 : XF 3899 := xx ee
def v4026 : XF 4026 := xx ee
def s4027 : XF 4027 := fin (sp LW10 v3003 (sp LW7 v3899 (sp LW3 v4019 (sp LW0 v4026 (zz (sm t184 ee))))))
def t185 : X 59993193920 4029 12 := tP 0x18830e49462065f69e722763 c54
def v3517 : XF 3517 := xx ee
def v4028 : XF 4028 := xx ee
def s4029 : XF 4029 := fin (sp LW9 v3517 (sp LW0 v4028 (zz (sm t185 ee))))
def t186 : X 16357786575 4030 10 := tP 0x0 c62
def v1982 : XF 1982 := xx ee
def v3006 : XF 3006 := xx ee
def v4022 : XF 4022 := xx ee
def s4030 : XF 4030 := fin (sp LW11 v1982 (sp LW10 v3006 (sp LW3 v4022 (sp LW2 v4026 (zz (sm t186 ee))))))
def c78 : XT 13197608354125 13194139676707 197 5 := xx ee
def t187 : XT 13197608354125 13194139676707 213 5 := tP 0x0 c78
def t188 : XT 13197608354125 13194726879232 213 5 := tP 0x1905815d30d619aab c78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c79 : XT 13197608354125 13194726879267 213 8 := xx (sm t187 (sm t188 ee))
def t189 : XT 299070631575885 299067162904868 775 5 := tP 0x20451881cb3984597ac7f0 c69
def c80 : XT 299070631575885 299067162935340 773 5 := xx ee
def t190 : XT 299070631575885 299067162935340 775 5 := tP 0x0 c80
def c81 : XT 299070631575885 299067162938112 774 5 := xx ee
def t191 : XT 299070631575885 299067162938112 775 5 := tP 0x0 c81
def t192 : XT 299070631575885 299067162902564 775 4 := tP 0x20453984597ac7f0 c73
def t193 : XT 299070631575885 299067162904832 775 4 := tP 0x804b3984597ac7f0 c73
def c82 : XT 281478445531469 281474976877096 519 4 := xx ee
def t194 : XT 299070631575885 281474976877096 775 4 := tP 0x0 c82
def c83 : XT 299070631575885 299067162757932 771 4 := xx ee
def t195 : XT 299070631575885 299067162757932 775 4 := tP 0x0 c83
def c84 : XT 281478445531469 281474976713256 515 3 := xx ee
def t196 : XT 299070631575885 281474976713256 775 3 := tP 0x0 c84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c85 : XT 299070631575885 299067162938156 775 8 := xx (sm t189 (sm t190 (sm t191 (sm t192 (sm t193 (sm t194 (sm t195 (sm t196 ee))))))))
def c86 : X 294707293585443 249 8 := xx ee
def t197 : X 294707293585443 505 8 := tP 0x0 c86
def t198 : X 303505568170021 505 8 := tP 0x1a05809815d4944d462065e69e7637a07e0aacaec c86
def t199 : X 307904705462310 505 8 := tP 0x249462065f6a07637a0aac c86
def c87 : X 312261966823463 473 8 := xx ee
def t200 : X 312261966823463 505 8 := tP 0x0 c87
def t201 : X 312303188443175 505 8 := tP 0x249462065f69e7637a0aac c87
def t202 : X 312303842754560 505 8 := tP 0x1a05809915d4944d462065e69f76379f7e0aacaec c87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c88 : X 312303842754599 505 10 := xx (sm t197 (sm t198 (sm t199 (sm t200 (sm t201 (sm t202 ee))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x2047 : E 68719476735 2047 14 [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184] := extRoot 2047 6 14 68719476735 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,1116964193296] (fun w : ℕ => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 8726282760 then 558482096648 else if w = 17452565520 then 1116964193296 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2543241547776,68786716672,7),(2582349086757,2200096997381,7),(2652142460928,277025521664,7),(2405181829155,137439084545,7),(2652779839488,2201271402496,7),(206745776163,206192115713,8),(2473901345580,2473901293836,8),(2722600058919,3330277381,10)]) (by decide +kernel) (bc (tV 0x7a48268e9 c1) (bc (tV 0x10450850c51e321e2607a37e98248669a9 c13) (bc (tV 0x30e34e62069f7637a67e08258e99a9 c1) (bc (tV 0xe05815a30d35d39d69d7a58248e9925 c1) (bc (tV 0x5d0990da1e321f26065d69d7e98258669699a9 c13) (bc (tV 0x92a96b c79) (bc (tV 0x9aca70 c85) (bc (tV 0x92a96b9aca70 c88) ball_nil)))))))))
def v1023 : XF 1023 := xx ee
def v1535 : XF 1535 := xx ee
def v1791 : XF 1791 := xx ee
def v1919 : XF 1919 := xx ee
def v1983 : XF 1983 := xx ee
def s2047 : XF 2047 := fin (sp LW10 v1023 (sp LW9 v1535 (sp LW8 v1791 (sp LW7 v1919 (sp LW6 v1983 (sp LW5 s2015 (sp LW4 s2031 (sp LW3 s2039 (sp LW2 s2043 (sp LW1 s2045 (sp LW0 s2046 x2047)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x3071 : E 68719476735 3071 14 [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,140772393486368] := extRoot 3071 6 14 68719476735 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,1134416758816] (fun w : ℕ => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 8726282760 then 558482096648 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2565174722560,275955843072,7),(2405505433600,68757225472,7),(2611345883158,137443147780,7),(2565169217557,2200096997381,7),(2635331534848,2201271402496,7),(206482178067,206196178945,8),(2473908504348,2473905357068,8),(2705147561408,3326083392,10)]) (by decide +kernel) (bc (tV 0x31439245649462069e7627a68248a48e9926 c1) (bc (tV 0x31239345665a71d7a48258e9 c1) (bc (tV 0x4c08e1113133944564d851a59d7a58268e9 c1) (bc (tV 0x10440840c41e221e2607a27e98248669a9 c13) (bc (tV 0x5c0990da1e221f26065c69c7e98258669699a9 c13) (bc (tV 0x10531235345671d92a96b c79) (bc (tV 0x10528b3943d54569aca70 c85) (bc (tV 0x604708814a59771d8a392a96b9aca70 c88) ball_nil)))))))))
def v2559 : XF 2559 := xx ee
def v2815 : XF 2815 := xx ee
def v2943 : XF 2943 := xx ee
def v3007 : XF 3007 := xx ee
def s3071 : XF 3071 := fin (sp LW11 v1023 (sp LW9 v2559 (sp LW8 v2815 (sp LW7 v2943 (sp LW6 v3007 (sp LW5 s3039 (sp LW4 s3055 (sp LW3 s3063 (sp LW2 s3067 (sp LW1 s3069 (sp LW0 s3070 x3071)))))))))))
def c89 : X 184550091 643 7 := xx ee
def c90 : X 42530242599 465 7 := xx ee
def t203 : X 25081937943 500 7 := tP 0x1a05809910515c62065e69f71d7628a3 c90
def c91 : X 385970199 468 6 := xx ee
def t204 : X 385970199 500 6 := tP 0x0 c91
def c92 : X 7633661959 469 6 := xx ee
def t205 : X 7633661959 500 6 := tP 0x1a05809930e34e62065e69f c92
def c93 : X 23991509014 421 6 := xx ee
def t206 : X 22900985877 500 6 := tP 0x105809a11c30d61979f c93
def t207 : X 24696156183 500 6 := tP 0x230e62065f69e7227a0 c91
def t208 : X 3271569411 500 5 := tP 0x1e04209f34e65a7e0 c40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c94 : X 25082032151 500 9 := xx (sm t203 (sm t204 (sm t205 (sm t206 (sm t207 (sm t208 ee))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x3583 : E 68719476735 3583 14 [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,70386196743184,140772393486368] := extRoot 3583 6 14 68719476735 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,567208379408,1134416758816] (fun w : ℕ => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2914135310362,551903297544,7),(3435974008874,137439084552,7),(2416992845835,2339683434505,7),(3436678479914,1237118353416,7),(2416992846528,2202244481088,7),(3367942393856,68853825536,7),(3848305606656,2199035969536,7),(1168919140928,1168365453376,8),(2984381513755,3388997641,9),(618901276224,618613702720,8)]) (by decide +kernel) (bc (tV 0x4c0ce11131139162269f7617a77e28258628e9967 c1) (bc (tV 0x4c0ce15835a3983dd45861a7a58288e9 c1) (bc (tV 0x1f06109e0de62165e69f7a57e9824925969 c39) (bc (tV 0x1b05d0d915b1991db25d6296686e5768 c89) (bc (tV 0x6109e0df1a11c92217e9824865929 c13) (bc (tV 0x31839d3dd45b69b7a48288e9 c1) (bc (tV 0x550970d61cf2112503d54174567e98288679e9 c13) (bc (tV 0x604b14924b31835d3dd45b65b92aa2b c79) (bc (tV 0x306109b0db12932936239c42762165f69f6e97257a97e98218628a49259679e9 c94) (bc (tV 0x604a14924a31835c45b49855c59b65b71d92a9eb c79) ball_nil)))))))))))
def v3327 : XF 3327 := xx ee
def v3455 : XF 3455 := xx ee
def v3519 : XF 3519 := xx ee
def s3583 : XF 3583 := fin (sp LW11 v1535 (sp LW10 v2559 (sp LW8 v3327 (sp LW7 v3455 (sp LW6 v3519 (sp LW5 s3551 (sp LW4 s3567 (sp LW3 s3575 (sp LW2 s3579 (sp LW1 s3581 (sp LW0 s3582 x3583)))))))))))
def c95 : X 184550091 579 6 := xx ee
def t209 : X 11995710144 482 6 := tP 0x1e0610df1c965b7e1 c95
def t210 : X 14176748352 482 6 := tP 0x60490c819e1e121e26065b6a06e0821 c95
def c96 : X 16357786560 482 8 := xx (sm t209 (sm t210 ee))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x3839 : E 68719476735 3839 14 [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,35193098371592,70386196743184,140772393486368] := extRoot 3839 6 14 68719476735 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,283604189704,567208379408,1134416758816] (fun w : ℕ => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 8726282760 then 283604189704 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2909840343062,551903297540,7),(3435973992486,137439084548,7),(2412697878535,2339683434501,7),(3436611371046,1237051244548,7),(3848304541696,2199035969536,7),(2412815319047,2202345144325,8),(3367875268608,68786716672,7),(1208580460544,1169372086272,8),(641381695488,619620335616,8),(2980019437591,3321888773,9)]) (by decide +kernel) (bc (tV 0x4c08e11131139162269f7607a77e28258e9 c1) (bc (tV 0x4c09815a35d39a45861d69d7a58288e9 c1) (bc (tV 0x1f06009e62065e69f7a57e9824 c39) (bc (tV 0x1a05d09a0d915919a1d925d6296686e5768968a29 c89) (bc (tV 0x540970d61ce2112503944174567e98288679e9 c13) (bc (tV 0x604708819f2192656206e9864925969 c96) (bc (tV 0x31839d45a7a48288e9 c1) (bc (tV 0x1104c14e31d35839145a62365e69d7607a082392aa2baab c79) (bc (tV 0x1605215431c35845a49651662265e69c7227607a282292a9ebaab c79) (bc (tV 0x206009a12932936239c42762065f69f72579f8a49299699e9 c94) ball_nil)))))))))))
def v3711 : XF 3711 := xx ee
def v3775 : XF 3775 := xx ee
def s3839 : XF 3839 := fin (sp LW11 v1791 (sp LW10 v2815 (sp LW9 v3327 (sp LW7 v3711 (sp LW6 v3775 (sp LW5 s3807 (sp LW4 s3823 (sp LW3 s3831 (sp LW2 s3835 (sp LW1 s3837 (sp LW0 s3838 x3839)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x3967 : E 68719476735 3967 14 [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,17596549185796,35193098371592,70386196743184,140772393486368] := extRoot 3967 6 14 68719476735 [63,4032,258048,16515072,1056964608,67645734912,69810262081,141802094852,283604189704,567208379408,1134416758816] (fun w : ℕ => if w = 1090785345 then 69810262081 else if w = 4363141380 then 141802094852 else if w = 8726282760 then 283604189704 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2405299126279,2267843395589,7),(2817817313299,549789368321,7),(3367841705984,68753162240,7),(3405422526464,1171485884416,7),(2554431799307,2477122387977,7),(2542620639947,2199023255625,7),(3476776181760,139586568192,7),(3848304009216,2199035969536,7),(1277752926246,1239098195972,8),(710822854678,689346445316,8),(2980019437591,3321888773,9)]) (by decide +kernel) (bc (tV 0x7a47e9825969 c39) (bc (tV 0xc04e11131c39845961965a69c71d7a78248e9927 c1) (bc (tV 0x31834e39d45965a7a48288e9 c1) (bc (tV 0x1f0630de1991dd2586296686e475f7a37e38e8928a29 c89) (bc (tV 0x308362165f69e7a67e9824929 c39) (bc (tV 0x21887e98248669299a9 c13) (bc (tV 0x3203603a345f62369f7607a57e38288e9969 c1) (bc (tV 0x530970d61cd2112503534174567e98288679e9 c13) (bc (tV 0x20453203633a045f62065f7637e096aa2b c79) (bc (tV 0x204410532036245f4e052259f62265f7607e282296a9eb c79) (bc (tV 0x1909f12931c3693a242769e7248a59699e9 c94) ball_nil))))))))))))
def v3903 : XF 3903 := xx ee
def s3967 : XF 3967 := fin (sp LW11 v1919 (sp LW10 v2943 (sp LW9 v3455 (sp LW8 v3711 (sp LW6 v3903 (sp LW5 s3935 (sp LW4 s3951 (sp LW3 s3959 (sp LW2 s3963 (sp LW1 s3965 (sp LW0 s3966 x3967)))))))))))
def c97 : X 29444015808 738 7 := xx ee
def t211 : X 452986587 739 7 := tP 0x1e05f0e11221c965b7e1 c97
def t212 : X 29444014107 739 7 := tP 0x308310562165f69e6de71d7628218a3 c90
def t213 : X 29444015808 739 7 := tP 0x0 c97
def c98 : X 29444015835 739 9 := xx (sm c58 (sm t211 (sm t212 (sm t213 ee))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4031 : E 68719476735 4031 14 [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] := extRoot 4031 6 14 68719476735 [63,4032,258048,16515072,1056964608,67645734912,70901047426,141802094852,283604189704,567208379408,1134416758816] (fun w : ℕ => if w = 2181570690 then 70901047426 else if w = 4363141380 then 141802094852 else if w = 8726282760 then 283604189704 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(3367254503459,68719607809,7),(2405299126279,2267843395589,7),(3404835323939,1171452329985,7),(3367841562659,1099545182209,7),(3573412960832,274878038080,7),(3848303742976,2199035969536,7),(3475702435840,138512826368,7),(2412815319047,2202345144325,8),(1277299937280,1238091563008,8),(710101172224,688339812352,8),(2696417379264,3456106816,9)]) (by decide +kernel) (bc (tV 0xe05815a31835d39a45a61d7a48288e9 c1) (bc (tV 0x1905809a7a47e9825969 c39) (bc (tV 0x1e0630df15f19e1df2636296686e4929 c89) (bc (tV 0xc04e15131161d65a7a88248e9928 c1) (bc (tV 0x18e2582da31839a3dd45a61d7a68288e9 c1) (bc (tV 0x520970d61cc2112503124174567e98288679e9 c13) (bc (tV 0x3203a345e62369e7607a58288e9969a29 c1) (bc (tV 0x604708819921f26469e6e9865969 c96) (bc (tV 0x1104e14c32336039145e61d65a69e7a396aa2baab c79) (bc (tV 0x1605415232236045e49661c65a6a272076082296a9ebaab c79) (bc (tV 0x190470df12419b1c92192612a665b6a16de7297a17e18218a59669a9 c98) ball_nil))))))))))))
def s4031 : XF 4031 := fin (sp LW11 v1983 (sp LW10 v3007 (sp LW9 v3519 (sp LW8 v3775 (sp LW7 v3903 (sp LW5 s3999 (sp LW4 s4015 (sp LW3 s4023 (sp LW2 s4027 (sp LW1 s4029 (sp LW0 s4030 x4031)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4063 : E 68719476735 4063 14 [68719476799,137438957504,274878164992,549772328960,1100568592384,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] := extRoot 4063 6 14 68719476735 [68719476799,137438957504,274878164992,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : ℕ => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 16515072 then 549772328960 else if w = 1056964608 then 1100568592384 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2415919104650,139586437128,7),(2617782591872,277025390848,7),(2579128000546,70867091456,7),(3372706955269,3299675734021,7),(3442516951424,2338710356224,7),(2418066588428,2199023255820,7),(3609400053760,1100585500672,7),(3075209363456,2199035969536,7),(384399728678,345744998404,8),(642103377942,620626968580,8),(3649765928967,3321888773,9)]) (by decide +kernel) (bc (tV 0x4c0ce1d12583113984656256a576479f7e58218648e9925 c1) (bc (tV 0x1cc21130d3584666a676579f7e68e9 c1) (bc (tV 0x4c14e3584646a476679f7e48238e9926 c1) (bc (tV 0x646687e9 c39) (bc (tV 0x1906809a1d92286196656a879f7e9968 c39) (bc (tV 0x641e57e9 c13) (bc (tV 0x31839d4686a87668238e9 c1) (bc (tV 0x670970d61e62112504274575e67e98238628a68e79a9 c13) (bc (tV 0x204e16030e45f62065f7637e092a9ab c79) (bc (tV 0x205410516031435345f4d459f62065f7627e092a9eb c79) (bc (tV 0x1f06009e12930d34e42662065e69f7248a8929a29 c94) ball_nil))))))))))))
def v4047 : XF 4047 := xx ee
def v4055 : XF 4055 := xx ee
def v4059 : XF 4059 := xx ee
def v4061 : XF 4061 := xx ee
def v4062 : XF 4062 := xx ee
def s4063 : XF 4063 := fin (sp LW11 s2015 (sp LW10 s3039 (sp LW9 s3551 (sp LW8 s3807 (sp LW7 s3935 (sp LW6 s3999 (sp LW4 v4047 (sp LW3 v4055 (sp LW2 v4059 (sp LW1 v4061 (sp LW0 v4062 x4063)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4079 : E 68719476735 4079 14 [68719476799,137438957504,274878164992,549772328960,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] := extRoot 4079 6 14 68719476735 [68719476799,137438957504,274878164992,549772328960,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : ℕ => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 16515072 then 549772328960 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2543191203874,68753162240,7),(3023963758592,274915655680,7),(3370525917187,2270997512193,7),(2817549664259,549789368321,7),(2542721327110,343698046980,7),(2611910682752,137472638976,7),(3024475062272,2199035969536,7),(3612671623168,1099578867712,7),(3374887993351,2202345144325,8),(1414738890752,1375530516480,8),(1672173846528,1650412486656,8),(3516689023691,3388997705,9)]) (by decide +kernel) (bc (tV 0x4c14e35846465a6a47667a48268e9 c1) (bc (tV 0x30d3904664e659862665a6a671d7677a68278e9 c1) (bc (tV 0x1f06809e62866469f7a47e9828a29 c39) (bc (tV 0xc04e3133924674a74da62765d7647a48278e9 c1) (bc (tV 0x240a40e41a61cd24e3643a66296a46e49269a9 c89) (bc (tV 0x1cc2ce35846565a6a57667a58268e9 c1) (bc (tV 0x670970d61e62112504274575e67267677e98278669a9 c13) (bc (tV 0x3203a34686236a87667a88268e9a29 c1) (bc (tV 0x60470882646e9868a29 c96) (bc (tV 0x1106315d30e36039145a61a65e6a37637a39aaa2b c79) (bc (tV 0x1606215c31436045a49652259c61c65e6a27207607a28229eaa2b c79) (bc (tV 0x1242a57298a8a29 c98) ball_nil)))))))))))))
def v4071 : XF 4071 := xx ee
def v4075 : XF 4075 := xx ee
def v4077 : XF 4077 := xx ee
def v4078 : XF 4078 := xx ee
def s4079 : XF 4079 := fin (sp LW11 s2031 (sp LW10 s3055 (sp LW9 s3567 (sp LW8 s3823 (sp LW7 s3951 (sp LW6 s4015 (sp LW5 v4047 (sp LW3 v4071 (sp LW2 v4075 (sp LW1 v4077 (sp LW0 v4078 x4079)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4087 : E 68719476735 4087 14 [68719476799,137438957504,274878164992,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] := extRoot 4087 6 14 68719476735 [68719476799,137438957504,274878164992,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : ℕ => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2405187978776,137443147784,7),(2886507693120,549760008256,7),(2817805254674,68757225472,7),(2405184045641,2199023255625,7),(3854835384320,2201271402496,7),(618799038483,618513039361,8),(3388734439444,1099515822084,7),(3372624379909,2200096997381,7),(2886303220032,2199090364736,7),(1260578669952,1239102259456,8),(3946461265947,3393191945,10)]) (by decide +kernel) (bc (tV 0xcc10e25129831839146555a59d6256a57647a48258e9 c1) (bc (tV 0x18c28e31c3984674a759a69c71d7657a58278e9 c1) (bc (tV 0x4c10e30e4644e459861c65a71d7677a78248e9927 c1) (bc (tV 0x10640a41a41e52244a55647e9825864929 c13) (bc (tV 0x670990da1e821f2604e751965a6a87e98278689e9a29 c13) (bc (tV 0x5810515231235c4564dc71d92a9eb c79) (bc (tV 0x8c10e3223a04685285986206a27647a08288e9 c1) (bc (tV 0x10640a40e41e821e2604a45287e9824868a29 c13) (bc (tV 0x650880c61a51e721a25849a5256276a77e98258679699e9 c13) (bc (tV 0x80601541c82202943143624564d452262065f7627e096aa2b c79) (bc (tV 0x5809e0de1051524dc52256259769f6df71d8218a392a9eba2ca70 c88) ball_nil))))))))))))
def v4083 : XF 4083 := xx ee
def v4085 : XF 4085 := xx ee
def v4086 : XF 4086 := xx ee
def s4087 : XF 4087 := fin (sp LW11 s2039 (sp LW10 s3063 (sp LW9 s3575 (sp LW8 s3831 (sp LW7 s3959 (sp LW6 s4023 (sp LW5 v4055 (sp LW4 v4071 (sp LW2 v4083 (sp LW1 v4085 (sp LW0 v4086 x4087)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4091 : E 68719476735 4091 14 [68719476799,137438957504,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] := extRoot 4091 6 14 68719476735 [68719476799,137438957504,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : ℕ => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 16515072 then 274894422016 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2405181852200,137439084552,7),(2886771808320,549755945024,7),(2818069110818,68753162240,7),(2405181723209,2199023255625,7),(3854833836032,2201271402496,7),(619062636579,618508976129,8),(3405909213220,1099511758852,7),(3372623089669,2200096997381,7),(2886301929792,2199090364736,7),(1277752928640,1239098196224,8),(4028260055488,3322020160,10)]) (by decide +kernel) (bc (tV 0xcc14e2582da31a3983dd4657647a58248e9925 c1) (bc (tV 0x18e2da31d39846761a7657a78258e9967 c1) (bc (tV 0x4c14e30e35846461d65a7677a48278e9 c1) (bc (tV 0x10640a41a41e52243253e47e9825864929 c13) (bc (tV 0x670990da1e821f26036739965a6a87e98278689e9a29 c13) (bc (tV 0x5814c35d92a9eb c79) (bc (tV 0x8c1583233a04686a37647a88e9929a29 c1) (bc (tV 0x10640a40e41e821e2603243a87e9824868a29 c13) (bc (tV 0x650880c61a51e721a25831a3a56276a77e98258679699e9 c13) (bc (tV 0x806014e1c82202ce30e36362065f7637e096aa2b c79) (bc (tV 0x605809e14c1d821e2cc3123533944574dd52369f96a9eba2ca70 c88) ball_nil))))))))))))
def v4089 : XF 4089 := xx ee
def v4090 : XF 4090 := xx ee
def s4091 : XF 4091 := fin (sp LW11 s2043 (sp LW10 s3067 (sp LW9 s3579 (sp LW8 s3835 (sp LW7 s3963 (sp LW6 s4027 (sp LW5 v4059 (sp LW4 v4075 (sp LW3 v4083 (sp LW1 v4089 (sp LW0 v4090 x4091)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4093 : E 68719476735 4093 14 [68719476799,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] := extRoot 4093 6 14 68719476735 [68719476799,137439211520,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : ℕ => if w = 63 then 68719476799 else if w = 258048 then 137439211520 else if w = 16515072 then 274894422016 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2886771808320,549755945024,7),(2611344643136,137443147840,7),(3023708094656,274911461440,7),(3854833811840,3300783030528,7),(3859195888256,2201338511360,7),(3474628692224,1099511759104,7),(2611352898560,2199035969536,7),(687782115520,687228452928,8),(3993363313088,3321889088,9),(824957469888,824671469632,8)]) (by decide +kernel) (bc (tV 0x18e2da31839d4676a77657a58278e9 c1) (bc (tV 0x18e29139041846549a59d61a69d7667a68258e9966 c1) (bc (tV 0x18c1ce3123934664a64da65d69d7677a68278e9 c1) (bc (tV 0x1a0670991da22762066869f7a77e98299e8a29 c39) (bc (tV 0x670990db1e821f2616676e77e9828a29 c13) (bc (tV 0x20c2d83203a34686236a87657a08238e9968 c1) (bc (tV 0x660970d61e52112502a62d74164655a55e57e98258669699a9 c13) (bc (tV 0x1105d14b1911dd35896a9eb c79) (bc (tV 0x60470881294257278a89699e9a29 c94) (bc (tV 0x1605c14a1961dc3123584564d871d9aa9eb c79) ball_nil)))))))))))
def v4092 : XF 4092 := xx ee
def s4093 : XF 4093 := fin (sp LW11 s2045 (sp LW10 s3069 (sp LW9 s3581 (sp LW8 s3837 (sp LW7 s3965 (sp LW6 s4029 (sp LW5 v4061 (sp LW4 v4077 (sp LW3 v4085 (sp LW2 v4089 (sp LW0 v4092 x4093)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4094 : E 68719476735 4094 14 [137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] := extRoot 4094 6 14 68719476735 [68719480768,137439211520,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : ℕ => if w = 4032 then 68719480768 else if w = 258048 then 137439211520 else if w = 16515072 then 274894422016 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(2886771806241,549755944961,7),(2611344642065,137443147777,7),(3023708094467,274911461377,7),(3854833811462,3300783030276,7),(2611352895536,2199035969536,7),(3474628689956,1099511758852,7),(3855924330503,2202345144325,8),(687782113315,687228452865,8),(824957468691,824671469569,8),(3993363312647,3321888773,9)]) (by decide +kernel) (bc (tV 0xe15a31839d4676a77657a58278e9 c1) (bc (tV 0xe11139041846549a59d61a69d7667a68258e9966 c1) (bc (tV 0xc04e3123934664a64da65d69d7677a68278e9 c1) (bc (tV 0x1a06709962066869f7a87e98279e9a29 c39) (bc (tV 0x660970d61261571e52112504164655a55e57e98258669699a9 c13) (bc (tV 0x8c1583203a34686236a87657a08238e9968 c1) (bc (tV 0x60470881991d821a2676e979f868a29 c96) (bc (tV 0x1105d35896a9eb c79) (bc (tV 0x1605c1053123584564d871d9aa9eb c79) (bc (tV 0x1294257278a89699e9a29 c94) ball_nil)))))))))))
def s4094 : XF 4094 := fin (sp LW11 s2046 (sp LW10 s3070 (sp LW9 s3582 (sp LW8 s3838 (sp LW7 s3966 (sp LW6 s4030 (sp LW5 v4062 (sp LW4 v4078 (sp LW3 v4086 (sp LW2 v4090 (sp LW1 v4092 x4094)))))))))))
def c99 : XT 70440932475213 351912440561712 3077 6 := xx ee
def c100 : XT 281478445531469 288075267702787 225 6 := xx ee
def c101 : XT 141840468803917 212756317863936 3096 6 := xx ee
def c102 : XT 318861840875853 319970969912064 818 7 := xx ee
def c103 : XT 2202492076365 6679747887949 867 8 := xx ee
def c104 : XT 20344433934669 90732263374848 1384 7 := xx ee
def c105 : XT 21993701376333 32992982466560 496 7 := xx ee
def c106 : XT 35187840909645 62672397665152 914 6 := xx ee
def t214 : XT 35187840909645 62672397665152 946 6 := tP 0x0 c106
def t215 : XT 35187840909645 62687430049792 946 6 := tP 0x1e021f26165a7e0aec c106
def c107 : XT 35187840909645 62687430050688 946 8 := xx (sm t214 (sm t215 ee))
def c108 : XT 145139003687245 461795571531817 2641 7 := xx ee
def c109 : XT 281547165008205 285941793030147 209 4 := xx ee
def t216 : XT 281547165008205 285941793030147 721 4 := tP 0x0 c109
def c110 : XT 281547165008205 316728236048394 657 4 := xx ee
def t217 : XT 281547165008205 316728236048394 721 4 := tP 0x0 c110
def t218 : XT 281547165008205 321126265782281 721 4 := tP 0x20830db16d21b2582ea62d92db2d c83
def c111 : XT 281547165008205 321126299336715 721 7 := xx (sm t216 (sm t217 (sm t218 ee)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c112 : XT 17595654865229 517652021202944 3436 9 := xx ee
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c113 : XT 140740957176141 145204942211689 2643 8 := xx ee
def c114 : XT 36287352537421 58357012496397 881 8 := xx ee
def c115 : XT 281478445531469 282711977623744 210 4 := xx ee
def t219 : XT 281478445531469 282711977623744 242 4 := tP 0x0 c115
def c116 : XT 281478445531469 303470577975301 353 4 := xx ee
def t220 : XT 281478445531469 283814660145344 242 4 := tP 0x1e08619e1de79f7e096aa6caac c116
def t221 : XT 281478445531469 284776783151104 242 4 := tP 0x1f09961f7e0a2aa6caac c116
def c117 : XT 281478445531469 284914222104768 242 7 := xx (sm t219 (sm t220 (sm t221 ee)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c118 : XT 1102980448589 465481727381545 2677 9 := xx ee
def c119 : XT 26391747887437 307869698253184 422 6 := xx ee
def t222 : XT 61576119976269 307869698253184 934 6 := tP 0x0 c119
def c120 : XT 61576119976269 343062660252544 930 6 := xx ee
def t223 : XT 61576119976269 343062660252544 934 6 := tP 0x0 c120
def c121 : XT 43983933931853 325466179281536 678 5 := xx ee
def t224 : XT 61576119976269 325466179281536 934 5 := tP 0x0 c121
def t225 : XT 61576119976269 334264419795712 934 5 := tP 0x1ce20e24f3603a03e17e0aec c121
def c122 : XT 61576119976269 343047627924352 902 5 := xx ee
def t226 : XT 61576119976269 343047627924352 934 5 := tP 0x0 c122
def t227 : XT 61576119976269 343062660308992 934 5 := tP 0x1e021f26134e7e0aec c122
def c123 : XT 61576119976269 343062660309888 934 8 := xx (sm t222 (sm t223 (sm t224 (sm t225 (sm t226 (sm t227 ee))))))
def c124 : XT 365934682440013 365931218677779 1229 7 := xx ee
def t228 : XT 367034194067789 365931218677779 1245 7 := tP 0x0 c124
def t229 : XT 367034194067789 366481288278035 1245 7 := tP 0x443504984dc59965c9e8aee c124
def c125 : XT 366759316160845 366756171087891 1241 7 := xx ee
def t230 : XT 367034194067789 366756171087891 1245 7 := tP 0x0 c125
def t231 : XT 367034194067789 366962329595904 1245 7 := tP 0x1605211331035049c4d859961965c9279e8aaeaee c124
def c126 : XT 296665449890125 296662032199683 221 6 := xx ee
def t232 : XT 367034194067789 296662032199683 1245 6 := tP 0x0 c126
def t233 : XT 367034194067789 358234921963537 1245 6 := tP 0x443504984dc59c65c9e8aee c126
def t234 : XT 367034194067789 362632985518098 1245 6 := tP 0x1605311631635341649661c9279a7aae c126
def c127 : XT 295565938262349 295562470240259 205 5 := xx ee
def t235 : XT 367034194067789 295562470240259 1245 5 := tP 0x0 c127
def c128 : XT 296115694076237 296112275599363 213 5 := xx ee
def t236 : XT 367034194067789 296112275599363 1245 5 := tP 0x0 c128
def t237 : XT 367034194067789 296387154280451 1245 5 := tP 0x3123539a7 c128
def t238 : XT 367034194067789 296593312722944 1245 5 := tP 0x1905830d493619928aab c127
def t239 : XT 367034194067789 357135125123089 1245 5 := tP 0x443504985999e8aee c128
def c129 : XT 367034194067789 367031049072659 1245 9 := xx (sm t228 (sm t229 (sm t230 (sm t231 (sm t232 (sm t233 (sm t234 (sm t235 (sm t236 (sm t237 (sm t238 (sm t239 ee))))))))))))
def c130 : X 788532207 979 7 := xx ee
def t240 : X 14176801613 883 7 := tP 0x1a0600c814e19b1e12cf3203e165e7607a1821 c130
def c131 : X 255591375 979 7 := xx ee
def t241 : X 31625054045 883 7 := tP 0x1a0600c812019b1e12a149c4e252056165e7a2 c131
def c132 : X 251659215 979 6 := xx ee
def t242 : X 14176748365 883 6 := tP 0x1a0600c819b1e165e7a0821 c132
def c133 : X 31625054016 882 6 := xx ee
def t243 : X 14176801600 883 6 := tP 0x19a26028e30e39c3e26de c133
def t244 : X 31625054016 883 6 := tP 0x0 c133
def c134 : X 486659933 851 6 := xx ee
def t245 : X 486659933 883 6 := tP 0x0 c134
def c135 : X 503441310 915 6 := xx ee
def t246 : X 31138633565 883 6 := tP 0x10490860c810a1871e121e2602a230d34f38f65e6a06e1722 c135
def c136 : X 14176748352 882 5 := xx ee
def t247 : X 14176748352 883 5 := tP 0x0 c136
def c137 : X 221512525 851 5 := xx ee
def t248 : X 218157901 883 5 := tP 0x3123943d5 c137
def t249 : X 486541149 883 5 := tP 0x80da11225829449455c c137
def c138 : X 117469639 467 5 := xx ee
def t250 : X 31625052189 883 5 := tP 0x1a0600e010619b1e122031c36239b65e6e17207a0822 c138
def c139 : X 22900987221 371 5 := xx ee
def t251 : X 22900987221 883 5 := tP 0x0 c139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c140 : X 31625172829 883 8 := xx (sm t240 (sm t241 (sm t242 (sm t243 (sm t244 (sm t245 (sm t246 (sm t247 (sm t248 (sm t249 (sm t250 (sm t251 ee))))))))))))
def t252 : X 342168451416909 2935 8 := tP 0x1242a532a3ac3ed4307288a9a2aa6caadb30 c140
def t253 : X 339955469517645 2903 6 := tP 0x1242a532a3ac3ed430728a2aaacb2db70 c134
def c141 : X 445783866497381 2391 6 := xx ee
def t254 : X 445783866497381 2903 6 := tP 0x0 c141
def c142 : X 480968372837229 2903 8 := xx (sm t253 (sm t254 ee))
def t255 : X 480968372837229 2935 8 := tP 0x0 c142
def c143 : X 483215714474861 2935 10 := xx (sm t252 (sm t255 ee))
def t256 : X 483215714474861 2943 10 := tP 0x0 c143
def t257 : X 483490603993965 2943 10 := tP 0x3123943d54579a7 c143
def c144 : X 483765482085229 2943 11 := xx (sm t256 (sm t257 ee))
def t258 : X 483765482085229 3071 11 := tP 0x0 c144
def t259 : X 489764499422191 3039 10 := tP 0x1a05e0c814e19b1e02cf31d3616637a382386392c96d9afa2aa6b c143
def t260 : X 490039389457391 3039 10 := tP 0x1a04c0c815419b1ce2d531d3943d54574954d751e5605e16637607a386392c96d9af9efa2aa6b c143
def c145 : X 490314267556847 3039 11 := xx (sm t259 (sm t260 ee))
def t261 : X 490314267556847 3071 11 := tP 0x0 c145
def c146 : X 492563756678127 3071 12 := xx (sm t258 (sm t261 ee))
def t262 : X 492563756678127 4095 12 := tP 0x0 c146
def c147 : X 315636190281735 497 6 := xx ee
def t263 : X 315636190281735 2549 6 := tP 0x0 c147
def c148 : X 463376119667305 2647 6 := xx ee
def t264 : X 439086905176099 2549 6 := tP 0x1e0430df16319e25f2e335e3de65f6df7a37e3929969aed c148
def c149 : X 456683453313063 2549 8 := xx (sm t263 (sm t264 ee))
def t265 : X 456683453313063 2557 8 := tP 0x0 c149
def t266 : X 456958341283879 2557 8 := tP 0x3123533944579a7 c149
def c150 : X 457233219350567 2557 9 := xx (sm t265 (sm t266 ee))
def t267 : X 457233219350567 3581 9 := tP 0x0 c150
def t268 : X 527344537960503 3581 9 := tP 0x5809e10c15235c3a24564dd52359c69f72292a9ae9efa2ba6c c150
def t269 : X 386572144607255 3581 8 := tP 0x10531235339445671d8a39a7baf c149
def t270 : X 456683453313063 3581 8 := tP 0x0 c149
def t271 : X 456958341283879 3581 8 := tP 0x3123533944579a7 c149
def c151 : X 510022866907187 3325 8 := xx ee
def t272 : X 510022866907187 3581 8 := tP 0x0 c151
def t273 : X 518821141499957 3581 8 := tP 0x1a05809811c15d30e34e4944d462065e69e7227637a07e0928a29aacaec c151
def t274 : X 523220278796342 3581 8 := tP 0x230e49462065f6a07227637a0a29aac c151
def t275 : X 525361337036855 3581 8 := tP 0x5809e10c15235c39f4564dd5226a37e38a392a9ae9efa2ba6c c151
def t276 : X 526518981718071 3581 8 := tP 0x206009810e15430e3623994564944e351c62065f7227637a07e08238a392c9ae9efa2ba6aaacaec c151
def t277 : X 527550696615936 3581 8 := tP 0x1a06010e15431c36239a45649d4e352065e92c9ae9efa2aa6b c151
def c152 : X 463925886229097 2655 7 := xx ee
def t278 : X 439636670165027 3581 7 := tP 0x1e0430df16319e25f2e335e3de4df55f6636e3929969aed c152
def t279 : X 448434944757797 3581 7 := tP 0x208319a2582dd30e39a3da49451855862069d6de7637a3968a29aacb2d c152
def t280 : X 452834082054182 3581 7 := tP 0x1a05a0830d915d19925a2dd30e35939a3d94944dd51a55d6206df7637e3928968a29aacaecb2d c152
def t281 : X 525086458904631 3581 7 := tP 0x20430860da1091542582d23183dc4564944d451855d59c61a65c69d6dc92c96a9ae9efa2baacaecb2eb6e c152
def t282 : X 526244103585847 3581 7 := tP 0x430860de1091522602d43203e24564d45205635a261e6df7607a27e38228a392a96c9ae9efa2ba6caeeb2eb6e c152
def t283 : X 527275818483712 3581 7 := tP 0x190df15319a2602d431c3e245649d4d951f56359965a6a06de71f79f7e28a392b96c9ae9efa2aa6baecb2eb6e c152
def c153 : X 481449420970816 2910 7 := xx ee
def t284 : X 454992320163879 3581 7 := tP 0x604808914b20934f4d565b925aed c153
def t285 : X 456133053411367 3581 7 := tP 0x604808914b18920930e34f4944d562069e6df7637a07e0925a29aacaed c153
def t286 : X 457164499873792 3581 7 := tP 0x19a2192582dd30e35a39a3da4944d951955962066069f6de7637a3968a29aacaedb2d c153
def c154 : X 486514568129454 2983 7 := xx ee
def t287 : X 507769082818611 3581 7 := tP 0x20530970d61161521cd2112502cc30d3533923d641145749759761f6607217637e08239279669a7a29aacb2fb6e c154
def c155 : X 508922499641395 3309 7 := xx ee
def t288 : X 508922499641395 3581 7 := tP 0x0 c155
def t289 : X 509747988791347 3581 7 := tP 0x604810914b21e2582d23183a23dc4564d852355d5a261e65c69f6dc72275e7a37e38a392596a9ae9efa2ba6eaecb2eb6e c153
def t290 : X 509954147430400 3581 7 := tP 0x1105010c14d31d35c4184594a34e259e5df61971d79f8a39269a89e9aafaeebaf c155
def t291 : X 516565209927733 3581 7 := tP 0x1105009010c14e31d35c39c41845a49c4dd51d59a5d861e69f7227639269a89e8a29aafaeeb2ebaf c155
def t292 : X 517720740679733 3581 7 := tP 0x1105009010e14c3233623a242045e4a34e25225a05de7e09269a99e9aafaeeb2e c155
def t293 : X 518546263375925 3581 7 := tP 0x608810914b19a2602d431c3a03e245649d56359c6de7207a28a392596c9ae9efa2aa6eb6e c153
def t294 : X 518752422023168 3581 7 := tP 0x520970d61541cc2112502ce31235839d3dc41745a4965da61a69d71d79f8238629279669a8aabb2fb6e c154
def t295 : X 520963273482294 3581 7 := tP 0x230e49465e69f72276379fa29aac c155
def t296 : X 522119861198902 3581 7 := tP 0x530970d61161541cd2112502ce3533943d64134574d75175978238629279669a7b2fb6e c154
def t297 : X 522945400668214 3581 7 := tP 0x4608810914b18821a2602d432039c3e24564944e051d56359c61a6626a26df7607e082392596c9ae9efa2ba6eaacaecb6e c153
def t298 : X 523151559319552 3581 7 := tP 0x1105010e14d32336239142045f49d4dc52059a5d965f6a272379f7e28229269a99e8a29aafaeeb2fbaf c155
def t299 : X 315636190281735 3581 6 := tP 0x0 c147
def t300 : X 368975595438099 3581 6 := tP 0x1e0430df10516219e25f2e23123d345649e4df5a265e6de71f75f7a27e29299699a79e9aedbaf c148
def t301 : X 377773870022677 3581 6 := tP 0x208310519a2582dc3143d245649a51859c6206a06de7207627a09689a79e8a29aacb2dbaf c148
def t302 : X 382173007314966 3581 6 := tP 0x1a05a0830d910515c19925a2dc3143d34564d951a59c62065a6df7627e09289689a79e8a29aacaecb2dbaf c148
def t303 : X 384348425289751 3581 6 := tP 0x20430850da1061541942582d23143dc4564984d859c61a65c69b6dc71d92c96a9ae9eaa2baacaeeb2db6ebaf c148
def t304 : X 385472247103511 3581 6 := tP 0x430850de1061521922602d43123e24564a04d45205a261e6df7607a27e282292a96c9ae9eca2ba6eb2db6ebaf c148
def t305 : X 386503425130496 3581 6 := tP 0x190df15319a2602d431c3e24564994df51f59a66069f6de7607a282292b96c9ae9eba2aa6caeeb2dbaf c148
def c156 : X 462825686735465 2639 6 := xx ee
def t306 : X 438536571334691 3581 6 := tP 0x1e0430df16319e25f2e335e3de4df55f7a37e3929969aed c156
def t307 : X 439086905176099 3581 6 := tP 0x1e0430df16319e25f2e335e3de65f6df7a37e3929969aed c148
def t308 : X 439361792114723 3581 6 := tP 0x1e0430df16319e25f2e33123d345749e4df5e365e6de79f7e39299699a79e9aed c148
def t309 : X 439567950688256 3581 6 := tP 0x1f0de1631992582dd30d35f3df4934de55e6237637a3929968a29aabaed c156
def t310 : X 446196193054757 3581 6 := tP 0x208319a2582dd30e39a3da49451855861d968aacb2d c156
def t311 : X 447334812373029 3581 6 := tP 0x8319e2602e339e3de5205607a3823969b2d c156
def t312 : X 447885179244581 3581 6 := tP 0x208319a2582dd30e39a3da6206a06de7637a3968a29aacb2d c148
def t313 : X 448160066699301 3581 6 := tP 0x208319a2582dd3143d245749a5185dd6206a06de7637a08239689a79e8a29aacb2d c148
def t314 : X 450594256609318 3581 6 := tP 0x1a05a0830d915d19925a2dd30e35939a3d94944dd51a55d928968aacaecb2d c156
def t315 : X 452284316278822 3581 6 := tP 0x1a05a0830d915d19925a2dd30e35939a3d962065d6df7637e3928968a29aacaecb2d c148
def t316 : X 452559203991590 3581 6 := tP 0x1a05a0830d915d19925a2dd3143d34574d951a5dd62065a6df7637e39289689a79e8a29aacaecb2d c148
def t317 : X 452765362577408 3581 6 := tP 0x190da15d19f2602e330d35939a3da4934dd51f55f6606a37607e3928969aabb2d c156
def t318 : X 454442554126375 3581 6 := tP 0x20430860da14e2582cc30e3583dd61a65d69b6dd92c96a9afa2baacaecb2d c148
def t319 : X 454717442097191 3581 6 := tP 0x20430860da1542582d23143dd4574984d85dd61a65d69b6dd92c96a9af9eaa2baacaefb2db6f c148
def t320 : X 455583287373863 3581 6 := tP 0x430860de14c2602ce3603e361e6df7607a37e382392a96c9afa2ba6cb2d c148
def t321 : X 455858175344679 3581 6 := tP 0x430860de1522602d43123e34574a04d45205e361e6df7607a37e382392a96c9af9eca2ba6fb2db6f c148
def t322 : X 456614733836288 3581 6 := tP 0x190df14d19a2602ce31d35939f3e36de7a082392b96c9afa2aa6baecb2d c148
def t323 : X 456889621807104 3581 6 := tP 0x190df15319a2602d431d3e34574994df51f5da66069f6de7607a07e382392b96c9af9eba2aa6caefb2d c148
def t324 : X 500124258603057 3581 6 := tP 0x170d61161521912502cc3123d64114574a35625975de7a38a39279669a79e9aafb6e c156
def t325 : X 505555010134016 3581 6 := tP 0x170d61531912502cd31d3573dc4164594a35625995df71f8a39279669a89e9a29aafaefb6e c156
def t326 : X 508647621525555 3581 6 := tP 0x1e0430de10615219f25e2d33223df4564a34de56359e7a292a96b9ae9efa6baabaeeb6e c156
def t327 : X 508853780164608 3581 6 := tP 0x170d11631962502e23123573d241145e4934e35575df7e28a392f96e9aa9eba6faabaeeb6e c156
def t328 : X 509679269314560 3581 6 := tP 0x1f0d915319e2582d23223dc4564a34df55d59961f65e71f7637a292b96a9ae9efa2ba6aaeeb6e c156
def t329 : X 512167146373172 3581 6 := tP 0x170970d61161541912502ce3143913d645749d51755c5975da71d9279669a79e8aafb2fb6e c156
def t330 : X 515464809107509 3581 6 := tP 0x170830d11061962502d63123903d241645749455692f96e9aa9ecaacb2eb6e c156
def t331 : X 516290331803701 3581 6 := tP 0x20830da10615419a2582d231a3dc45649451855d59861a69c92c96a9ae9efa2aaacb2eb6e c156
def t332 : X 517445862555701 3581 6 := tP 0x830de10615219e2602d431e3e24565205635a082292a96c9ae9efa6cb2eb6e c156
def t333 : X 520688395354166 3581 6 := tP 0x1a05a08310615419925a2d331c3d945649d4da51a55a59c69c71d92c96b9ae9efa2baabaeeb2eb6e c156
def t334 : X 520894554005504 3581 6 := tP 0x170d115d1962502dc3133573913d741d4594944d651d55959c5da65c71d92f96e9ab9eca2faacaeeb6e c156
def t335 : X 522876681191424 3581 6 := tP 0x190df15319a2602d431c3e245649d4d951f56359965a6a071f75f7e292b96c9ae9efa2ba6caabaeeb2eb6e c156
def c157 : X 500055539126272 3180 5 := xx ee
def t336 : X 367875765043219 3581 5 := tP 0xc0501113114a24d759f5de79f7e38a39269e9aaeaefbaf c157
def t337 : X 368906875961344 3581 5 := tP 0x31c4184594a24dc59e5df71f7e39a89e9aaeaef c157
def t338 : X 375552298188821 3581 5 := tP 0xc09011131c41845a49a51759c5d861e6a27237a39269a89e8a29aaeb2f c157
def t339 : X 376674006073365 3581 5 := tP 0xc09011132242045e49e5175a05e27a08239269a99e9aaeb2fbaf c157
def t340 : X 379950361739286 3581 5 := tP 0x4c09011131141149c4dc5175995da65e6a27238a39269e8a29aaeaeeb2f c157
def t341 : X 382104287838208 3581 5 := tP 0x32242045f49c4e252059a5d965f69c71f79f8238a39a99e8a29aaeaeeb2fbaf c157
def t342 : X 437986806345763 3581 5 := tP 0x100521563163574124524a359f5de7a37e28a39279a79e9aafaee c157
def t343 : X 438261693284387 3581 5 := tP 0xc0501513114a34d659f5de7e29269e9aafaee c157
def t344 : X 439018185699328 3581 5 := tP 0x31d3504184594a359e5df62365e75f7e29a89e9a29aafaeebaf c157
def t345 : X 439293072637952 3581 5 := tP 0x31d4184594a34dd59e5df75e79f7e28a39a89e9aafaeebaf c157
def t346 : X 445646427541541 3581 5 := tP 0x1009215631d39741845a4965985d861e6a27637a28a39279a8a29aafb2ebaf c157
def t347 : X 445921314996261 3581 5 := tP 0xc09015131d41845a49a51659d5d861e6a27639269a89e8a29aafb2ebaf c157
def t348 : X 446785046859813 3581 5 := tP 0x1009215632339742045e4965e08229279a9aafb2e c157
def t349 : X 447059934314533 3581 5 := tP 0xc09015132342045e49e5165a05e37a38229269a99e9aafb2e c157
def t350 : X 450044490833958 3581 5 := tP 0x4c09015231235639741245249d5995da65e6a27637a38a39279a79e8a29aafaefb2ebaf c157
def t351 : X 450319378546726 3581 5 := tP 0x4c09015131141149d4dd5165995da65e6a27637a28a39269e8a29aafaefb2ebaf c157
def t352 : X 452215596802048 3581 5 := tP 0x32336339042045f49d59a5d965d79f8229a99e8aafaefb2e c157
def t353 : X 452490484514816 3581 5 := tP 0x32342045f49d4e352059a5d965f69d79f8229a99e8a29aafaefb2e c157
def t354 : X 497872621998129 3581 5 := tP 0x1e122163929 c157
def t355 : X 500055539126272 3581 5 := tP 0x0 c157
def t356 : X 503302299787264 3581 5 := tP 0x30d49365e722763a29aab c157
def t357 : X 504454659645440 3581 5 := tP 0x30d49379faab c157
def t358 : X 511066762330164 3581 5 := tP 0x8c11215e30e3a24945237a28a3929aac c157
def t359 : X 512098426896384 3581 5 := tP 0x30e49469e722763a29aac c157
def c158 : X 465550446860864 2678 5 := xx ee
def t360 : X 437400065945635 3581 5 := tP 0x604914b19124d2cc34f49b4de5e161d6636e37a19259669e9aafaed c158
def t361 : X 448366225281024 3581 5 := tP 0x19124c2ce31d3913d845a49d51a5d862369b6de7607a38219669a89e8a29aafb2db6f c158
def t362 : X 451733932892198 3581 5 := tP 0x4608914b19124d2ce30e34e38f3d14d851b5dd6236df7607a07e08218639259669e8a29aafaefb2db6f c158
abbrev n0_m : ℕ := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev n0_g : ℕ := 125628140430783255395810804327439842557527034464107601226190758650360495292206662689684521173964721264557547390992324743797518747584381566967642491480326688465578042996164640
abbrev n0_b : ℕ := 145257537373093139051406242503602317957140633599123742368862388881378800100983571237383457482004491279636184527614279163623168999310098711484787980204339447606387751042820193
abbrev n0_ln : List (ℕ × ℕ) := [(457233219350567,10),(527344537960503,10),(386572144607255,9),(456683453313063,9),(456958341283879,9),(510022866907187,9),(518821141499957,9),(523220278796342,9),(525361337036855,9),(526518981718071,9),(527550696615936,9),(439636670165027,8),(448434944757797,8),(452834082054182,8),(525086458904631,8),(526244103585847,8),(527275818483712,8),(454992320163879,8),(456133053411367,8),(457164499873792,8),(507769082818611,8),(508922499641395,8),(509747988791347,8),(509954147430400,8),(516565209927733,8),(517720740679733,8),(518546263375925,8),(518752422023168,8),(520963273482294,8),(522119861198902,8),(522945400668214,8),(523151559319552,8),(315636190281735,7),(368975595438099,7),(377773870022677,7),(382173007314966,7),(384348425289751,7),(385472247103511,7),(386503425130496,7),(438536571334691,7),(439086905176099,7),(439361792114723,7),(439567950688256,7),(446196193054757,7),(447334812373029,7),(447885179244581,7),(448160066699301,7),(450594256609318,7),(452284316278822,7),(452559203991590,7),(452765362577408,7),(454442554126375,7),(454717442097191,7),(455583287373863,7),(455858175344679,7),(456614733836288,7),(456889621807104,7),(500124258603057,7),(505555010134016,7),(508647621525555,7),(508853780164608,7),(509679269314560,7),(512167146373172,7),(515464809107509,7),(516290331803701,7),(517445862555701,7),(520688395354166,7),(520894554005504,7),(522876681191424,7),(367875765043219,6),(368906875961344,6),(375552298188821,6),(376674006073365,6),(379950361739286,6),(382104287838208,6),(437986806345763,6),(438261693284387,6),(439018185699328,6),(439293072637952,6),(445646427541541,6),(445921314996261,6),(446785046859813,6),(447059934314533,6),(450044490833958,6),(450319378546726,6),(452215596802048,6),(452490484514816,6),(497872621998129,6),(500055539126272,6),(503302299787264,6),(504454659645440,6),(511066762330164,6),(512098426896384,6),(437400065945635,6),(448366225281024,6),(451733932892198,6)]
abbrev n0_f (k : ℕ) (s : St) : Bool := !noptF 527619416092727 3334602757 527616081489970 n0_m n0_g k s.ls s.pz s.ws
abbrev n0_k := kidsL 527619416092727 n0_m n0_g
abbrev n0_L : List St := ((rootsQ n0_m (mkInpwF 527619416092727 3334602757 n0_ln (inpA 3581)) (fun l => reqIn 527619416092727 [] l && okRoot n0_m n0_g n0_b 11 l)).map (fun l => (⟨0, Nat.sub n0_b (sumC l), l⟩ : St)))
abbrev n0_I : List W := mkInpwF 527619416092727 3334602757 n0_ln (inpA 3581)
abbrev n0_R : List St := [1023].map (rootM n0_b n0_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n0_e : n0_L = n0_R := by decide +kernel
abbrev n0_Y1 : List St := (n0_R).flatMap (n0_k 10)
def n0_h2 : (n0_Y1.take 12).all (n0_f 10) = true := by decide +kernel
def n0_h3 : ((n0_Y1.drop 12).take 7).all (n0_f 10) = true := by decide +kernel
def n0_h4 : (n0_Y1.drop 19).all (n0_f 10) = true := by decide +kernel
def n0_h1 : (n0_R).all (n0_f 11) = true := expand_refute _ _ _ _ _ 8 _ (by decide +kernel) (all_first n0_Y1 (n0_f 10) 12 n0_h2 (all_next n0_Y1 (n0_f 10) 12 7 n0_h3 n0_h4))
def n0_h0 : (n0_L).all (n0_f 11) = true := all_of_eq n0_e n0_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n0_c : checkNodeS 3468820813 527619416092727 3334602757 527616081489970 n0_m n0_g n0_b 11 n0_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n0_u : E 527619416092727 3581 11 [] := prove_rootFreeF n0_c (sm t267 (sm t268 (sm t269 (sm t270 (sm t271 (sm t272 (sm t273 (sm t274 (sm t275 (sm t276 (sm t277 (sm t278 (sm t279 (sm t280 (sm t281 (sm t282 (sm t283 (sm t284 (sm t285 (sm t286 (sm t287 (sm t288 (sm t289 (sm t290 (sm t291 (sm t292 (sm t293 (sm t294 (sm t295 (sm t296 (sm t297 (sm t298 (sm t299 (sm t300 (sm t301 (sm t302 (sm t303 (sm t304 (sm t305 (sm t306 (sm t307 (sm t308 (sm t309 (sm t310 (sm t311 (sm t312 (sm t313 (sm t314 (sm t315 (sm t316 (sm t317 (sm t318 (sm t319 (sm t320 (sm t321 (sm t322 (sm t323 (sm t324 (sm t325 (sm t326 (sm t327 (sm t328 (sm t329 (sm t330 (sm t331 (sm t332 (sm t333 (sm t334 (sm t335 (sm t336 (sm t337 (sm t338 (sm t339 (sm t340 (sm t341 (sm t342 (sm t343 (sm t344 (sm t345 (sm t346 (sm t347 (sm t348 (sm t349 (sm t350 (sm t351 (sm t352 (sm t353 (sm t354 (sm t355 (sm t356 (sm t357 (sm t358 (sm t359 (sm t360 (sm t361 (sm t362 ee)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (rootsQ_all n0_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c159 : X 527619416092727 3581 11 := fin n0_u
def t363 : X 527619416092727 3583 11 := tP 0x0 c159
def t364 : X 527688135572928 3583 11 := tP 0x604708810a14b925 c159
def c160 : X 527756855049719 3583 12 := xx (sm t363 (sm t364 ee))
def t365 : X 527756855049719 4095 12 := tP 0x0 c160
def t366 : X 545215965278267 3839 11 := tP 0x8338f51569b821b2d c159
def c161 : X 342099731940160 882 6 := xx ee
def t367 : X 342099731940160 2934 6 := tP 0x0 c161
def t368 : X 447953898723648 2934 6 := tP 0x80c614b19a2582dd30e39a3da62069d6de7637a0823925968a29aacb2d c148
def c162 : X 483146994998080 2934 8 := xx (sm t367 (sm t368 ee))
def t369 : X 483146994998080 2942 8 := tP 0x0 c162
def t370 : X 483421884517184 2942 8 := tP 0x3123943d54579a7 c162
def c163 : X 483696762608448 2942 9 := xx (sm t369 (sm t370 ee))
def t371 : X 472722013338347 2815 9 := tP 0x804e0d415a1881de21424e2da36038f3e04e151556166369b6e37a1929969aecb2d c163
def c164 : X 332270481179339 739 6 := xx ee
def t372 : X 332270481179339 2791 6 := tP 0x0 c164
def c165 : X 464518966844009 2663 6 := xx ee
def t373 : X 438124245301475 2791 6 := tP 0x1e0430df16319e1c925f2e334f7e1929969aed c165
def c166 : X 473317207358187 2791 8 := xx (sm t372 (sm t373 ee))
def t374 : X 473317207358187 2799 8 := tP 0x0 c166
def t375 : X 473592096361195 2799 8 := tP 0x3123533d54579a7 c166
def c167 : X 473866974444267 2799 9 := xx (sm t374 (sm t375 ee))
def t376 : X 473866974444267 2815 9 := tP 0x0 c167
def c168 : X 474967207492331 2815 10 := xx (sm t371 (sm t376 ee))
def t377 : X 474967207492331 3839 10 := tP 0x0 c168
def c169 : X 545353404235515 3839 12 := xx (sm t366 (sm t377 ee))
def t378 : X 545353404235515 4095 12 := tP 0x0 c169
def t379 : X 483765482085229 3967 11 := tP 0x0 c144
def t380 : X 553876800671613 3967 11 := tP 0x1a0600c812015419b1e12a12d531c3623a03e145649d4e359c65e7227a08218628a392c96d9ae9efa2aa6eaee c145
def c170 : X 554151678828413 3967 12 := xx (sm t379 (sm t380 ee))
def t381 : X 554151678828413 4095 12 := tP 0x0 c170
def t382 : X 560683284430847 4095 12 := tP 0x1a05e0c810e15419b1e028f2d531c36145649d4e26637a38238638a392c96d9ae9efa2aa6b c170
def t383 : X 562675075256319 4095 12 := tP 0x1a0600c810c15419b1e128d2d531c36239c3e245649d4e359c65e72292c96d9ae9efa2aa6b c146
def t384 : X 562812514463807 4095 12 := tP 0x206009a0c610e1541e121b28f2d530e36239c3e14564944e351d55b62065f69f6e172276379f92c96d9ae9efa2ba6aaacaec c160
def t385 : X 562881233944512 4095 12 := tP 0x190470df10d15319b1c921926128f2d531c34f3a13e245649d4d551f56365b6a26de7a27e28238638a392b96d9ae9efa2aa6caedb2d c169
def t386 : X 483765482085229 4095 11 := tP 0x0 c144
def t387 : X 560408406265855 4095 11 := tP 0x1a04c0c810e15419b1cf2912d531c3d145649d4de5a06617237a182386392c96d9ae9efa2aa6baee c144
def t388 : X 483215714474861 3063 10 := tP 0x0 c143
def t389 : X 489764499422191 3063 10 := tP 0x1a05e0c814e19b1e02cf31d3616637a382386392c96d9afa2aa6b c143
def c171 : X 492013988543471 3063 11 := xx (sm t388 (sm t389 ee))
def t390 : X 421902681901023 4095 11 := tP 0x10528b3123533943d545671d8a39a7baf c171
def t391 : X 490314267556847 4095 11 := tP 0x0 c145
def t392 : X 492013988543471 4095 11 := tP 0x0 c171
def t393 : X 492288878578671 4095 11 := tP 0x3123533943d54579a7 c171
def t394 : X 527619416092727 4095 11 := tP 0x0 c159
def t395 : X 527688135572928 4095 11 := tP 0x604708810a14b925 c159
def t396 : X 545215965278267 4095 11 := tP 0x8338f51569b821b2d c159
def t397 : X 553876800671613 4095 11 := tP 0x1a0600c812015419b1e12a12d531c3623a03e145649d4e359c65e7227a08218628a392c96d9ae9efa2aa6eaee c145
def t398 : X 341068721685325 2919 6 := tP 0x10490860c81251a51e121e2602a936d3aa3ec43065e6a06e57247a182986d92a96ca70aadb30b70 c135
def t399 : X 446922485815653 2919 6 := tP 0x218830e62069e7637a0a29aac c141
def c172 : X 482115447872365 2919 8 := xx (sm t398 (sm t399 ee))
def t400 : X 482115447872365 2927 8 := tP 0x0 c172
def t401 : X 482390337391469 2927 8 := tP 0x3123943d54579a7 c172
def c173 : X 482665215482733 2927 9 := xx (sm t400 (sm t401 ee))
def t402 : X 485916204002222 3007 9 := tP 0x1a05a09b0d915d19b1db21925a2dd30e34e38f4944d451565e6a06e1763928968a29aacaecb2d c173
def t403 : X 485366436129710 2999 8 := tP 0x1a05a09b0d915d19b1db21925a2dd30e34e38f65e6a06e1763928968a29aacaecb2d c172
def t404 : X 487546132032384 2999 8 := tP 0x190470df14d19b1c92192612cf31d34f3a13e365f6a37a382386392b96d9afa2ba6caabaedb2d c166
def c174 : X 487614851509166 2999 9 := xx (sm t403 (sm t404 ee))
def t405 : X 487614851509166 3007 9 := tP 0x0 c174
def c175 : X 488164619381678 3007 10 := xx (sm t402 (sm t405 ee))
def t406 : X 488164619381678 4031 10 := tP 0x0 c175
def t407 : X 482665215482733 3951 9 := tP 0x0 c173
def t408 : X 552776265633661 3951 9 := tP 0x860de10c15226028e2d43e24565635a292a96c9ae9efa6d c173
def c176 : X 553051143790461 3951 10 := xx (sm t407 (sm t408 ee))
def t409 : X 556285220876222 4031 10 := tP 0x1a05a09b0d911c15d19b1db21925a29c2dd30e34e38f4944d451565e6a06e1722763928968a29aacaecb2d c176
def c177 : X 558550816124862 4031 11 := xx (sm t406 (sm t409 ee))
def t410 : X 558550816124862 4095 11 := tP 0x0 c177
def t411 : X 561849384828927 4095 11 := tP 0x190600c810e15419a1e128f2d531b36245649c4e365e69e6de71e75e92c96d9ae9efa2aa6b c177
def t412 : X 413104407316317 4095 10 := tP 0x10528b3123943d545671d8a39a7baf c143
def t413 : X 419670372648927 4095 10 := tP 0x1a0450c810b15419b1cc28e2d531c3953d54564954d651d55e5a066172375e7a182186392c96d9ae9eea2aa6bbaf c143
def t414 : X 483215714474861 4095 10 := tP 0x0 c143
def t415 : X 483490603993965 4095 10 := tP 0x3123943d54579a7 c143
def t416 : X 489764499422191 4095 10 := tP 0x1a05e0c814e19b1e02cf31d3616637a382386392c96d9afa2aa6b c143
def t417 : X 490039389457391 4095 10 := tP 0x1a04c0c815419b1ce2d531d3943d54574954d751e5605e16637607a386392c96d9af9efa2aa6b c143
def t418 : X 456683453313063 2551 8 := tP 0x0 c149
def t419 : X 456752172792256 2551 8 := tP 0x604708814b925 c149
def c178 : X 456820892269031 2551 9 := xx (sm t418 (sm t419 ee))
def t420 : X 456820892269031 2559 9 := tP 0x0 c178
def t421 : X 457095780239847 2559 9 := tP 0x3123533944579a7 c178
def c179 : X 457370658306535 2559 10 := xx (sm t420 (sm t421 ee))
def t422 : X 457370658306535 4095 10 := tP 0x0 c179
def t423 : X 474967207492331 4095 10 := tP 0x0 c168
def t424 : X 488164619381678 4095 10 := tP 0x0 c175
def t425 : X 561574506663935 4095 10 := tP 0xd0600c810e15418f1e12912d53623d14564994e359a65e6a26e275e7a292c96d9ae9efa2aa6baae c175
def t426 : X 562537636298815 4095 10 := tP 0x206009a0c61071541e121b2d532136239c4564944e351d55b59b62065f69f6e172276379f86292c96d9ae9efa2ba6aaacaec c179
def t427 : X 562606355779520 4095 10 := tP 0x190470df15319b1c92192612a12d531c3613e245649d4d551f5635a365b69c6de7217a17e18228628a392b96d9ae9efa2aa6caedb2d c168
def t428 : X 473866974444267 3055 9 := tP 0x0 c167
def t429 : X 482665215482733 3055 9 := tP 0x0 c173
def c180 : X 491463456521199 3055 10 := xx (sm t428 (sm t429 ee))
def t430 : X 491463456521199 4095 10 := tP 0x0 c180
def t431 : X 457233219350567 3069 9 := tP 0x0 c150
def t432 : X 474829768536107 3069 9 := tP 0x8338f51569b821b2d c150
def c181 : X 492426317721647 3069 10 := xx (sm t431 (sm t432 ee))
def t433 : X 492426317721647 4095 10 := tP 0x0 c181
def t434 : X 457301938829760 3070 9 := tP 0x604708814b925 c150
def t435 : X 474898488015552 3070 9 := tP 0x19e1c821f2612e334e4d465a7e0969aec c163
def c182 : X 492495037201344 3070 10 := xx (sm t434 (sm t435 ee))
def t436 : X 492495037201344 4095 10 := tP 0x0 c182
def t437 : X 527481976917495 4095 10 := tP 0x1a0600c810815418c1cd20e28f2d131c36245649d4e355665e6dc86292c9669ae9efa2aa6bb6e c181
def t438 : X 472722013338347 3807 9 := tP 0x804e0d415a1881de21424e2da36038f3e04e151556166369b6e37a1929969aecb2d c163
def t439 : X 542816152063739 3807 9 := tP 0x804c0ce10f15119b1d420e29a2d531c38f3da45649d4de5165a06617237a182386392696d9ae9efa2aa6bb2e c163
def c183 : X 543091030212347 3807 10 := xx (sm t438 (sm t439 ee))
def t440 : X 543091030212347 4095 10 := tP 0x0 c183
def t441 : X 473866974444267 3823 9 := tP 0x0 c167
def t442 : X 487546132032384 3006 8 := tP 0x190470df14d19b1c92192612cf31d34f3a13e365f6a37a382386392b96d9afa2ba6caabaedb2d c166
def t443 : X 487821021809536 3006 8 := tP 0x190470df15319b1c92192612d531d3553e34574e151f5615db65d6a16e37637a17e382192b96d9af9eba2fa6caafaedb2fb6f c166
def c184 : X 488095899904896 3006 9 := xx (sm t442 (sm t443 ee))
def t444 : X 543978024603387 3823 9 := tP 0x804d0ce10f1511941cd21f24d2992d334f3a23d945649a4d652355659b65f69e6e375e7e282186292696b9ae9efa2aa6daeeb2db6e c184
def c185 : X 544252902751995 3823 10 := xx (sm t441 (sm t444 ee))
def t445 : X 544252902751995 4095 10 := tP 0x0 c185
def t446 : X 545078526086907 4095 10 := tP 0x804c0cd10e14f1991cc21f24c2912d331c34e3a23d145649d4d65235565a365f69e6df71e79f7e282186292696b9ae9efa2aa6daeeb2db6e c182
def t447 : X 474898488015552 3838 9 := tP 0x19e1c821f2612e334e4d465a7e0969aec c163
def t448 : X 545009806610112 3838 9 := tP 0x1991c821f25f28c2d331c3a23dc45649d4e252356259c65c69e6dc7237a37e38218638a396b9ae9efa2aa6daeeb2db6e c163
def c186 : X 545284684758720 3838 10 := xx (sm t447 (sm t448 ee))
def t449 : X 545284684758720 4095 10 := tP 0x0 c186
def t450 : X 480968372837229 2911 8 := tP 0x0 c142
def t451 : X 481243262356333 2911 8 := tP 0x3123943d54579a7 c142
def c187 : X 481518140447597 2911 9 := xx (sm t450 (sm t451 ee))
def t452 : X 481518140447597 3935 9 := tP 0x0 c187
def t453 : X 551612279164797 3935 9 := tP 0x80da10c15425828e2d230e3dc45655d59c92c96a9ae9efa2d c187
def c188 : X 551887157321597 3935 10 := xx (sm t452 (sm t453 ee))
def t454 : X 551887157321597 4095 10 := tP 0x0 c188
def t455 : X 553051143790461 4095 10 := tP 0x0 c176
def t456 : X 483696762608448 3966 9 := tP 0x0 c163
def t457 : X 553808081194816 3966 9 := tP 0x19a26028c2d431c39c3e245649d56359c6de72296c9ae9efa2aa6d c163
def c189 : X 554082959351616 3966 10 := xx (sm t456 (sm t457 ee))
def t458 : X 554082959351616 4095 10 := tP 0x0 c189
def t459 : X 556285220876222 4095 10 := tP 0x1a05a09b0d911c15d19b1db21925a29c2dd30e34e38f4944d451565e6a06e1722763928968a29aacaecb2d c176
def t460 : X 558275937963966 4095 10 := tP 0x1a0600c811a15419b1e129b2d531c36239a3db45649d4e359c6627a292c96d9ae9efa2ea6baae c180
def t461 : X 558482096648064 4095 10 := tP 0x190470df10d15319b1c921926128f2d531c34f3a13e245649d4d551f5636626a37a37e28238638a392b96d9ae9efa2ba6caabaedb2d c185
def t462 : X 342168451416909 1011 8 := tP 0x1242a532a3ac3ed4307288a9a2aa6caadb30 c140
def t463 : X 348751596094415 1011 8 := tP 0x1a0440c812c19b1ca2ad3283a43e543066872a7a882c86d8aba30af0 c140
def c190 : X 350966725477327 1011 9 := xx (sm t462 (sm t463 ee))
def t464 : X 350966725477327 4095 9 := tP 0x0 c190
def t465 : X 386709583562199 4095 9 := tP 0x10528b31235339445671d8a39a7baf c178
def t466 : X 472172246252267 2807 8 := tP 0x804e0da15e1881e021a24e2de36138f3e166369b6e37a3821929969aecb2d c162
def t467 : X 473317207358187 2807 8 := tP 0x0 c166
def c191 : X 474417440406251 2807 9 := xx (sm t466 (sm t467 ee))
def t468 : X 404306132731611 4095 9 := tP 0x10528b3123533d545671d8a39a7baf c191
def t469 : X 417503544608670 4095 9 := tP 0x10528b3533943d545671d8a39a7baf c174
def t470 : X 420802650179551 4095 9 := tP 0x50600c810b15418d1e128e2d53623953d54564954d651955a59b65e69e6e275e8a392c96d9ae9eea2aa6bbaf c174
def t471 : X 421765242945567 4095 9 := tP 0x206009a0c51061541941e121b2d531436239c4564a14db5155a262065f69f6dc72276279f8628a392c96d9ae9eda2ba6aaacaecb6ebaf c178
def t472 : X 421833962424256 4095 9 := tP 0x190470df15319b1c92192612a12d531c3613e245649f51555c5a165b6a26de72175f7a27e28228628a392b96d9ae9eba2aa6caedb2eb6ebaf c191
def t473 : X 456820892269031 4095 9 := tP 0x0 c178
def t474 : X 457095780239847 4095 9 := tP 0x3123533944579a7 c178
def t475 : X 457233219350567 4095 9 := tP 0x0 c150
def t476 : X 457301938829760 4095 9 := tP 0x604708814b925 c150
def t477 : X 472722013338347 4095 9 := tP 0x804e0d415a1881de21424e2da36038f3e04e151556166369b6e37a1929969aecb2d c163
def t478 : X 473866974444267 4095 9 := tP 0x0 c167
def t479 : X 474417440406251 4095 9 := tP 0x0 c191
def t480 : X 474692329409259 4095 9 := tP 0x3123533d54579a7 c191
def t481 : X 474829768536107 4095 9 := tP 0x8338f51569b821b2d c150
def t482 : X 474898488015552 4095 9 := tP 0x19e1c821f2612e334e4d465a7e0969aec c163
def t483 : X 481518140447597 4095 9 := tP 0x0 c187
def t484 : X 482665215482733 4095 9 := tP 0x0 c173
def t485 : X 483696762608448 4095 9 := tP 0x0 c163
def t486 : X 485916204002222 4095 9 := tP 0x1a05a09b0d915d19b1db21925a2dd30e34e38f4944d451565e6a06e1763928968a29aacaecb2d c173
def t487 : X 487614851509166 4095 9 := tP 0x0 c174
def t488 : X 487889741286318 4095 9 := tP 0x3533943d54579a7 c174
def t489 : X 488095899904896 4095 9 := tP 0x0 c184
def t490 : X 490913688386543 4095 9 := tP 0x190600c814e19a1e12cf31b36365e69e6de75e92c96d9afa2aa6b c174
def t491 : X 491188578421743 4095 9 := tP 0xd0600c815418e1e12d53633943d54574954d751955a5db65e6a36de7637a392c96d9af9efa2aa6b c174
def t492 : X 491876549586991 4095 9 := tP 0x206009a0c614e1e121b2cf30e36339d3e162065f69f76379f92c96d9afa2ba6aaacaec c178
def t493 : X 491945269066688 4095 9 := tP 0x190470df14d19b1c92192612cf31d34f3a13e365b69f6de79f82386392b96d9afa2aa6caedb2d c191
def t494 : X 492151439622191 4095 9 := tP 0x206009a0c61541e121b2d531436339d4574a14db5155e362065f69f6dd79f86392c96d9af9eda2ba6aaacaecb6f c178
def t495 : X 492220159101888 4095 9 := tP 0x190470df15319b1c92192612d531d3553e34574a14df51f55d5dd65b6a36de7617a37e382192b96d9af9eba2aa6caedb2fb6f c191
def t496 : X 527344537960503 4095 9 := tP 0x5809e10c15235c3a24564dd52359c69f72292a9ae9efa2ba6c c150
def t497 : X 527413257440704 4095 9 := tP 0x605809e1521d821e2922cc31235c3a24564dd52359c69f72292a96a9ae9efa2ba6c c150
def t498 : X 542816152063739 4095 9 := tP 0x804c0ce10f15119b1d420e29a2d531c38f3da45649d4de5165a06617237a182386392696d9ae9efa2aa6bb2e c163
def t499 : X 543978024603387 4095 9 := tP 0x804d0ce10f1511941cd21f24d2992d334f3a23d945649a4d652355659b65f69e6e375e7e282186292696b9ae9efa2aa6daeeb2db6e c184
def t500 : X 544941087129659 4095 9 := tP 0x5809e0de10c15235c3a24564dd52355c5a269f6e27237e282186292a9ae9efa2ba6db2db6e c150
def t501 : X 545009806610112 4095 9 := tP 0x1991c821f25f28c2d331c3a23dc45649d4e252356259c65c69e6dc7237a37e38218638a396b9ae9efa2aa6daeeb2db6e c163
def t502 : X 551612279164797 4095 9 := tP 0x80da10c15425828e2d230e3dc45655d59c92c96a9ae9efa2d c187
def t503 : X 552776265633661 4095 9 := tP 0x860de10c15226028e2d43e24565635a292a96c9ae9efa6d c173
def t504 : X 553808081194816 4095 9 := tP 0x19a26028c2d431c39c3e245649d56359c6de72296c9ae9efa2aa6d c163
def t505 : X 556010342715326 4095 9 := tP 0x1a05a0c810615419b1cc28e2d531c39b3db45649d4db65d69e6e07217637a382392c96d9ae9efa2ea6baae c173
def t506 : X 558207218487168 4095 9 := tP 0x190470df15319b1c92192612a12d531c3613e245649d4d551f5635a365b69c6e17227637a27e182386392b96d9ae9efa2ba6caabaedb2eb6e c167
def c192 : X 510160305863923 3327 9 := xx ee
def t507 : X 510160305863923 4095 9 := tP 0x0 c192
def c193 : X 518958580456821 3455 9 := xx ee
def t508 : X 518958580456821 4095 9 := tP 0x0 c193
def t509 : X 523357717753270 4095 9 := tP 0x218830e49462065f6a07227637a0a29aac c192
def t510 : X 536555129642617 4095 9 := tP 0x60490c910a14b19e1e12612a22e334f4d565b7e1925969aed c192
def t511 : X 560545845473343 4095 9 := tP 0x204609a0c810e15418821b28f2d530e34f39c3d54564944de51d56061b6626a26e372075e7a28238a392c96d9ae9efa2ba6aaacaedb2d c193
def t512 : X 560614564954048 4095 9 := tP 0x1904710d15319b1c921928f2d531c34f38f3d345649d4d551e55f65b6a26e37a27e38a392b96d9ae9efa2aa6caedb2d c192
def t513 : X 561711945871423 4095 9 := tP 0x20600860c710e1541871e128f2d530e36238f3d54564944e351855962065f7227637a17e18228638a392c96d9ae9efa2ba6aaacaecb2d c192
def t514 : X 562743794987008 4095 9 := tP 0x1a06010e15419b1e128f2d531c36239a3e045649d4e351a55a65e69b6e192c96d9ae9efa2aa6b c192
def c194 : X 525498775993847 3551 9 := xx ee
def t515 : X 525498775993847 4095 9 := tP 0x0 c194
def t516 : X 526656420675063 4095 9 := tP 0x218830e49462065f69e7227637a0a29aac c194
def t517 : X 554014239871037 4095 9 := tP 0x1a0600e010e15419b1e122028f2d531c3623db45649d4e356165e6e07a08218628a392c96d9ae9efa2aa6daed c194
def c195 : X 557450264309694 4015 9 := xx ee
def t518 : X 557450264309694 4095 9 := tP 0x0 c195
def t519 : X 558413377167422 4095 9 := tP 0x206009a0da10e15419a1e121b28f2d530e36239c3da4564944e351d56162065f69f7227638218628a392c96d9ae9efa2ba6daacaedb2d c194
def t520 : X 342168451416909 4095 8 := tP 0x1242a532a3ac3ed4307288a9a2aa6caadb30 c140
def t521 : X 348751596094415 4095 8 := tP 0x1a0440c812c19b1ca2ad3283a43e543066872a7a882c86d8aba30af0 c140
def t522 : X 386572144607255 4095 8 := tP 0x10531235339445671d8a39a7baf c149
def t523 : X 386640864085440 4095 8 := tP 0x604708814a31235339445671d8a39259a7baf c149
def t524 : X 402078118446811 4095 8 := tP 0x804b0cc10e1881cf20c24b2912ce3123953d345649a4dd55e5a066169b6e17237637a18218639269669a79e9aecb2dbaf c162
def t525 : X 403206168119003 4095 8 := tP 0x10528b3123533d54568a39a7baf c166
def t526 : X 404168693776411 4095 8 := tP 0x8310531235339545669b71d8218a39a7b2dbaf c149
def t527 : X 404237413254848 4095 8 := tP 0x19e1c821f26128b2e23123933d545665a71d7e08a39699a7aecbaf c162
def t528 : X 410874245547869 4095 8 := tP 0x10528b3123943d545671d9a7baf c142
def t529 : X 412004409149277 4095 8 := tP 0x10528b3123943d54568a39a7baf c172
def t530 : X 413035687839552 4095 8 := tP 0x28b3123943d545671d8a39a7baf c162
def t531 : X 415272309098398 4095 8 := tP 0x1a05a09b0d910515c19b1db21925a28b2dc3143953d34564d451565e6a06e17239289689a7a29aacaecb2dbaf c172
def t532 : X 417434825131904 4095 8 := tP 0x190470df15319b1c92192612a12d531c3613e24564df51f55b59b65c6a16e27227a17e28218a392b96d9ae9eba2ea6caaeaedb2eb6ebaf c166
def t533 : X 456683453313063 4095 8 := tP 0x0 c149
def t534 : X 456752172792256 4095 8 := tP 0x604708814b925 c149
def t535 : X 456958341283879 4095 8 := tP 0x3123533944579a7 c149
def t536 : X 457027060763072 4095 8 := tP 0x604708814b3123533944579259a7 c149
def t537 : X 472172246252267 4095 8 := tP 0x804e0da15e1881e021a24e2de36138f3e166369b6e37a3821929969aecb2d c162
def t538 : X 472447135255275 4095 8 := tP 0x804c0ce14f1881d120e24c2cf3123953d345749a4de5605e166369b6e37a08239269669a79e9aecb2d c162
def t539 : X 473317207358187 4095 8 := tP 0x0 c166
def t540 : X 473592096361195 4095 8 := tP 0x3123533d54579a7 c166
def t541 : X 474280001450027 4095 8 := tP 0x8338f69b821b2d c149
def t542 : X 474348720929472 4095 8 := tP 0x19e1c821f2612e334e65a7e0969aec c162
def t543 : X 474554890453035 4095 8 := tP 0x8331235339545769b8219a7b2d c149
def t544 : X 474623609932480 4095 8 := tP 0x19e1c821f2612e33123933d545765a7e09699a7aec c162
def t545 : X 480968372837229 4095 8 := tP 0x0 c142
def t546 : X 481243262356333 4095 8 := tP 0x3123943d54579a7 c142
def t547 : X 482115447872365 4095 8 := tP 0x0 c172
def t548 : X 482390337391469 4095 8 := tP 0x3123943d54579a7 c172
def t549 : X 483146994998080 4095 8 := tP 0x0 c162
def t550 : X 483421884517184 4095 8 := tP 0x3123943d54579a7 c162
def t551 : X 485366436129710 4095 8 := tP 0x1a05a09b0d915d19b1db21925a2dd30e34e38f65e6a06e1763928968a29aacaecb2d c172
def t552 : X 485641325906862 4095 8 := tP 0x1a05a09b0d915d19b1db21925a2dd3143953d34574d451565e6a06e17639289689a7a29aacaecb2d c172
def t553 : X 487546132032384 4095 8 := tP 0x190470df14d19b1c92192612cf31d34f3a13e365f6a37a382386392b96d9afa2ba6caabaedb2d c166
def t554 : X 487821021809536 4095 8 := tP 0x190470df15319b1c92192612d531d3553e34574e151f5615db65d6a16e37637a17e382192b96d9af9eba2fa6caafaedb2fb6f c166
def c196 : X 466168932899433 2687 8 := xx ee
def t555 : X 439774109120739 4095 8 := tP 0x1e0430df16319e1c925f2e334f4d565b7e1929969aed c196
def c197 : X 448572383713637 2431 8 := xx ee
def t556 : X 448572383713637 4095 8 := tP 0x0 c197
def t557 : X 452971521010086 4095 8 := tP 0x1a05a0830d915d1991d920925a2dd30e34e38f4944d451562066069b6df76379f821928968a29aacaecb2d c196
def t558 : X 466168932899433 4095 8 := tP 0x0 c196
def t559 : X 560270967308351 4095 8 := tP 0x204609a0c810b15418821b2d531539c4564944d551d55c61b65e69e6e072376392c96d9ae9efa2ba6aaacaedb2db6e c197
def t560 : X 560339686789056 4095 8 := tP 0x1a0c81541991da25a2942d331c3d445649d4dc55c65e6a16de72392c96b9ae9efa2aa6daecb2eb6e c196
def t561 : X 561437067706431 4095 8 := tP 0x460890de10b1521892602d43143e24564d45225636206df7627e092a96c9ae9efa2ba6daecb2e c196
def t562 : X 562468916822016 4095 8 := tP 0x190df15319a2602d431c3e245649d4d951f56359965a6a06de71f82292b96c9ae9efa2aa6d c196
def c198 : X 455129759119847 2527 8 := xx ee
def t563 : X 455129759119847 4095 8 := tP 0x0 c198
def t564 : X 456270492367335 4095 8 := tP 0x218830e49462065f69e7637a0a29aac c198
def c199 : X 483628043128877 2941 8 := xx ee
def t565 : X 483628043128877 4095 8 := tP 0x0 c199
def c200 : X 487064336001966 2991 8 := xx ee
def t566 : X 487064336001966 4095 8 := tP 0x0 c200
def t567 : X 488027180425262 4095 8 := tP 0x1905909a0db15d30d49361979f928aab c199
def c201 : X 448022618200421 2423 7 := xx ee
def t568 : X 489627060465711 3037 7 := tP 0x204609a0c814e18821b2cf30e34f39d3de61b6606a06e375e7a082392c96d9afa2ba6aaacaedb2d c201
def t569 : X 489901950500911 3037 7 := tP 0x204609a0c815418821b2d531439d4574954d451d5575de61b6606a06e37a082392c96d9af9eda2ba6aaacaefb2fb6f c201
def c202 : X 490176828600367 3037 8 := xx (sm t568 (sm t569 ee))
def t570 : X 490176828600367 4095 8 := tP 0x0 c202
def c203 : X 490245548080064 3038 8 := xx ee
def t571 : X 490245548080064 4095 8 := tP 0x0 c203
def t572 : X 491326017564719 4095 8 := tP 0x60470880c914b19f1e021e2612e330d34e4934d462065e69f6e17637a07e0925969a29aabaec c203
def t573 : X 492357598244864 4095 8 := tP 0x19e1e021f2612e334e4d465a7e0969aec c203
def t574 : X 507906521775347 4095 8 := tP 0x20530970d61161521881cd2112502902cc30e3533923d641645749455661f6607217637e08239279669a7a29aacb2fb6e c200
def c204 : X 509059938598131 3311 8 := xx ee
def t575 : X 509059938598131 4095 8 := tP 0x0 c204
def t576 : X 509885427748083 4095 8 := tP 0x804910c14d1991c921f28e2d331c35c3a23e245649d4dc52355c5a265f69e6df7227a37e28a392696b9ae9efa2aa6caeeb6e c203
def t577 : X 510022866907187 4095 8 := tP 0x0 c151
def t578 : X 510091586387136 4095 8 := tP 0x604710a14b925 c151
def c205 : X 516702648884597 3423 8 := xx ee
def t579 : X 516702648884597 4095 8 := tP 0x0 c205
def t580 : X 517858179636597 4095 8 := tP 0x218830e49462069e7227637a0a29aac c205
def t581 : X 518683702332789 4095 8 := tP 0x1a0600c812015418820c28d2ce31c3623a03e245649d4e35605a265e6dc7227a38a392c9669ae9efa2aa6bb6e c202
def t582 : X 518821141499957 4095 8 := tP 0x1a05809811c15d30e34e4944d462065e69e7227637a07e0928a29aacaec c151
def t583 : X 518889860980032 4095 8 := tP 0x1a05811c15d19a21829c2dd30e34e4944d462065e69e7227637a07e0928968a29aacaec c151
def t584 : X 521100712439222 4095 8 := tP 0x218830e49465e69f72276379fa29aac c204
def t585 : X 522257300155830 4095 8 := tP 0x530970d61161541cd2112502902ce3533943d64164575568238629279669a7b2fb6e c200
def t586 : X 523082839625142 4095 8 := tP 0x4608910c14d19f1df21925f28e2d332236239c3dc4564a34e251d56259c62065f6df7e382292696b9ae9efa2ca6aaeeb6e c203
def t587 : X 523220278796342 4095 8 := tP 0x230e49462065f6a07227637a0a29aac c151
def t588 : X 523288998276480 4095 8 := tP 0x804710a14b1c830e49462065f6a07227637a0925a29aac c151
def t589 : X 525223897861623 4095 8 := tP 0x1a0430c810c15418e1cf2112952db31c39c3d545649d4de55b5a06616dc7237a186392c9669ae9efa2aa6bb6e c199
def t590 : X 525361337036855 4095 8 := tP 0x5809e10c15235c39f4564dd5226a37e38a392a9ae9efa2ba6c c151
def t591 : X 525430056517056 4095 8 := tP 0x605810c1521d820c2922de31235c39f45649e4dd5226a37e38a392a96a9ae9efa2ba6c c151
def t592 : X 526381542542839 4095 8 := tP 0x1e04309e0c610c15218e1cf2112952d83223a23d54564a34da52355859b62069e76379f7e382286292a9669ae9efa2ca6baabaecb6e c199
def t593 : X 526518981718071 4095 8 := tP 0x206009810e15430e3623994564944e351c62065f7227637a07e08238a392c9ae9efa2ba6aaacaec c151
def t594 : X 526587701198272 4095 8 := tP 0x806010e1541881e020e2942d83143623994564984e351c62065f72276379f82392c96c9ae9efa2ba6aaacaec c151
def t595 : X 527550696615936 4095 8 := tP 0x1a06010e15431c36239a45649d4e352065e92c9ae9efa2aa6b c151
def t596 : X 534294903103097 4095 8 := tP 0x60490c910a14b18d2532992de34f3df4d556265b6e379f7e28a3925969aed c151
def t597 : X 535454661713529 4095 8 := tP 0x60490c910a14b19e1e12612a22e334f4d57e1925969aed c204
def t598 : X 536280251502201 4095 8 := tP 0x70c810c14d19b1c926128e2d531c34e39c3e245649d4d551c5635a265b6a16de7227a38628a392696d9ae9efa2aa6baedb2e c203
def t599 : X 536417690685497 4095 8 := tP 0x1b0580d811c15d30f34f4954d562165e6de7227637a17e1928a29aadaed c151
def t600 : X 536486410165824 4095 8 := tP 0x550970d61521951cf2112502972cc3163503963d74124554974e15235625a25de61e6e272176379f7e28238a39279669e9a29aabaedb2fb6ebaf c200
def t601 : X 540816827981882 4095 8 := tP 0x330f49562165f6e17227637a1a29aad c151
def t602 : X 542953591255099 4095 8 := tP 0x580de10c15235c3df4564dd5626e37e38a392a9ae9efa2ba6d c151
def t603 : X 543022310735552 4095 8 := tP 0x4b0970d115d18b1ca2162502972dc3113573933d741d4594964dd51555759d5db61b65f6e07217637e182392f96e9ab9eda2fa6aaeeb2db6e c200
def t604 : X 544115463794747 4095 8 := tP 0x30610d810f15530f3623d94564954e355c62165f7227637a17e18638a392d9ae9efa2ba6aaadaed c151
def t605 : X 545147245801472 4095 8 := tP 0x1b06110f15531c3623db45649d4e356165e92d9ae9efa2aa6b c151
def t606 : X 547489093766972 4095 8 := tP 0x319b21a25b29c2dd30f49561b968aad c205
def t607 : X 550786622283645 4095 8 := tP 0x60860d810c15218825a28e2d430e3dc45649455d61a92a96c9ae9efa2daac c205
def t608 : X 551749718364221 4095 8 := tP 0x1a0c610e15419b21b28f2d531c3db45649d55b92c96d9ae9efa2a c205
def t609 : X 551818437844800 4095 8 := tP 0x605810c15221824c2922cd31235c3933d945649c4dd51e55f61c65b6a26e372375f7a37e292a96a9ae9efa2da6caed c151
def t610 : X 552913704833085 4095 8 := tP 0x20600a00c610e1541e128f2d530e3623a14564944e35155627a07e08238638a392c96d9ae9efa6aaacaecb2d c204
def t611 : X 553739361714237 4095 8 := tP 0x1a0600e010615419b1e12202d531c36239b45649d4e35615a065e6e17a28218a392c96d9ae9efa2aa6daedb6e c198
def t612 : X 553945520394240 4095 8 := tP 0x630970d115d1e22162502dc3233603943d441745a49a4e151559d5db62269d7607a17e18638a392f96e9ac9eda2fa6aaaeaeeb2d c200
def t613 : X 556147781918782 4095 8 := tP 0x204209a0c610e15421b28f2d530e35b39c4564944d551d55c61a65d69d6dd71d92c96d9ae9efa2baacaedb2d c205
def t614 : X 556216501399424 4095 8 := tP 0x1904710d15319b1c921928f2d531c34f38f3d345649d4d551b55c65d69e6df7227637e392b96d9ae9efa2ba6caabaed c204
def t615 : X 557175386148798 4095 8 := tP 0x600c810d1541e128e2d53623a23e24564e35a292c96d9ae9efa6b c200
def t616 : X 557312825352254 4095 8 := tP 0x630970d11071e22162502e23603943d44164574e151582192f96e9ac9eda6bb2d c200
def t617 : X 558138499006526 4095 8 := tP 0x206009a0da10615419a1e121b2d531a36239c4564944e351d56159b62065f69f6e171f7637e28228a392c96d9ae9efa2ba6daacaedb2db6e c198
def t618 : X 558344657690624 4095 8 := tP 0x1a06010e15419b1e128f2d531c36239a3e045649d4e351a55a65b6a16e07217617a082192c96d9ae9efa2ca6baacb2d c204
def t619 : X 315636190281735 499 6 := tP 0x0 c147
def t620 : X 315704909758912 499 6 := tP 0x6047088925 c147
def c206 : X 315773629235655 499 7 := xx (sm t619 (sm t620 ee))
def t621 : X 315773629235655 4095 7 := tP 0x0 c206
def c207 : X 333370177356491 755 7 := xx ee
def t622 : X 333370177356491 4095 7 := tP 0x0 c207
def c208 : X 346567588447118 947 7 := xx ee
def t623 : X 346567588447118 4095 7 := tP 0x0 c208
def t624 : X 349866962191311 4095 7 := tP 0x190600c819a1e165e69e6de92c96da2aa6b c208
def t625 : X 350829286522895 4095 7 := tP 0x206009a0c61e121b62065f69f6e179f92c96da2ba6aaacaec c206
def t626 : X 350898006000576 4095 7 := tP 0x190470df19b1c921926165b6a16de7a17e182192b96da2aa6caedb2d c207
def c209 : X 465619166337641 2679 7 := xx ee
def t627 : X 369113034392787 4095 7 := tP 0x1e0430df10516219e1c925f28b2e23123d345665b71d7e18a39299699a7aedbaf c209
def t628 : X 377911308977493 4095 7 := tP 0x10528b31239445671d8a39a7baf c201
def t629 : X 382310446269846 4095 7 := tP 0x1a05a0830d910515c1991d920925a28b2dc3143d34564d462066069b6df71d76279f8218a39289689a7a29aacaecb2dbaf c209
def t630 : X 395507858146905 4095 7 := tP 0x10528b3123d545671d8a39a7baf c209
def t631 : X 419532933693471 4095 7 := tP 0x204509a0c610815421b2d531b39c4564954db51c55659d61c65e69e6e072376082392c96d9ae9eda2ba6aaacaeeb2eb6ebaf c201
def t632 : X 419601653172160 4095 7 := tP 0x1a0c81541991da25a2942d331c3d44564934dc55659d65e6a16de72376392c96b9ae9eca2aa6daeeb2db6ebaf c209
def t633 : X 420665211224095 4095 7 := tP 0x450860de1091522602d43203e24564944e05225565986226df7608a392a96c9ae9eca2ba6daeeb2ebaf c209
def t634 : X 421696523468800 4095 7 := tP 0x190df15319a2602d431c3e24564994df51f55a5a065f69c6de72275f7e08a392b96c9ae9eba2aa6daecb2ebaf c209
def c210 : X 465068733405801 2671 7 := xx ee
def t635 : X 438674010290403 4095 7 := tP 0x1e0430df16319e1c925f2e334f4d57e1929969aed c210
def t636 : X 439224344131811 4095 7 := tP 0x1e0430df16319e1c925f2e334f65b7e1929969aed c209
def t637 : X 439499231070435 4095 7 := tP 0x1e0430df16319e1c925f2e33123d345765b7e19299699a7aed c209
def t638 : X 439636670165027 4095 7 := tP 0x1e0430df16319e25f2e335e3de4df55f6636e3929969aed c152
def t639 : X 439705389643968 4095 7 := tP 0x1e0df1631de25e35f3df4e356365e6de79f7e3929aed c152
def c211 : X 446333632010597 2399 7 := xx ee
def t640 : X 446333632010597 4095 7 := tP 0x0 c211
def t641 : X 447472251328869 4095 7 := tP 0x218830e49462069e7637a0a29aac c211
def t642 : X 448022618200421 4095 7 := tP 0x0 c201
def t643 : X 448297505655141 4095 7 := tP 0x3123944579a7 c201
def t644 : X 448434944757797 4095 7 := tP 0x208319a2582dd30e39a3da49451855862069d6de7637a3968a29aacb2d c152
def t645 : X 448503664236864 4095 7 := tP 0x80c614b19a2582dd30e39a3da49451d55d6206a06de7637a0823925968a29aacb2d c152
def t646 : X 450731695565222 4095 7 := tP 0x1a05a0830d915d1991d920925a2dd30e34e38f4944d451565e6a17637a1928968a29aacaecb2d c210
def t647 : X 452421755234726 4095 7 := tP 0x1a05a0830d915d1991d920925a2dd30e34e38f62066069b6df76379f821928968a29aacaecb2d c209
def t648 : X 452696642947494 4095 7 := tP 0x1a05a0830d915d1991d920925a2dd3143d34574d462066069b6df76379f8219289689a7a29aacaecb2d c209
def t649 : X 452834082054182 4095 7 := tP 0x1a05a0830d915d19925a2dd30e35939a3d94944dd51a55d6206df7637e3928968a29aacaecb2d c152
def t650 : X 452902801533312 4095 7 := tP 0x1a0d915d1881da21925a30e35d3993dd4944da51955a62065d69d6df7637e3928a29aacaecb2d c152
def t651 : X 463925886229097 4095 7 := tP 0x0 c152
def t652 : X 465068733405801 4095 7 := tP 0x0 c210
def t653 : X 465619166337641 4095 7 := tP 0x0 c209
def t654 : X 465894054824553 4095 7 := tP 0x3123d54579a7 c209
def t655 : X 466031493943337 4095 7 := tP 0x319b2582dd30f4956216de763968a29aad c152
def t656 : X 470430631239722 4095 7 := tP 0x1b05b0d915d19925b2dd30f3593d94954db55b62165d6df7637e3863928968a29aadaed c152
def t657 : X 477120076892972 4095 7 := tP 0x319b21a25b2dd30f49561b968aad c211
def t658 : X 489627060465711 4095 7 := tP 0x204609a0c814e18821b2cf30e34f39d3de61b6606a06e375e7a082392c96d9afa2ba6aaacaedb2d c201
def t659 : X 489695779945408 4095 7 := tP 0x1a0c814e1991da25a2cd31d34e39e3de6616a36e17a186392c96b9afa2aa6daecb2d c209
def t660 : X 489901950500911 4095 7 := tP 0x204609a0c815418821b2d531439d4574954d451d5575de61b6606a06e37a082392c96d9af9eda2ba6aaacaefb2fb6f c201
def t661 : X 489970669980608 4095 7 := tP 0x1a0c81541991da25a2d331d3d34574944dd51d5575de6616a36e17a186392c96b9af9eca2aa6daefb2db6f c209
def t662 : X 490776249430063 4095 7 := tP 0x460890de14c1892602ce34e3983e36206df76092a96c9afa2ba6daec c209
def t663 : X 491051139465263 4095 7 := tP 0x460890de1521892602d43123e34574944d45235575d86206df76382392a96c9af9eca2ba6daefb2f c209
def t664 : X 491807830110208 4095 7 := tP 0x190df14d19a2602ce31d35939f3e36de7e092b96c9afa2aa6d c209
def t665 : X 492082720145408 4095 7 := tP 0x190df15319a2602d431d3e34574994df51f55a5e065f69d6de75f7e392b96c9af9eba2aa6daecb2f c209
def c212 : X 500261697559665 3183 7 := xx ee
def t666 : X 500261697559665 4095 7 := tP 0x0 c212
def t667 : X 512304585329972 4095 7 := tP 0x218830e49469e722763a29aac c212
def t668 : X 525086458904631 4095 7 := tP 0x20430860da1091542582d23183dc4564944d451855d59c61a65c69d6dc92c96a9ae9efa2baacaecb2eb6e c152
def t669 : X 525155178384832 4095 7 := tP 0x80da1541c821a2582942d23143dc4564d855d59c61a65c69d6dc92c96a9ae9efa2baecb2eb6e c152
def t670 : X 526244103585847 4095 7 := tP 0x430860de1091522602d43203e24564d45205635a261e6df7607a27e38228a392a96c9ae9efa2ba6caeeb2eb6e c152
def t671 : X 526312823066048 4095 7 := tP 0x60de1521881c821e2602922d43123e24564944e05635a261e6df7607a27e38228a392a96c9ae9efa2ba6aaacaeeb2eb6e c152
def t672 : X 527275818483712 4095 7 := tP 0x190df15319a2602d431c3e245649d4d951f56359965a6a06de71f79f7e28a392b96c9ae9efa2aa6baecb2eb6e c152
def t673 : X 542678713106491 4095 7 := tP 0x30460db10915519b2582d23183dc4564954d555d59861b65c6dc92d96a9ae9efa2baadaed c152
def t674 : X 543840585646139 4095 7 := tP 0x460de10915219e2612d53213e24564d55635a161e6df7637a27e186292a96d9ae9efa2ba6daee c152
def t675 : X 544872367652864 4095 7 := tP 0x190df15319b2612d531c3e245649d4d956359f6de71e7a17e392b96d9ae9efa2aa6baed c152
def t676 : X 550511744126845 4095 7 := tP 0x60860cc10e1521882512982d431845649455a59d61d69d92a96c9ae9efa2daacb6e c211
def t677 : X 550649183326269 4095 7 := tP 0x860ca10c15228e2d43943de4565225637a292a96c9ae9efa6d c212
def t678 : X 551474840207421 4095 7 := tP 0x1a0c610815419b21b2d531c39b45649d59c92c96d9ae9efa2a c211
def t679 : X 551543559688000 4095 7 := tP 0x80da15425829a2d231a3dc45655d59a69c92c96a9ae9efa2d c152
def t680 : X 552638826676285 4095 7 := tP 0x860de1091522602d43203e24565635a082292a96c9ae9efa6d c210
def t681 : X 555872903757886 4095 7 := tP 0x204209a0c610815421b2d531b39c4564944d551d55b59c61a65c69c6dd92c96d9ae9efa2baacaedb2db6e c211
def t682 : X 555941623238528 4095 7 := tP 0x1a0c81541991da25a2942d331c3d445649d4d951c55959c65c69d6de72176386392c96b9ae9efa2ca6daacaeeb2db6e c210
def t683 : X 556079062441984 4095 7 := tP 0x1910d15319a28e2d431c3593993d345649d4da51955965c69d6de7227638a392b96c9ae9efa2ba6daabaecb2d c212
def t684 : X 558069779529728 4095 7 := tP 0x190df15319a2602d431c3e245649d4d951f56359965a6a06df76279f7e082292b96c9ae9efa2ba6daabaecb2e c210
def c213 : X 483078275518509 2933 7 := xx ee
def t685 : X 384485864244695 4095 7 := tP 0x1a0430c810515418c1ce20f29131c3943d145649b4dd51e5a06616dc7237637a192c9669ae9e9a2aa6baedb6ebaf c213
def t686 : X 385609686058455 4095 7 := tP 0x1e04309e0c610515218c1ce20f2913223923d14564984da51b59d62069e6dd79f7e18228628a392a9669ae9e8a2ca6baabaedb2db6ebaf c213
def t687 : X 412966968360989 4095 7 := tP 0x1053123943d545671d8a39a7baf c213
def t688 : X 416403529664414 4095 7 := tP 0x10528b3533943d54568a39a7baf c154
def t689 : X 417366105653278 4095 7 := tP 0x1905909a0db10515c3133943d545661971d79f8a39289a7aabbaf c213
def t690 : X 454579993082343 4095 7 := tP 0x1a0430c814e18f1db21e2e031d3613e06636e07a382386392c9699afa2aa6baed c213
def t691 : X 454854881053159 4095 7 := tP 0x1a0430c815418c1ce20f2d131d3943d145749b4de5205e16636dd7a382192c9669af9e9a2aa6baedb6f c213
def t692 : X 454992320163879 4095 7 := tP 0x604808914b20934f4d565b925aed c153
def t693 : X 455061039643072 4095 7 := tP 0x1c934f4d565baed c153
def t694 : X 455720726329831 4095 7 := tP 0x1e04309e0c614c18f1d821a2db32335d3a33db62069e6de76379f7e182192a9689afa2ca6baabaedb2d c213
def t695 : X 455995614300647 4095 7 := tP 0x1e04309e0c615218c1ce20f2d13233923d14574984da51b5dd62069e6dd79f7e182386392a9669af9e8a2ca6baabaedb2db6f c213
def t696 : X 456133053411367 4095 7 := tP 0x604808914b18920930e34f4944d562069e6df7637a07e0925a29aacaed c153
def t697 : X 456201772890560 4095 7 := tP 0x1881c930e34f4944d562069e6df7637a07e0a29aacaed c153
def t698 : X 457164499873792 4095 7 := tP 0x19a2192582dd30e35a39a3da4944d951955962066069f6de7637a3968a29aacaedb2d c153
def t699 : X 472584574382123 4095 7 := tP 0x60480c914b20934e38f4d451565a69b925aecb2d c153
def t700 : X 473729535488043 4095 7 := tP 0x60480c914b18920930f34e38f4954d451562169e6df7637a17e1925a29aadaecb2d c153
def t701 : X 474761049059328 4095 7 := tP 0x19b2192582dd30f35b39b4954d951962166169f6de7637a37e3968a29aadaec c153
def c214 : X 480417873845101 2895 7 := xx ee
def t702 : X 480417873845101 4095 7 := tP 0x0 c214
def t703 : X 481380701491245 4095 7 := tP 0x208319a21b2582dd30e38f49451561a69b968aacb2d c214
def t704 : X 481449420970816 4095 7 := tP 0x0 c153
def c215 : X 482527776526381 2925 7 := xx ee
def t705 : X 482527776526381 4095 7 := tP 0x0 c215
def t706 : X 483078275518509 4095 7 := tP 0x0 c213
def t707 : X 483353165037613 4095 7 := tP 0x3123943d54579a7 c213
def t708 : X 485778765045806 4095 7 := tP 0x1a05a09b0d915d19b21925a2dd30e35b38f3db4944d951555965a69d928968aacaecb2d c214
def t709 : X 485847484525440 4095 7 := tP 0x1a0990db15d1da21925b2dd30e34e4944d465e6a06e1763928968a29aacaec c215
def t710 : X 486514568129454 4095 7 := tP 0x0 c154
def t711 : X 486789457906606 4095 7 := tP 0x3533943d54579a7 c154
def t712 : X 487477412552750 4095 7 := tP 0x1905909a0db15d30d61979f928aab c213
def t713 : X 487752302329902 4095 7 := tP 0x1905909a0db15d3133943d545761979f9289a7aab c213
def t714 : X 487958460948480 4095 7 := tP 0x1909a0db15d30d3594934da65b69d79f928aab c215
def t715 : X 507769082818611 4095 7 := tP 0x20530970d61161521cd2112502cc30d3533923d641145749759761f6607217637e08239279669a7a29aacb2fb6e c154
def t716 : X 507837802298560 4095 7 := tP 0x530970d61521931cd2112502972cc3163963d741245349361f6607217637e0823927966a29aacb2fb6e c154
def t717 : X 508785060482291 4095 7 := tP 0x1e04209e0c610615218c1ce28f2d13223a24564a34d452355679f7e086292a9669ae9efa6baabaecb6e c215
def t718 : X 508922499641395 4095 7 := tP 0x0 c155
def t719 : X 508991219121344 4095 7 := tP 0x604710a14b925 c155
def t720 : X 509747988791347 4095 7 := tP 0x604810914b21e2582d23183a23dc4564d852355d5a261e65c69f6dc72275e7a37e38a392596a9ae9efa2ba6eaecb2eb6e c153
def t721 : X 509816708271296 4095 7 := tP 0x1c821e2582982d23183a23dc4564d852355d5a261e65c69f6dc72275e7a37e38a396a9ae9efa2ba6eaecb2eb6e c153
def t722 : X 509954147430400 4095 7 := tP 0x1105010c14d31d35c4184594a34e259e5df61971d79f8a39269a89e9aafaeebaf c155
def c216 : X 515602248064373 3407 7 := xx ee
def t723 : X 515602248064373 4095 7 := tP 0x0 c216
def t724 : X 516427770760565 4095 7 := tP 0x20880da11a1541882582982d231a3983dc45649455d59a69c92c96a9ae9efa2eaacb6e c214
def t725 : X 516565209927733 4095 7 := tP 0x1105009010c14e31d35c39c41845a49c4dd51d59a5d861e69f7227639269a89e8a29aafaeeb2ebaf c155
def t726 : X 516633929407808 4095 7 := tP 0x1105010c14e19121028c2ce31d35c39c41845a49c4dd51d59a5d861e69f7227639269669a89e8a29aafaeeb2ebaf c155
def t727 : X 517583301512565 4095 7 := tP 0x860de11e1522602a02d431e3a03e245656359e7a082292a96c9ae9efa6eb6e c214
def t728 : X 517720740679733 4095 7 := tP 0x1105009010e14c3233623a242045e4a34e25225a05de7e09269a99e9aafaeeb2e c155
def t729 : X 517789460159808 4095 7 := tP 0x1105010e14c19121028e2cc3233623a242045e4a34e25225a05de7e09269669a99e9aafaeeb2e c155
def t730 : X 518546263375925 4095 7 := tP 0x608810914b19a2602d431c3a03e245649d56359c6de7207a28a392596c9ae9efa2aa6eb6e c153
def t731 : X 518614982856000 4095 7 := tP 0x19a2602a02d431c3a03e245649d56359c6de7207a28a396c9ae9efa2aa6eb6e c153
def t732 : X 518752422023168 4095 7 := tP 0x520970d61541cc2112502ce31235839d3dc41745a4965da61a69d71d79f8238629279669a8aabb2fb6e c154
def t733 : X 520825834311094 4095 7 := tP 0x1a05a0c81081541cc20e28f2d131c45649d4dd55665e6a072176392c9669ae9efa29a6baabb6e c215
def t734 : X 520963273482294 4095 7 := tP 0x230e49465e69f72276379fa29aac c155
def t735 : X 521031992962432 4095 7 := tP 0x804710a14b1c830e49465e69f72276379f925a29aac c155
def t736 : X 522119861198902 4095 7 := tP 0x530970d61161541cd2112502ce3533943d64134574d75175978238629279669a7b2fb6e c154
def t737 : X 522188580679040 4095 7 := tP 0x530970d61541cd2112502932ce3d34174d6597823862927966b2fb6e c154
def t738 : X 522945400668214 4095 7 := tP 0x4608810914b18821a2602d432039c3e24564944e051d56359c61a6626a26df7607e082392596c9ae9efa2ba6eaacaecb6e c153
def t739 : X 523014120148352 4095 7 := tP 0x1881c821a2602a02d432039c3e24564944e051d56359c61a6626a26df7607e082396c9ae9efa2ba6eaacaecb6e c153
def t740 : X 523151559319552 4095 7 := tP 0x1105010e14d32336239142045f49d4dc52059a5d965f6a272379f7e28229269a99e8a29aafaeeb2fbaf c155
def t741 : X 533194435174009 4095 7 := tP 0x110500d010f14c18d25329e2df31f35e3e241345e49f4e25635a25de7e28a39269699a99e9aafaeeb6e c155
def t742 : X 534020024962681 4095 7 := tP 0x80cc10e14f2582912d23113dc45651c55d59c69c92696a9ae9efa2db2e c153
def t743 : X 534157464145977 4095 7 := tP 0x110500d010c14f31d35c3dc41845b49c4dd55d59b5d861e6df7227639269a89e8a29aafaeeb6ebaf c155
def t744 : X 534226183626304 4095 7 := tP 0x550970d61521951cf2112502972cc3163503963d741245549759761f6e07217637e0823927966a29aabaedb2fb6ebaf c154
def t745 : X 535179783573113 4095 7 := tP 0x860de10615218c24e28f2d138f3e245651656382292a9669ae9efa6db2e c215
def t746 : X 535317222756409 4095 7 := tP 0x110500d010f14c3233623e242145e4a34e25625a15de7e19269a99e9aafaeeb6e c155
def t747 : X 536142812545081 4095 7 := tP 0x60c810914b19b2612d531c3a13e245649d51556359c69b6de7217a28a392596d9ae9efa2aa6eb2db6e c153
def t748 : X 536348971208704 4095 7 := tP 0x520970d61551cc2112502cf31235839d3dc41745b4965db61b6dc79f8238628a39279669a8aabb2fb6ebaf c154
def t749 : X 538555527700538 4095 7 := tP 0x330f49565e6df72276379fa29aad c155
def t750 : X 539716343275578 4095 7 := tP 0x530970d61171551cd2112502cf3533953d74134564d65565978238628a39279669a7b2fb6ebaf c154
def t751 : X 540541949837370 4095 7 := tP 0x460c810914b18821b2612d532139c3e24564954e151d56359c61b6626a26df7617e38a392596d9ae9efa2ba6eaadaedb2db6e c153
def t752 : X 540748108505088 4095 7 := tP 0x1105010f14d3233623d142145f49d4dc56159b5d965f6e272379f7e28629269a99e8a29aafaeeb6fbaf c155
def t753 : X 546388575506236 4095 7 := tP 0x110500910d010f14e20c24d2922d331335239e3df41245349e4df52256359e5df79f8a39269699a99e9aafaeeb2fb6e c155
def t754 : X 547214215614268 4095 7 := tP 0x209a0c811a15418821b29b2d531a39c3db45649451d59a69c92c96d9ae9efa2eaacb2e c214
def t755 : X 547351654809660 4095 7 := tP 0x208319a21b29c2dd30e38f3da49451555b69c6dd968aacb2d c216
def t756 : X 547420374290176 4095 7 := tP 0x804910a14b30e34f4944d569e6df722763925a29aacaed c155
def t757 : X 315636190281735 4095 6 := tP 0x0 c147
def t758 : X 315704909758912 4095 6 := tP 0x6047088925 c147
def t759 : X 331159342940875 4095 6 := tP 0x805a0de1881e021e25a66169b6e1821929969aecb2d c161
def t760 : X 332270481179339 4095 6 := tP 0x0 c164
def t761 : X 333232738402315 4095 6 := tP 0x8369b821b2d c147
def t762 : X 333301457879744 4095 6 := tP 0x19e1c821f26165a7e0969aec c161
def t763 : X 339955469517645 4095 6 := tP 0x1242a532a3ac3ed430728a2aaacb2db70 c134
def t764 : X 341068721685325 4095 6 := tP 0x10490860c81251a51e121e2602a936d3aa3ec43065e6a06e57247a182986d92a96ca70aadb30b70 c135
abbrev n1_m : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev n1_g : ℕ := 4103746802706159657233635135069200248945282878694029718365758149526940335094335351517104941145766789039837201386907685015126293225459164583503257445898194681984873316482666170380977492112971696101086684239246675336735519827634254750709599281076339107375447092322070481636517573529024229664451098301451477526592296303449948243896504734801850094584911242581120261343213417057908087962979087511143948300212967203294425869011029505726774749498621702146501284220099965870111198058516852028591377997070644250117910168972279102862983780108317287392447640176436487053155826721679949796230917918089161675372171887118678886432
abbrev n1_b : ℕ := 5001441415798131626646074061240776599896824945836132837386163741285482153379262151817717126239532696102822892163996154427278567095725668960303737526849007536156621431188175827175668916479827109032805951019578427515348835172920340113873896955603994845379595824455552351673083022898376739973763307693573360099761950259649551251035663053734501469520779494313005571430836762005017207322760033646644769291590094345282021301349480028531477601133108633584699310683746972645356510152984844477484123815940357401157540237621024511235554705980098754591464600093849506137327003190062520698544513272798898928719481018634532690017
abbrev n1_ln : List (ℕ × ℕ) := [(492563756678127,13),(527756855049719,13),(545353404235515,13),(554151678828413,13),(560683284430847,13),(562675075256319,13),(562812514463807,13),(562881233944512,13),(483765482085229,12),(560408406265855,12),(421902681901023,12),(490314267556847,12),(492013988543471,12),(492288878578671,12),(527619416092727,12),(527688135572928,12),(545215965278267,12),(553876800671613,12),(558550816124862,12),(561849384828927,12),(413104407316317,11),(419670372648927,11),(483215714474861,11),(483490603993965,11),(489764499422191,11),(490039389457391,11),(457370658306535,11),(474967207492331,11),(488164619381678,11),(561574506663935,11),(562537636298815,11),(562606355779520,11),(491463456521199,11),(492426317721647,11),(492495037201344,11),(527481976917495,11),(543091030212347,11),(544252902751995,11),(545078526086907,11),(545284684758720,11),(551887157321597,11),(553051143790461,11),(554082959351616,11),(556285220876222,11),(558275937963966,11),(558482096648064,11),(350966725477327,10),(386709583562199,10),(404306132731611,10),(417503544608670,10),(420802650179551,10),(421765242945567,10),(421833962424256,10),(456820892269031,10),(457095780239847,10),(457233219350567,10),(457301938829760,10),(472722013338347,10),(473866974444267,10),(474417440406251,10),(474692329409259,10),(474829768536107,10),(474898488015552,10),(481518140447597,10),(482665215482733,10),(483696762608448,10),(485916204002222,10),(487614851509166,10),(487889741286318,10),(488095899904896,10),(490913688386543,10),(491188578421743,10),(491876549586991,10),(491945269066688,10),(492151439622191,10),(492220159101888,10),(527344537960503,10),(527413257440704,10),(542816152063739,10),(543978024603387,10),(544941087129659,10),(545009806610112,10),(551612279164797,10),(552776265633661,10),(553808081194816,10),(556010342715326,10),(558207218487168,10),(510160305863923,10),(518958580456821,10),(523357717753270,10),(536555129642617,10),(560545845473343,10),(560614564954048,10),(561711945871423,10),(562743794987008,10),(525498775993847,10),(526656420675063,10),(554014239871037,10),(557450264309694,10),(558413377167422,10),(342168451416909,9),(348751596094415,9),(386572144607255,9),(386640864085440,9),(402078118446811,9),(403206168119003,9),(404168693776411,9),(404237413254848,9),(410874245547869,9),(412004409149277,9),(413035687839552,9),(415272309098398,9),(417434825131904,9),(456683453313063,9),(456752172792256,9),(456958341283879,9),(457027060763072,9),(472172246252267,9),(472447135255275,9),(473317207358187,9),(473592096361195,9),(474280001450027,9),(474348720929472,9),(474554890453035,9),(474623609932480,9),(480968372837229,9),(481243262356333,9),(482115447872365,9),(482390337391469,9),(483146994998080,9),(483421884517184,9),(485366436129710,9),(485641325906862,9),(487546132032384,9),(487821021809536,9),(439774109120739,9),(448572383713637,9),(452971521010086,9),(466168932899433,9),(560270967308351,9),(560339686789056,9),(561437067706431,9),(562468916822016,9),(455129759119847,9),(456270492367335,9),(483628043128877,9),(487064336001966,9),(488027180425262,9),(490176828600367,9),(490245548080064,9),(491326017564719,9),(492357598244864,9),(507906521775347,9),(509059938598131,9),(509885427748083,9),(510022866907187,9),(510091586387136,9),(516702648884597,9),(517858179636597,9),(518683702332789,9),(518821141499957,9),(518889860980032,9),(521100712439222,9),(522257300155830,9),(523082839625142,9),(523220278796342,9),(523288998276480,9),(525223897861623,9),(525361337036855,9),(525430056517056,9),(526381542542839,9),(526518981718071,9),(526587701198272,9),(527550696615936,9),(534294903103097,9),(535454661713529,9),(536280251502201,9),(536417690685497,9),(536486410165824,9),(540816827981882,9),(542953591255099,9),(543022310735552,9),(544115463794747,9),(545147245801472,9),(547489093766972,9),(550786622283645,9),(551749718364221,9),(551818437844800,9),(552913704833085,9),(553739361714237,9),(553945520394240,9),(556147781918782,9),(556216501399424,9),(557175386148798,9),(557312825352254,9),(558138499006526,9),(558344657690624,9),(315773629235655,8),(333370177356491,8),(346567588447118,8),(349866962191311,8),(350829286522895,8),(350898006000576,8),(369113034392787,8),(377911308977493,8),(382310446269846,8),(395507858146905,8),(419532933693471,8),(419601653172160,8),(420665211224095,8),(421696523468800,8),(438674010290403,8),(439224344131811,8),(439499231070435,8),(439636670165027,8),(439705389643968,8),(446333632010597,8),(447472251328869,8),(448022618200421,8),(448297505655141,8),(448434944757797,8),(448503664236864,8),(450731695565222,8),(452421755234726,8),(452696642947494,8),(452834082054182,8),(452902801533312,8),(463925886229097,8),(465068733405801,8),(465619166337641,8),(465894054824553,8),(466031493943337,8),(470430631239722,8),(477120076892972,8),(489627060465711,8),(489695779945408,8),(489901950500911,8),(489970669980608,8),(490776249430063,8),(491051139465263,8),(491807830110208,8),(492082720145408,8),(500261697559665,8),(512304585329972,8),(525086458904631,8),(525155178384832,8),(526244103585847,8),(526312823066048,8),(527275818483712,8),(542678713106491,8),(543840585646139,8),(544872367652864,8),(550511744126845,8),(550649183326269,8),(551474840207421,8),(551543559688000,8),(552638826676285,8),(555872903757886,8),(555941623238528,8),(556079062441984,8),(558069779529728,8),(384485864244695,8),(385609686058455,8),(412966968360989,8),(416403529664414,8),(417366105653278,8),(454579993082343,8),(454854881053159,8),(454992320163879,8),(455061039643072,8),(455720726329831,8),(455995614300647,8),(456133053411367,8),(456201772890560,8),(457164499873792,8),(472584574382123,8),(473729535488043,8),(474761049059328,8),(480417873845101,8),(481380701491245,8),(481449420970816,8),(482527776526381,8),(483078275518509,8),(483353165037613,8),(485778765045806,8),(485847484525440,8),(486514568129454,8),(486789457906606,8),(487477412552750,8),(487752302329902,8),(487958460948480,8),(507769082818611,8),(507837802298560,8),(508785060482291,8),(508922499641395,8),(508991219121344,8),(509747988791347,8),(509816708271296,8),(509954147430400,8),(515602248064373,8),(516427770760565,8),(516565209927733,8),(516633929407808,8),(517583301512565,8),(517720740679733,8),(517789460159808,8),(518546263375925,8),(518614982856000,8),(518752422023168,8),(520825834311094,8),(520963273482294,8),(521031992962432,8),(522119861198902,8),(522188580679040,8),(522945400668214,8),(523014120148352,8),(523151559319552,8),(533194435174009,8),(534020024962681,8),(534157464145977,8),(534226183626304,8),(535179783573113,8),(535317222756409,8),(536142812545081,8),(536348971208704,8),(538555527700538,8),(539716343275578,8),(540541949837370,8),(540748108505088,8),(546388575506236,8),(547214215614268,8),(547351654809660,8),(547420374290176,8),(315636190281735,7),(315704909758912,7),(331159342940875,7),(332270481179339,7),(333232738402315,7),(333301457879744,7),(339955469517645,7),(341068721685325,7)]
abbrev n1_f (k : ℕ) (s : St) : Bool := !noptF 562949953421311 3468820813 562946484600498 n1_m n1_g k s.ls s.pz s.ws
abbrev n1_k := kidsL 562949953421311 n1_m n1_g
abbrev n1_L : List St := ((rootsQ n1_m (mkInpwF 562949953421311 3468820813 n1_ln (inpA 4095)) (fun l => reqIn 562949953421311 [] l && okRoot n1_m n1_g n1_b 14 l)).map (fun l => (⟨0, Nat.sub n1_b (sumC l), l⟩ : St)))
abbrev n1_I : List W := mkInpwF 562949953421311 3468820813 n1_ln (inpA 4095)
abbrev n1_R : List St := [4095].map (rootM n1_b n1_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n1_e : n1_L = n1_R := by decide +kernel
abbrev n1_Y1 : List St := (n1_R).flatMap (n1_k 13)
def n1_h2 : (n1_Y1.take 1).all (n1_f 13) = true := by decide +kernel
abbrev n1_z1 : List St := ((n1_Y1.drop 1).take 1).flatMap (n1_k 12)
def n1_s1_0 : (n1_z1.take 9).all (n1_f 12) = true := by decide +kernel
def n1_s1_1 : ((n1_z1.drop 9).take 5).all (n1_f 12) = true := by decide +kernel
def n1_s1_2 : (n1_z1.drop 14).all (n1_f 12) = true := by decide +kernel
def n1_h3 : ((n1_Y1.drop 1).take 1).all (n1_f 13) = true := expand_refute _ _ _ _ _ 10 _ (by decide +kernel) (all_first n1_z1 (n1_f 12) 9 n1_s1_0 (all_next n1_z1 (n1_f 12) 9 5 n1_s1_1 n1_s1_2))
def n1_h4 : ((n1_Y1.drop 2).take 3).all (n1_f 13) = true := by decide +kernel
abbrev n1_z5 : List St := ((n1_Y1.drop 5).take 1).flatMap (n1_k 12)
def n1_s5_0 : (n1_z5.take 5).all (n1_f 12) = true := by decide +kernel
def n1_s5_1 : ((n1_z5.drop 5).take 8).all (n1_f 12) = true := by decide +kernel
def n1_s5_2 : ((n1_z5.drop 13).take 4).all (n1_f 12) = true := by decide +kernel
def n1_s5_3 : (n1_z5.drop 17).all (n1_f 12) = true := by decide +kernel
def n1_h5 : ((n1_Y1.drop 5).take 1).all (n1_f 13) = true := expand_refute _ _ _ _ _ 10 _ (by decide +kernel) (all_first n1_z5 (n1_f 12) 5 n1_s5_0 (all_next n1_z5 (n1_f 12) 5 8 n1_s5_1 (all_next n1_z5 (n1_f 12) 13 4 n1_s5_2 n1_s5_3)))
def n1_h6 : ((n1_Y1.drop 6).take 4).all (n1_f 13) = true := by decide +kernel
abbrev n1_z10 : List St := ((n1_Y1.drop 10).take 1).flatMap (n1_k 12)
def n1_s10_0 : (n1_z10.take 12).all (n1_f 12) = true := by decide +kernel
def n1_s10_1 : (n1_z10.drop 12).all (n1_f 12) = true := by decide +kernel
def n1_h7 : ((n1_Y1.drop 10).take 1).all (n1_f 13) = true := expand_refute _ _ _ _ _ 10 _ (by decide +kernel) (all_first n1_z10 (n1_f 12) 12 n1_s10_0 n1_s10_1)
abbrev n1_z11 : List St := ((n1_Y1.drop 11).take 1).flatMap (n1_k 12)
def n1_s11_0 : (n1_z11.take 6).all (n1_f 12) = true := by decide +kernel
def n1_s11_1 : ((n1_z11.drop 6).take 7).all (n1_f 12) = true := by decide +kernel
def n1_s11_2 : ((n1_z11.drop 13).take 8).all (n1_f 12) = true := by decide +kernel
def n1_s11_3 : (n1_z11.drop 21).all (n1_f 12) = true := by decide +kernel
def n1_h8 : ((n1_Y1.drop 11).take 1).all (n1_f 13) = true := expand_refute _ _ _ _ _ 10 _ (by decide +kernel) (all_first n1_z11 (n1_f 12) 6 n1_s11_0 (all_next n1_z11 (n1_f 12) 6 7 n1_s11_1 (all_next n1_z11 (n1_f 12) 13 8 n1_s11_2 n1_s11_3)))
abbrev n1_z12 : List St := ((n1_Y1.drop 12).take 1).flatMap (n1_k 12)
def n1_s12_0 : (n1_z12.take 5).all (n1_f 12) = true := by decide +kernel
def n1_s12_1 : (n1_z12.drop 5).all (n1_f 12) = true := by decide +kernel
def n1_h9 : ((n1_Y1.drop 12).take 1).all (n1_f 13) = true := expand_refute _ _ _ _ _ 10 _ (by decide +kernel) (all_first n1_z12 (n1_f 12) 5 n1_s12_0 n1_s12_1)
abbrev n1_z13 : List St := ((n1_Y1.drop 13).take 1).flatMap (n1_k 12)
def n1_s13_0 : (n1_z13.take 11).all (n1_f 12) = true := by decide +kernel
def n1_s13_1 : (n1_z13.drop 11).all (n1_f 12) = true := by decide +kernel
def n1_h10 : ((n1_Y1.drop 13).take 1).all (n1_f 13) = true := expand_refute _ _ _ _ _ 10 _ (by decide +kernel) (all_first n1_z13 (n1_f 12) 11 n1_s13_0 n1_s13_1)
abbrev n1_z14 : List St := ((n1_Y1.drop 14).take 1).flatMap (n1_k 12)
def n1_s14_0 : (n1_z14.take 10).all (n1_f 12) = true := by decide +kernel
def n1_s14_1 : (n1_z14.drop 10).all (n1_f 12) = true := by decide +kernel
def n1_h11 : ((n1_Y1.drop 14).take 1).all (n1_f 13) = true := expand_refute _ _ _ _ _ 10 _ (by decide +kernel) (all_first n1_z14 (n1_f 12) 10 n1_s14_0 n1_s14_1)
def n1_h12 : ((n1_Y1.drop 15).take 2).all (n1_f 13) = true := by decide +kernel
abbrev n1_z17 : List St := ((n1_Y1.drop 17).take 1).flatMap (n1_k 12)
def n1_s17_0 : (n1_z17.take 6).all (n1_f 12) = true := by decide +kernel
def n1_s17_1 : ((n1_z17.drop 6).take 5).all (n1_f 12) = true := by decide +kernel
def n1_s17_2 : ((n1_z17.drop 11).take 3).all (n1_f 12) = true := by decide +kernel
def n1_s17_3 : (n1_z17.drop 14).all (n1_f 12) = true := by decide +kernel
def n1_h13 : ((n1_Y1.drop 17).take 1).all (n1_f 13) = true := expand_refute _ _ _ _ _ 10 _ (by decide +kernel) (all_first n1_z17 (n1_f 12) 6 n1_s17_0 (all_next n1_z17 (n1_f 12) 6 5 n1_s17_1 (all_next n1_z17 (n1_f 12) 11 3 n1_s17_2 n1_s17_3)))
abbrev n1_z18 : List St := ((n1_Y1.drop 18).take 1).flatMap (n1_k 12)
def n1_s18_0 : (n1_z18.take 6).all (n1_f 12) = true := by decide +kernel
def n1_s18_1 : ((n1_z18.drop 6).take 11).all (n1_f 12) = true := by decide +kernel
def n1_s18_2 : (n1_z18.drop 17).all (n1_f 12) = true := by decide +kernel
def n1_h14 : ((n1_Y1.drop 18).take 1).all (n1_f 13) = true := expand_refute _ _ _ _ _ 10 _ (by decide +kernel) (all_first n1_z18 (n1_f 12) 6 n1_s18_0 (all_next n1_z18 (n1_f 12) 6 11 n1_s18_1 n1_s18_2))
def n1_h15 : ((n1_Y1.drop 19).take 1).all (n1_f 13) = true := by decide +kernel
abbrev n1_z20 : List St := ((n1_Y1.drop 20).take 1).flatMap (n1_k 12)
def n1_s20_0 : (n1_z20.take 5).all (n1_f 12) = true := by decide +kernel
def n1_s20_1 : ((n1_z20.drop 5).take 5).all (n1_f 12) = true := by decide +kernel
def n1_s20_2 : ((n1_z20.drop 10).take 2).all (n1_f 12) = true := by decide +kernel
def n1_s20_3 : (n1_z20.drop 12).all (n1_f 12) = true := by decide +kernel
def n1_h16 : ((n1_Y1.drop 20).take 1).all (n1_f 13) = true := expand_refute _ _ _ _ _ 10 _ (by decide +kernel) (all_first n1_z20 (n1_f 12) 5 n1_s20_0 (all_next n1_z20 (n1_f 12) 5 5 n1_s20_1 (all_next n1_z20 (n1_f 12) 10 2 n1_s20_2 n1_s20_3)))
def n1_h17 : ((n1_Y1.drop 21).take 1).all (n1_f 13) = true := by decide +kernel
def n1_h18 : ((n1_Y1.drop 22).take 1).all (n1_f 13) = true := by decide +kernel
abbrev n1_z23 : List St := ((n1_Y1.drop 23).take 1).flatMap (n1_k 12)
def n1_s23_0 : (n1_z23.take 5).all (n1_f 12) = true := by decide +kernel
def n1_s23_1 : ((n1_z23.drop 5).take 5).all (n1_f 12) = true := by decide +kernel
def n1_s23_2 : (n1_z23.drop 10).all (n1_f 12) = true := by decide +kernel
def n1_h19 : ((n1_Y1.drop 23).take 1).all (n1_f 13) = true := expand_refute _ _ _ _ _ 10 _ (by decide +kernel) (all_first n1_z23 (n1_f 12) 5 n1_s23_0 (all_next n1_z23 (n1_f 12) 5 5 n1_s23_1 n1_s23_2))
abbrev n1_z24 : List St := ((n1_Y1.drop 24).take 1).flatMap (n1_k 12)
def n1_s24_0 : (n1_z24.take 10).all (n1_f 12) = true := by decide +kernel
def n1_s24_1 : (n1_z24.drop 10).all (n1_f 12) = true := by decide +kernel
def n1_h20 : ((n1_Y1.drop 24).take 1).all (n1_f 13) = true := expand_refute _ _ _ _ _ 10 _ (by decide +kernel) (all_first n1_z24 (n1_f 12) 10 n1_s24_0 n1_s24_1)
abbrev n1_z25 : List St := ((n1_Y1.drop 25).take 1).flatMap (n1_k 12)
def n1_s25_0 : (n1_z25.take 14).all (n1_f 12) = true := by decide +kernel
def n1_s25_1 : (n1_z25.drop 14).all (n1_f 12) = true := by decide +kernel
def n1_h21 : ((n1_Y1.drop 25).take 1).all (n1_f 13) = true := expand_refute _ _ _ _ _ 10 _ (by decide +kernel) (all_first n1_z25 (n1_f 12) 14 n1_s25_0 n1_s25_1)
abbrev n1_z26 : List St := ((n1_Y1.drop 26).take 1).flatMap (n1_k 12)
def n1_s26_0 : (n1_z26.take 11).all (n1_f 12) = true := by decide +kernel
def n1_s26_1 : (n1_z26.drop 11).all (n1_f 12) = true := by decide +kernel
def n1_h22 : ((n1_Y1.drop 26).take 1).all (n1_f 13) = true := expand_refute _ _ _ _ _ 10 _ (by decide +kernel) (all_first n1_z26 (n1_f 12) 11 n1_s26_0 n1_s26_1)
def n1_h23 : ((n1_Y1.drop 27).take 5).all (n1_f 13) = true := by decide +kernel
def n1_h24 : ((n1_Y1.drop 32).take 2).all (n1_f 13) = true := by decide +kernel
def n1_h25 : ((n1_Y1.drop 34).take 3).all (n1_f 13) = true := by decide +kernel
def n1_h26 : (n1_Y1.drop 37).all (n1_f 13) = true := by decide +kernel
def n1_h1 : (n1_R).all (n1_f 14) = true := expand_refute _ _ _ _ _ 11 _ (by decide +kernel) (all_first n1_Y1 (n1_f 13) 1 n1_h2 (all_next n1_Y1 (n1_f 13) 1 1 n1_h3 (all_next n1_Y1 (n1_f 13) 2 3 n1_h4 (all_next n1_Y1 (n1_f 13) 5 1 n1_h5 (all_next n1_Y1 (n1_f 13) 6 4 n1_h6 (all_next n1_Y1 (n1_f 13) 10 1 n1_h7 (all_next n1_Y1 (n1_f 13) 11 1 n1_h8 (all_next n1_Y1 (n1_f 13) 12 1 n1_h9 (all_next n1_Y1 (n1_f 13) 13 1 n1_h10 (all_next n1_Y1 (n1_f 13) 14 1 n1_h11 (all_next n1_Y1 (n1_f 13) 15 2 n1_h12 (all_next n1_Y1 (n1_f 13) 17 1 n1_h13 (all_next n1_Y1 (n1_f 13) 18 1 n1_h14 (all_next n1_Y1 (n1_f 13) 19 1 n1_h15 (all_next n1_Y1 (n1_f 13) 20 1 n1_h16 (all_next n1_Y1 (n1_f 13) 21 1 n1_h17 (all_next n1_Y1 (n1_f 13) 22 1 n1_h18 (all_next n1_Y1 (n1_f 13) 23 1 n1_h19 (all_next n1_Y1 (n1_f 13) 24 1 n1_h20 (all_next n1_Y1 (n1_f 13) 25 1 n1_h21 (all_next n1_Y1 (n1_f 13) 26 1 n1_h22 (all_next n1_Y1 (n1_f 13) 27 5 n1_h23 (all_next n1_Y1 (n1_f 13) 32 2 n1_h24 (all_next n1_Y1 (n1_f 13) 34 3 n1_h25 n1_h26))))))))))))))))))))))))
def n1_h0 : (n1_L).all (n1_f 14) = true := all_of_eq n1_e n1_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n1_c : checkNodeS 3468820813 562949953421311 3468820813 562946484600498 n1_m n1_g n1_b 14 n1_ln = true := by decide +kernel
set_option maxRecDepth 20000 in
def n1_u : E 562949953421311 4095 14 [] := prove_rootFreeF n1_c (sm t262 (sm t365 (sm t378 (sm t381 (sm t382 (sm t383 (sm t384 (sm t385 (sm t386 (sm t387 (sm t390 (sm t391 (sm t392 (sm t393 (sm t394 (sm t395 (sm t396 (sm t397 (sm t410 (sm t411 (sm t412 (sm t413 (sm t414 (sm t415 (sm t416 (sm t417 (sm t422 (sm t423 (sm t424 (sm t425 (sm t426 (sm t427 (sm t430 (sm t433 (sm t436 (sm t437 (sm t440 (sm t445 (sm t446 (sm t449 (sm t454 (sm t455 (sm t458 (sm t459 (sm t460 (sm t461 (sm t464 (sm t465 (sm t468 (sm t469 (sm t470 (sm t471 (sm t472 (sm t473 (sm t474 (sm t475 (sm t476 (sm t477 (sm t478 (sm t479 (sm t480 (sm t481 (sm t482 (sm t483 (sm t484 (sm t485 (sm t486 (sm t487 (sm t488 (sm t489 (sm t490 (sm t491 (sm t492 (sm t493 (sm t494 (sm t495 (sm t496 (sm t497 (sm t498 (sm t499 (sm t500 (sm t501 (sm t502 (sm t503 (sm t504 (sm t505 (sm t506 (sm t507 (sm t508 (sm t509 (sm t510 (sm t511 (sm t512 (sm t513 (sm t514 (sm t515 (sm t516 (sm t517 (sm t518 (sm t519 (sm t520 (sm t521 (sm t522 (sm t523 (sm t524 (sm t525 (sm t526 (sm t527 (sm t528 (sm t529 (sm t530 (sm t531 (sm t532 (sm t533 (sm t534 (sm t535 (sm t536 (sm t537 (sm t538 (sm t539 (sm t540 (sm t541 (sm t542 (sm t543 (sm t544 (sm t545 (sm t546 (sm t547 (sm t548 (sm t549 (sm t550 (sm t551 (sm t552 (sm t553 (sm t554 (sm t555 (sm t556 (sm t557 (sm t558 (sm t559 (sm t560 (sm t561 (sm t562 (sm t563 (sm t564 (sm t565 (sm t566 (sm t567 (sm t570 (sm t571 (sm t572 (sm t573 (sm t574 (sm t575 (sm t576 (sm t577 (sm t578 (sm t579 (sm t580 (sm t581 (sm t582 (sm t583 (sm t584 (sm t585 (sm t586 (sm t587 (sm t588 (sm t589 (sm t590 (sm t591 (sm t592 (sm t593 (sm t594 (sm t595 (sm t596 (sm t597 (sm t598 (sm t599 (sm t600 (sm t601 (sm t602 (sm t603 (sm t604 (sm t605 (sm t606 (sm t607 (sm t608 (sm t609 (sm t610 (sm t611 (sm t612 (sm t613 (sm t614 (sm t615 (sm t616 (sm t617 (sm t618 (sm t621 (sm t622 (sm t623 (sm t624 (sm t625 (sm t626 (sm t627 (sm t628 (sm t629 (sm t630 (sm t631 (sm t632 (sm t633 (sm t634 (sm t635 (sm t636 (sm t637 (sm t638 (sm t639 (sm t640 (sm t641 (sm t642 (sm t643 (sm t644 (sm t645 (sm t646 (sm t647 (sm t648 (sm t649 (sm t650 (sm t651 (sm t652 (sm t653 (sm t654 (sm t655 (sm t656 (sm t657 (sm t658 (sm t659 (sm t660 (sm t661 (sm t662 (sm t663 (sm t664 (sm t665 (sm t666 (sm t667 (sm t668 (sm t669 (sm t670 (sm t671 (sm t672 (sm t673 (sm t674 (sm t675 (sm t676 (sm t677 (sm t678 (sm t679 (sm t680 (sm t681 (sm t682 (sm t683 (sm t684 (sm t685 (sm t686 (sm t687 (sm t688 (sm t689 (sm t690 (sm t691 (sm t692 (sm t693 (sm t694 (sm t695 (sm t696 (sm t697 (sm t698 (sm t699 (sm t700 (sm t701 (sm t702 (sm t703 (sm t704 (sm t705 (sm t706 (sm t707 (sm t708 (sm t709 (sm t710 (sm t711 (sm t712 (sm t713 (sm t714 (sm t715 (sm t716 (sm t717 (sm t718 (sm t719 (sm t720 (sm t721 (sm t722 (sm t723 (sm t724 (sm t725 (sm t726 (sm t727 (sm t728 (sm t729 (sm t730 (sm t731 (sm t732 (sm t733 (sm t734 (sm t735 (sm t736 (sm t737 (sm t738 (sm t739 (sm t740 (sm t741 (sm t742 (sm t743 (sm t744 (sm t745 (sm t746 (sm t747 (sm t748 (sm t749 (sm t750 (sm t751 (sm t752 (sm t753 (sm t754 (sm t755 (sm t756 (sm t757 (sm t758 (sm t759 (sm t760 (sm t761 (sm t762 (sm t763 (sm t764 ee))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (rootsQ_all n1_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c217 : X 562949953421311 4095 14 := fin n1_u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x4095 : E 68719476735 4095 14 [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] := extRoot 4095 13 14 68719476735 [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] (fun w : ℕ => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 16515072 then 549772328960 else if w = 1056964608 then 1100568592384 else if w = 67645734912 then 2266668990464 else if w = 1090785345 then 4399137296449 else if w = 2181570690 then 8798274592898 else if w = 4363141380 then 17596549185796 else if w = 8726282760 then 35193098371592 else if w = 17452565520 then 70386196743184 else if w = 34905131040 then 140772393486368 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(351912440561712,70437463785472,6),(288075267702787,281478197936129,6),(286147905654784,4672928612352,6),(299204685594944,281475043819840,6),(301304840863744,19791209431040,6),(317759028199434,281475144482824,6),(422762233659392,281474989424640,6),(212756317863936,141837012566016,6),(145960177373184,4947810844672,6),(422281754968098,140806241386496,6),(319970969912064,318858573381888,7),(288625074634752,286426033815552,7),(286973088632832,5497558269952,6),(361760045400064,352946487296000,7),(6679747887949,2200096997709,8),(439942090066732,422349904019724,7),(90732263374848,20342043049984,7),(353493806415872,352943245230080,7),(32992982466560,21993554444288,7),(62687430050688,35186754453760,8),(426885402529792,286147913842688,7),(27488025576334,8796327903500,8),(7768572428291,1171485884417,7),(323270377210688,318859445797184,7),(18829371507598,137673834764,8),(7839472943424,3299675734336,7),(291508188086922,290408676458504,7),(461795571531817,145135669084169,7),(146510478184481,146235046625281,7),(283193065865222,618575953924,7),(321126299336715,281543863959561,7),(517652021202944,17593272500224,9),(145204942211689,140737622573129,8),(58357012496397,36285158785037,8),(496979268800512,74766803402752,7),(284914222104768,281478231490624,7),(282368342687792,343610097664,7),(534088744669184,4398193442816,9),(74835929597529,70368878395465,8),(317002946220617,316934226706505,7),(465481727381545,1100719718409,9),(343062660309888,61574798639360,8),(6879463895047,278099132421,8),(283908075685530,2407329169416,8),(503371019264050,68765745152,9),(388128024035353,352943366733833,7),(7154343608327,552977039365,8),(367031049072659,367030762995713,9),(562949953421311,3468820813,14)]) (by decide +kernel) (bc (tV 0x0 c99) (bc (tV 0x0 c100) (bc (tV 0x10c150412456926aae c99) (bc (tV 0x1a05819a21861e69f969aac c100) (bc (tV 0x1201633a0420823929b2e c99) (bc (tV 0x365e6df79fa29aad c100) (bc (tV 0x1105041159e5df79f9e9aaf c100) (bc (tV 0x0 c101) (bc (tV 0x31645c49d59c9a89efa2aaae c101) (bc (tV 0x4410541d45965dbaf c99) (bc (tV 0x0 c102) (bc (tV 0x2192584994d861a65b69f6de7a07e18219e8a29aad c102) (bc (tV 0x11815d31841861d928aae c99) (bc (tV 0x21e25861e65e69f6de71f7e0822862a2ba6eaeeb6e c102) (bc (tV 0x0 c103) (bc (tV 0x9a0db16021b2e1968a2ca6fb2fb6f c102) (bc (tV 0x0 c104) (bc (tV 0x21125041159a5db69b7207618219e9a29b6e c102) (bc (tV 0x0 c105) (bc (tV 0x0 c107) (bc (tV 0x21625031645a49b5a05e16a16e18219a8a2fa6ab6f c102) (bc (tV 0x1a05a0c819b1db65e6a06e192ca2ca6baac c103) (bc (tV 0x1a06062065f69f79f92ba2ca6aaab c105) (bc (tV 0x19a2606dea2aa6d c102) (bc (tV 0x1a05a09b0d919b1db21925a65e6a06e1928968a29aac c103) (bc (tV 0x19921f62065f96ba2ca6a c105) (bc (tV 0x480da1e021a25a66169b6e1821969aed c102) (bc (tV 0x0 c108) (bc (tV 0x1215431645e49451d59e6207627a29a79efa29a6aaacbaf c104) (bc (tV 0x20420830da1544d451861a65b69d92a9eda2fb6f c108) (bc (tV 0x0 c111) (bc (tV 0x0 c112) (bc (tV 0x0 c113) (bc (tV 0x0 c114) (bc (tV 0x160d715231641745249859b5dd61d6ddaaeb6fbaf c108) (bc (tV 0x0 c117) (bc (tV 0x110d711141745859b5dd61d92a9ad9efaadb6f c108) (bc (tV 0x30f38f49551561e6e07227637a0a29aadb2d c112) (bc (tV 0x10528b71dbaf c113) (bc (tV 0x80da19b21b3203e169b9289a9 c102) (bc (tV 0x0 c118) (bc (tV 0x0 c123) (bc (tV 0x1e0430850de14c19f25e2cd31f35e39e6206df75e7a092a9aaa6faaf c113) (bc (tV 0x480cd10e1c821f25f28f34e3a27e282186292b96ca6db2d c123) (bc (tV 0x4c10e15231c35445649d4de51d6607227637a08228a39299ae9efa2aa6baec c112) (bc (tV 0x80c911a2586206a0721a2da6e c102) (bc (tV 0x1e0430850de15219f25e2d349f4de51e6206df75e7a092a9eaa6faaf c113) (bc (tV 0x0 c129) (bc (tV 0x0 c217) ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))
def s4095 : XF 4095 := fin (sp LW11 s2047 (sp LW10 s3071 (sp LW9 s3583 (sp LW8 s3839 (sp LW7 s3967 (sp LW6 s4031 (sp LW5 s4063 (sp LW4 s4079 (sp LW3 s4087 (sp LW2 s4091 (sp LW1 s4093 (sp LW0 s4094 x4095))))))))))))
lemma main_refute : SubRefute CELL_FULL 14 := subRefute_of_all (subRefuteFrom_mono (by decide +kernel) s4095)
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (3468820813 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
 ⟨[⟨GateOp.and, [3, 10]⟩,
 ⟨GateOp.or, [2, 3]⟩,
 ⟨GateOp.or, [4, 6]⟩,
 ⟨GateOp.or, [0, 1]⟩,
 ⟨GateOp.or, [5, 8]⟩,
 ⟨GateOp.or, [9, 16]⟩,
 ⟨GateOp.or, [0, 14]⟩,
 ⟨GateOp.or, [14, 16]⟩,
 ⟨GateOp.or, [7, 15]⟩,
 ⟨GateOp.and, [17, 18]⟩,
 ⟨GateOp.and, [11, 13]⟩,
 ⟨GateOp.and, [19, 20]⟩,
 ⟨GateOp.or, [21, 23]⟩,
 ⟨GateOp.or, [12, 22]⟩,
 ⟨GateOp.or, [24, 25]⟩], 26⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
end Wit
theorem engine_credit_davidmacro_V_meta_125261_k14_Apache2 : True := trivial
end PEqualNP.Outside.V_meta_125283__k15_aux
theorem PEqualNP.Outside.V_meta_125283__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3468820813 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3468820813 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125283__k15_aux.wit, PEqualNP.Outside.V_meta_125283__k15_aux.legal, PEqualNP.Outside.V_meta_125283__k15_aux.earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_125283__k15_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
