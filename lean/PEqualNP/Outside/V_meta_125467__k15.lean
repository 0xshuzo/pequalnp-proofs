import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   RD139 specializes bose317's merged 125411 framework and adapts RD130 transport. -/
namespace PEqualNP.Outside.V_meta_125467__k15_aux
abbrev packWord64 (high low : Nat) : Nat := high * 18446744073709551616 + low
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α → α → Finset α) (uop:α → Finset α) (goal:α)
def build:ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))
def reachAv:ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)
def stepOk (A:Finset α) (z:α):Prop:=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def liveStep (s:Finset α) (z:α) (s':Finset α):Prop:=
  ∃ A rest:Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def liveTrace:List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'
variable {bop uop goal}
theorem build_mono {k n:ℕ} {av:Finset α} (h:build bop uop goal k av) (hle:k ≤ n) :
    build bop uop goal n av:=by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem build_subset {k:ℕ} {av1 av2:Finset α} (h:build bop uop goal k av1) (hsub:av1 ⊆ av2) :
    build bop uop goal k av2:=by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem reachAv_subset_right {u:ℕ} {av0 av1 av2:Finset α}
    (h:reachAv bop uop u av0 av1) (hsub:av2 ⊆ av1):reachAv bop uop u av0 av2:=by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem reachAv_build {u m:ℕ} {av0 av:Finset α}
    (hr:reachAv bop uop u av0 av) (hb:build bop uop goal m av) :
    build bop uop goal (u + m) av0:=by
  induction u generalizing av0 with
  | zero => (have carried:=build_subset hb hr; simp at carried ⊢; exact carried)
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem reachAv_snoc_noop {u:ℕ} {av0 av:Finset α} (h:reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av:=Or.inl h
theorem reachAv_snoc_bop {u:ℕ} {av0 av:Finset α} (h:reachAv bop uop u av0 av)
    {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a ≠ b) (hz:z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av):=by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem reachAv_snoc_uop {u:ℕ} {av0 av:Finset α} (h:reachAv bop uop u av0 av)
    {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av):=by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u:ℕ} {av0 s s':Finset α} {z:α}
    (hr:reachAv bop uop u av0 s) (hs:liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s':=by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
    have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)
theorem compress_trace {k:ℕ} {av:Finset α} (h:build bop uop goal k av) :
    ∃ zs:List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s:=by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩:=ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩:=ih tail
      by_cases sub:t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem:z ∈ t:=by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout:z ∉ av:=fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest:=t.erase z
        have hrest:rest ⊆ av:=by
          intro u hu; have hu':=Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s:Finset α:=({a, b}:Finset α) ∪ rest
        have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        (have carried:=htr; simp [rest, Finset.insert_erase hzmem] at carried ⊢; exact carried)
    · obtain ⟨zs, hlen, t, ht, htr⟩:=ih tail
      by_cases sub:t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem:z ∈ t:=by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout:z ∉ av:=fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest:=t.erase z
        have hrest:rest ⊆ av:=by
          intro u hu; have hu':=Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s:Finset α:={a} ∪ rest
        have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        (have carried:=htr; simp [rest, Finset.insert_erase hzmem] at carried ⊢; exact carried)
theorem liveTrace_to_build {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s:=by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)
theorem liveTrace_card {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1:=by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr:z ∉ rest:=fun hm => hout (Finset.mem_union_right _ hm)
    have ht:=ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1:=Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega
theorem liveTrace_separates (D:α → Prop) (hd:D goal)
    (hbop:∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop:∀ a, ∀ z ∈ uop a, D z → D a)
    {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s):∃ w ∈ s, D w:=by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩:=ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
theorem liveTrace_tight (D:α → Prop) (hd:D goal)
    (hbop:∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s) (hc:s.card = zs.length + 1) :
    ∃ w ∈ s, D w:=by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr:z ∉ rest:=fun hm => hout (Finset.mem_union_right _ hm)
    have ht:=liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1:=Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard':(insert z rest).card = zs.length + 1:=by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩:=ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
end Live
section Por
variable (bop:ℕ → ℕ → Finset ℕ) (uop:ℕ → Finset ℕ) (goal:ℕ)
def liveStepPor (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop:=
  ∃ A rest:Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def livePor:ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'
variable {bop uop goal}
theorem livePor_to_trace {ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s:=by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2:Finset ℕ} {z1 z2:ℕ}
    (h1:liveStep bop uop s0 z1 s1) (h2:liveStep bop uop s1 z2 s2)
    (hnot:¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2):=by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne:z1 ≠ z2:=fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond:¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2):=fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2:z1 ∉ A2:=fun hm => hcond (Or.inr (Or.inl hm))
  have hlt:z2 < z1:=by
    have hle:z2 ≤ z1:=Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2:z1 ∈ r2:=by
    have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q:=r2.erase z1
  have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 r2
  have hr2_eq:r2 = insert z1 Q:=(Finset.insert_erase hz1_r2).symm
  have hz1_nr1:z1 ∉ r1:=fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq:r1 = A2 ∪ Q:=by
    ext x
    have hmem:x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q):=by
      have:insert z1 r1 = A2 ∪ insert z1 Q:=by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx:x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · (have carried:=hmem; simp [Finset.mem_insert, hx] at carried ⊢; exact carried)
  by_cases hz2_0:z2 ∈ s0
  · left
    have hz2_nr1:z2 ∉ r1:=fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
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
def listLex:List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False
lemma listLex_append_left (pfx:List ℕ) {xs ys:List ℕ} (h:listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys):=by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min:∀ (t:ℕ) (P:List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs:=by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx:xs = []:=List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd:∃ a:ℕ, ∃ tl:List ℕ, tl.length = t ∧ P (a :: tl):=by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0:=Nat.find hex_hd
    have ha0:∃ tl:List ℕ, tl.length = t ∧ P (a0 :: tl):=Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩:=ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def traceReach (bop:ℕ → ℕ → Finset ℕ) (uop:ℕ → Finset ℕ):List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s
lemma traceReach_append {p q:List ℕ} {s0 s1 s2:Finset ℕ}
    (h1:traceReach bop uop p s0 s1) (h2:traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2:=by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p:List ℕ} {s0 s1 s2:Finset ℕ} {z:ℕ}
    (h1:traceReach bop uop p s0 s1) (h2:liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2:=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q:List ℕ} {s0 s1:Finset ℕ}
    (h1:traceReach bop uop p s0 s1) (h2:liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0:=by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p:List ℕ} {av0 s0 s:Finset ℕ}
    (hsub:s0 ⊆ av0) (h:traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s:=by
  have h0:reachAv bop uop 0 av0 s0:=hsub
  have go:∀ (p:List ℕ) (u:ℕ) (s1 s2:Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2:=by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; exact hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr':=liveStep_reachAv hr hst
      have res:=ih (u + 1) sm s2 hr' htr
      (have carried:=res; simp [List.length_cons, Nat.add_comm, Nat.add_left_comm] at carried ⊢; exact carried)
  (have carried:=go p 0 s0 s h0 h; simp at carried ⊢; exact carried)
lemma suffix_por_of_min {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
    (hmin_len:∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex:∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx:List ℕ) (pfx:List ℕ) (s:Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s:=by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2:liveStepPor bop uop (pfx.getLastD 0) s z2 s_next:=by
      cases hpeq:pfx.reverse with
      | nil =>
        have hp:pfx = []:=List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp:pfx = prev_rev.reverse ++ [z1]:=by
          have:=congrArg List.reverse hpeq; (have carried:=this; simp at carried ⊢; exact carried)
        have hlast:pfx.getLastD 0 = z1:=by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit:∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s:=by
          rw [hp] at hreach
          have go:∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s:=by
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
              obtain ⟨s_prev, htr_p, hst1⟩:=ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩:=hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av:reachAv bop uop prev_rev.reverse.length av0 s':=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short:liveTrace bop uop goal (z1 :: sfx) s':=⟨s_next, hst_short, htr_tl⟩
          have hb_tl:build bop uop goal (1 + sfx.length) s':=by
            (have carried:=liveTrace_to_build htr_short; simp [Nat.add_comm] at carried ⊢; exact carried)
          have hb_all:build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0:=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩:=compress_trace hb_all
          have hlt_t:zs'.length < t:=by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys:=prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys:liveTrace bop uop goal ys s0:=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys:ys.length = t:=by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex:listLex ys full_zs:=by
            have heq:full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx):=by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach':traceReach bop uop (pfx ++ [z2]) s0 s_next:=traceReach_snoc hreach hst2
    have heq':(pfx ++ [z2]) ++ sfx = full_zs:=by (have carried:=heq_full; simp [List.append_assoc] at carried ⊢; exact carried)
    have hlast':(pfx ++ [z2]).getLastD 0 = z2:=by simp
    have htl_por:=ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem exists_min_por {k:ℕ} {av0:Finset ℕ} (h:build bop uop goal k av0) :
    ∃ zs:List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s:=by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩:=compress_trace h
  have hex:∃ t:ℕ, ∃ zs:List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s:=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t:=Nat.find hex
  have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec:∃ zs:List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s:=Nat.find_spec hex
  have hmin_len:∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s:=by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩:=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor:=suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  exact hpor
end Por
section Lists
theorem Nz {α:Type} {P:α → Prop}:∀ x ∈ ([]:List α), P x:=fun _ h => nomatch h
theorem ball_cons {α:Type} {P:α → Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x:=fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem singleton_list_map {α:Type} {f:α → ℕ} {goal:ℕ} {ws:List α}
    (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal:=by
  have hc:=List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by (have carried:=hs; simp at carried ⊢; exact carried)⟩
    | cons => simp at hc
lemma split_two {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))):=by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩:=List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩:=List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩:=ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma land_eq (a b:ℕ):Nat.land a b = a &&& b:=rfl
lemma lor_eq (a b:ℕ):Nat.lor a b = a ||| b:=rfl
lemma xor_eq (a b:ℕ):Nat.xor a b = a ^^^ b:=rfl
theorem brec {α:Type} (f t:α) (c:Bool) :
    (Bool.rec (motive:=fun _ => α) f t c) = if c = true then t else f:=by
  cases c <;> rfl
def laneVal (x l:ℕ):ℕ:=(x >>> (6 * l)) &&& 63
lemma laneVal_eq (x l:ℕ):laneVal x l = (x / 64 ^ l) % 64:=by
  unfold laneVal
  have h63:(63:ℕ) = 2 ^ 6 - 1:=by decide
  have h64:(64:ℕ) ^ l = 2 ^ (6 * l):=by
    have:(64:ℕ) = 2 ^ 6:=by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma laneVal_zero (x:ℕ):laneVal x 0 = x % 64:=by rw [laneVal_eq]; simp
lemma laneVal_succ (x l:ℕ):laneVal x (l + 1) = laneVal (x / 64) l:=by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma laneVal_land (x y l:ℕ):laneVal (x &&& y) l = laneVal x l &&& laneVal y l:=by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63:ℕ).testBit r <;> rfl
lemma laneVal_lor (x y l:ℕ):laneVal (x ||| y) l = laneVal x l ||| laneVal y l:=by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63:ℕ).testBit r <;> rfl
lemma laneVal_add_packed:∀ (L x y:ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l:=by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0:x = 0:=by simp at hx; omega
    have hy0:y = 0:=by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx':x / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by (have carried:=hx; simp [Nat.pow_succ, Nat.mul_comm] at carried ⊢; exact carried))
    have hy':y / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by (have carried:=hy; simp [Nat.pow_succ, Nat.mul_comm] at carried ⊢; exact carried))
    have h0:x % 64 + y % 64 < 64:=by (have carried:=hsum 0 (Nat.zero_lt_succ L); simp [laneVal_zero] at carried ⊢; exact carried)
    have htail:∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64:=fun l hl => by
      (have carried:=hsum (l + 1) (Nat.succ_lt_succ hl); simp [laneVal_succ] at carried ⊢; exact carried)
    obtain ⟨hlt', hl_eq⟩:=ih (x / 64) (y / 64) hx' hy' htail
    have hdiv:(x + y) / 64 = x / 64 + y / 64:=by omega
    have hmod:(x + y) % 64 = x % 64 + y % 64:=by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have:64 ^ (L + 1) = 64 * 64 ^ L:=by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_sub_packed:∀ (L x y:ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l:=by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0:x = 0:=by simp at hx; omega
    have hy0:y = 0:=by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx':x / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by (have carried:=hx; simp [Nat.pow_succ, Nat.mul_comm] at carried ⊢; exact carried))
    have hy':y / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by (have carried:=hy; simp [Nat.pow_succ, Nat.mul_comm] at carried ⊢; exact carried))
    have h0:y % 64 ≤ x % 64:=by (have carried:=hle 0 (Nat.zero_lt_succ L); simp [laneVal_zero] at carried ⊢; exact carried)
    have htail:∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l:=fun l hl => by
      (have carried:=hle (l + 1) (Nat.succ_lt_succ hl); simp [laneVal_succ] at carried ⊢; exact carried)
    obtain ⟨hlt', hl_eq⟩:=ih (x / 64) (y / 64) hx' hy' htail
    have hge_div:y / 64 ≤ x / 64:=by
      by_contra hlt
      have hgt:x / 64 < y / 64:=Nat.lt_of_not_le hlt
      have:∀ (k a b:ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a:=by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha':a / 64 < 64 ^ k:=Nat.div_lt_of_lt_mul (by (have carried:=ha; simp [Nat.pow_succ, Nat.mul_comm] at carried ⊢; exact carried))
          have hb':b / 64 < 64 ^ k:=Nat.div_lt_of_lt_mul (by (have carried:=hb; simp [Nat.pow_succ, Nat.mul_comm] at carried ⊢; exact carried))
          have hhd:b % 64 ≤ a % 64:=by (have carried:=h 0 (Nat.zero_lt_succ k); simp [laneVal_zero] at carried ⊢; exact carried)
          have htl:=ihk (a / 64) (b / 64) ha' hb' (fun l hl => by (have carried:=h (l + 1) (Nat.succ_lt_succ hl); simp [laneVal_succ] at carried ⊢; exact carried))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv:(x - y) / 64 = x / 64 - y / 64:=by omega
    have hmod:(x - y) % 64 = x % 64 - y % 64:=by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def pkG:ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * pkG L
def packedBInit (K:ℕ):List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest
lemma laneVal_guard_iff:∀ (L x:ℕ), x < 64 ^ L →
    (x &&& pkG L = pkG L ↔ ∀ l < L, 32 ≤ laneVal x l):=by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0:x = 0:=by simp at hx; omega
    subst hx0; simp [pkG]
  | succ L ih =>
    intro x hx
    have hx':x / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by (have carried:=hx; simp [Nat.pow_succ, Nat.mul_comm] at carried ⊢; exact carried))
    have hsplit:∀ a b:ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64):=by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64:(64:ℕ) = 2 ^ 6:=by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr:r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64:(64:ℕ) = 2 ^ 6:=by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr:r < 6
        · have h64:(64:ℕ) = 2 ^ 6:=by decide
          have h1:=congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64:(64:ℕ) = 2 ^ 6:=by decide
          have hr':r = (r - 6) + 6:=by omega
          have h1:=congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold pkG
    have hm:(32 + 64 * pkG L) % 64 = 32:=by omega
    have hd:(32 + 64 * pkG L) / 64 = pkG L:=by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32:∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v):=by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by (have carried:=h 0 (Nat.zero_lt_succ L); simp [laneVal_zero] at carried ⊢; exact carried),
        fun l hl => by (have carried:=h (l + 1) (Nat.succ_lt_succ hl); simp [laneVal_succ] at carried ⊢; exact carried)⟩
lemma packedBInit_props (K:ℕ) (Lz:List (ℕ × ℕ))
    (hK:K ≤ 30) (hLb:∀ p ∈ Lz, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    packedBInit K Lz < 64 ^ Lz.length ∧
    ∀ l < Lz.length, laneVal (packedBInit K Lz) l = 32 + K - (Lz.getD l (0, 0)).2:=by
  induction Lz with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp:=hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩:=ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval:32 + K - p.2 < 64:=by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv:((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest:=by omega
        rw [hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma lt_64_pow_land_left {x y L:ℕ} (hx:x < 64 ^ L):x &&& y < 64 ^ L:=
  lt_of_le_of_lt Nat.and_le_left hx
lemma bit01_or {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1):=by
  rcases (by omega:u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega:v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1):=by
  rcases (by omega:u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega:v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and_add {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1):=by
  rcases (by omega:x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega:y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_closed_and {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)):=by
  rcases (by omega:aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega:ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega:ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega:bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_closed_or {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)):=by
  rcases (by omega:aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega:ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega:ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega:bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_le1_and {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1:=by
  rcases (by omega:u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega:v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega:x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega:y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_le1_or {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1:=by
  rcases (by omega:u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega:v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega:x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega:y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma lt_64_pow_lor {x y L:ℕ} (hx:x < 64 ^ L) (hy:y < 64 ^ L):x ||| y < 64 ^ L:=by
  have h64:(64:ℕ) ^ L = 2 ^ (6 * L):=by
    have:(64:ℕ) = 2 ^ 6:=by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b:ℕ):Finset ℕ:=({a &&& b, a ||| b}:Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a:ℕ):Finset ℕ:=({M ^^^ a}:Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x = 0 ∨ x = M ∨ x ∈ av
lemma bopM_comm (M a b:ℕ):bopM M a b = bopM M b a:=by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma restrict_and (M a b:ℕ):(a &&& b) &&& M = (a &&& M) &&& (b &&& M):=by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_or (M a b:ℕ):(a ||| b) &&& M = (a &&& M) ||| (b &&& M):=by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_xor {M M':ℕ} (hsub:M' &&& M = M') (a:ℕ):(M ^^^ a) &&& M' = M' ^^^ (a &&& M'):=by
  apply Nat.eq_of_testBit_eq; intro r
  have hm:=congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma lor_M_of_sub {M x:ℕ} (h:x &&& M = x):x ||| M = M:=by
  apply Nat.eq_of_testBit_eq; intro r
  have hm:=congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma restrict_step_bop {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
    (ha:inAvailM M' av (a &&& M')) (hb:inAvailM M' av (b &&& M'))
    (hz:z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b'):=by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0:z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1:z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; (have carried:=hb; simp [Nat.and_self] at carried ⊢; exact carried)
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he:a &&& M' = b &&& M'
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
          · by_cases he:a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma restrict_step_uop {M M':ℕ} (hsub:M' &&& M = M') (av:Finset ℕ) {a z:ℕ}
    (ha:inAvailM M' av (a &&& M')) (hz:z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a'):=by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0:M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1:M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def isFlatOn (M' w:ℕ):Bool:=decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma isFlatOn_iff (M' w:ℕ):isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M'):=by
  unfold isFlatOn; simp
theorem liveTrace_proj_submat {M M' Tz:ℕ} (hsub:M' &&& M = M')
    (ht0:Tz &&& M' ≠ 0) (ht1:Tz &&& M' ≠ M') :
    ∀ (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
      liveTrace (bopM M) (uopM M) Tz zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (Tz &&& M') m av:=by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {Tz} at htr; subst htr
    have hnf:isFlatOn M' Tz = false:=by
      cases h:isFlatOn M' Tz
      · rfl
      · rcases (isFlatOn_iff M' Tz).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc:({Tz}:Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅:=by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv Tz (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr:z ∉ rest:=fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest:∀ w ∈ rest, inAvailM M' av (w &&& M'):=fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv:=hinv a ha_mem
      have hb_inv:=hinv b hb_mem
      have hcard_s:(s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0):=by
        rw [hs, Finset.filter_union]
        have hu:=Finset.card_union_le (({a, b}:Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair:(({a, b}:Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0):=by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s':((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0):=by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat:isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true:=by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv:isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in:inAvailM M' av (z &&& M'):=by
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
        have hinv':∀ w ∈ insert z rest, inAvailM M' av (w &&& M'):=fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩:=ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa:isFlatOn M' a <;> cases hfb:isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz:=hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩:=htriv
        have hfa':isFlatOn M' a = false:=Bool.eq_false_iff.mpr hfa
        have hfb':isFlatOn M' b = false:=Bool.eq_false_iff.mpr hfb
        have hfz':isFlatOn M' z = false:=Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv':∀ w ∈ insert z rest, inAvailM M' av (w &&& M'):=fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩:=ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv':∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M'):=by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩:=ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv:=hinv a ha_mem
      have hzeq:z = M ^^^ a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq:isFlatOn M' z = isFlatOn M' a:=by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have:=congrArg (M' ^^^ ·) h0; (have carried:=this; simp  at carried ⊢; exact carried)
          · left; have:=congrArg (M' ^^^ ·) h1; (have carried:=this; simp  at carried ⊢; exact carried)
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s:(s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0):=by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu:=Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s':((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0):=by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa:isFlatOn M' a = true
      · have hz_in:inAvailM M' av (z &&& M'):=by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv':∀ w ∈ insert z rest, inAvailM M' av (w &&& M'):=fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩:=ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv':∀ w ∈ insert z rest, inAvailM M' av (w &&& M'):=fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩:=ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv':∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M'):=by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩:=ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩
end MaskOps
section Encoding
def enc:List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l
theorem testBit_enc (l:List Bool) (i:ℕ):(enc l).testBit i = l.getD i false:=by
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
def loOf (Pz:List (ℕ × ℕ)) (w:ℕ):ℕ:=enc (Pz.map fun pq => w.testBit pq.1)
def hiOf (Pz:List (ℕ × ℕ)) (w:ℕ):ℕ:=enc (Pz.map fun pq => w.testBit pq.2)
lemma getD_map_bool {α:Type} (l:List α) (f:α → Bool) (r:ℕ) :
    (l.map f).getD r false = if h:r < l.length then f l[r] else false:=by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h:r < l.length
  · simp [h]
  · simp [h]
lemma testBit_loOf (Pz:List (ℕ × ℕ)) (w r:ℕ) :
    (loOf Pz w).testBit r = if h:r < Pz.length then w.testBit Pz[r].1 else false:=by
  rw [loOf, testBit_enc, getD_map_bool]
lemma testBit_hiOf (Pz:List (ℕ × ℕ)) (w r:ℕ) :
    (hiOf Pz w).testBit r = if h:r < Pz.length then w.testBit Pz[r].2 else false:=by
  rw [hiOf, testBit_enc, getD_map_bool]
lemma loOf_and (Pz:List (ℕ × ℕ)) (a b:ℕ):loOf Pz (a &&& b) = loOf Pz a &&& loOf Pz b:=by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma loOf_or (Pz:List (ℕ × ℕ)) (a b:ℕ):loOf Pz (a ||| b) = loOf Pz a ||| loOf Pz b:=by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma hiOf_and (Pz:List (ℕ × ℕ)) (a b:ℕ):hiOf Pz (a &&& b) = hiOf Pz a &&& hiOf Pz b:=by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma hiOf_or (Pz:List (ℕ × ℕ)) (a b:ℕ):hiOf Pz (a ||| b) = hiOf Pz a ||| hiOf Pz b:=by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma loOf_xor {M:ℕ} {Pz:List (ℕ × ℕ)} (hM:∀ pq ∈ Pz, M.testBit pq.1 = true) (a:ℕ) :
    loOf Pz (M ^^^ a) = (2 ^ Pz.length - 1) ^^^ loOf Pz a:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr:r < Pz.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M:ℕ} {Pz:List (ℕ × ℕ)} (hM:∀ pq ∈ Pz, M.testBit pq.2 = true) (a:ℕ) :
    hiOf Pz (M ^^^ a) = (2 ^ Pz.length - 1) ^^^ hiOf Pz a:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr:r < Pz.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def mkPairs (M Tz:ℕ) (cells:List ℕ):List (ℕ × ℕ):=
  (cells.filter fun b => M.testBit b && Tz.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !Tz.testBit b).map fun q => (p, q)
lemma valid_mkPairs (M Tz:ℕ) (cells:List ℕ) :
    ∀ pq ∈ mkPairs M Tz cells,
      M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false:=by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩
end Encoding
abbrev W:Type:=((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))
abbrev W.tt (w:W):ℕ:=w.1.1.1
abbrev W.lo (w:W):ℕ:=w.1.1.2
abbrev W.hi (w:W):ℕ:=w.1.2.1
abbrev W.s0 (w:W):ℕ:=w.1.2.2
abbrev W.s1 (w:W):ℕ:=w.2.1.1
abbrev W.a (w:W):ℕ:=w.2.1.2
abbrev W.b (w:W):ℕ:=w.2.2.1
abbrev W.c (w:W):ℕ:=w.2.2.2
section Wmk
variable (x0 x1 x2 x3 x4 x5 x6 x7:ℕ)
theorem W.tt_mk:W.tt (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x0:=rfl
theorem W.lo_mk:W.lo (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x1:=rfl
theorem W.hi_mk:W.hi (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x2:=rfl
theorem W.s0_mk:W.s0 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x3:=rfl
theorem W.s1_mk:W.s1 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x4:=rfl
theorem W.a_mk:W.a (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x5:=rfl
theorem W.b_mk:W.b (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x6:=rfl
theorem W.c_mk:W.c (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x7:=rfl
end Wmk
abbrev St:Type:=ℕ × ℕ × List W
abbrev St.ls (s:St):ℕ:=s.1
abbrev St.pz (s:St):ℕ:=s.2.1
abbrev St.ws (s:St):List W:=s.2.2
section FastEval
def st (n:ℕ) (f:ℕ → Bool):Bool:=
  Nat.rec (motive:=fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α:Type} (n:ℕ) (f:ℕ → α):α:=
  Nat.rec (motive:=fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem st_eq (n:ℕ) (f:ℕ → Bool):st n f = f n:=by cases n <;> rfl
theorem stT_eq {α:Type} (n:ℕ) (f:ℕ → α):stT n f = f n:=by cases n <;> rfl
def orB (x y:Bool):Bool:=Bool.rec (motive:=fun _ => Bool) y true x
theorem orB_eq (x y:Bool):orB x y = (x || y):=by cases x <;> rfl
def porOk (ls a b s:ℕ):Bool:=
  Bool.rec (motive:=fun _ => Bool)
    (Bool.rec (motive:=fun _ => Bool)
      (Bool.rec (motive:=fun _ => Bool)
        (Bool.rec (motive:=fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def porOk1 (ls a s:ℕ):Bool:=
  Bool.rec (motive:=fun _ => Bool)
    (Bool.rec (motive:=fun _ => Bool)
      (Bool.rec (motive:=fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s:ℕ) (h:ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s):porOk ls a b s = true:=by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble:Nat.ble s ls = false:=by
      cases hb:Nat.ble s ls
      · rfl
      · have:=Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s:ℕ) (h:ls = 0 ∨ ls = a ∨ ls < s):porOk1 ls a s = true:=by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble:Nat.ble s ls = false:=by
      cases hb:Nat.ble s ls
      · rfl
      · have:=Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d:Bool) (w:W):ℕ:=Bool.rec (motive:=fun _ => ℕ) w.s0 w.s1 d
def ncuts (d:Bool) (ws:List W):ℕ:=
  List.rec (motive:=fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem ncuts_nil (d:Bool):ncuts d [] = 0:=rfl
theorem ncuts_cons (d:Bool) (w:W) (ws:List W):ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws:=rfl
theorem ncuts_append (d:Bool) (l1 l2:List W):ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2:=by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]
theorem testBit_ncuts (d:Bool) (ws:List W) (r:ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r):=by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]
def disjPairGo (mQ:ℕ) (ws:List W):ℕ → ℕ → Bool:=
  List.rec (motive:=fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) mQ)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive:=fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive:=fun _ => Bool)
               (Bool.rec (motive:=fun _ => Bool)
                 (orB
                   (Bool.rec (motive:=fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) mQ))
                   (Bool.rec (motive:=fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) mQ)))
                 (Bool.rec (motive:=fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) mQ))
                 (Nat.beq s1 sA))
               (Bool.rec (motive:=fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) mQ))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) mQ))))
    ws
def disjPair (mQ:ℕ) (ws:List W):Bool:=
  Bool.rec (motive:=fun _ => Bool) (disjPairGo mQ ws 0 0) true (Nat.beq (ncuts false ws) mQ)
def memW (z:ℕ) (ws:List W):Bool:=
  List.rec (motive:=fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive:=fun _ => Bool) ih true (Nat.beq z x.tt))
    ws
theorem memW_eq (z:ℕ) (ws:List W):memW z ws = (ws.map W.tt).contains z:=by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive:=fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq:Nat.beq z x.tt = (z == x.tt):=rfl
    rw [hq]; cases z == x.tt <;> simp
def isFreshW (cell z:ℕ) (ws:List W):Bool:=
  Bool.rec (motive:=fun _ => Bool)
    (Bool.rec (motive:=fun _ => Bool)
      (Bool.rec (motive:=fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem isFreshW_true {cell z:ℕ} {ws:List W} (h0:z ≠ 0) (h1:z ≠ cell) (hm:z ∉ ws.map W.tt) :
    isFreshW cell z ws = true:=by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0:Nat.beq z 0 = false:=by
    cases h:Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1:Nat.beq z cell = false:=by
    cases h:Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm:(ws.map W.tt).contains z = false:=by
    cases h:(ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]
def revK (xs acc:List W) (k:List W → Bool):Bool:=
  List.rec (motive:=fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs:List W):∀ acc k, revK xs acc k = k (xs.reverse ++ acc):=by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def isGoalW (Tz:ℕ) (ws:List W):Bool:=
  List.rec (motive:=fun _ => Bool) false
    (fun a t _ => List.rec (motive:=fun _ => Bool) (Nat.beq a.tt Tz) (fun _ _ _ => false) t) ws
theorem isGoalW_eq (Tz:ℕ) (ws:List W):isGoalW Tz ws = (ws.map W.tt == [Tz]):=by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]
def reach1W (Tz Uz:ℕ) (ws:List W):Bool:=
  List.rec (motive:=fun _ => Bool) false
    (fun a t _ => List.rec (motive:=fun _ => Bool)
      (orB (Nat.beq a.tt Tz) (Nat.beq a.tt Uz))
      (fun b t2 _ => List.rec (motive:=fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) Tz) (Nat.beq (Nat.lor a.tt b.tt) Tz))
        (fun _ _ _ => false) t2)
      t)
    ws
def reach2W (cell Tz Uz:ℕ) (ws:List W):Bool:=
  List.rec (motive:=fun _ => Bool) false
    (fun a t _ => List.rec (motive:=fun _ => Bool)
      (orB (Nat.beq a.tt Tz) (Nat.beq a.tt Uz))
      (fun b t2 _ => List.rec (motive:=fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt Tz)
           (orB (Nat.beq b.tt Tz)
           (orB (Nat.beq ab Tz)
           (orB (Nat.beq aob Tz)
           (orB (Nat.beq ab Uz)
           (orB (Nat.beq aob Uz)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) Tz)
                (orB (Nat.beq (Nat.lor na b.tt) Tz)
                (orB (Nat.beq (Nat.land a.tt nb) Tz)
                     (Nat.beq (Nat.lor a.tt nb) Tz))))))))))
        (fun c t3 _ => List.rec (motive:=fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt Tz)
             (orB (Nat.beq b.tt Tz)
             (orB (Nat.beq c.tt Tz)
             (orB (Nat.beq (Nat.land ab c.tt) Tz)
             (orB (Nat.beq (Nat.lor aob c.tt) Tz)
             (orB (Nat.beq (Nat.lor ab c.tt) Tz)
             (orB (Nat.beq (Nat.land aob c.tt) Tz)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) Tz)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) Tz)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) Tz)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) Tz)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws
def lenW (ws:List W):ℕ:=
  List.rec (motive:=fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem lenW_eq (ws:List W):lenW ws = ws.length:=by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def callChk (mQ:ℕ) (chkT chkS:Bool) (next:ℕ → ℕ → List W → Bool) (ls z:ℕ) (c:List W):Bool:=
  Bool.rec (motive:=fun _ => Bool)
    (Bool.rec (motive:=fun _ => Bool) (next ls z c) (Bool.rec (motive:=fun _ => Bool) false (next ls z c) (disjPair mQ c)) chkS)
    (Bool.rec (motive:=fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) mQ))
    chkT
def bOneG (mQ Gz:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool) (tt x y zc pz0:ℕ):Bool:=
  (st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive:=fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive:=fun _ => Bool) false
          (Bool.rec (motive:=fun _ => Bool) false
            (callChk mQ false (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ mQ))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive:=fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive:=fun _ => Bool) false
              (Bool.rec (motive:=fun _ => Bool) false
                (callChk mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) mQ))
              (Nat.beq (Nat.land pza Gz) Gz))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive:=fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive:=fun _ => Bool) false
              (Bool.rec (motive:=fun _ => Bool) false
                (callChk mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) mQ))
              (Nat.beq (Nat.land pzb Gz) Gz))
          (Nat.ble sz maxNext))
        (Bool.rec (motive:=fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive:=fun _ => Bool) false
              (callChk mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab Gz) Gz))
          (Nat.ble (Nat.succ sz) maxNext)))))
def bOneL (cell mQ Gz:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool) (tt:ℕ):Bool:=
  st (Bool.rec (motive:=fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive:=fun _ => Bool) false
      (Bool.rec (motive:=fun _ => Bool) false
        (bOneG mQ Gz d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 Gz) Gz)
def bOne (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool):Bool:=
  st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive:=fun _ => Bool) false
      (bOneL cell mQ Gz d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)
def bInner (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a:W) (sa:ℕ) (pre:List W) (rem mid:List W) (pmCut:ℕ):Bool:=
  List.rec (motive:=fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive:=fun _ => Bool)
          (Bool.rec (motive:=fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut
def bOuter (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (rem pre:List W) (preCut:ℕ):Bool:=
  List.rec (motive:=fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive:=fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell mQ Gz d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def uOneG (mQ Gz:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (a:W) (preCut:ℕ) (pre post:List W) (tt pz0:ℕ):Bool:=
  (st (Nat.xor mQ a.lo) fun zlo =>
   st (Nat.xor mQ a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive:=fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive:=fun _ => Bool) false
          (Bool.rec (motive:=fun _ => Bool) false
            (callChk mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ mQ))
          (Nat.ble sz maxNext))
        (Bool.rec (motive:=fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive:=fun _ => Bool) false
              (callChk mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza Gz) Gz))
          (Nat.ble (Nat.succ sz) maxNext)))
def uOneL (cell mQ Gz:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a:W) (preCut:ℕ) (pre post:List W) (tt:ℕ):Bool:=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive:=fun _ => Bool) false
      (Bool.rec (motive:=fun _ => Bool) false
        (uOneG mQ Gz d maxNext sz next a preCut pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 Gz) Gz)
def uOne (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a:W) (preCut:ℕ) (pre post:List W):Bool:=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive:=fun _ => Bool) false
      (uOneL cell mQ Gz d maxNext sz pz next ws a preCut pre post tt)
      (porOk1 ls a.tt tt)
def uAux (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (rem pre:List W) (preCut:ℕ):Bool:=
  List.rec (motive:=fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive:=fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell mQ Gz d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def stepF (cell Tz mQ Gz:ℕ) (nk:ℕ) (next:ℕ → ℕ → List W → Bool) (ls pz:ℕ) (ws:List W):Bool:=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW Tz ws)
        (Bool.rec (motive:=fun _ => Bool)
          (orB (bOuter cell mQ Gz true maxNext sz ls pz next ws ws [] 0)
               (uAux cell mQ Gz true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive:=fun _ => Bool) false (bOuter cell mQ Gz false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) mQ))
          (Nat.beq sz (Nat.succ maxNext)))
def noptF (cell Tz Uz mQ Gz:ℕ):ℕ → ℕ → ℕ → List W → Bool:=
  Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW Tz ws)
    (fun k ih =>
      Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W Tz Uz ws)
        (fun k1 _ =>
          Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell Tz Uz ws)
            (fun k2 _ => stepF cell Tz mQ Gz (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post:List W):List W:=pre.reverse ++ (mid.reverse ++ post)
def keepChk (mQ:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List W):List St:=
  if chkT then (if Nat.beq (ncuts false c) mQ then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair mQ c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem callChk_eq (mQ:ℕ) (chkT chkS:Bool) (next:ℕ → ℕ → List W → Bool) (ls pz:ℕ) (c:List W) :
    callChk mQ chkT chkS next ls pz c = (keepChk mQ chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws):=by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) mQ <;> cases disjPair mQ c <;> simp
def kidsBOne (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W)
    (a b:W) (sa sb pmCut:ℕ) (r post:List W) (isOr:Bool):List St:=
  let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc:=Nat.lor x y
  let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 Gz) Gz then [] else
  if !isFreshW cell tt ws then [] else
  let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1:=Nat.xor zlo zhi
  let zs0:=Nat.land zlo zs1
  let nw:W:=⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
  let baseZ:=Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ mQ then keepChk mQ false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza:=Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza Gz) Gz && Nat.beq (Nat.lor baseZ sa) mQ
   then keepChk mQ (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb:=Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb Gz) Gz && Nat.beq (Nat.lor baseZ sb) mQ
   then keepChk mQ (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab Gz) Gz
   then keepChk mQ (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def kidsBInner (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W) (a:W) (sa:ℕ) (pre:List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb:=wsep d b
    let r:=rOfW pre mid post
    kidsBOne cell mQ Gz d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell mQ Gz d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell mQ Gz d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def kidsBOuter (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W):List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa:=wsep d a
    kidsBInner cell mQ Gz d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell mQ Gz d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def kidsUOne (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W) (a:W) (preCut:ℕ) (r post:List W):List St:=
  let tt:=Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0:=Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 Gz) Gz then [] else
  if !isFreshW cell tt ws then [] else
  let zlo:=Nat.xor mQ a.lo
  let zhi:=Nat.xor mQ a.hi
  let zs0:=Nat.land a.hi a.s1
  let nw:W:=⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ:=Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ mQ
   then keepChk mQ (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza:=Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza Gz) Gz
   then keepChk mQ (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def kidsU (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W):List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell mQ Gz d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell mQ Gz d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def kidsL (cell mQ Gz:ℕ) (nk:ℕ) (st0:St):List St:=
  let sz:=lenW st0.ws
  let maxNext:=Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) mQ then kidsBOuter cell mQ Gz false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell mQ Gz true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell mQ Gz true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma if_bool_any {α:Type} (c:Bool) (l:List α) (f:α → Bool) :
    (if c = true then l else []).any f = (c && l.any f):=by
  cases c <;> simp
theorem bOne_eq (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool) :
    bOne cell mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell mQ Gz d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws):=by
  unfold bOne bOneL bOneG kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd:∀ (b1:Bool) (c:Bool), (if b1 = true then c else false) = (b1 && c):=by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) Gz) Gz
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) Gz) Gz
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
theorem bInner_eq (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) (a:W) (sa:ℕ) (pre:List W) :
    ∀ rem mid pmCut,
      bInner cell mQ Gz d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell mQ Gz d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws):=by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive:=fun _ => Bool)
        (Bool.rec (motive:=fun _ => Bool) (bInner cell mQ Gz d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell mQ Gz d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell mQ Gz d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) :
    ∀ rem pre preCut,
      bOuter cell mQ Gz d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell mQ Gz d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws):=by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive:=fun _ => Bool)
        (bOuter cell mQ Gz d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell mQ Gz d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell mQ Gz d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) (a:W) (preCut:ℕ) (pre post:List W) :
    uOne cell mQ Gz d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell mQ Gz d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws):=by
  unfold uOne uOneL uOneG kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd:∀ (b1:Bool) (c:Bool), (if b1 = true then c else false) = (b1 && c):=by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) Gz) Gz
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]
theorem uAux_eq (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) :
    ∀ rem pre preCut,
      uAux cell mQ Gz d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell mQ Gz d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws):=by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _ => Bool)
      (uAux cell mQ Gz d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell mQ Gz d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell mQ Gz d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem stepF_eq (cell Tz mQ Gz:ℕ) (nk:ℕ) (next:ℕ → ℕ → List W → Bool) (st0:St) :
    stepF cell Tz mQ Gz nk next st0.ls st0.pz st0.ws =
      (isGoalW Tz st0.ws || (kidsL cell mQ Gz nk st0).any (fun s => next s.ls s.pz s.ws)):=by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) mQ <;> simp
def sumC (ws:List W):ℕ:=
  List.rec (motive:=fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def okRoot (mQ Gz Iz k:ℕ) (l:List W):Bool:=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub Iz (sumC l)) Gz) Gz &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) mQ &&
  (if Nat.beq l.length k then disjPair mQ l else true)
end FastEval
section Soundness
def bitLane (x L:ℕ) (P:ℕ → Prop):Prop:=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)
def WWF (M:ℕ) (Pz:List (ℕ × ℕ)) (Lz:List (ℕ × ℕ)) (w:W):Prop:=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf Pz w.tt) ∧ (w.hi = hiOf Pz w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  bitLane w.a Lz.length (fun l => w.tt &&& (Lz.getD l (0, 0)).1 = 0) ∧
  bitLane w.b Lz.length (fun l => w.tt &&& (Lz.getD l (0, 0)).1 = (Lz.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M:ℕ} {Pz Lz:List (ℕ × ℕ)} {w:W}
theorem WWF.sub (h:WWF M Pz Lz w):w.tt &&& M = w.tt:=h.1
theorem WWF.hlo (h:WWF M Pz Lz w):w.lo = loOf Pz w.tt:=h.2.1
theorem WWF.hhi (h:WWF M Pz Lz w):w.hi = hiOf Pz w.tt:=h.2.2.1
theorem WWF.hs1 (h:WWF M Pz Lz w):w.s1 = w.lo ^^^ w.hi:=h.2.2.2.1
theorem WWF.hs0 (h:WWF M Pz Lz w):w.s0 = w.lo &&& w.s1:=h.2.2.2.2.1
theorem WWF.ha (h:WWF M Pz Lz w):bitLane w.a Lz.length (fun l => w.tt &&& (Lz.getD l (0, 0)).1 = 0):=h.2.2.2.2.2.1
theorem WWF.hb (h:WWF M Pz Lz w):bitLane w.b Lz.length (fun l => w.tt &&& (Lz.getD l (0, 0)).1 = (Lz.getD l (0, 0)).1):=h.2.2.2.2.2.2.1
theorem WWF.hc (h:WWF M Pz Lz w):w.c = w.a ||| w.b:=h.2.2.2.2.2.2.2
end WWFacc
lemma WWF_c_bitLane {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {w:W}
    (hw:WWF M Pz Lz w) :
    bitLane w.c Lz.length (fun l => isFlatOn (Lz.getD l (0, 0)).1 w.tt = true):=by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩:=hw.ha.2 l hl
  have ⟨hb1, hbP⟩:=hw.hb.2 l hl
  obtain ⟨h1, h2⟩:=bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma WWF_testBit_s0 {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {w:W}
    (hw:WWF M Pz Lz w) (r:ℕ) :
    w.s0.testBit r = if h:r < Pz.length then (w.tt.testBit Pz[r].1 && !w.tt.testBit Pz[r].2) else false:=by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit Pz[r].1 <;> cases w.tt.testBit Pz[r].2 <;> rfl
  · rfl
lemma WWF_testBit_sA {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {w:W}
    (hw:WWF M Pz Lz w) (r:ℕ) :
    (w.hi &&& w.s1).testBit r = if h:r < Pz.length then (!w.tt.testBit Pz[r].1 && w.tt.testBit Pz[r].2) else false:=by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit Pz[r].1 <;> cases w.tt.testBit Pz[r].2 <;> rfl
  · rfl
lemma WWF_testBit_s1 {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {w:W}
    (hw:WWF M Pz Lz w) (r:ℕ) :
    w.s1.testBit r = if h:r < Pz.length then (w.tt.testBit Pz[r].1 != w.tt.testBit Pz[r].2) else false:=by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit Pz[r].1 <;> cases w.tt.testBit Pz[r].2 <;> rfl
  · rfl
lemma WWF_and {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {a b:W}
    (ha:WWF M Pz Lz a) (hb:WWF M Pz Lz b) :
    let tt:=a.tt &&& b.tt
    let lo:=a.lo &&& b.lo
    let hi:=a.hi &&& b.hi
    let s1:=lo ^^^ hi
    let s0:=lo &&& s1
    let xa:=a.a ||| b.a
    let xb:=a.b &&& b.b
    WWF M Pz Lz ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩:=by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩:=ha.ha.2 l hl; have ⟨v1, vP⟩:=hb.ha.2 l hl
    obtain ⟨h1, h2⟩:=bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩:=ha.hb.2 l hl; have ⟨v1, vP⟩:=hb.hb.2 l hl
    obtain ⟨h1, h2⟩:=bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma WWF_or {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {a b:W}
    (ha:WWF M Pz Lz a) (hb:WWF M Pz Lz b) :
    let tt:=a.tt ||| b.tt
    let lo:=a.lo ||| b.lo
    let hi:=a.hi ||| b.hi
    let s1:=lo ^^^ hi
    let s0:=lo &&& s1
    let xa:=a.a &&& b.a
    let xb:=a.b ||| b.b
    WWF M Pz Lz ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩:=by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩:=ha.ha.2 l hl; have ⟨v1, vP⟩:=hb.ha.2 l hl
    obtain ⟨h1, h2⟩:=bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩:=ha.hb.2 l hl; have ⟨v1, vP⟩:=hb.hb.2 l hl
    obtain ⟨h1, h2⟩:=bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
lemma WWF_not {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {a:W}
    (hM_p:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub:∀ p ∈ Lz, p.1 &&& M = p.1)
    (ha:WWF M Pz Lz a) :
    let mQ:=2 ^ Pz.length - 1
    let lo:=mQ ^^^ a.lo
    let hi:=mQ ^^^ a.hi
    WWF M Pz Lz ⟨⟨⟨M ^^^ a.tt, lo⟩, ⟨hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [W.tt_mk, W.lo_mk, W.hi_mk, W.s0_mk, W.s1_mk, W.a_mk, W.b_mk, W.c_mk]
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub:=congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ Pz.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr:r < Pz.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit Pz[r].1 <;> cases a.tt.testBit Pz[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩:=ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem:Lz.getD l (0, 0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩:=ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem:Lz.getD l (0, 0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]
lemma flat_binary_closed {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {a b:W}
    (ha:WWF M Pz Lz a) (hb:WWF M Pz Lz b) (isOr:Bool) :
    ∀ l < Lz.length,
      let za:=if isOr then a.a &&& b.a else a.a ||| b.a
      let zb:=if isOr then a.b ||| b.b else a.b &&& b.b
      let zc:=za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l:=by
  intro l hl
  have h1:=(ha.ha.2 l hl).1; have h2:=(ha.hb.2 l hl).1
  have h3:=(hb.ha.2 l hl).1; have h4:=(hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4
lemma bopM_sep (M p q a b z:ℕ) (hz:z ∈ bopM M a b)
    (hd:z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q:=by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma uopM_sep (M p q:ℕ) (hp:M.testBit p = true) (hq:M.testBit q = true)
    (a z:ℕ) (hz:z ∈ uopM M a) (hd:z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q:=by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp
lemma bopM_mon (M p q a b z:ℕ) (hz:z ∈ bopM M a b)
    (hd:z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false):=by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bopM_anti (M p q a b z:ℕ) (hz:z ∈ bopM M a b)
    (hd:z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true):=by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma ncuts1_of_live {M Tz:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (hp:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false)
    {zs:List ℕ} {ws:List W} (hwf:∀ w ∈ ws, WWF M Pz Lz w)
    (h:liveTrace (bopM M) (uopM M) Tz zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ Pz.length - 1:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr:r < Pz.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr:=hp _ (List.getElem_mem hr)
    have hgd:Tz.testBit Pz[r].1 ≠ Tz.testBit Pz[r].2:=by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩:=liveTrace_separates (fun w => w.testBit Pz[r].1 ≠ w.testBit Pz[r].2)
      hgd (bopM_sep M Pz[r].1 Pz[r].2) (uopM_sep M Pz[r].1 Pz[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1:ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩:=List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_live {M Tz:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (hp:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false)
    {k:ℕ} {zs:List ℕ} {ws:List W} (hnd:(ws.map W.tt).Nodup)
    (hwf:∀ w ∈ ws, WWF M Pz Lz w)
    (h:liveTrace (bopM M) (uopM M) Tz zs (ws.map W.tt).toFinset)
    (hle:zs.length ≤ k) (hc:ws.length = k + 1) :
    ncuts false ws = 2 ^ Pz.length - 1:=by
  have hcard_le:=liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq:zs.length = k:=by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr:r < Pz.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr:=hp _ (List.getElem_mem hr)
    have hgd:Tz.testBit Pz[r].1 = true ∧ Tz.testBit Pz[r].2 = false:=⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩:=liveTrace_tight (fun w => w.testBit Pz[r].1 = true ∧ w.testBit Pz[r].2 = false)
      hgd (bopM_mon M Pz[r].1 Pz[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1:ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩:=List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M Tz:ℕ} {Pz:List (ℕ × ℕ)}
    (hp:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false) :
    ∀ (zs:List ℕ) (s:Finset ℕ), liveTrace (bopM M) (uopM M) Tz zs s → s.card = zs.length →
    ∃ R S:Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr:r < Pz.length),
        (∃ w ∈ R, w.testBit Pz[r].1 = true ∧ w.testBit Pz[r].2 = false) ∨
        (∃ w ∈ S, w.testBit Pz[r].1 = false ∧ w.testBit Pz[r].2 = true):=by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {Tz} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr:z ∉ rest:=fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs':s = insert a (insert b rest):=by rw [hs]; ext x; simp
      by_cases hreuse:a ∈ rest ∨ b ∈ rest
      · have hrc:rest.card ≥ zs.length:=by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have:=Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have:=Finset.card_insert_le a rest; omega
        have ht_eq:(insert z rest).card = zs.length + 1:=by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr:=hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩:=liveTrace_tight (fun w => w.testBit Pz[r].1 = true ∧ w.testBit Pz[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M Pz[r].1 Pz[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M Pz[r].1 Pz[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩:=hreuse
        have hsc:s.card = rest.card + 2:=by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq:(insert z rest).card = zs.length:=by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩:=ih (insert z rest) htl ht_eq
        have hsubR:R'.erase z ⊆ rest:=fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS:S'.erase z ⊆ rest:=fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR:z ∈ R'
        · have hzS:z ∉ S':=Finset.disjoint_left.mp hdisj hzR
          have hSrest:S' ⊆ rest:=fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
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
            · by_cases hwz:w = z
              · subst hwz
                rcases bopM_mon M Pz[r].1 Pz[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS:z ∈ S'
          · have hRrest:R' ⊆ rest:=fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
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
              · by_cases hwz:w = z
                · subst hwz
                  rcases bopM_anti M Pz[r].1 Pz[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest:R' ⊆ rest:=fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest:S' ⊆ rest:=fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs':s = insert a rest:=by rw [hs]; ext x; simp
      have ha_nr:a ∉ rest:=by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc:s.card = rest.card + 1:=by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq:(insert z rest).card = zs.length + 1:=by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq:z = M ^^^ a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr:=hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩:=liveTrace_tight (fun w => w.testBit Pz[r].1 = true ∧ w.testBit Pz[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M Pz[r].1 Pz[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1:a.testBit Pz[r].1 <;> cases ha2:a.testBit Pz[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma suf_eq_m60 {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (rest:List W) (hwf:∀ w ∈ rest, WWF M Pz Lz w)
    (R S:Finset ℕ) (r0 sA:ℕ)
    (hR:R ⊆ (rest.map W.tt).toFinset) (hS:S ⊆ (rest.map W.tt).toFinset)
    (hcov:∀ r (hr:r < Pz.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit Pz[r].1 = true ∧ u.testBit Pz[r].2 = false) ∨
      (∃ u ∈ S, u.testBit Pz[r].1 = false ∧ u.testBit Pz[r].2 = true))
    (hhi:∀ r, Pz.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ Pz.length - 1) = true:=by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr:r < Pz.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩:=hhi r (Nat.le_of_not_lt hr)
    have h3:rest.any (fun w => (wsep true w).testBit r) = false:=by
      cases hq:rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩:=List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} :
    ∀ (ws:List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M Pz Lz w) →
    ∀ (R S:Finset ℕ) (r0 sA:ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr:r < Pz.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit Pz[r].1 = true ∧ u.testBit Pz[r].2 = false) ∨
        (∃ u ∈ S, u.testBit Pz[r].1 = false ∧ u.testBit Pz[r].2 = true)) →
      (∀ r, Pz.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ Pz.length - 1) ws r0 sA = true:=by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0:R = ∅:=Finset.subset_empty.mp (by exact hR)
    have hS0:S = ∅:=Finset.subset_empty.mp (by exact hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ Pz.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr:r < Pz.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩:=hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd':w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup:=List.nodup_cons.mp hnd
    have hwf_w:=hwf w (by simp)
    have hwf_r:∀ x ∈ rest, WWF M Pz Lz x:=fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ Pz.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ Pz.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ Pz.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ Pz.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ Pz.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ Pz.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ Pz.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ Pz.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ Pz.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone:Nat.beq (Nat.lor r0 sA) (2 ^ Pz.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er:∀ (A:Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset:=by
        intro A hA u hu
        have hu':=Finset.mem_erase.mp hu
        have hm:=List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1:∀ r, Pz.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false:=by
        intro r hr; have ⟨h1, h2⟩:=hhi r hr
        have hlt:¬ r < Pz.length:=by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1:∀ r, Pz.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false:=by
        intro r hr; have ⟨h1, h2⟩:=hhi r hr
        have hlt:¬ r < Pz.length:=by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R:w.tt ∉ S → ∀ r (hr:r < Pz.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit Pz[r].1 = true ∧ u.testBit Pz[r].2 = false) ∨
          (∃ u ∈ S, u.testBit Pz[r].1 = false ∧ u.testBit Pz[r].2 = true):=by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw:u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S:w.tt ∉ R → ∀ r (hr:r < Pz.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit Pz[r].1 = true ∧ u.testBit Pz[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit Pz[r].1 = false ∧ u.testBit Pz[r].2 = true):=by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw:u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1:Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r:Nat.lor r0 w.s0 = r0:=Nat.beq_eq.mp hr1
        have hcov':∀ r (hr:r < Pz.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit Pz[r].1 = true ∧ u.testBit Pz[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit Pz[r].1 = false ∧ u.testBit Pz[r].2 = true):=by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw:u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw:u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf:=suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s:Nat.lor sA (Nat.land w.hi w.s1) = sA:=Nat.beq_eq.mp hs1
          have hcov':∀ r (hr:r < Pz.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit Pz[r].1 = true ∧ u.testBit Pz[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit Pz[r].1 = false ∧ u.testBit Pz[r].2 = true):=by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw:u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw:u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf:=suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS:w.tt ∈ S
          · right
            have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
            have hRrest:R ⊆ (rest.map W.tt).toFinset:=fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf:=suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest:S ⊆ (rest.map W.tt).toFinset:=fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf:=suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma disjPair_of_live {M Tz:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (hp:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false)
    {k:ℕ} {zs:List ℕ} {ws:List W} (hnd:(ws.map W.tt).Nodup)
    (hwf:∀ w ∈ ws, WWF M Pz Lz w)
    (h:liveTrace (bopM M) (uopM M) Tz zs (ws.map W.tt).toFinset)
    (hle:zs.length ≤ k) (hc:ws.length = k) :
    disjPair (2 ^ Pz.length - 1) ws = true:=by
  unfold disjPair; rw [brec]
  by_cases h0:Nat.beq (ncuts false ws) (2 ^ Pz.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le:=liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight:zs.length + 1 = k
    · exfalso
      have hcut0:=ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq:zs.length = k:=by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩:=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma reach1W_complete {M Tz:ℕ} {zs:List ℕ} {ws:List W}
    (hnd:(ws.map W.tt).Nodup)
    (h:liveTrace (bopM M) (uopM M) Tz zs (ws.map W.tt).toFinset) (hle:zs.length ≤ 1) :
    reach1W Tz (M ^^^ Tz) ws = true:=by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩:=singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0:zs = []:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {Tz} at htl
    have hzr:z ∉ rest:=fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0:rest = ∅:=by
      have hc:=congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg:z = Tz:=Finset.singleton_injective (by exact htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs':(ws.map W.tt).toFinset = {a, b}:=by (have carried:=hs; simp at carried ⊢; exact carried)
      have hlen:ws.length = 2:=by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs:({x.tt, y.tt}:Finset ℕ) = {a, b}:=by (have carried:=hs'; simp at carried ⊢; exact carried)
        have hxy:(x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a):=by
          have hx:x.tt ∈ ({a, b}:Finset ℕ):=hxy_fs ▸ by simp
          have hy:y.tt ∈ ({a, b}:Finset ℕ):=hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne:x.tt ≠ y.tt:=by (have carried:=(List.nodup_cons.mp hnd).1; simp at carried ⊢; exact carried)
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs':(ws.map W.tt).toFinset = {a}:=by exact hs
      obtain ⟨x, rfl, hx⟩:=singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae:a = M ^^^ z:=by
        have:=congrArg (M ^^^ ·) hz.1; (have carried:=this.symm; simp  at carried ⊢; exact carried)
      simp [reach1W, orB_eq, hx, hae]
lemma reach2W_complete {M Tz:ℕ} {zs:List ℕ} {ws:List W}
    (hnd:(ws.map W.tt).Nodup) (hsub:∀ w ∈ ws, w.tt &&& M = w.tt) (ht0:Tz ≠ 0) (ht1:Tz ≠ M)
    (h:liveTrace (bopM M) (uopM M) Tz zs (ws.map W.tt).toFinset) (hle:zs.length ≤ 2) :
    reach2W M Tz (M ^^^ Tz) ws = true:=by
  have hcomp_and_or:∀ a:ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M:=by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr:=congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr:=congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1:zs.length ≤ 1
  · have hr1:=reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => exact hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2:zs.length = 2:=by omega
    have hcard_ws:=liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {Tz} at htl
      have hzr2:z2 ∉ rest2:=fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20:rest2 = ∅:=by
        have hc:=congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g:z2 = Tz:=Finset.singleton_injective (by exact htl)
      subst z2
      have hs1':insert z1 rest1 = A2:=by (have carried:=hs1; simp at carried ⊢; exact carried)
      have hzr1:z1 ∉ rest1:=fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne:ws ≠ []:=by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs:({x.tt}:Finset ℕ) = A1 ∪ rest1:=by exact hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha:a ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb:b ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa:x.tt = a:=by
            have ha:a ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq:z1 = M ^^^ a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub:rest1 ⊆ {a}:=by
            intro u hu; have:u ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_right _ hu
            (have carried:=this; simp [hxa] at carried ⊢; exact carried)
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2:({u, v}:Finset ℕ) ⊆ {z1, a}:=hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu:u = z1 ∨ u = a:=by (have carried:=hsub2 (show u ∈ ({u,v}:Finset ℕ) by simp); simp at carried ⊢; exact carried)
            have hv:v = z1 ∨ v = a:=by (have carried:=hsub2 (show v ∈ ({u,v}:Finset ℕ) by simp); simp at carried ⊢; exact carried)
            have huv_pair:(u = z1 ∧ v = a) ∨ (u = a ∧ v = z1):=by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza:=hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq:z1 = u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq:Tz = M ^^^ z1:=by
              have:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt:x.tt = Tz:=by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy:x.tt ≠ y.tt:=by (have carried:=(List.nodup_cons.mp hnd).1; simp at carried ⊢; exact carried)
        have hxyfs:({x.tt, y.tt}:Finset ℕ) = A1 ∪ rest1:=by (have carried:=hs0; simp at carried ⊢; exact carried)
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy:∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt:=fun u hu => by
          rw [← hxyfs] at hu; (have carried:=hu; simp only [Finset.mem_insert, Finset.mem_singleton] at carried ⊢; exact carried)
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy:(a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt):=by
            have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op:z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt:=by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv:z1 = u ∨ z1 = v:=by
              have:z1 ∈ ({u, v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
              (have carried:=this; simp at carried ⊢; exact carried)
            have hother:∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)):=by
              rcases hz1_uv with rfl | rfl
              · have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1, v}:Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u, z1}:Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩:=hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz:Tz = z1 &&& w ∨ Tz = z1 ||| w:=by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb:∀ p q:ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q:=fun p q => by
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
          · have hu_eq:z1 = u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq:z1 = M ^^^ Tz:=by
              have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have:=congrArg (M ^^^ ·) h1; (have carried:=this.symm; simp  at carried ⊢; exact carried)
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy:a = x.tt ∨ a = y.tt:=hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq:z1 = M ^^^ a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv:z1 = u ∨ z1 = v:=by
              have:z1 ∈ ({u, v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
              (have carried:=this; simp at carried ⊢; exact carried)
            have hother:∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)):=by
              rcases hz1_uv with rfl | rfl
              · have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1, v}:Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u, z1}:Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩:=hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz:Tz = z1 &&& w ∨ Tz = z1 ||| w:=by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza:=hcomp_and_or x.tt (hsub x (by simp))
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
              have hza:=hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq:z1 = u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq:Tz = M ^^^ z1:=by
              have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat:a = Tz:=by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3:x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt:=by
          have h1:=List.nodup_cons.mp hnd
          have h2:=List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs:({x.tt, y.tt, w.tt}:Finset ℕ) = A1 ∪ rest1:=by (have carried:=hs0; simp at carried ⊢; exact carried)
        have hcard3:(A1 ∪ rest1).card = 3:=by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard:rest1.card = 1:=by
              have hc2:(insert z1 rest1).card = 2:=by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩:=Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair:(u = z1 ∧ v = c) ∨ (u = c ∧ v = z1):=by
              have h1:u ∈ ({z1, c}:Finset ℕ):=hs1' ▸ by simp
              have h2:v ∈ ({z1, c}:Finset ℕ):=hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc:({a, b, c}:Finset ℕ) = {x.tt, y.tt, w.tt}:=by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc:a ≠ c:=by
              intro he; subst he
              have:({a, b}:Finset ℕ) ∪ {a} = {a, b}:=by ext q; simp
              rw [this] at hcard3; have:=Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc:b ≠ c:=by
              intro he; subst he
              have:({a, b}:Finset ℕ) ∪ {b} = {a, b}:=by ext q; simp
              rw [this] at hcard3; have:=Finset.card_insert_le a {b}; simp at this; omega
            have hperm3:(c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))):=by
              have ha:a ∈ ({x.tt, y.tt, w.tt}:Finset ℕ):=habc ▸ by simp
              have hb:b ∈ ({x.tt, y.tt, w.tt}:Finset ℕ):=habc ▸ by simp
              have hc':c ∈ ({x.tt, y.tt, w.tt}:Finset ℕ):=habc ▸ by simp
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
            have htz:Tz = z1 &&& c ∨ Tz = z1 ||| c:=by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3:∀ p q r:ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r:=fun p q r => by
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
            have hc1:(insert z1 rest1).card = 1:=by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0:rest1.card = 0:=by omega
            have hu:=Finset.card_union_le ({a, b}:Finset ℕ) rest1
            have h2:=Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard:rest1.card ≤ 1:=by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2:(insert z1 rest1).card = 2:=by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1:(insert z1 rest1).card = 1:=by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega
def sumLaneC (ws:List W) (l:ℕ):ℕ:=(ws.map fun w => laneVal w.c l).sum
lemma sumLaneC_le_filter {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    {ws:List W} (hnd:(ws.map W.tt).Nodup) (hwf:∀ w ∈ ws, WWF M Pz Lz w)
    {l:ℕ} (hl:l < Lz.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (Lz.getD l (0, 0)).1 t = true)).card:=by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd':=List.nodup_cons.mp hnd
    have hwf_w:=hwf w (by simp)
    have hwf_r:∀ x ∈ rest, WWF M Pz Lz x:=fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht:=ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩:=(WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm:w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (Lz.getD l (0, 0)).1 t = true):=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf:isFlatOn (Lz.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0:laneVal w.c l = 0:=by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def LaneInv (avF:ℕ → Finset ℕ) (Lz:List (ℕ × ℕ)) (k pz:ℕ) (ws:List W):Prop:=
  pz < 64 ^ Lz.length ∧
  ∀ l < Lz.length,
    let M_l:=(Lz.getD l (0, 0)).1
    let lb_l:=(Lz.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u:ℕ, ∃ av:Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avF M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k
lemma laneInv_guard {M Tz:ℕ} {avF:ℕ → Finset ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (hL_ok:∀ p ∈ Lz, p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avF p.1))
    {k pz:ℕ} {zs:List ℕ} {ws:List W}
    (hnd:(ws.map W.tt).Nodup) (hwf:∀ w ∈ ws, WWF M Pz Lz w)
    (hinv:LaneInv avF Lz k pz ws)
    (htr:liveTrace (bopM M) (uopM M) Tz zs (ws.map W.tt).toFinset) (hle:zs.length ≤ k) :
    pz &&& pkG Lz.length = pkG Lz.length:=by
  rw [laneVal_guard_iff Lz.length pz hinv.1]
  intro l hl
  have hmem:Lz.getD l (0, 0) ∈ Lz:=by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩:=hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩:=hinv.2 l hl
  have hav_fs:∀ t ∈ (ws.map W.tt).toFinset, inAvailM (Lz.getD l (0, 0)).1 av (t &&& (Lz.getD l (0, 0)).1):=by
    intro t ht; obtain ⟨w, hw, rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩:=liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all:=reachAv_build hr_av hb_m
  have hge_lb:(Lz.getD l (0, 0)).2 ≤ u + m:=by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc:=sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell mQ Gz:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List W} {a b:W} :
    ∀ (l1 acc:List W) (accCut:ℕ) (post:List W) (c:St),
      (c ∈ kidsBOne cell mQ Gz d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell mQ Gz d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell mQ Gz d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut:=by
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
    (have carried:=hc; simp [List.reverse_cons, List.append_assoc, ncuts_cons, Nat.or_assoc] at carried ⊢; exact carried)
lemma mem_kidsBOuter_app {cell mQ Gz:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List W} {a b:W} :
    ∀ (l0 acc:List W) (accCut:ℕ) (l1 post:List W) (c:St),
      (c ∈ kidsBOne cell mQ Gz d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell mQ Gz d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell mQ Gz d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut:=by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by (have carried:=hc; simp at carried ⊢; exact carried))
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    (have carried:=hc; simp [List.reverse_cons, List.append_assoc, ncuts_cons, Nat.or_assoc] at carried ⊢; exact carried)
lemma mem_kidsU_app {cell mQ Gz:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List W} {a:W} :
    ∀ (l0 acc:List W) (accCut:ℕ) (post:List W) (c:St),
      c ∈ kidsUOne cell mQ Gz d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell mQ Gz d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut:=by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    (have carried:=hc; simp [List.reverse_cons, List.append_assoc, ncuts_cons, Nat.or_assoc] at carried ⊢; exact carried)
lemma sumLaneC_perm {l1 l2:List W} (hp:l1.Perm l2) (l:ℕ):sumLaneC l1 l = sumLaneC l2 l:=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M:ℕ} {avF:ℕ → Finset ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    {k pz:ℕ} {ws r:List W} {a b nw:W} (isOr:Bool)
    (hwf_a:WWF M Pz Lz a) (hwf_b:WWF M Pz Lz b)
    (hnw_tt:nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c:nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop:nw.tt ∈ bopM M a.tt b.tt)
    (hperm:ws.Perm (a :: b :: r))
    (hinv:LaneInv avF Lz (k + 1) pz ws)
    (hge32:∀ l < Lz.length, 32 ≤ laneVal pz l)
    (keepA keepB:Bool) :
    let pz0:=(pz + (a.c &&& b.c)) - nw.c
    let pz':=match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws:=match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avF Lz k pz' cws ∧
    (pz0 < 64 ^ Lz.length ∧ ∀ l < Lz.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l):=by
  have hac_bl:=WWF_c_bitLane hwf_a
  have hbc_bl:=WWF_c_bitLane hwf_b
  have habc_lt:a.c &&& b.c < 64 ^ Lz.length:=lt_64_pow_land_left hac_bl.1
  have hzc_lt:nw.c < 64 ^ Lz.length:=by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1:∀ l < Lz.length, laneVal nw.c l ≤ 1:=by
    intro l hl; rw [hnw_c]
    have h1:=(hwf_a.ha.2 l hl).1; have h2:=(hwf_a.hb.2 l hl).1
    have h3:=(hwf_b.ha.2 l hl).1; have h4:=(hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1:∀ l < Lz.length, laneVal (a.c &&& b.c) l ≤ 1:=by
    intro l hl; rw [laneVal_land]
    have h1:=(hac_bl.2 l hl).1; have h2:=(hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd:=laneVal_add_packed Lz.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have:=(hinv.2 l hl).1; have:=habc_le1 l hl; omega)
  have hsub0:=laneVal_sub_packed Lz.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have:=hge32 l hl; have:=hzc_le1 l hl; omega)
  have hcl:=flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props:∀ l < Lz.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l:=by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62:=(hinv.2 l hl).1
    have h32:=hge32 l hl
    have hcz:=hzc_le1 l hl
    have hle_cz:laneVal (a.c &&& b.c) l ≤ laneVal nw.c l:=by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane:∀ l (hl:l < Lz.length),
      let M_l:=(Lz.getD l (0, 0)).1
      let lb_l:=(Lz.getD l (0, 0)).2
      ∃ u':ℕ, ∃ av':Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avF M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k:=by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩:=hinv.2 l hl
    have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
    have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
    have hr_in:∀ x ∈ r, x ∈ ws:=fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws:sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l:=by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr:sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l:=by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩:=hpz0_props l hl
    have hca1:=(hac_bl.2 l hl).1; have hcb1:=(hbc_bl.2 l hl).1
    by_cases hboth0:laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0:laneVal (a.c &&& b.c) l = 0:=by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (Lz.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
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
        · have hab0:laneVal (a.c &&& b.c) l = 0:=by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone:laneVal a.c l = 1 ∨ laneVal b.c l = 1:=by omega
      have hz_in:inAvailM (Lz.getD l (0, 0)).1 av (nw.tt &&& (Lz.getD l (0, 0)).1):=by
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
      · have hrel:=(bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:=hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb:=laneVal_sub_packed Lz.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have:=(hpz0_props l hl).2.1; have:=(hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:=hstep_lane l hl
    have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1; have hcb:=(hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc:sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l:=by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa:=laneVal_sub_packed Lz.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:=hstep_lane l hl
    have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1; have hca:=(hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc:sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l:=by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa:=laneVal_sub_packed Lz.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; omega)
    have hsab:=laneVal_sub_packed Lz.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; have:=(hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:=hstep_lane l hl
    have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1
    have hca:=(hac_bl.2 l hl).1; have hcb:=(hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc:sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l:=by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M:ℕ} {avF:ℕ → Finset ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (hL_sub:∀ p ∈ Lz, p.1 &&& M = p.1)
    {k pz:ℕ} {ws r:List W} {a nw:W}
    (hwf_a:WWF M Pz Lz a)
    (hnw_tt:nw.tt = M ^^^ a.tt) (hnw_c:nw.c = a.c)
    (hz_uop:nw.tt ∈ uopM M a.tt)
    (hperm:ws.Perm (a :: r))
    (hinv:LaneInv avF Lz (k + 1) pz ws)
    (hge32:∀ l < Lz.length, 32 ≤ laneVal pz l)
    (keepA:Bool) :
    let pz0:=pz - a.c
    let pz':=if keepA then pz0 - a.c else pz0
    let cws:=if keepA then nw :: a :: r else nw :: r
    LaneInv avF Lz k pz' cws ∧
    (pz0 < 64 ^ Lz.length ∧ ∀ l < Lz.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l):=by
  have hac_bl:=WWF_c_bitLane hwf_a
  have hsub0:=laneVal_sub_packed Lz.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have:=hge32 l hl; have:=(hac_bl.2 l hl).1; omega)
  have hstep_lane:∀ l (hl:l < Lz.length),
      let M_l:=(Lz.getD l (0, 0)).1
      let lb_l:=(Lz.getD l (0, 0)).2
      ∃ u':ℕ, ∃ av':Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avF M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k:=by
    intro l hl
    have hmem:Lz.getD l (0, 0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩:=hinv.2 l hl
    have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
    have hr_in:∀ x ∈ r, x ∈ ws:=fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws:sumLaneC ws l = laneVal a.c l + sumLaneC r l:=by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr:sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l:=by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1:=(hac_bl.2 l hl).1; have h32:=hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0:laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (Lz.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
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
    · have hca1':laneVal a.c l = 1:=by omega
      have hz_in:inAvailM (Lz.getD l (0, 0)).1 av (nw.tt &&& (Lz.getD l (0, 0)).1):=by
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
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have:=(hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:=hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have:=(hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa:=laneVal_sub_packed Lz.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have:=hge32 l hl; have:=(hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:=hstep_lane l hl
    have h62:=(hinv.2 l hl).1; have h32:=hge32 l hl; have hca:=(hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc:sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l:=by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma step_kidsL {M Tz:ℕ} {avF:ℕ → Finset ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (hp:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false)
    (hL_ok:∀ p ∈ Lz, p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avF p.1))
    {k ls pz:ℕ} {zs:List ℕ} {ws:List W}
    (hnd:(ws.map W.tt).Nodup) (hwf:∀ w ∈ ws, WWF M Pz Lz w)
    (hinv:LaneInv avF Lz (k + 3) pz ws)
    (hpor:livePor (bopM M) (uopM M) Tz ls zs (ws.map W.tt).toFinset)
    (hle:zs.length ≤ k + 3) (hng:ws.map W.tt ≠ [Tz]) :
    ∃ c ∈ kidsL M (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M Pz Lz w) ∧
        LaneInv avF Lz (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) Tz c.ls zs' (c.ws.map W.tt).toFinset:=by
  have htr:=livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩:=singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr:=livePor_to_trace htl_por
    have hzr:z ∉ rest:=fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length ≤ k + 2:=by simp only [List.length_cons] at hle; omega
    have htr_card:=liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32:∀ l < Lz.length, 32 ≤ laneVal pz l:=
      (laneVal_guard_iff Lz.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let mQ:=2 ^ Pz.length - 1
    let gd:=pkG Lz.length
    have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M Pz Lz w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk mQ chkT chkS cls cpz cws:=by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd:=disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, mQ]
      · have h0:=ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, mQ]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem:a_tt ∈ ws.map W.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem:b_tt ∈ ws.map W.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩:=List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩:=List.mem_map.mp hb_mem
      have hwab:wa ≠ wb:=fun he => hab_tt (congrArg W.tt he)
      have go:∀ {d:Bool} {a b:W} {l0 l1 post:List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt}:Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws:List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M Pz Lz w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = mQ) →
          ∃ c ∈ kidsBOuter M mQ gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M Pz Lz w) ∧
              LaneInv avF Lz (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) Tz c.ls zs' (c.ws.map W.tt).toFinset:=by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r:=l0 ++ l1 ++ post
        have hperm:ws.Perm (a :: b :: r):=by
          rw [hws]
          have p1:(l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))):=List.perm_middle
          have p2:(l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)):=by
            (have carried:=(List.perm_middle (l₁:=l0 ++ l1) (a:=b) (l₂:=post)); simp [List.append_assoc] at carried ⊢; exact carried)
          exact p1.trans (p2.cons a)
        have hnd_abr:((a :: b :: r).map W.tt).Nodup:=(hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr:a.tt ∉ r.map W.tt:=fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr:b.tt ∉ r.map W.tt:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd:(r.map W.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab':a.tt ≠ b.tt:=fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len:ws.length = r.length + 2:=by exact hperm.length_eq
        have hwf_a:WWF M Pz Lz a:=hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b:WWF M Pz Lz b:=hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r:∀ w ∈ r, WWF M Pz Lz w:=fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props:=Finset.mem_filter.mp hz'
        have hfr:isFreshW M z ws = true:=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b:porOk ls a.tt b.tt z = true:=porOk_of ls a.tt b.tt z hpor_ab
        have hz_op:∃ isOr:Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt:=by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩:=hz_op
        let zlo:=if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi:=if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1:=zlo ^^^ zhi
        let zs0:=zlo &&& zs1
        let za:=if isOr then a.a &&& b.a else a.a ||| b.a
        let zb:=if isOr then a.b ||| b.b else a.b &&& b.b
        let zc:=za ||| zb
        let nw:W:=⟨⟨⟨z, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, za⟩, ⟨zb, zc⟩⟩⟩
        have hwf_nw:WWF M Pz Lz nw:=by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne:∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt:=by
          intro v
          have hbase:(ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset):=by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he:v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt}:Finset ℕ) ∪ rest:=by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1:v ≠ a.tt:=fun h => ha_nr (h ▸ hv)
            have h2:v ≠ b.tt:=fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA:Bool:=decide (a.tt ∈ rest)
        let keepB:Bool:=decide (b.tt ∈ rest)
        let pz0:=(pz + (a.c &&& b.c)) - nw.c
        have hli:=laneInv_binary_step (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv:=hli.1
        have hpz0_lt:=hli.2.1
        have h_cws_def:∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M Pz Lz w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3:=by
          have hz_nr:z ∉ r.map W.tt:=fun hm => hzr (henne z |>.mp hm).1
          have hz_na:z ≠ a.tt:=fun he => hout (hset ▸ by simp [he])
          have hz_nb:z ≠ b.tt:=fun he => hout (hset ▸ by simp [he])
          cases hka:keepA <;> cases hkb:keepB
          · have ha':a.tt ∉ rest:=by (have carried:=hka; simp [keepA] at carried ⊢; exact carried)
            have hb':b.tt ∉ rest:=by (have carried:=hkb; simp [keepB] at carried ⊢; exact carried)
            have hnd_c:((nw :: r).map W.tt).Nodup:=List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c:((nw :: r).map W.tt).toFinset = insert z rest:=by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c:(nw :: r).length ≤ k + 3:=by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha':a.tt ∉ rest:=by (have carried:=hka; simp [keepA] at carried ⊢; exact carried)
            have hb':b.tt ∈ rest:=by (have carried:=hkb; simp [keepB] at carried ⊢; exact carried)
            have hnd_c:((nw :: b :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c:((nw :: b :: r).map W.tt).toFinset = insert z rest:=by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2:v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c:(nw :: b :: r).length ≤ k + 3:=by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha':a.tt ∈ rest:=by (have carried:=hka; simp [keepA] at carried ⊢; exact carried)
            have hb':b.tt ∉ rest:=by (have carried:=hkb; simp [keepB] at carried ⊢; exact carried)
            have hnd_c:((nw :: a :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c:((nw :: a :: r).map W.tt).toFinset = insert z rest:=by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1:v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c:(nw :: a :: r).length ≤ k + 3:=by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha':a.tt ∈ rest:=by (have carried:=hka; simp [keepA] at carried ⊢; exact carried)
            have hb':b.tt ∈ rest:=by (have carried:=hkb; simp [keepB] at carried ⊢; exact carried)
            have hnd_c:((nw :: a :: b :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c:((nw :: a :: b :: r).map W.tt).toFinset = insert z rest:=by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1:v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2:v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c:(nw :: a :: b :: r).length ≤ k + 3:=by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩:=h_cws_def
        have hstep_inv':LaneInv avF Lz (k + 2) cpz cws:=by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd:cpz &&& gd = gd:=laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd:pz0 &&& gd = gd:=by
          rw [laneVal_guard_iff Lz.length pz0 hpz0_lt]
          intro l hl
          have h32c:=(laneVal_guard_iff Lz.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le:laneVal cpz l ≤ laneVal pz0 l:=by
            rw [hcpz_eq]
            have hac_bl:=WWF_c_bitLane hwf_a; have hbc_bl:=WWF_c_bitLane hwf_b
            have h31:∀ j < Lz.length, 31 ≤ laneVal pz0 j:=by
              intro j hj
              have hq:laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j:=(hli.2.2 j hj).2
              have:=hge32 j hj
              have:=(WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed Lz.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have:=h31 j hj; have:=(hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed Lz.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have:=h31 j hj; have:=(hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa:=laneVal_sub_packed Lz.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have:=h31 j hj; have:=(hac_bl.2 j hj).1; omega)
              have hsab:=laneVal_sub_packed Lz.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have:=h31 j hj; have:=(hac_bl.2 j hj).1; have:=(hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut:ncuts d cws = mQ:=hcut_c cws hnc hwfc hfc
        have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r:=by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin:⟨z, cpz, cws⟩ ∈ kidsBOne M mQ gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr:=by
          unfold kidsBOne
          have hpor':porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true:=by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> (have carried:=hpor_b; simp [← hz_eq] at carried ⊢; exact carried)
          have hpz0':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true:=by
            (have carried:=hpz0_gd; simp [Nat.beq_eq, pz0, nw, zc, za, zb] at carried ⊢; exact carried)
          have hfr':isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true:=by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> (have carried:=hfr; simp [← hz_eq] at carried ⊢; exact carried)
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd = true:=Nat.beq_eq.mpr hpz0_gd
          have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r:=by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq:(⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt, if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩, ⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi, Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩, ⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi), if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩, ⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b, Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩:W) = nw:=by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z:=by
            cases isOr <;> simp [hz_eq]
          have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0:=by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r:=by
            cases isOr <;> exact hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka:keepA <;> cases hkb:keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b:Nat.ble (Nat.sub ws.length 1) (k + 3) = true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b:Nat.beq (wsep d nw ||| ncuts d r) mQ = true:=by (have carried:=hcut; simp [Nat.beq_eq, ncuts_cons] at carried ⊢; exact carried)
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b:Nat.ble ws.length (k + 3) = true:=Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true:=Nat.beq_eq.mpr hcpz_gd
            have hcut_b:Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) mQ = true:=by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b:Nat.ble ws.length (k + 3) = true:=Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true:=Nat.beq_eq.mpr hcpz_gd
            have hcut_b:Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) mQ = true:=by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b:Nat.ble (Nat.succ ws.length) (k + 3) = true:=Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true:=Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out:⟨z, cpz, cws⟩ ∈ kidsBOuter M mQ gd d (k + 3) ws.length ls pz ws ws [] 0:=by
          have htmp:⟨z, cpz, cws⟩ ∈ kidsBOuter M mQ gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0:=by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq:rOfW (l0.reverse ++ []) l1.reverse post = r:=by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t:ws.length = k + 4:=Nat.beq_eq.mp htight
        have hcut_child:∀ (cws:List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M Pz Lz w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = mQ:=by
          intro cws hnc hwfc hfc
          have hwr:ws.length ≤ rest.card + 2:=by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1:=Finset.card_union_le ({wa.tt, wb.tt}:Finset ℕ) rest
            have h2:=Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen:cws.length = k + 3:=by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair:ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z:=by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩:=split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0:=ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair:ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z:=by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩:=split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩:=go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩:=go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem:a_tt ∈ ws.map W.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩:=List.mem_map.mp ha_mem
      have hz_props:=Finset.mem_filter.mp hz
      have hzeq:z = M ^^^ a.tt:=Finset.mem_singleton.mp hz_props.1
      have hws_le:ws.length ≤ k + 3:=by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr:isFreshW M z ws = true:=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u:porOk1 ls a.tt z = true:=porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩:=List.append_of_mem ha_in
      let r:=l0 ++ post
      have hperm:ws.Perm (a :: r):=by rw [hws]; exact List.perm_middle
      have hnd_ar:((a :: r).map W.tt).Nodup:=(hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr:a.tt ∉ r.map W.tt:=(List.nodup_cons.mp hnd_ar).1
      have hr_nd:(r.map W.tt).Nodup:=(List.nodup_cons.mp hnd_ar).2
      have hr_len:ws.length = r.length + 1:=by exact hperm.length_eq
      have hwf_a:WWF M Pz Lz a:=hwf a ha_in
      have hwf_r:∀ w ∈ r, WWF M Pz Lz w:=fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw:W:=⟨⟨⟨z, mQ ^^^ a.lo⟩, ⟨mQ ^^^ a.hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
      have hwf_nw:WWF M Pz Lz nw:=by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne:∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt:=by
        intro v
        have hbase:(ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset:=by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he:v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne:v ≠ a.tt:=fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA:Bool:=decide (a.tt ∈ rest)
      have hli:=laneInv_unary_step (nw:=nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv:=hli.1
      have hpz0_lt:=hli.2.1
      have hz_nr:z ∉ r.map W.tt:=fun hm => hzr (henne z |>.mp hm).1
      have hz_na:z ≠ a.tt:=fun he => hout (hs ▸ by simp [he])
      let cws:=if keepA then nw :: a :: r else nw :: r
      let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c:(cws.map W.tt).Nodup:=by
        cases hka:keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc:∀ w ∈ cws, WWF M Pz Lz w:=by
        cases hka:keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc:(cws.map W.tt).toFinset = insert z rest:=by
        cases hka:keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha':a.tt ∉ rest:=by (have carried:=hka; simp [keepA] at carried ⊢; exact carried)
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha':a.tt ∈ rest:=by (have carried:=hka; simp [keepA] at carried ⊢; exact carried)
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1:v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c:cws.length ≤ k + 3:=by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd:cpz &&& gd = gd:=laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd:(pz - a.c) &&& gd = gd:=by
        rw [laneVal_guard_iff Lz.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c:=(laneVal_guard_iff Lz.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka:keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl:=WWF_c_bitLane hwf_a
          have hsa:=laneVal_sub_packed Lz.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have:=hge32 j hj; have:=(hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut:ncuts true cws = mQ:=ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut:Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r:=by
        simp [r, ncuts_append]
      have hun:⟨z, cpz, cws⟩ ∈ kidsUOne M mQ gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post:=by
        unfold kidsUOne
        have hpor':porOk1 ls a.tt (Nat.xor M a.tt) = true:=by (have carried:=hpor_u; simp [ ← hzeq] at carried ⊢; exact carried)
        have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true:=Nat.beq_eq.mpr hpz0_gd
        have hfr':isFreshW M (Nat.xor M a.tt) ws = true:=by (have carried:=hfr; simp [ ← hzeq] at carried ⊢; exact carried)
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq:(⟨⟨⟨Nat.xor M a.tt, Nat.xor mQ a.lo⟩, ⟨Nat.xor mQ a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩:W) = nw:=by
          simp [nw, hzeq]
        have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r:=by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka:keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b:Nat.ble ws.length (k + 3) = true:=Nat.ble_eq.mpr hws_le
          have hcut_b:Nat.beq (wsep true nw ||| ncuts true r) mQ = true:=by (have carried:=hcut; simp [Nat.beq_eq, ncuts_cons] at carried ⊢; exact carried)
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b:Nat.ble (Nat.succ ws.length) (k + 3) = true:=Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true:=Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un:⟨z, cpz, cws⟩ ∈ kidsU M mQ gd true (k + 3) ws.length ls pz ws ws [] 0:=by
        have htmp:⟨z, cpz, cws⟩ ∈ kidsU M mQ gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0:=by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          (have carried:=hun; simp [r] at carried ⊢; exact carried)
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap:Nat.beq ws.length (k + 4) = false:=by
        cases hb:Nat.beq ws.length (k + 4)
        · rfl
        · have:=Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩
theorem noptF_complete {M Tz:ℕ} {avF:ℕ → Finset ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (ht0:Tz ≠ 0) (ht1:Tz ≠ M)
    (hp:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false)
    (hL_ok:∀ p ∈ Lz, p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avF p.1)) :
    ∀ (k ls pz:ℕ) (zs:List ℕ) (ws:List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M Pz Lz w) →
      LaneInv avF Lz k pz ws →
      livePor (bopM M) (uopM M) Tz ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M Tz (M ^^^ Tz) (2 ^ Pz.length - 1) (pkG Lz.length) k ls pz ws = true:=by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0:zs = []:=List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩:=singleton_list_map hnd hpor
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
        change stepF M Tz (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)
          (noptF M Tz (M ^^^ Tz) (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)) ls pz ws = true
        have hst:=stepF_eq M Tz (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)
          (noptF M Tz (M ^^^ Tz) (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg:ws.map W.tt = [Tz]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩:=step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def packFlatA (tt:ℕ):List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest
def packFlatB (tt:ℕ):List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest
lemma packFlatA_bitLane (tt:ℕ) (Lz:List (ℕ × ℕ)) :
    bitLane (packFlatA tt Lz) Lz.length (fun l => tt &&& (Lz.getD l (0, 0)).1 = 0):=by
  induction Lz with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have:=ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        (have carried:=he; simp [Nat.beq_eq] at carried ⊢; exact carried)
      | succ l =>
        rw [laneVal_succ]
        have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest:=by omega
        rw [hd]; exact ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt:ℕ) (Lz:List (ℕ × ℕ)) :
    bitLane (packFlatB tt Lz) Lz.length (fun l => tt &&& (Lz.getD l (0, 0)).1 = (Lz.getD l (0, 0)).1):=by
  induction Lz with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have:=ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        (have carried:=he; simp [Nat.beq_eq] at carried ⊢; exact carried)
      | succ l =>
        rw [laneVal_succ]
        have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest:=by omega
        rw [hd]; exact ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma sumC_props {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    {ws:List W} (hwf:∀ w ∈ ws, WWF M Pz Lz w) (hlen:ws.length ≤ 63) :
    sumC ws < 64 ^ Lz.length ∧
    ∀ l < Lz.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length:=by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w:=hwf w (by simp)
    have hwf_r:∀ x ∈ rest, WWF M Pz Lz x:=fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl:=WWF_c_bitLane hwf_w
    have hadd:=laneVal_add_packed Lz.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have:=(hc_bl.2 l hl).1; have:=(hl_r l hl).1; have:=(hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have:=(hc_bl.2 l hl).1; have:=(hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM:ℕ:=36
def gMF:ℕ:=68719476735
def gTF:ℕ:=17212435791
lemma hCELL_def:gMF = 2 ^ NM - 1:=by decide +kernel
lemma testBit_CELL (r:ℕ):gMF.testBit r = decide (r < NM):=by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def allCells:List (Fin 6 × Fin 6):=[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)]
def oneRow (p:Fin 6 × Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def X_FULL:List (List Bool):=allCells.map oneRow
def INP_ALL:List ℕ:=[63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M:ℕ):Finset ℕ:=(INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefute (M k:ℕ):Prop:=¬ build (bopM M) (uopM M) (gTF &&& M) k (avM M)
def checkW (M:ℕ) (Pz:List (ℕ × ℕ)) (Lz:List (ℕ × ℕ)) (w:W):Bool:=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf Pz w.tt) && Nat.beq w.hi (hiOf Pz w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt Lz) && Nat.beq w.b (packFlatB w.tt Lz) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (Pz:List (ℕ × ℕ)) (Lz:List (ℕ × ℕ)) (w:ℕ):W:=
  let lo:=loOf Pz w
  let hi:=hiOf Pz w
  let s1:=Nat.xor lo hi
  let s0:=Nat.land lo s1
  let a:=packFlatA w Lz
  let b:=packFlatB w Lz
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
def dedupNat:List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)
lemma checkW_WWF {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {w:W}
    (h:checkW M Pz Lz w = true):WWF M Pz Lz w:=by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩:=h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt Lz
  · rw [hb]; exact packFlatB_bitLane w.tt Lz
def step (w:List Bool) (g:Gate):List Bool:=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W:List (List Bool)) (i:ℕ):ℕ:=enc (W.map fun w => w.getD i false)
theorem getD_map_row (W:List (List Bool)) (i r:ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false:=by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem beh_testBit (W:List (List Bool)) (i r:ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false:=by
  rw [beh, testBit_enc, getD_map_row]
theorem row_of_lt {W:List (List Bool)} {r:ℕ} (h:r < W.length):W.getD r [] ∈ W:=by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem row_of_ge {W:List (List Bool)} {r:ℕ} (h:W.length ≤ r):W.getD r [] = []:=by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem getD_step_ne {w:List Bool} {g:Gate} {i:ℕ} (hi:i ≠ w.length) :
    (step w g).getD i false = w.getD i false:=by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem getD_step_eq {w:List Bool} {g:Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false):=by
  simp [step, List.getD_eq_getElem?_getD]
theorem mapstep_row (W:List (List Bool)) (g:Gate) (r:ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else []:=by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h:r < W.length
  · simp [h]
  · simp [h]
theorem beh_old {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W, w.length = L) (g:Gate) {i:ℕ}
    (hi:i ≠ L):beh (W.map (fun w => step w g)) i = beh W i:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h:r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]
theorem beh_beyond {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W, w.length = L) {i:ℕ}
    (hi:L ≤ i):beh W i = 0:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h:r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W:List (List Bool)} (hN:W.length = NM) (i r:ℕ) (hr:NM ≤ r) :
    (beh W i).testBit r = false:=by
  rw [beh_testBit, row_of_ge (by omega)]; rfl
lemma land_CELL {x:ℕ} (hx:∀ r, NM ≤ r → x.testBit r = false):x &&& gMF = x:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h:r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma lor_CELL {x:ℕ} (hx:∀ r, NM ≤ r → x.testBit r = false):x ||| gMF = gMF:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h:r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def okGateN (g:Gate):Prop:=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2
theorem beh_new {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W, w.length = L)
    (hN:W.length = NM) (g:Gate) (z:ℕ)
    (hz:∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h:r < W.length
  · simp only [h, ↓reduceIte]
    have:=getD_step_eq (w:=W.getD r []) (g:=g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W, w.length = L)
    (hN:W.length = NM) (av:Finset ℕ) (hinv:∀ i, inAvailM gMF av (beh W i))
    (g:Gate) (hg:okGateN g) :
    ∃ z, (inAvailM gMF av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM gMF a b) ∨
        (∃ a ∈ av, z ∈ uopM gMF a)) ∧
      beh (W.map (fun w => step w g)) L = z:=by
  obtain ⟨op, inputs⟩:=g
  obtain ⟨hop, hlen⟩:=hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi:=beh_ltNM hN
  have hmk:∀ r, NM ≤ r → gMF.testBit r = false:=fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk':∀ r, r < NM → gMF.testBit r = true:=fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨gMF, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨gMF, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨gMF ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0:gMF ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1:gMF ^^^ beh W i = gMF
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0:beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1:beh W i &&& beh W j = gMF
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he:beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0:beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1:beh W i ||| beh W j = gMF
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he:beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨gMF ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0:gMF ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1:gMF ^^^ beh W i = gMF
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def stepAll (gs:List Gate) (W:List (List Bool)):List (List Bool):=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs:List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w):=by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs:List Gate) (hg:∀ g ∈ gs, okGateN g)
    (ht0:gTF ≠ 0) (ht1:gTF ≠ gMF) :
    ∀ (L:ℕ) (W:List (List Bool)) (av:Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM gMF av (beh W i)) → ∀ o, beh (stepAll gs W) o = gTF →
      build (bopM gMF) (uopM gMF) gTF gs.length av:=by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩:=gate_stepM hl hN av hinv g (hg g (by simp))
    have hl':∀ w ∈ W.map (fun w => step w g), w.length = L + 1:=by
      intro w hw; obtain ⟨w0, hw0, rfl⟩:=List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN':(W.map (fun w => step w g)).length = NM:=by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv':∀ i, inAvailM gMF av (beh (W.map (fun w => step w g)) i):=by
        intro i; by_cases hi:i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv':∀ i, inAvailM gMF (insert z av) (beh (W.map (fun w => step w g)) i):=by
        intro i; by_cases hi:i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv':∀ i, inAvailM gMF (insert z av) (beh (W.map (fun w => step w g)) i):=by
        intro i; by_cases hi:i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len:X_FULL.length = NM:=by decide +kernel
lemma hX_wlen:∀ w ∈ X_FULL, w.length = 12:=by decide +kernel
lemma hTARGET_proper:gTF ≠ 0 ∧ gTF ≠ gMF ∧ gTF &&& gMF = gTF:=by decide +kernel
lemma hINP_cov:(List.range 12).all (fun i =>
    let x:=beh X_FULL i
    Nat.beq x 0 || Nat.beq x gMF || (INP_ALL.map (fun u => Nat.land u gMF)).contains x) = true:=by decide +kernel
lemma hGOAL_eq:enc (allCells.map (fun p => (17212435791:ℕ).testBit (6 * p.1.val + p.2.val))) = gTF:=by decide +kernel
def swapGateWord (i j w:Nat):Nat:=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k:Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k):=by
  by_cases eqij:i = j
  · subst j
    simp [swapGateWord]
  by_cases ki:k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h:w.testBit i = w.testBit j
    · (have carried:=h; simp only [swapGateWord, ite_eq_left h] at carried ⊢; exact carried)
    · simp only [swapGateWord, ite_eq_right h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
  by_cases kj:k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h:w.testBit i = w.testBit j
    · (have carried:=h.symm; simp only [swapGateWord, ite_eq_left h] at carried ⊢; exact carried)
    · simp only [swapGateWord, ite_eq_right h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def permGateWord:List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)
def permGateIndex:List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)
theorem permGateWord_bit (xs:List (Nat × Nat)) (w k:Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k):=by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs:List (Nat × Nat)):Function.Injective (permGateWord xs):=by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩:=(permGateIndex xs).surjective k
  (have carried:=congrArg (fun z:Nat => z.testBit j) eq; simp only [permGateWord_bit] at carried ⊢; exact carried)
theorem permGateWord_and (xs:List (Nat × Nat)) (a b:Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b:=by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]
theorem permGateWord_or (xs:List (Nat × Nat)) (a b:Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b:=by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]
theorem permGateWord_xor (xs:List (Nat × Nat)) (a b:Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b:=by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]
theorem permGateWord_zero (xs:List (Nat × Nat)):permGateWord xs 0 = 0:=by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]
theorem permGateWord_build (xs:List (Nat × Nat)) (m g:Nat) (k:Nat) (s:Finset Nat) :
    build (bopM m) (uopM m) g k s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k (s.image (permGateWord xs)):=by
  let f:=permGateWord xs
  have fi:Function.Injective f:=permGateWord_inj xs
  have z0:f 0 = 0:=permGateWord_zero xs
  have proper {x:Nat} (hn:x ≠ 0 ∧ x ≠ m):f x ≠ 0 ∧ f x ≠ f m:=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · (have carried:=ih _ next; simp only [Finset.image_insert] at carried ⊢; exact carried)
    · obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · (have carried:=ih _ next; simp only [Finset.image_insert] at carried ⊢; exact carried)
def avMA (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefuteFrom (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=
  ¬ build (bopM M) (uopM M) (gTF &&& M) k (avMA M A)
def maskList:List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)
def inpA (am:ℕ):List ℕ:=maskList INP_ALL am
theorem subRefute_of_all {M k:ℕ} (h:SubRefuteFrom M INP_ALL k):SubRefute M k:=h
def RootFree (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop:=
  ∀ (zs:List ℕ) (S:Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (gTF &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K:ℕ} {A:List ℕ} (h:RootFree M A K []) :
    SubRefuteFrom M A K:=by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩:=exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def reqIn (M:ℕ) (req:List ℕ) (l:List W):Bool:=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def mkInpwA (M Tz:ℕ) (Lz:List (ℕ × ℕ)) (A:List ℕ):List W:=
  let Pz:=mkPairs M Tz (List.range NM)
  let raw:=(A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW Pz Lz)
def checkNodeA (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)) (inpw:List W)
    (A:List ℕ):Bool:=
  let Pz:=mkPairs M Tz (List.range NM)
  Nat.beq (Nat.land M gMF) M &&
  Nat.beq Tz (Nat.land gTF M) && !Nat.beq Tz 0 && !Nat.beq Tz M &&
  Nat.beq Uz (Nat.xor M Tz) &&
  Nat.beq mQ (2 ^ Pz.length - 1) &&
  Nat.beq Gz (pkG Lz.length) &&
  Nat.beq Iz (packedBInit K Lz) &&
  Nat.ble K 15 &&
  Lz.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land gTF p.1) 0 && !Nat.beq (Nat.land gTF p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M Pz Lz) &&
  A.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
def checkNodeS (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)):Bool:=
  let Pz:=mkPairs M Tz (List.range NM)
  Nat.beq (Nat.land M gMF) M &&
  Nat.beq Tz (Nat.land gTF M) && !Nat.beq Tz 0 && !Nat.beq Tz M &&
  Nat.beq Uz (Nat.xor M Tz) &&
  Nat.beq mQ (2 ^ Pz.length - 1) &&
  Nat.beq Gz (pkG Lz.length) &&
  Nat.beq Iz (packedBInit K Lz) &&
  Nat.ble K 15 &&
  Lz.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land gTF p.1) 0 && !Nat.beq (Nat.land gTF p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)) (inpw:List W)
    (A:List ℕ) :
    checkNodeA M Tz Uz mQ Gz Iz K Lz inpw A =
      (checkNodeS M Tz Uz mQ Gz Iz K Lz &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M Tz (List.range NM)) Lz) &&
      A.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)):=rfl
theorem dedupNat_mem:∀ (xs acc:List ℕ) (y:ℕ), y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc:=by
  intro xs
  induction xs with
  | nil => intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc:acc.contains x = true
    · have hx:x ∈ acc:=List.contains_iff_mem.mp hc
      rw [dedupNat, ite_eq_left hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [dedupNat, ite_eq_right hc, ih, List.mem_cons, List.mem_cons]
      tauto
theorem dedupNat_nodup:∀ (xs acc:List ℕ), acc.Nodup → (dedupNat xs acc).Nodup:=by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc:acc.contains x = true
    · rw [dedupNat, ite_eq_left hc]; exact ih acc h
    · rw [dedupNat, ite_eq_right hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (Pz Lz:List (ℕ × ℕ)) (w:ℕ):(mkW Pz Lz w).tt = w:=rfl
theorem map_tt_mkW (Pz Lz:List (ℕ × ℕ)) :
    ∀ L:List ℕ, (L.map (mkW Pz Lz)).map W.tt = L:=by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem mkInpwA_tt (M Tz:ℕ) (Lz:List (ℕ × ℕ)) (A:List ℕ) :
    (mkInpwA M Tz Lz A).map W.tt =
      dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) []:=
  map_tt_mkW _ _ _
theorem checkW_mkW {M:ℕ} {Pz Lz:List (ℕ × ℕ)} {y:ℕ} (hy:Nat.land y M = y)
    (h0:Nat.beq y 0 = false) (h1:Nat.beq y M = false) :
    checkW M Pz Lz (mkW Pz Lz y) = true:=by
  have e:checkW M Pz Lz (mkW Pz Lz y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf Pz y) (loOf Pz y) && Nat.beq (hiOf Pz y) (hiOf Pz y) &&
      Nat.beq (Nat.xor (loOf Pz y) (hiOf Pz y)) (Nat.xor (loOf Pz y) (hiOf Pz y)) &&
      Nat.beq (Nat.land (loOf Pz y) (Nat.xor (loOf Pz y) (hiOf Pz y)))
        (Nat.land (loOf Pz y) (Nat.xor (loOf Pz y) (hiOf Pz y))) &&
      Nat.beq (packFlatA y Lz) (packFlatA y Lz) && Nat.beq (packFlatB y Lz) (packFlatB y Lz) &&
      Nat.beq (Nat.lor (packFlatA y Lz) (packFlatB y Lz))
        (Nat.lor (packFlatA y Lz) (packFlatB y Lz))):=rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem mem_mkInpwA {M Tz:ℕ} {Lz:List (ℕ × ℕ)} {A:List ℕ} {w:W}
    (hw:w ∈ mkInpwA M Tz Lz A) :
    ∃ x ∈ A, w = mkW (mkPairs M Tz (List.range NM)) Lz (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false:=by
  simp only [mkInpwA, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩:=hw
  have h:=(dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩:=h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {A:List ℕ}
    (h:checkNodeS M Tz Uz mQ Gz Iz K Lz = true) :
    checkNodeA M Tz Uz mQ Gz Iz K Lz (mkInpwA M Tz Lz A) A = true:=by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩:=mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M Tz Lz A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0:Nat.beq (Nat.land x M) 0
    · cases h1:Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩:=mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α:Type} {P:α → Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x:=ball_cons ha hl
def unpackSwF:ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: unpackSwF n (Nat.div h 4096)
abbrev unpackSw (h:ℕ):List (ℕ × ℕ):=unpackSwF 96 h

theorem maskList_sublist:∀ (L:List ℕ) (am:ℕ), (maskList L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [maskList]
    split_ifs
    · exact (maskList_sublist xs (am / 2)).cons_cons x
    · exact (maskList_sublist xs (am / 2)).cons x
lemma inpAll_cell_nodup:(INP_ALL.map (· &&& gMF)).Nodup:=by decide +kernel
def chkKill (Ms Ks K:ℕ) (A:List ℕ):Bool:=
  Nat.beq (Nat.land Ms gMF) Ms && !Nat.beq (Nat.land gTF Ms) 0 &&
  !Nat.beq (Nat.land gTF Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem killP {Ms Ks K m:ℕ} (h:chkKill Ms Ks K (inpA m) = true) (hL:SubRefuteFrom Ms (inpA m) Ks) :
    RootFree gMF (inpA m) K (inpA m):=by
  unfold chkKill at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩:=h
  have hsub:Ms &&& gMF = Ms:=Nat.eq_of_beq_eq_true hsubb
  have ht0:gTF &&& Ms ≠ 0:=fun he => by simp [ he] at ht0b
  have ht1:gTF &&& Ms ≠ Ms:=fun he => by simp [ he] at ht1b
  have hlen:K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks:=
    Nat.le_of_ble_eq_true hlenb
  have hcm:∀ u:ℕ, (u &&& gMF) &&& Ms = u &&& Ms:=fun u => by
    rw [Nat.and_assoc, Nat.and_comm gMF Ms, hsub]
  intro zs S hzs hS hreq hpor
  have htr:=livePor_to_trace hpor
  have hinv:∀ w ∈ S, inAvailM Ms (avMA Ms (inpA m)) (w &&& Ms):=by
    intro w hw
    have hav:=hS hw
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hav
    obtain ⟨⟨u, hu, rfl⟩, _, _⟩:=hav
    rw [hcm u]
    by_cases h0:u &&& Ms = 0
    · exact Or.inl h0
    · by_cases h1:u &&& Ms = Ms
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩), h0, h1⟩))
  obtain ⟨mc, hmc, hb⟩:=liveTrace_proj_submat (M:=gMF) (M':=Ms)
    (Tz:=gTF &&& gMF) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard:((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => isFlatOn Ms w = true)).card:=by
    have hsl:(((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& gMF)).Sublist (INP_ALL.map (· &&& gMF)):=
      (List.filter_sublist.trans (maskList_sublist INP_ALL m)).map _
    have hnd:=inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f:=(· &&& gMF)), ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨u, hu, rfl⟩:=List.mem_map.mp hy
    obtain ⟨hu1, hu2⟩:=List.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hreq u hu1, (isFlatOn_iff _ _).mpr ?_⟩
    rw [hcm u]
    simp only [Bool.or_eq_true] at hu2
    rcases hu2 with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (Nat.eq_of_beq_eq_true h2)
  have hmcK:mc ≤ Ks:=by omega
  have hb2:=build_mono hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {inpw:List W}
    {A req:List ℕ}
    (hchk:checkNodeA M Tz Uz mQ Gz Iz K Lz inpw A = true)
    (hL:∀ p ∈ Lz, SubRefuteFrom p.1 A (p.2 - 1))
    (hR:∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ Gz Iz K l),
      ∀ zs:List ℕ, zs.length ≤ K →
        ¬ livePor (bopM M) (uopM M) (gTF &&& M) 0 zs (l.map W.tt).toFinset) :
    RootFree M A K req:=by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩:=hchk
  have ht0:Tz ≠ 0:=fun he => by simp [he] at ht0_b
  have ht1:Tz ≠ M:=fun he => by simp [he] at ht1_b
  let Pz:=mkPairs M Tz (List.range NM)
  have hpairs:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false:=valid_mkPairs M Tz (List.range NM)
  have hL_props:∀ p ∈ Lz, p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avMA p.1 A):=by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩:=hL_chk p hp
    have htp_eq:Tz &&& p.1 = gTF &&& p.1:=by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd:∀ p ∈ Lz, 1 ≤ p.2 ∧ p.2 ≤ 16 + K:=by
    intro p hp
    have hc:=hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l:=inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
  have hl_nd:(l.map W.tt).Nodup:=by
    have hsubl:(l.map W.tt).Sublist (inpw.map W.tt):=List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l:∀ w ∈ l, WWF M Pz Lz w:=fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs:(l.map W.tt).toFinset = S:=by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av:=hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩:=List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor':livePor (bopM M) (uopM M) Tz 0 zs (l.map W.tt).toFinset:=hl_fs ▸ hpor
  have htr':=livePor_to_trace hpor'
  have hcard_l:l.length ≤ K + 1:=by
    have:=liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi:=packedBInit_props K Lz (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have:=(hL_bnd p hp).2; omega⟩)
  have hsc:=sumC_props hwf_l (by omega)
  have hsub_bi:=laneVal_sub_packed Lz.length (packedBInit K Lz) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem:Lz.getD idx (0, 0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have:=hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have:=(hsc.2 idx hidx).2; omega)
  have hinv_l:LaneInv (fun M' => avMA M' A) Lz K (Iz - sumC l) l:=by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem:Lz.getD idx (0, 0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp:=hL_props _ hmem
    have hlb:=hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl:=(hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (Lz.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm:w.tt &&& (Lz.getD idx (0, 0)).1 = u &&& (Lz.getD idx (0, 0)).1:=by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0:u &&& (Lz.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1:u &&& (Lz.getD idx (0, 0)).1 = (Lz.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l:(Iz - sumC l) &&& Gz = Gz:=by
    rw [hguard]
    exact laneInv_guard (avF:=fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne:l.isEmpty = false:=by
    cases hl:l
    · exfalso
      have h1:=ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos:0 < Pz.length:=by
        have hpos:∃ b < NM, M.testBit b = true ∧ Tz.testBit b = true:=by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg:∃ b < NM, M.testBit b = true ∧ Tz.testBit b = false:=by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · have htb:Tz.testBit b = true:=by
                cases h:Tz.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩:=hpos
        obtain ⟨q, hq1, hq2, hq3⟩:=hneg
        have hmem:(p, q) ∈ Pz:=by
          simp only [Pz, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow:1 < 2 ^ Pz.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok:okRoot mQ Gz Iz K l = true:=by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen:Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l:reqIn M req l = true:=by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS:=hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root:l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ Gz Iz K l):=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F:ℕ:=2 ^ (mkPairs gMF gTF (List.range NM)).length - 1
theorem coverTop {K:ℕ} {masks:List ℕ}
    (hcov:(checkNodeS gMF gTF (Nat.xor gMF gTF) m60F 0 0 K [] &&
      (((mkInpwA gMF gTF [] INP_ALL).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all
      (fun (s:St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& gMF)))) = true)
    (every:∀ m ∈ masks, RootFree gMF (inpA m) K (inpA m)):SubRefuteFrom gMF INP_ALL K:=by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩:=hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req:=[]) (checkNodeA_mk (A:=INP_ALL) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl':=List.mem_filter.mp hl
  have hok:okRoot m60F 0 0 K l = true:=((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub:=List.mem_sublists.mp hl'.1
  have hmem:(⟨0, Nat.sub 0 (sumC l), l⟩:St) ∈
      (((mkInpwA gMF gTF [] INP_ALL).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))):=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩:=List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e:l.map W.tt = (inpA m).map (· &&& gMF):=beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx':=hx
    obtain ⟨w, hw, rfl⟩:=List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩:=mem_mkInpwA (hlsub.subset hw)
    have htt:w.tt = y &&& gMF:=by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [land_eq, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [land_eq, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev root (a:Nat):=RootFree gMF (inpA a) 14 (inpA a)
def cases935:List Nat:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈cases935,root a):SubRefute gMF 14:=
 subRefute_of_all (coverTop (masks:=cases935) (by decide +kernel) ha)
theorem refute_core (main_refute:SubRefute gMF 14) (C:Circuit) (hF:∀ g ∈ C.gates, okGateN g) (hs:C.size ≤ 14)
    (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6) => (17212435791:ℕ).testBit (6 * u.val + v.val)) C):False:=by
  have hinv:∀ i, inAvailM gMF (avM gMF) (beh X_FULL i):=by
    intro i; by_cases h:i < 12
    · have hm:=List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0:beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1:beh X_FULL i = gMF
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩:=List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin:beh (stepAll C.gates X_FULL) C.output = gTF:=by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb:=build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM gMF) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:SubRefute gMF 14) (C:Circuit) (hf:FanInTwo C)
    (_:NestedCover.ReadsBack 12 C)
    (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
      (17212435791:ℕ).testBit (6 * u.val + v.val)) C):15 ≤ C.size:=by
  by_contra h
  exact PEqualNP.Outside.V_meta_125467__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125467__k15_aux
namespace PEqualNP.Outside.V_meta_125467__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E:Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: stepOk (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ stepOk (bopM E) (uopM E) (a.image f) w:=by
  have nonflat (w:Nat) (hw:w &&& M=z) (nz:z≠0 ∧ z≠M): w≠0 ∧ w≠E:=by
    constructor
    · intro e;subst w;simp at hw;exact nz.1 hw.symm
    · intro e;subst w;rw [Nat.and_comm,sub] at hw;exact nz.2 hw.symm
  rcases h with ⟨x,y,ne,rfl,h⟩ | ⟨x,rfl,h⟩
  · have hx :=ok x (by simp)
    have hy :=ok y (by simp)
    have diff:f x≠f y:=by intro eq;rw [eq,hy] at hx;exact ne hx.symm
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    have go (w:Nat) (hw:w &&& M=z) (hh:w=f x &&& f y ∨ w=f x ||| f y):
        ∃ w,w &&& M=z ∧ stepOk (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w:=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by (have carried:=hh; simp only [Finset.mem_insert,Finset.mem_singleton] at carried ⊢; exact carried),nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [restrict_and,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [restrict_or,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [restrict_xor sub,hx,Finset.mem_singleton.mp hm]
    exact ⟨_,hw,Or.inr ⟨f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ hw nf⟩⟩⟩
lemma ext_trace {M E t:Nat} (sub:M &&& E=M) (zs:List Nat):
    ∀ (s:Finset Nat) (f:Nat → Nat), liveTrace (bopM M) (uopM M) t zs s →
      (∀x∈s,f x &&& M=x) →
      ∃ y vs,y &&& M=t ∧ vs.length=zs.length ∧ liveTrace (bopM E) (uopM E) y vs (s.image f):=by
  induction zs with
  | nil =>
    intro s f tr ok
    change s={t} at tr
    subst s
    exact ⟨f t,[],ok t (by simp),rfl,by simp [liveTrace]⟩
  | cons z zs ih =>
    intro s f tr ok
    obtain ⟨s',⟨a,r,h,fresh,eq,rfl⟩,tr⟩:=tr
    have hr:r ⊆ s:=by rw [eq]; exact Finset.subset_union_right
    obtain ⟨w,hw,hs⟩:=ext_gate sub h f (fun x hx=>ok x (eq ▸ Finset.mem_union_left _ hx))
    have hn:w∉s.image f:=by
      rintro hh
      obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hh
      have ee:=ok x hx
      rw [he,hw] at ee
      exact fresh (ee.symm ▸ hx)
    let g:=fun x=>if x=z then w else f x
    have gz:g z=w:=by simp [g]
    have gr:∀x∈r,g x=f x:=by
      intro x hx
      have hne:x≠z:=fun hh=>fresh (hh ▸ hr hx)
      simp [g,hne]
    have hg:∀x∈insert z r,g x &&& M=x:=by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|he
      · rw [gz,hw]
      · rw [gr _ he,ok _ (hr he)]
    obtain ⟨y,vs,hy,hl,hv⟩:=ih _ g tr hg
    have ee:r.image g=r.image f:=Finset.image_congr gr
    rw [Finset.image_insert,gz,ee] at hv
    exact ⟨y,w::vs,hy,by simp [hl],_,⟨a.image f,r.image f,hs,hn,by rw [eq,Finset.image_union],rfl⟩,hv⟩
def Ext (d:Nat):Nat:=2^(36+d)-1
def Y (j:Nat):Nat:=17212435791+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& gMF=gTF) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [hCELL_def,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=17212435791 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=17212435791+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def sFV (Q:Nat) (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=
  ¬ build (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def rFV (Q:Nat) (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop:=
  ∀ (zs:List ℕ) (S:Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem subRefuteFrom_of_rootFreeV {M K:ℕ} {A:List ℕ} (h:rFV Q M A K []) :
    sFV Q M A K:=by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩:=exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def checkNodeAV (Q:Nat) (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)) (inpw:List W)
    (A:List ℕ):Bool:=
  let Pz:=mkPairs M Tz (List.range NM)
  Nat.beq (Nat.land M gMF) M &&
  Nat.beq Tz (Nat.land Q M) && !Nat.beq Tz 0 && !Nat.beq Tz M &&
  Nat.beq Uz (Nat.xor M Tz) &&
  Nat.beq mQ (2 ^ Pz.length - 1) &&
  Nat.beq Gz (pkG Lz.length) &&
  Nat.beq Iz (packedBInit K Lz) &&
  Nat.ble K 15 &&
  Lz.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M Pz Lz) &&
  A.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {inpw:List W}
    {A req:List ℕ}
    (hchk:checkNodeAV Q M Tz Uz mQ Gz Iz K Lz inpw A = true)
    (hL:∀ p ∈ Lz, sFV Q p.1 A (p.2 - 1))
    (hRoots:((inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ Gz Iz K l)).map
      (fun l => (⟨0, Nat.sub Iz (sumC l), l⟩:St))).all
      (fun (s:St) => !noptF M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    rFV Q M A K req:=by
  unfold checkNodeAV at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩:=hchk
  have ht0:Tz ≠ 0:=fun he => by simp [he] at ht0_b
  have ht1:Tz ≠ M:=fun he => by simp [he] at ht1_b
  let Pz:=mkPairs M Tz (List.range NM)
  have hpairs:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false:=valid_mkPairs M Tz (List.range NM)
  have hL_props:∀ p ∈ Lz, p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avMA p.1 A):=by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩:=hL_chk p hp
    have htp_eq:Tz &&& p.1 = Q &&& p.1:=by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd:∀ p ∈ Lz, 1 ≤ p.2 ∧ p.2 ≤ 16 + K:=by
    intro p hp
    have hc:=hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l:=inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
  have hl_nd:(l.map W.tt).Nodup:=by
    have hsubl:(l.map W.tt).Sublist (inpw.map W.tt):=List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l:∀ w ∈ l, WWF M Pz Lz w:=fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs:(l.map W.tt).toFinset = S:=by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av:=hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩:=List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor':livePor (bopM M) (uopM M) Tz 0 zs (l.map W.tt).toFinset:=hl_fs ▸ hpor
  have htr':=livePor_to_trace hpor'
  have hcard_l:l.length ≤ K + 1:=by
    have:=liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi:=packedBInit_props K Lz (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have:=(hL_bnd p hp).2; omega⟩)
  have hsc:=sumC_props hwf_l (by omega)
  have hsub_bi:=laneVal_sub_packed Lz.length (packedBInit K Lz) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem:Lz.getD idx (0, 0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have:=hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have:=(hsc.2 idx hidx).2; omega)
  have hinv_l:LaneInv (fun M' => avMA M' A) Lz K (Iz - sumC l) l:=by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem:Lz.getD idx (0, 0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp:=hL_props _ hmem
    have hlb:=hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl:=(hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (Lz.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm:w.tt &&& (Lz.getD idx (0, 0)).1 = u &&& (Lz.getD idx (0, 0)).1:=by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0:u &&& (Lz.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1:u &&& (Lz.getD idx (0, 0)).1 = (Lz.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l:(Iz - sumC l) &&& Gz = Gz:=by
    rw [hguard]
    exact laneInv_guard (avF:=fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne:l.isEmpty = false:=by
    cases hl:l
    · exfalso
      have h1:=ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos:0 < Pz.length:=by
        have hpos:∃ b < NM, M.testBit b = true ∧ Tz.testBit b = true:=by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg:∃ b < NM, M.testBit b = true ∧ Tz.testBit b = false:=by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · have htb:Tz.testBit b = true:=by
                cases h:Tz.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩:=hpos
        obtain ⟨q, hq1, hq2, hq3⟩:=hneg
        have hmem:(p, q) ∈ Pz:=by
          simp only [Pz, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow:1 < 2 ^ Pz.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok:okRoot mQ Gz Iz K l = true:=by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen:Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l:reqIn M req l = true:=by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS:=hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root:l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ Gz Iz K l):=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1:=noptF_complete (avF:=fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (Iz - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2:=List.all_eq_true.mp hRoots ⟨0, Nat.sub Iz (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M Tz Uz mQ Gz K 0 (Iz - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem filter_reqIn_nilV (M:ℕ) (p:List W → Bool) (L:List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p:=by
  have h:(fun l => reqIn M [] l && p l) = p:=by
    funext l; simp [reqIn]
  rw [h]
theorem prove_submatAV {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {inpw:List W}
    {A:List ℕ}
    (hchk:checkNodeAV Q M Tz Uz mQ Gz Iz K Lz inpw A = true)
    (hL:∀ p ∈ Lz, sFV Q p.1 A (p.2 - 1))
    (hRoots:((inpw.sublists.filter (okRoot mQ Gz Iz K)).map
      (fun l => (⟨0, Nat.sub Iz (sumC l), l⟩:St))).all
      (fun (s:St) => !noptF M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    sFV Q M A K:=by
  refine subRefuteFrom_of_rootFreeV (prove_rootFreeV (req:=[]) hchk hL ?_)
  rw [filter_reqIn_nilV]; exact hRoots
def checkNodeSV (Q:Nat) (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)):Bool:=
  let Pz:=mkPairs M Tz (List.range NM)
  Nat.beq (Nat.land M gMF) M &&
  Nat.beq Tz (Nat.land Q M) && !Nat.beq Tz 0 && !Nat.beq Tz M &&
  Nat.beq Uz (Nat.xor M Tz) &&
  Nat.beq mQ (2 ^ Pz.length - 1) &&
  Nat.beq Gz (pkG Lz.length) &&
  Nat.beq Iz (packedBInit K Lz) &&
  Nat.ble K 15 &&
  Lz.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)) (inpw:List W)
    (A:List ℕ) :
    checkNodeAV Q M Tz Uz mQ Gz Iz K Lz inpw A =
      (checkNodeSV Q M Tz Uz mQ Gz Iz K Lz &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M Tz (List.range NM)) Lz) &&
      A.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)):=rfl
theorem checkNodeA_mkV {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {A:List ℕ}
    (h:checkNodeSV Q M Tz Uz mQ Gz Iz K Lz = true) :
    checkNodeAV Q M Tz Uz mQ Gz Iz K Lz (mkInpwA M Tz Lz A) A = true:=by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩:=mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M Tz Lz A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0:Nat.beq (Nat.land x M) 0
    · cases h1:Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩:=mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem ePV {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {A:List ℕ}
    (hchk:checkNodeSV Q M Tz Uz mQ Gz Iz K Lz = true)
    (hL:∀ p ∈ Lz, sFV Q p.1 A (p.2 - 1))
    (hRoots:(((mkInpwA M Tz Lz A).sublists.filter (okRoot mQ Gz Iz K)).map
      (fun l => (⟨0, Nat.sub Iz (sumC l), l⟩:St))).all
      (fun (s:St) => !noptF M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    sFV Q M A K:=
  prove_submatAV (checkNodeA_mkV hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125467__k15_aux
namespace PEqualNP.Outside.V_meta_125467__k15_aux
abbrev V (M T:Nat) (A:List Nat) (k:Nat):=
 ¬build (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool:=
 let f:=permGateWord (unpackSw code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=permGateWord_build (unpackSw code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop:=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤14 →
 ¬liveTrace (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vkill (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (14≤k+(U.toFinset.filter (fun w=>isFlatOn m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vkill d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vkill,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
 obtain ⟨⟨⟨sub,h0⟩,h1⟩,len⟩:=h
 intro y zs hy hl tr
 have eq:y &&& m=Y j &&& m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (Ext d),sub]
 have hinv:∀ w ∈ U.toFinset, inAvailM m (avMA m U) (w &&& m):=by
   intro w hw
   by_cases e:w &&& m=0
   · exact Or.inl e
   by_cases e':w &&& m=m
   · exact Or.inr (Or.inl e')
   exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
     ⟨w,List.mem_toFinset.mp hw,rfl⟩),e,e'⟩))
 obtain ⟨n,hn,hb⟩:=liveTrace_proj_submat sub (by rw [eq];exact h0) (by rw [eq];exact h1) zs _ _ tr hinv
 rw [eq] at hb
 exact l (build_mono hb (by omega))
lemma extension (a d:Nat) (U:List Nat) (f:Nat → Nat)
    (sub:gMF &&& Ext d=gMF)
    (ok:(inpA a).all (fun w=> f (w &&& gMF) &&& gMF == w &&& gMF)=true)
    (eq: (avMA gMF (inpA a)).image f=U.toFinset)
    (all:∀j∈List.range (2^d),Cut d j U):root a:=by
 intro zs S hl hS req tr
 have es:S = avMA gMF (inpA a):=by
   apply Finset.Subset.antisymm hS
   intro x hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx
   exact req w hw
 have hok:∀x∈S,f x &&& gMF=x:=by
   intro x hx
   have hu:=hS hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hu
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hu
   exact beq_iff_eq.mp (List.all_eq_true.mp ok w hw)
 obtain ⟨y,vs,hy,hv,ht⟩:=ext_trace sub zs S f (livePor_to_trace tr) hok
 have et:gTF &&& gMF=gTF:=by decide +kernel
 rw [et] at hy
 obtain ⟨j,hj,e⟩:=ext_range d y hy
 rw [es,eq] at ht
 exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
end PEqualNP.Outside.V_meta_125467__k15_aux
namespace PEqualNP.Outside.V_meta_125467__k15_aux
abbrev CellC:= Nat × Nat × Nat
def chkC (d:Nat) (U:List Nat) (b:CellC):Bool:=
 (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
 decide (14≤b.2.2+(U.toFinset.filter (fun w=>isFlatOn b.1 w=true)).card)
lemma trC (i:Nat) {M T M' T' k} {A A'} (h:V M' T' A' k) (e:vt i M M' T T' A A'=true):
 V M T A k:=vtr i e h
abbrev CB (d : Nat) (u : List Nat) (m v : Nat) :=
  ∀ j : Nat, Y j &&& m = v → Cut d j u

theorem clf {d m v k : Nat} {u : List Nat} (p : V m v u k)
    (ck : chkC d u (m,v,k) = true := by decide +kernel) : CB d u m v := by
  intro j eq
  apply vcut (m := m) (k := k)
  · unfold vkill
    rw [eq]
    exact ck
  · rw [eq]
    exact p

theorem cubeWeaken {d m v p w : Nat} {u : List Nat} (h : CB d u p w)
    (sub : m &&& p = p) (val : v &&& p = w) : CB d u m v := by
  intro j eq
  apply h
  calc
    Y j &&& p = Y j &&& (m &&& p) := congrArg (Nat.land (Y j)) sub.symm
    _ = (Y j &&& m) &&& p := (Nat.and_assoc ..).symm
    _ = w := by rw [eq,val]

theorem oneBit (x i : Nat) : x &&& 2^i = if x.testBit i then 2^i else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases e : i = j
  · subst j
    cases h : x.testBit i <;> simp [h, Nat.testBit_and]
  · have off := Nat.testBit_two_pow_of_ne (n := i) (m := j) e
    cases h : x.testBit i <;> simp [Nat.testBit_and,off]

theorem cj (b m v : Nat) {d p q s w : Nat} {u : List Nat}
    (l : CB d u p q) (r : CB d u s w)
    (h0 : (m ||| 2^b) &&& p = p := by decide +kernel)
    (v0 : v &&& p = q := by decide +kernel)
    (h1 : (m ||| 2^b) &&& s = s := by decide +kernel)
    (v1 : (v ||| 2^b) &&& s = w := by decide +kernel) : CB d u m v := by
  intro j eq
  cases h : (Y j).testBit b
  · apply cubeWeaken l h0 v0 j
    simp only [Nat.and_or_distrib_left, eq, oneBit, h, Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
  · apply cubeWeaken r h1 v1 j
    simp only [Nat.and_or_distrib_left, eq, oneBit, h, ↓reduceIte]

theorem cubeDone {d : Nat} {u : List Nat} (h : CB d u gMF gTF) :
    ∀ j ∈ List.range (2^d), Cut d j u := by
  intro j _
  apply h
  rw [hCELL_def,Nat.and_two_pow_sub_one_eq_mod]
  unfold Y gTF NM
  omega

theorem cv (c : Nat) {m t n v k : Nat} {a s : List Nat} (p : V n v s k)
    (h : vt c m n t v a s = true := by decide +kernel) : V m t a k := trC c p h

theorem lk (m t : Nat) (a : List Nat) (k q g i : Nat) (l : List (Nat × Nat))
    (p : ∀ x ∈ l, sFV t x.1 a (x.2-1))
    (h : checkNodeSV t m t (m ^^^ t) q g i k l = true := by decide +kernel)
    (v : (((mkInpwA m t l a).sublists.filter (okRoot q g i k)).map
        (fun z => (⟨0, Nat.sub i (sumC z), z⟩ : St))).all
        (fun (z : St) => !noptF m t (m ^^^ t) q g k z.ls z.pz z.ws) = true := by decide +kernel) :
    sFV t m a k := ePV h p v


theorem lk0 (m t : Nat) (a : List Nat) (k q : Nat)
    (h : checkNodeSV t m t (m ^^^ t) q 0 0 k [] = true := by decide +kernel)
    (v : (((mkInpwA m t [] a).sublists.filter (okRoot q 0 0 k)).map
        (fun z => (⟨0, Nat.sub 0 (sumC z), z⟩ : St))).all
        (fun (z : St) => !noptF m t (m ^^^ t) q 0 k z.ls z.pz z.ws) = true := by decide +kernel) :
    sFV t m a k := ePV h Nz v


theorem expand_refute (cell Tz Uz mQ Gz k:ℕ) (L:List St)
    (h1:L.all (fun s => !isGoalW Tz s.ws) = true)
    (h2:(L.flatMap (kidsL cell mQ Gz (k + 2))).all
      (fun (s:St) => !noptF cell Tz Uz mQ Gz (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s:St) => !noptF cell Tz Uz mQ Gz (k + 3) s.ls s.pz s.ws) = true:=by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell Tz mQ Gz (k + 2) (noptF cell Tz Uz mQ Gz (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng:isGoalW Tz s.ws = false:=by (have carried := List.all_eq_true.mp h1 s hs; simp at carried ⊢; exact carried)
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h:(kidsL cell mQ Gz (k + 2) s).any (fun c => noptF cell Tz Uz mQ Gz (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩:=List.any_eq_true.mp h
    have hm:c ∈ L.flatMap (kidsL cell mQ Gz (k + 2)):=List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have:=List.all_eq_true.mp h2 c hm
    simp [hnc] at this
def starts (m t q g i k : Nat) (l : List (Nat × Nat)) (a : List Nat) : List St :=
  ((mkInpwA m t l a).sublists.filter (okRoot q g i k)).map (fun z => (⟨0, Nat.sub i (sumC z), z⟩ : St))
inductive Op where
  | x
  | l (n : Nat)
  | r (n : Nat)
inductive SP where
  | t
  | s (n : Nat) (l r : SP)
  | e (p : SP)
def walk (m t q g : Nat) : List Op → Nat → List St → Bool
  | [], k, xs => xs.all (fun (z : St) => !noptF m t (m ^^^ t) q g k z.ls z.pz z.ws)
  | .l n :: r, k, xs => walk m t q g r k (xs.take n)
  | .r n :: r, k, xs => walk m t q g r k (xs.drop n)
  | .x :: r, k + 3, xs =>
    xs.all (fun s => !isGoalW t s.ws) && walk m t q g r (k + 2) (xs.flatMap (kidsL m q g (k + 2)))
  | .x :: _, _, _ => false
def paths : SP → List (List Op)
  | .t => [[]]
  | .s n l r => (paths l).map (fun p => .l n :: p) ++ (paths r).map (fun p => .r n :: p)
  | .e p => (paths p).map (fun p => .x :: p)
theorem paths_ne (p : SP) : ∃ c, c ∈ paths p := by
  induction p with
  | t => exact ⟨[], by simp [paths]⟩
  | s n l r hl _ => obtain ⟨c, hc⟩ := hl; exact ⟨.l n :: c, by simp [paths, hc]⟩
  | e p ih => obtain ⟨c, hc⟩ := ih; exact ⟨.x :: c, by simp [paths, hc]⟩
theorem walkSound (m t q g : Nat) (p : SP) (k : Nat) (xs : List St)
    (h : ∀ c ∈ paths p, walk m t q g c k xs = true) :
    xs.all (fun (z : St) => !noptF m t (m ^^^ t) q g k z.ls z.pz z.ws) = true := by
  induction p generalizing k xs with
  | t => exact h [] (by simp [paths])
  | s n l r hl hr =>
    have a := hl k (xs.take n) (fun c hc => by
      have u := h (.l n :: c) (by simp [paths, hc])
      simpa only [walk] using u)
    have b := hr k (xs.drop n) (fun c hc => by
      have u := h (.r n :: c) (by simp [paths, hc])
      simpa only [walk] using u)
    rw [← List.take_append_drop n xs, List.all_append, a, b]
    rfl
  | e p ih =>
    obtain ⟨c0, hc0⟩ := paths_ne p
    match k with
    | 0 | 1 | 2 =>
      have u := h (.x :: c0) (by simp [paths, hc0])
      simp [walk] at u
    | k + 3 =>
      have u0 := h (.x :: c0) (by simp [paths, hc0])
      simp only [walk, Bool.and_eq_true] at u0
      refine expand_refute m t (m ^^^ t) q g k xs u0.1 (ih (k + 2) _ (fun c hc => ?_))
      have u := h (.x :: c) (by simp [paths, hc])
      simp only [walk, Bool.and_eq_true] at u
      exact u.2
theorem lkS (m t : Nat) (a : List Nat) (k q g i : Nat) (l : List (Nat × Nat))
    (p : ∀ x ∈ l, sFV t x.1 a (x.2-1)) (plan : SP) {w : List Op → Bool}
    (v : ∀ c ∈ paths plan, w c = true)
    (hw : ∀ c, w c = walk m t q g c k (starts m t q g i k l a) := by intro _; rfl)
    (h : checkNodeSV t m t (m ^^^ t) q g i k l = true := by decide +kernel) :
    sFV t m a k :=
  ePV h p (walkSound m t q g plan k _ (fun c hc => (hw c) ▸ v c hc))
abbrev s4:List Nat:=[170,3840,8716,17456,35008,61440]
abbrev s5:List Nat:=[42,448,1164,2352,3584]
abbrev s6:List Nat:=[56,448,1170,2340,3584]
abbrev s3:List Nat:=[42,140,304,448]
abbrev s8:List Nat:=[56,448,3584,9362,18724,28672]
abbrev s7:List Nat:=[240,546,1092,2184,3840]
abbrev sg:List Nat:=[1066,2496,8332,16688,36352,61440]
abbrev sh:List Nat:=[1162,2352,8236,16832,36352,61440]
abbrev si:List Nat:=[240,3840,8738,17476,34952,61440]
abbrev s9:List Nat:=[140,304,1066,2496,3584]
abbrev sc:List Nat:=[146,292,1080,2496,3584]
abbrev sd:List Nat:=[44,448,1162,2352,3584]
abbrev so:List Nat:=[170,3840,61440,139788,279600,559296,983040]
abbrev sj:List Nat:=[138,304,1068,2496,3584]
abbrev sk:List Nat:=[172,522,1072,2240,3840]
abbrev sp:List Nat:=[1164,2352,8234,16832,36352,61440]
abbrev sq:List Nat:=[1170,2340,4152,8640,19968,28672]
abbrev se:List Nat:=[44,138,304,448]
abbrev sr:List Nat:=[44,448,3584,9354,18736,28672]
abbrev ss:List Nat:=[28,224,1792,4682,9360,14336]
abbrev sl:List Nat:=[56,73,146,292,448]
abbrev su:List Nat:=[56,448,585,1170,2340,3584]
abbrev sv:List Nat:=[170,524,1072,2240,3840]
abbrev sw:List Nat:=[172,266,560,1216,1792]
abbrev sC:List Nat:=[37002,74032,151040,263212,526784,1077248,2326528,3932160]
abbrev sx:List Nat:=[76,176,554,1216,1792]
abbrev sD:List Nat:=[172,3840,61440,983040,2236938,4473904,8947904,15728640]
abbrev sf:List Nat:=[10,44,48]
abbrev sE:List Nat:=[682,31744,67596,135216,270528,541440,1015808]
abbrev sF:List Nat:=[8738,17476,34952,131312,265984,585728,983040]
abbrev sG:List Nat:=[992,31744,67650,135300,270600,541200,1015808]
abbrev sH:List Nat:=[172,3840,61440,139786,279600,559296,983040]
abbrev sI:List Nat:=[240,3840,61440,139810,279620,559240,983040]
abbrev sJ:List Nat:=[568,1472,30720,69778,139556,280064,491520]
abbrev sK:List Nat:=[568,1472,30720,37010,74020,148992,229376]
abbrev sL:List Nat:=[585,1170,30720,36892,73952,149248,229376]
abbrev sM:List Nat:=[2104,4544,9728,17042,34084,79872,114688]
abbrev sN:List Nat:=[428,7680,8714,17456,35008,69888,122880]
abbrev sy:List Nat:=[10,48,172,192]
abbrev sB:List Nat:=[21,70,152,224]
abbrev sO:List Nat:=[85,896,7168,9350,18712,37472,57344]
abbrev sP:List Nat:=[92,896,7168,9353,18706,37472,57344]
abbrev sQ:List Nat:=[1068,2496,8330,16688,36352,61440]
abbrev sR:List Nat:=[1170,2340,8248,16832,36352,61440]
abbrev sn:List Nat:=[18,36,56]
abbrev sS:List Nat:=[1080,2496,4242,8484,19968,28672]
abbrev sT:List Nat:=[172,3840,8714,17456,35008,61440]
abbrev sU:List Nat:=[184,3840,8722,17444,35008,61440]
abbrev sV:List Nat:=[170,3840,4620,9264,18624,28672]
abbrev sW:List Nat:=[533,1248,4166,8344,18176,30720]
abbrev sX:List Nat:=[546,1092,2184,8432,20224,28672]
abbrev sY:List Nat:=[556,1472,4234,8496,17920,30720]
abbrev sZ:List Nat:=[568,1472,4242,8484,17920,30720]
abbrev x9:Nat:=0x800401f0ed4f
abbrev x8:Nat:=17212435791
abbrev xd:Nat:=0xa40fffffffff
abbrev xf:Nat:=0x800fffffffff
abbrev xq:Nat:=0xa00fffffffff
abbrev xv:Nat:=356516645306367
abbrev xm:Nat:=4415258946895
abbrev xr:Nat:=35201584524623
abbrev xw:Nat:=0x805fffffffff
abbrev xx:Nat:=0x8c0fffffffff
abbrev xy:Nat:=356379206352895
abbrev xc:Nat:=68719476735
abbrev xB:Nat:=0xa00401f0ed4f
abbrev xC:Nat:=0x801fffffffff
abbrev xg:Nat:=70403649308704
abbrev xN:Nat:=0x8c8fffffffff
abbrev xO:Nat:=0xa44fffffffff
abbrev xj:Nat:=35201824654352
abbrev xU:Nat:=0x825fffffffff
abbrev xn:Nat:=17600912327176
abbrev xh:Nat:=137438957504
abbrev xW:Nat:=0x801401f0ed4f
abbrev xX:Nat:=0x804401f0ed4f
abbrev xY:Nat:=0x804fffffffff
abbrev xZ:Nat:=0x840401f0ed4f
abbrev xe:Nat:=68719476799
abbrev xk:Nat:=274878164992
abbrev xP:Nat:=292090342735
abbrev x13:Nat:=0xa01fffffffff
abbrev x14:Nat:=0xa42fffffffff
abbrev x15:Nat:=286010462175231
abbrev xo:Nat:=549772328960
abbrev xt:Nat:=1100568592384
abbrev xu:Nat:=8800456163588
abbrev xQ:Nat:=0x7fffffffffffffff
abbrev xl:Nat:=34905131040
abbrev x18:Nat:=0x80cfffffffff
abbrev x19:Nat:=0xa25fffffffff
abbrev x1a:Nat:=0xa40401f0ed4f
abbrev x1b:Nat:=0xa50fffffffff
abbrev x1c:Nat:=0xb00fffffffff
abbrev x1d:Nat:=365312738328575
abbrev xp:Nat:=34359738367
abbrev xV:Nat:=85931912527
abbrev xz:Nat:=2266668990464
abbrev xA:Nat:=4400228081794
abbrev xR:Nat:=0xffffffffffffff
abbrev x10:Nat:=0xffffffffffffffff
abbrev x1h:Nat:=0x805401f0ed4f
abbrev x1i:Nat:=0x848401f0ed4f
abbrev x1j:Nat:=0x880401f0ed4f
abbrev x1k:Nat:=0x88cfffffffff
abbrev x1l:Nat:=0x905fffffffff
abbrev x1m:Nat:=0xa01401f0ed4f
abbrev x1n:Nat:=0xa46fffffffff
abbrev x1o:Nat:=0xb08fffffffff
abbrev xD:Nat:=2200114040897
abbrev xE:Nat:=4399137296449
abbrev x1e:Nat:=566968249679
abbrev xi:Nat:=1048575
abbrev xS:Nat:=1167157362688
abbrev xT:Nat:=8798274592898
abbrev x1s:Nat:=0x808401f0ed4f
abbrev x1t:Nat:=0x822fffffffff
abbrev x1u:Nat:=0x840fffffffff
abbrev x1v:Nat:=0x880fffffffff
abbrev x1w:Nat:=0x8acfffffffff
abbrev x1x:Nat:=0x8c1fffffffff
abbrev x1y:Nat:=0x8c9fffffffff
abbrev xF:Nat:=17452565520
abbrev x1z:Nat:=0xa41fffffffff
abbrev x1A:Nat:=0xa65fffffffff
abbrev x1B:Nat:=0xa70fffffffff
abbrev x1C:Nat:=285890235657551
abbrev x1D:Nat:=285941742698495
abbrev x1E:Nat:=357066401120255
abbrev x1F:Nat:=365862494142463
abbrev x1G:Nat:=365999933095935
abbrev xG:Nat:=67645734912
abbrev x11:Nat:=17596549185796
abbrev x1H:Nat:=35270304001359
abbrev x1I:Nat:=39599631035727
abbrev x1J:Nat:=70385956613455
abbrev x1K:Nat:=(packWord64 0x7ffffffff 0xffffffffffffffff)
abbrev xH:Nat:=1056964608
abbrev xI:Nat:=1090785345
abbrev xJ:Nat:=2181570690
abbrev xK:Nat:=4363141380
abbrev xL:Nat:=8726282760
abbrev x1L:Nat:=2216235691343
abbrev x1M:Nat:=4552697900367
abbrev x1N:Nat:=223370865999
abbrev x12:Nat:=550812778496
abbrev x1T:Nat:=0x802401f0ed4f
abbrev x1U:Nat:=0x844401f0ed4f
abbrev x1V:Nat:=0x862fffffffff
abbrev x1W:Nat:=0x8c8401f0ed4f
abbrev x1X:Nat:=0xa11fffffffff
abbrev x1Y:Nat:=0xa44401f0ed4f
abbrev x1Z:Nat:=0xa61fffffffff
abbrev x20:Nat:=281560908623183
abbrev x21:Nat:=286096394087759
abbrev x22:Nat:=365175299375103
abbrev x16:Nat:=2233928386592
abbrev x23:Nat:=(packWord64 0x10414518620 0x724828930a34b38c)
abbrev x24:Nat:=(packWord64 0x30840960470 0x6987a02a83b45bc1)
abbrev x1f:Nat:=35193098371592
abbrev x25:Nat:=35339023478095
abbrev x26:Nat:=36369815629135
abbrev x27:Nat:=39874508942671
abbrev x28:Nat:=70454676090191
abbrev x29:Nat:=83580096146767
abbrev x2a:Nat:=83648815623503
abbrev x2b:Nat:=(packWord64 0x910830640 0x4907982a85b43bc1)
abbrev x1O:Nat:=0xfffffffffffffff
abbrev x2c:Nat:=2491113598287
abbrev x2d:Nat:=3040869412175
abbrev x2e:Nat:=4483978423631
abbrev x2f:Nat:=8813305457999
abbrev x2g:Nat:=(packWord64 0x10218320 0x42452c63073883c9)
abbrev x2h:Nat:=(packWord64 0x1851c620 0x72482c930a34b3cc)
abbrev x2m:Nat:=(packWord64 (packWord64 0x70460c800f0ce2 0x5048b4ca54c90594) 0xd9c9a83ac2b44bc1)
abbrev xM:Nat:=16515072
abbrev x1p:Nat:=0xffffffffffff
abbrev x1P:Nat:=0x1851c62072482c9
abbrev x2i:Nat:=154651389263
abbrev x1g:Nat:=274894422016
abbrev x2j:Nat:=360809819471
abbrev x2k:Nat:=704407203151
abbrev x2l:Nat:=841846156623
abbrev x1Q:Nat:=0x3fffffffffffff
abbrev x1q:Nat:=1099528404992
abbrev x17:Nat:=4294967295
abbrev x1r:Nat:=4398046511103
abbrev x2n:Nat:=0x601401f0ed4f
abbrev x2o:Nat:=0x80c401f0ed4f
abbrev x2p:Nat:=0x820fffffffff
abbrev x2q:Nat:=0x823fffffffff
abbrev x2r:Nat:=0x826fffffffff
abbrev x2s:Nat:=0x82afffffffff
abbrev x2t:Nat:=0x841401f0ed4f
abbrev x2u:Nat:=0x841fffffffff
abbrev x2v:Nat:=0x842401f0ed4f
abbrev x2w:Nat:=0x861fffffffff
abbrev x2x:Nat:=0x865fffffffff
abbrev x2y:Nat:=0x900401f0ed4f
abbrev x2z:Nat:=0x925fffffffff
abbrev x2A:Nat:=0xa04401f0ed4f
abbrev x2B:Nat:=0xa05401f0ed4f
abbrev x2C:Nat:=0xa43fffffffff
abbrev x2D:Nat:=0xa49401f0ed4f
abbrev x2E:Nat:=0xa4efffffffff
abbrev x2F:Nat:=0xa51fffffffff
abbrev x2G:Nat:=0xa62fffffffff
abbrev x2H:Nat:=0xa63fffffffff
abbrev x1R:Nat:=0xa65000013013
abbrev x2I:Nat:=0xb00401f0ed4f
abbrev x2J:Nat:=0xb03401f0ed4f
abbrev x2K:Nat:=0xb09fffffffff
abbrev x2L:Nat:=281492189146447
abbrev x2M:Nat:=281543696187391
abbrev x2N:Nat:=285958955134287
abbrev x2O:Nat:=351929652800847
abbrev x2P:Nat:=352118598795263
abbrev x2Q:Nat:=356258979835215
abbrev x2R:Nat:=356327699311951
abbrev x2S:Nat:=360777252863999
abbrev x2T:Nat:=365261231287631
abbrev x2U:Nat:=365725055188991
abbrev x1S:Nat:=562949953421311
abbrev x2V:Nat:=(packWord64 (packWord64 0xa0 0x4b10c30434640890) 0x9982a43a85b47bc1)
abbrev x2W:Nat:=(packWord64 (packWord64 0xa0 0x4b10c30634740890) 0x9985a42a83b44bc1)
abbrev x2X:Nat:=(packWord64 0x431021441851c630 0x73883c940a48b4cc)
theorem fd:sFV 2672 4095 s6 7:=lk0 4095 2672 s6 7 xp
theorem fI:sFV 1904 4095 s6 7:=lk0 4095 1904 s6 7 xc
theorem fs:sFV 23008 65535 si 9:=lk 65535 23008 si 9 xQ 133152 137313 [(30583,8),(48059,8),(56797,8)] (bc (cv x23 fd) (bc (cv (packWord64 0xc31041451c 0x620a20b3073483c9) fd) (bc (cv (packWord64 0x820c31041851c620 0x72882c930a38b3cc) fI) Nz)))
theorem fe:sFV 344 511 s3 5:=lk0 511 344 s3 5 xi
abbrev fX_l:List (Nat×Nat):=[(4095,8),(28891,6),(29037,6),(46619,6)]
def fX_w(c:List Op):Bool:=walk 65535 55920 x10 8521760 c 9 (starts 65535 55920 x10 8521760 9320673 9 fX_l sR)
theorem fX_0:fX_w [.x,.l 3]=true:=by decide +kernel
theorem fX_1:fX_w [.x,.r 3,.l 9]=true:=by decide +kernel
theorem fX_2:fX_w [.x,.r 3,.r 9,.l 11]=true:=by decide +kernel
theorem fX_3:fX_w [.x,.r 3,.r 9,.r 11]=true:=by decide +kernel
theorem fX:sFV 55920 65535 sR 9:=lkS 65535 55920 sR 9 x10 8521760 9320673 fX_l (bc (cv 0 fd) (bc (cv 0xc31041851c6307348389 fe) (bc (cv (packWord64 0x820c314 0x4185206307348389) fe) (bc (cv 0xc31042452863073483c9 fe) Nz)))) (.e (.s 3 .t (.s 9 .t (.s 11 .t .t)))) (bc fX_0 (bc fX_1 (bc fX_2 (bc fX_3 Nz))))
abbrev f1F_l:List (Nat×Nat):=[(4095,8),(28879,6),(47667,6)]
def f1F_w(c:List Op):Bool:=walk 65535 55144 xQ 133152 c 9 (starts 65535 55144 xQ 133152 145633 9 f1F_l sp)
theorem f1F_0:f1F_w [.x,.l 8]=true:=by decide +kernel
theorem f1F_1:f1F_w [.x,.r 8,.l 9]=true:=by decide +kernel
theorem f1F_2:f1F_w [.x,.r 8,.r 9]=true:=by decide +kernel
theorem f1F:sFV 55144 65535 sp 9:=lkS 65535 55144 sp 9 xQ 133152 145633 f1F_l (bc (cv 1141383301 fI) (bc (cv 0x431851c6307348389 fe) (bc (cv (packWord64 0x4310214 0x42452c63073483c9) fe) Nz))) (.e (.s 8 .t (.s 9 .t .t))) (bc f1F_0 (bc f1F_1 (bc f1F_2 Nz)))
theorem fz:sFV 1424 4095 s7 6:=lk0 4095 1424 s7 6 x17
theorem fY:sFV 3432 4095 sk 6:=lk0 4095 3432 sk 6 xc
abbrev f1G_l:List (Nat×Nat):=[(65535,10),(1013623,10),(1031099,10),(1039837,10),(65295,7),(461755,7),(749687,7)]
def f1G_w(c:List Op):Bool:=walk xi 874976 (packWord64 0xfffffffff 0xffffffffffffffff) x16 c 11 (starts xi 874976 (packWord64 0xfffffffff 0xffffffffffffffff) x16 2513168636001 11 f1G_l sF)
theorem f1G_0:f1G_w [.x,.l 1,.x,.l 6]=true:=by decide +kernel
theorem f1G_1:f1G_w [.x,.l 1,.x,.r 6,.l 8]=true:=by decide +kernel
theorem f1G_2:f1G_w [.x,.l 1,.x,.r 6,.r 8]=true:=by decide +kernel
theorem f1G_3:f1G_w [.x,.r 1,.l 1,.x,.l 6]=true:=by decide +kernel
theorem f1G_4:f1G_w [.x,.r 1,.l 1,.x,.r 6,.l 7]=true:=by decide +kernel
theorem f1G_5:f1G_w [.x,.r 1,.l 1,.x,.r 6,.r 7,.l 5]=true:=by decide +kernel
theorem f1G_6:f1G_w [.x,.r 1,.l 1,.x,.r 6,.r 7,.r 5]=true:=by decide +kernel
theorem f1G_7:f1G_w [.x,.r 1,.r 1,.l 1,.x,.l 10]=true:=by decide +kernel
theorem f1G_8:f1G_w [.x,.r 1,.r 1,.l 1,.x,.r 10]=true:=by decide +kernel
theorem f1G_9:f1G_w [.x,.r 1,.r 1,.r 1,.l 1,.x,.l 14]=true:=by decide +kernel
theorem f1G_10:f1G_w [.x,.r 1,.r 1,.r 1,.l 1,.x,.r 14]=true:=by decide +kernel
theorem f1G_11:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.l 1,.x,.l 15]=true:=by decide +kernel
theorem f1G_12:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.l 1,.x,.r 15]=true:=by decide +kernel
theorem f1G_13:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.r 1,.l 1]=true:=by decide +kernel
theorem f1G_14:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.l 1]=true:=by decide +kernel
theorem f1G_15:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.l 1,.x,.l 14]=true:=by decide +kernel
theorem f1G_16:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.l 1,.x,.r 14]=true:=by decide +kernel
theorem f1G_17:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.l 1]=true:=by decide +kernel
theorem f1G_18:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.l 1]=true:=by decide +kernel
theorem f1G_19:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.l 1]=true:=by decide +kernel
theorem f1G_20:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.l 1]=true:=by decide +kernel
theorem f1G_21:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.l 1,.x,.l 8]=true:=by decide +kernel
theorem f1G_22:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.l 1,.x,.r 8]=true:=by decide +kernel
theorem f1G_23:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.l 1]=true:=by decide +kernel
theorem f1G_24:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.l 1,.x,.l 8]=true:=by decide +kernel
theorem f1G_25:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.l 1,.x,.r 8]=true:=by decide +kernel
theorem f1G_26:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.l 1]=true:=by decide +kernel
theorem f1G_27:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.l 2]=true:=by decide +kernel
theorem f1G_28:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 2,.l 2]=true:=by decide +kernel
theorem f1G_29:f1G_w [.x,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 2,.r 2]=true:=by decide +kernel
theorem f1G:sFV 874976 xi sF 11:=lkS xi 874976 sF 11 (packWord64 0xfffffffff 0xffffffffffffffff) x16 2513168636001 f1G_l (bc (cv 0 fs) (bc (cv (packWord64 (packWord64 0x1041451 0x8620724828930a34) 0xb38c40d44e48f4d0) fX) (bc (cv (packWord64 (packWord64 0xc31041 0x451c620a20b30734) 0x83c940d44e4904cf) fX) (bc (cv (packWord64 (packWord64 0xc50c21841 0xc62072882c930a38) 0xb3cc40d44e48f4d0) f1F) (bc (cv (packWord64 0x20524628 0x72c830934a38b3cc) fz) (bc (cv (packWord64 0xc50c314 0x41c62cb40744848c) fY) (bc (cv (packWord64 0x8514418630 0x934a38b4074484cc) fY) Nz))))))) (.e (.s 1 (.e (.s 6 .t (.s 8 .t .t))) (.s 1 (.e (.s 6 .t (.s 7 .t (.s 5 .t .t)))) (.s 1 (.e (.s 10 .t .t)) (.s 1 (.e (.s 14 .t .t)) (.s 1 (.e (.s 15 .t .t)) (.s 1 .t (.s 1 .t (.s 1 (.e (.s 14 .t .t)) (.s 1 .t (.s 1 .t (.s 1 .t (.s 1 .t (.s 1 (.e (.s 8 .t .t)) (.s 1 .t (.s 1 (.e (.s 8 .t .t)) (.s 1 .t (.s 2 .t (.s 2 .t .t))))))))))))))))))) (bc f1G_0 (bc f1G_1 (bc f1G_2 (bc f1G_3 (bc f1G_4 (bc f1G_5 (bc f1G_6 (bc f1G_7 (bc f1G_8 (bc f1G_9 (bc f1G_10 (bc f1G_11 (bc f1G_12 (bc f1G_13 (bc f1G_14 (bc f1G_15 (bc f1G_16 (bc f1G_17 (bc f1G_18 (bc f1G_19 (bc f1G_20 (bc f1G_21 (bc f1G_22 (bc f1G_23 (bc f1G_24 (bc f1G_25 (bc f1G_26 (bc f1G_27 (bc f1G_28 (bc f1G_29 Nz))))))))))))))))))))))))))))))
theorem fl:sFV 6 15 [10,12] 3:=lk0 15 6 [10,12] 3 15
theorem f1:sFV 88 511 s3 7:=lk 511 88 s3 7 262143 32 35 [(337,4)] (bc (cv 4330107396 fl) Nz)
theorem fZ:sFV 1384 4095 sk 8:=lk 4095 1384 sk 8 xp 32 32 [(3023,8)] (bc (cv 0x431851c62072482c9 f1) Nz)
theorem fJ:sFV 2648 4095 s9 8:=lk 4095 2648 s9 8 xp 32 32 [(511,8)] (bc (cv 0 f1) Nz)
theorem ff:sFV 216 511 s3 6:=lk0 511 216 s3 6 xi
theorem fA:sFV 54 63 sf 4:=lk0 63 54 sf 4 255
theorem fh:sFV 1880 4095 s5 8:=lk 4095 1880 s5 8 xc 133152 145569 [(3647,7),(511,6),(2897,5)] (bc (cv 9783771849 ff) (bc (cv 0 fe) (bc (cv 72928759537476292 fA) Nz)))
theorem f10:sFV 20 63 sf 4:=lk0 63 20 sf 4 255
abbrev f11_l:List (Nat×Nat):=[(48703,9),(63183,9),(64373,9),(4095,8),(28879,6),(38403,5)]
def f11_w(c:List Op):Bool:=walk 65535 23144 xQ xl c 10 (starts 65535 23144 xQ xl 40341477473 10 f11_l sh)
theorem f11_0:f11_w [.x,.l 1]=true:=by decide +kernel
theorem f11_1:f11_w [.x,.r 1,.l 1]=true:=by decide +kernel
theorem f11_2:f11_w [.x,.r 1,.r 1,.l 2]=true:=by decide +kernel
theorem f11_3:f11_w [.x,.r 1,.r 1,.r 2,.l 1]=true:=by decide +kernel
theorem f11_4:f11_w [.x,.r 1,.r 1,.r 2,.r 1,.l 2]=true:=by decide +kernel
theorem f11_5:f11_w [.x,.r 1,.r 1,.r 2,.r 1,.r 2,.l 3]=true:=by decide +kernel
theorem f11_6:f11_w [.x,.r 1,.r 1,.r 2,.r 1,.r 2,.r 3,.l 4]=true:=by decide +kernel
theorem f11_7:f11_w [.x,.r 1,.r 1,.r 2,.r 1,.r 2,.r 3,.r 4]=true:=by decide +kernel
theorem f11:sFV 23144 65535 sh 10:=lkS 65535 23144 sh 10 xQ xl 40341477473 f11_l (bc (cv 0x24928a2cb3073483cc fZ) (bc (cv (packWord64 0x18a1cb18 0x51c630734838c3c9) fJ) (bc (cv (packWord64 0x8210314420 0x82cb3053463893cc) fh) (bc (cv 540805 fd) (bc (cv 0x1851c6307348389 fe) (bc (cv 39799384724422 f10) Nz)))))) (.e (.s 1 .t (.s 1 .t (.s 2 .t (.s 1 .t (.s 2 .t (.s 3 .t (.s 4 .t .t)))))))) (bc f11_0 (bc f11_1 (bc f11_2 (bc f11_3 (bc f11_4 (bc f11_5 (bc f11_6 (bc f11_7 Nz))))))))
theorem fm:sFV 9 15 [10,12] 3:=lk0 15 9 [10,12] 3 15
theorem f4:sFV 417 511 s3 7:=lk 511 417 s3 7 xi 32 35 [(337,4)] (bc (cv 4330107396 fm) Nz)
theorem f1H:sFV 1953 4095 s5 8:=lk 4095 1953 s5 8 xc 32 32 [(511,8)] (bc (cv 0 f4) Nz)
theorem f1I:sFV 4001 4095 sj 8:=lk 4095 4001 sj 8 xp 32 32 [(511,8)] (bc (cv 67 f4) Nz)
theorem fB:sFV 241 511 s3 6:=lk0 511 241 s3 6 xi
theorem fb:sFV 217 511 s3 6:=lk0 511 217 s3 6 xi
theorem fK:sFV 33 63 sf 4:=lk0 63 33 sf 4 255
theorem fC:sFV 1761 4095 sc 8:=lk 4095 1761 sc 8 xc 133152 145505 [(3803,7),(3949,7),(63,5)] (bc (cv 0xc31041851c62472882c9 fB) (bc (cv (packWord64 0x820c314 0x41852062472882c9) fb) (bc (cv 544963 fK) Nz)))
theorem f2:sFV 249 511 s3 7:=lk 511 249 s3 7 262143 32 35 [(15,4)] (bc (cv 0 fm) Nz)
theorem f12:sFV 2017 4095 sk 8:=lk 4095 2017 sk 8 xp 32 32 [(3573,8)] (bc (cv (packWord64 0x8210314 0x41851c62072882c9) f2) Nz)
theorem fn:sFV 49 63 sn 4:=lk0 63 49 sn 4 511
theorem fL:sFV 30625 65535 sp 10:=lk 65535 30625 sp 10 xQ xl 40324438113 [(4095,9),(29183,9),(48703,9),(63183,9),(56145,7),(371,5)] (bc (cv 0 f1H) (bc (cv 4617261069196 f1I) (bc (cv (packWord64 0x4408208524 0x72882c930a34b3cc) fC) (bc (cv (packWord64 0x1851c624 0x728830934a38b3cc) f12) (bc (cv x2g fb) (bc (cv 17872518132230 fn) Nz))))))
theorem fM:sFV 1624 4095 s5 8:=lk 4095 1624 s5 8 xp 32 32 [(511,8)] (bc (cv 0 f1) Nz)
theorem f6:sFV 342 511 s3 7:=lk 511 342 s3 7 xi 133152 145635 [(15,4),(51,4),(197,4)] (bc (cv 0 fl) (bc (cv 1061188 fl) (bc (cv 2182623684 fl) Nz)))
theorem f13:sFV 2644 4095 sj 8:=lk 4095 2644 sj 8 xp 32 32 [(3957,8)] (bc (cv (packWord64 0x10214 0x41852062472882c9) f6) Nz)
theorem f14:sFV 1740 4095 sc 8:=lk 4095 1740 sc 8 xc 32 32 [(3949,8)] (bc (cv 0x820c51832042472892c8 f6) Nz)
theorem f15:sFV 22 63 [12,42,48] 4:=lk0 63 22 [12,42,48] 4 511
theorem f1J:sFV 14680 65535 s4 10:=lk 65535 14680 s4 10 xQ x16 2580764039265 [(4095,9),(30527,9),(48079,9),(56819,9),(65365,9),(28735,7),(53329,5)] (bc (cv 27083176702472 fJ) (bc (cv 0x20724828930a34b38c fM) (bc (cv x2h fh) (bc (cv 0x10314420a3053863c9 f13) (bc (cv (packWord64 0x8210318a20418528 0x62cb3073483893cc) f14) (bc (cv 13005783945 ff) (bc (cv 72928763766653894 f15) Nz)))))))
theorem f16:sFV 1905 4095 sc 8:=lk 4095 1905 sc 8 xp 32 32 [(3949,8)] (bc (cv (packWord64 0x820c314 0x41852062472882c9) f2) Nz)
theorem ft:sFV 361 511 se 6:=lk0 511 361 se 6 xi
abbrev f17_l:List (Nat×Nat):=[(57203,9),(64469,9),(3791,7),(28735,7),(371,5),(469,5),(15,4)]
def f17_w(c:List Op):Bool:=walk 65535 23465 xQ x16 c 10 (starts 65535 23465 xQ x16 2651698640993 10 f17_l sg)
theorem f17_0:f17_w [.x,.l 16]=true:=by decide +kernel
theorem f17_1:f17_w [.x,.r 16]=true:=by decide +kernel
theorem f17:sFV 23465 65535 sg 10:=lkS 65535 23465 sg 10 xQ x16 2651698640993 f17_l (bc (cv (packWord64 0x10414518320624 0x72882c930a38b3cc) f16) (bc (cv (packWord64 0x821031841c520 0x62cb3073483893cc) f16) (bc (cv 0x1851c62472882c9 ft) (bc (cv 4617210725257 ft) (bc (cv 17872518132230 fn) (bc (cv 0x821031841c5206 fn) (bc (cv 0 fm) Nz))))))) (.e (.s 16 .t .t)) (bc f17_0 (bc f17_1 Nz))
theorem f1K:sFV 212 255 sy 5:=lk0 255 212 sy 5 65535
abbrev f18_l:List (Nat×Nat):=[(56657,8),(1855,7),(3023,7),(28735,7),(39363,6),(53329,5),(1297,4)]
def f18_w(c:List Op):Bool:=walk 65535 45912 x10 x16 c 10 (starts 65535 45912 x10 x16 2651681863906 10 f18_l s4)
theorem f18_0:f18_w [.x,.l 1]=true:=by decide +kernel
theorem f18_1:f18_w [.x,.r 1,.l 5]=true:=by decide +kernel
theorem f18_2:f18_w [.x,.r 1,.r 5,.l 13]=true:=by decide +kernel
theorem f18_3:f18_w [.x,.r 1,.r 5,.r 13]=true:=by decide +kernel
theorem f18:sFV 45912 65535 s4 10:=lkS 65535 45912 s4 10 x10 x16 2651681863906 f18_l (bc (cv (packWord64 0x10318520 0x22842c63073883c9) f6) (bc (cv 8709767817 ff) (bc (cv x1P ff) (bc (cv 13005783945 ff) (bc (cv 0x1831c42052c63073c8 f1K) (bc (cv 72647288806720454 fA) (bc (cv 4330631812 fl) Nz))))))) (.e (.s 1 .t (.s 5 .t (.s 13 .t .t)))) (bc f18_0 (bc f18_1 (bc f18_2 (bc f18_3 Nz))))
theorem f8:sFV 2 15 [4,8] 5:=lk0 15 2 [4,8] 5 7
theorem f0:sFV 10 15 [4,8] 5:=lk0 15 10 [4,8] 5 15
theorem f3:sFV 14 15 [4,8] 5:=lk0 15 14 [4,8] 5 7
theorem f5:sFV 29 63 sn 4:=lk0 63 29 sn 4 255
theorem f9:sFV 1889 4095 sv 8:=lk 4095 1889 sv 8 xc 8521760 9320673 [(3571,7),(63,5),(2885,5),(3409,5)] (bc (cv (packWord64 0x10314 0x41851c62072882c9) fb) (bc (cv 67 fK) (bc (cv 0x821832042452c6 f5) (bc (cv 72647147088532166 f5) Nz))))
theorem fN:sFV 41 63 sn 3:=lk0 63 41 sn 3 511
theorem f7:sFV 1881 4095 s7 8:=lk 4095 1881 s7 8 xp 8521760 9582819 [(221,5),(2827,5),(3341,5),(119,4)] (bc (cv 0x820c31041851c6 f5) (bc (cv 0xc32042452c6 f5) (bc (cv 0x820c32042852c6 f5) (bc (cv 4363407750 fN) Nz))))
theorem f1L:sFV 2977 4095 s9 8:=lk 4095 2977 s9 8 xc 32 32 [(511,8)] (bc (cv 0 f4) Nz)
theorem f1M:sFV 161 255 sy 5:=lk0 255 161 sy 5 32767
theorem fD:sFV 40353 65535 sQ 10:=lk 65535 40353 sQ 10 x10 0x820820820820 0x9659648e38a1 [(48847,9),(511,8),(54837,7),(56145,7),(1599,6),(373,5),(2897,5),(3653,5)] (bc (cv (packWord64 0x1851c624 0x72882c930a34b3cc) f1L) (bc (cv 67 f4) (bc (cv (packWord64 0x10214 0x42452863073883c9) ft) (bc (cv x2g ft) (bc (cv 2388616 f1M) (bc (cv 0x82104145183206 fn) (bc (cv 72647215824515782 fn) (bc (cv 0x821832442852c6 fn) Nz))))))))
theorem f19:sFV 1878 4095 s5 8:=lk 4095 1878 s5 8 xp 32 32 [(3647,8)] (bc (cv 0x850c62472892c8 f6) Nz)
theorem f1N:sFV 22870 65535 s4 10:=lk 65535 22870 s4 10 x10 8521760 9054305 [(56819,9),(65365,9),(3023,8),(28735,8)] (bc (cv (packWord64 0x1031441851c620 0x72882c930a38b3cc) f19) (bc (cv (packWord64 0x8210710a20310428 0x82cb3053463893cc) f19) (bc (cv x1P f6) (bc (cv 13005783945 f6) Nz))))
theorem fO:sFV 212 511 se 6:=lk0 511 212 se 6 xi
theorem fg:sFV 1876 4095 sd 8:=lk 4095 1876 sd 8 xc 133152 145633 [(3647,7),(373,5),(2897,5)] (bc (cv 9783771849 fO) (bc (cv 0x82103144185206 fA) (bc (cv 72928759537476292 fA) Nz)))
abbrev fj_l:List (Nat×Nat):=[(4095,9),(29183,9),(32319,9),(32723,9),(20533,5)]
def fj_w(c:List Op):Bool:=walk 32767 14936 xR 545392672 c 10 (starts 32767 14936 xR 545392672 629545057 10 fj_l sr)
theorem fj_0:fj_w [.x,.l 3]=true:=by decide +kernel
theorem fj_1:fj_w [.x,.r 3]=true:=by decide +kernel
theorem fj:sFV 14936 32767 sr 10:=lkS 32767 14936 sr 10 xR 545392672 629545057 fj_l (bc (cv 1077576 fJ) (bc (cv 4617261069196 fM) (bc (cv 0x432472882c930a34b38c fh) (bc (cv (packWord64 0x1831c420624 0x72882c930a34b38c) fg) (bc (cv 0x82103144305386 f10) Nz))))) (.e (.s 3 .t .t)) (bc fj_0 (bc fj_1 Nz))
theorem f1O:sFV 1753 4095 s9 8:=lk 4095 1753 s9 8 xp 32 32 [(3791,8)] (bc (cv 0x431851c62472882c9 f2) Nz)
theorem f1P:sFV 57 63 sf 4:=lk0 63 57 sf 4 255
abbrev f1a_l:List (Nat×Nat):=[(4095,9),(57203,9),(63039,9),(64469,9),(46607,7),(20531,5)]
def f1a_w(c:List Op):Bool:=walk 65535 30433 xQ xl c 10 (starts 65535 30433 xQ xl 40324438113 10 f1a_l sg)
theorem f1a_0:f1a_w [.x,.l 1]=true:=by decide +kernel
theorem f1a_1:f1a_w [.x,.r 1,.l 5]=true:=by decide +kernel
theorem f1a_2:f1a_w [.x,.r 1,.r 5]=true:=by decide +kernel
theorem f1a:sFV 30433 65535 sg 10:=lkS 65535 30433 sg 10 xQ xl 40324438113 f1a_l (bc (cv 1141383301 fC) (bc (cv (packWord64 0x4310214418520624 0x72882c930a38b3cc) f1O) (bc (cv 0x4324728830934a38b3cc f12) (bc (cv (packWord64 0x1021851c720624 0x42c830934b38a3cc) f7) (bc (cv 0x2452863073483c9 fB) (bc (cv 17803783459718 f1P) Nz)))))) (.e (.s 1 .t (.s 5 .t .t))) (bc f1a_0 (bc f1a_1 (bc f1a_2 Nz)))
theorem f1b:sFV 29601 65535 sh 10:=lk 65535 29601 sh 10 x10 545392672 646854817 [(63183,9),(511,8),(47669,7),(56145,7),(337,4)] (bc (cv (packWord64 0x1851c624 0x728830934a38b3cc) f9) (bc (cv 67 f4) (bc (cv (packWord64 0x10214 0x42452c63073483c9) fb) (bc (cv x2g fb) (bc (cv 4330107396 fm) Nz)))))
theorem f1Q:sFV 2646 4095 s9 8:=lk 4095 2646 s9 8 xc 32 32 [(3955,8)] (bc (cv (packWord64 0x4310214 0x41852062472882c9) f6) Nz)
theorem f1c:sFV 22100 65535 sh 10:=lk 65535 22100 sh 10 xQ xl 40324438113 [(29183,9),(57299,9),(63183,9),(64373,9),(3647,7),(39441,5)] (bc (cv 13056127884 f13) (bc (cv (packWord64 0x1031841c520624 0x72882c930a38b3cc) f14) (bc (cv 53134218531788 fg) (bc (cv (packWord64 0x10214418a20b18 0x52c630734838c3c9) f1Q) (bc (cv 9783771849 fO) (bc (cv 72941750707049414 f15) Nz))))))
theorem fk:sFV 1864 4095 s6 6:=lk0 4095 1864 s6 6 xp
abbrev fP_l:List (Nat×Nat):=[(4095,8),(29183,8),(32319,8),(32711,7)]
def fP_w(c:List Op):Bool:=walk 32767 14960 xR 8521760 c 9 (starts 32767 14960 xR 8521760 9050209 9 fP_l s8)
theorem fP_0:fP_w [.x,.l 7]=true:=by decide +kernel
theorem fP_1:fP_w [.x,.r 7]=true:=by decide +kernel
theorem fP:sFV 14960 32767 s8 9:=lkS 32767 14960 s8 9 xR 8521760 9050209 fP_l (bc (cv 0 fd) (bc (cv 0x431061c930a34c38b fd) (bc (cv 0x2472882c930a34b38c fI) (bc (cv (packWord64 0x1841c520624 0x72882c930a34b38c) fk) Nz)))) (.e (.s 7 .t .t)) (bc fP_0 (bc fP_1 Nz))
theorem f1R:sFV 865 4095 sv 7:=lk 4095 865 sv 7 xp 32 34 [(63,5)] (bc (cv 67 fK) Nz)
theorem f1S:sFV 1625 4095 s5 7:=lk 4095 1625 s5 7 xc 32 32 [(3647,7)] (bc (cv 9783771849 fb) Nz)
theorem f1T:sFV 209 511 s3 5:=lk0 511 209 s3 5 xi
theorem f1U:sFV 213 511 se 5:=lk0 511 213 se 5 xi
abbrev f1d_l:List (Nat×Nat):=[(61695,9),(65365,9),(4095,8),(56819,8),(45263,6),(56657,6),(2885,5),(51,4)]
def f1d_w(c:List Op):Bool:=walk 65535 29537 x10 0x820820820820 c 10 (starts 65535 29537 x10 0x820820820820 0x9a59248a2861 10 f1d_l s4)
theorem f1d_0:f1d_w [.x,.l 1,.x,.l 7]=true:=by decide +kernel
theorem f1d_1:f1d_w [.x,.l 1,.x,.r 7,.l 6]=true:=by decide +kernel
theorem f1d_2:f1d_w [.x,.l 1,.x,.r 7,.r 6]=true:=by decide +kernel
theorem f1d_3:f1d_w [.x,.r 1,.l 1]=true:=by decide +kernel
theorem f1d_4:f1d_w [.x,.r 1,.r 1,.l 1]=true:=by decide +kernel
theorem f1d_5:f1d_w [.x,.r 1,.r 1,.r 1,.l 1]=true:=by decide +kernel
theorem f1d_6:f1d_w [.x,.r 1,.r 1,.r 1,.r 1,.l 3]=true:=by decide +kernel
theorem f1d_7:f1d_w [.x,.r 1,.r 1,.r 1,.r 1,.r 3,.l 4]=true:=by decide +kernel
theorem f1d_8:f1d_w [.x,.r 1,.r 1,.r 1,.r 1,.r 3,.r 4,.l 3]=true:=by decide +kernel
theorem f1d_9:f1d_w [.x,.r 1,.r 1,.r 1,.r 1,.r 3,.r 4,.r 3,.l 6]=true:=by decide +kernel
theorem f1d_10:f1d_w [.x,.r 1,.r 1,.r 1,.r 1,.r 3,.r 4,.r 3,.r 6]=true:=by decide +kernel
theorem f1d:sFV 29537 65535 s4 10:=lkS 65535 29537 s4 10 x10 0x820820820820 0x9a59248a2861 f1d_l (bc (cv 53409163555788 f9) (bc (cv (packWord64 0x10218420524728 0x62c830934b38a3cc) f7) (bc (cv 0 f1R) (bc (cv (packWord64 0x1031441851c620 0x72882c930a38b3cc) f1S) (bc (cv 0x1851c63073483c9 f1T) (bc (cv (packWord64 0x10218520 0x32842c63073883c9) f1U) (bc (cv 0x821832042452c6 f5) (bc (cv 1061188 fm) Nz)))))))) (.e (.s 1 (.e (.s 7 .t (.s 6 .t .t))) (.s 1 .t (.s 1 .t (.s 1 .t (.s 3 .t (.s 4 .t (.s 3 .t (.s 6 .t .t))))))))) (bc f1d_0 (bc f1d_1 (bc f1d_2 (bc f1d_3 (bc f1d_4 (bc f1d_5 (bc f1d_6 (bc f1d_7 (bc f1d_8 (bc f1d_9 (bc f1d_10 Nz)))))))))))
theorem f1V:sFV 63337 65535 sU 9:=lk 65535 63337 sU 9 0x7fffffffffffff 32 32 [(4095,9)] (bc (cv 3305922759 f7) Nz)
theorem fo:sFV 2909 4095 [184,530,1060,2240,3840] 7:=lk 4095 2909 [184,530,1060,2240,3840] 7 x17 32 34 [(1799,5)] (bc (cv 8659423878 f5) Nz)
theorem fu:sFV 1981 4095 s7 7:=lk 4095 1981 s7 7 134217727 2080 2210 [(119,5),(2827,5)] (bc (cv 4363407750 f5) (bc (cv 0xc32042452c6 f5) Nz))
theorem fv:sFV 477 511 se 5:=lk0 511 477 se 5 16383
theorem f1W:sFV 31581 65535 sT 9:=lk 65535 31581 sT 9 0x7fffffffffffff 545392672 596514913 [(4095,8),(61695,8),(65363,8),(3023,6),(28735,6)] (bc (cv 540805 fo) (bc (cv (packWord64 0x8408508 0x714830934a38c3cb) fo) (bc (cv (packWord64 0x10318420524628 0x72c830934a38b3cc) fu) (bc (cv x1P fv) (bc (cv 13005783945 fv) Nz)))))
theorem f1X:sFV 14169 32767 sX 9:=lk 32767 14169 sX 9 x1Q 32 32 [(4095,9)] (bc (cv 0 f7) Nz)
theorem fp:sFV 2009 4095 s7 7:=lk 4095 2009 s7 7 x17 2080 2274 [(2827,5),(119,4)] (bc (cv 0xc32042452c6 f5) (bc (cv 4363407750 fN) Nz))
abbrev f1Y_l:List (Nat×Nat):=[(507375,10),(980925,10),(32767,10),(24311,8),(754423,8),(912411,8),(951229,8),(371723,6),(429,5),(19475,5),(21525,5),(622611,5)]
def f1Y_w(c:List Op):Bool:=walk xi 499385 (packWord64 0x7ffffff 0xffffffffffffffff) 0x820820820820820820 c 11 (starts xi 499385 (packWord64 0x7ffffff 0xffffffffffffffff) 0x820820820820820820 0x9a69a69638e38e1861 11 f1Y_l sG)
theorem f1Y_0:f1Y_w [.x,.l 1]=true:=by decide +kernel
theorem f1Y_1:f1Y_w [.x,.r 1,.l 1]=true:=by decide +kernel
theorem f1Y_2:f1Y_w [.x,.r 1,.r 1,.l 1]=true:=by decide +kernel
theorem f1Y_3:f1Y_w [.x,.r 1,.r 1,.r 1,.l 2]=true:=by decide +kernel
theorem f1Y_4:f1Y_w [.x,.r 1,.r 1,.r 1,.r 2,.l 1,.x,.l 5]=true:=by decide +kernel
theorem f1Y_5:f1Y_w [.x,.r 1,.r 1,.r 1,.r 2,.l 1,.x,.r 5,.l 3]=true:=by decide +kernel
theorem f1Y_6:f1Y_w [.x,.r 1,.r 1,.r 1,.r 2,.l 1,.x,.r 5,.r 3]=true:=by decide +kernel
theorem f1Y_7:f1Y_w [.x,.r 1,.r 1,.r 1,.r 2,.r 1,.l 2]=true:=by decide +kernel
theorem f1Y_8:f1Y_w [.x,.r 1,.r 1,.r 1,.r 2,.r 1,.r 2,.l 1,.x,.l 6]=true:=by decide +kernel
theorem f1Y_9:f1Y_w [.x,.r 1,.r 1,.r 1,.r 2,.r 1,.r 2,.l 1,.x,.r 6]=true:=by decide +kernel
theorem f1Y_10:f1Y_w [.x,.r 1,.r 1,.r 1,.r 2,.r 1,.r 2,.r 1,.l 1]=true:=by decide +kernel
theorem f1Y_11:f1Y_w [.x,.r 1,.r 1,.r 1,.r 2,.r 1,.r 2,.r 1,.r 1,.l 1]=true:=by decide +kernel
theorem f1Y_12:f1Y_w [.x,.r 1,.r 1,.r 1,.r 2,.r 1,.r 2,.r 1,.r 1,.r 1,.l 1]=true:=by decide +kernel
theorem f1Y_13:f1Y_w [.x,.r 1,.r 1,.r 1,.r 2,.r 1,.r 2,.r 1,.r 1,.r 1,.r 1,.l 1,.x,.l 9]=true:=by decide +kernel
theorem f1Y_14:f1Y_w [.x,.r 1,.r 1,.r 1,.r 2,.r 1,.r 2,.r 1,.r 1,.r 1,.r 1,.l 1,.x,.r 9]=true:=by decide +kernel
theorem f1Y_15:f1Y_w [.x,.r 1,.r 1,.r 1,.r 2,.r 1,.r 2,.r 1,.r 1,.r 1,.r 1,.r 1,.l 1]=true:=by decide +kernel
theorem f1Y_16:f1Y_w [.x,.r 1,.r 1,.r 1,.r 2,.r 1,.r 2,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.l 3]=true:=by decide +kernel
theorem f1Y_17:f1Y_w [.x,.r 1,.r 1,.r 1,.r 2,.r 1,.r 2,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 3,.l 2]=true:=by decide +kernel
theorem f1Y_18:f1Y_w [.x,.r 1,.r 1,.r 1,.r 2,.r 1,.r 2,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 3,.r 2,.l 1]=true:=by decide +kernel
theorem f1Y_19:f1Y_w [.x,.r 1,.r 1,.r 1,.r 2,.r 1,.r 2,.r 1,.r 1,.r 1,.r 1,.r 1,.r 1,.r 3,.r 2,.r 1]=true:=by decide +kernel
theorem f1Y:sFV 499385 xi sG 11:=lkS xi 499385 sG 11 (packWord64 0x7ffffff 0xffffffffffffffff) 0x820820820820820820 0x9a69a69638e38e1861 f1Y_l (bc (cv (packWord64 (packWord64 0xc71441 0x451c62082892ca30) 0xb34c3cd40e44f490) f1V) (bc (cv (packWord64 (packWord64 0x820c50c71491 0xca14b1cc14330434) 0x63883cd44e48f4d0) f1W) (bc (cv (packWord64 0x10d14518 0x61c720824e2892ca) f1X) (bc (cv (packWord64 0x1041451861c 0x72482892ca30b38c) fp) (bc (cv (packWord64 0x1041451861c 0x72483c940a44b4cc) fp) (bc (cv (packWord64 0xc71032842c534 0x83863c940a48c4cb) fo) (bc (cv (packWord64 0x820c31041451c620 0x72483c944a48b4cc) fu) (bc (cv 0xc52832c43463c7408489 fv) (bc (cv 0x820c31441c5206 f5) (bc (cv 17809151906694 f5) (bc (cv 0x82103284305386 f5) (bc (cv 17814521926854 f5) Nz)))))))))))) (.e (.s 1 .t (.s 1 .t (.s 1 .t (.s 2 .t (.s 1 (.e (.s 5 .t (.s 3 .t .t))) (.s 2 .t (.s 1 (.e (.s 6 .t .t)) (.s 1 .t (.s 1 .t (.s 1 .t (.s 1 (.e (.s 9 .t .t)) (.s 1 .t (.s 3 .t (.s 2 .t (.s 1 .t .t)))))))))))))))) (bc f1Y_0 (bc f1Y_1 (bc f1Y_2 (bc f1Y_3 (bc f1Y_4 (bc f1Y_5 (bc f1Y_6 (bc f1Y_7 (bc f1Y_8 (bc f1Y_9 (bc f1Y_10 (bc f1Y_11 (bc f1Y_12 (bc f1Y_13 (bc f1Y_14 (bc f1Y_15 (bc f1Y_16 (bc f1Y_17 (bc f1Y_18 (bc f1Y_19 Nz))))))))))))))))))))
theorem f1Z:sFV 63329 65535 s4 9:=lk 65535 63329 s4 9 x1O 32 32 [(4095,9)] (bc (cv 0 f9) Nz)
theorem f1e:sFV 3801 4095 s5 7:=lk 4095 3801 s5 7 x17 32 32 [(511,7)] (bc (cv 0 fb) Nz)
theorem f20:sFV 45913 65535 s4 9:=lk 65535 45913 s4 9 xQ 8521760 9054305 [(48079,8),(65365,8),(1855,7),(28735,7)] (bc (cv x2h f1e) (bc (cv (packWord64 0x8210320424528 0x62c830934a38b3cc) fo) (bc (cv 8709767817 fb) (bc (cv 13005783945 fb) Nz))))
theorem f21:sFV 1745 4095 s5 6:=lk0 4095 1745 s5 6 xc
theorem f22:sFV 3793 4095 s5 6:=lk 4095 3793 s5 6 xp 32 32 [(4053,6)] (bc (cv 0x821831c42062472882c9 fv) Nz)
theorem f1f:sFV 121 255 [34,68,136,240] 5:=lk0 255 121 [34,68,136,240] 5 32767
abbrev f23_l:List (Nat×Nat):=[(778047,10),(980979,10),(15615,9),(491775,9),(912709,8),(980305,8),(371919,7),(642831,7),(709905,6),(23829,6),(491605,6),(13393,5)]
def f23_w(c:List Op):Bool:=walk xi 761185 x1K 0x820820820820820820 c 11 (starts xi 761185 x1K 0x820820820820820820 0x9a59659248e38a2861 11 f23_l sE)
theorem f23_0:f23_w [.x,.l 3]=true:=by decide +kernel
theorem f23_1:f23_w [.x,.r 3]=true:=by decide +kernel
theorem f23:sFV 761185 xi sE 11:=lkS xi 761185 sE 11 x1K 0x820820820820820820 0x9a59659248e38a2861 f23_l (bc (cv (packWord64 0x2072482892ca30 0xb38c3cd40e44f4d0) f1Z) (bc (cv (packWord64 (packWord64 0x1031441851 0xc620724828930a34) 0xb38c3cd44e48f4d0) f20) (bc (cv 44610922525516 f9) (bc (cv 66606525101196 f9) (bc (cv (packWord64 0x821832072842c534 0x63883c940a48b4cc) fo) (bc (cv (packWord64 (packWord64 0x1 0x0218320728430534) 0x63883c944a48b4cc) fo) (bc (cv (packWord64 0x1851c628 0x72c83493ca40b48c) f21) (bc (cv (packWord64 0x20524628 0x72c83893ca40b4cc) f22) (bc (cv (packWord64 0x10220528 0x33043863c74484c9) fv) (bc (cv 0x821032042852c6307388 f1f) (bc (cv 0x821031843c5406447488 f1f) (bc (cv 72647149236540230 f5) Nz)))))))))))) (.e (.s 3 .t .t)) (bc f23_0 (bc f23_1 Nz))
theorem f1g:sFV 46464 65535 s4 7:=lk0 65535 46464 s4 7 x1O
theorem f1h:sFV 30560 32767 sr 7:=lk0 32767 30560 sr 7 xR
theorem f24:sFV 2656 4095 sd 6:=lk0 4095 2656 sd 6 x17
theorem fQ:sFV 232 511 [56,146,292,448] 4:=lk0 511 232 [56,146,292,448] 4 xi
theorem f25:sFV 775552 xi sH 9:=lk xi 775552 sH 9 x1K 8521760 9578593 [(987135,8),(908789,8),(48079,7),(487443,5)] (bc (cv 0x4340d44e48f4d0 f1g) (bc (cv (packWord64 0x1021441851c620 0xa38e3cf4074884c9) f1h) (bc (cv x2h f24) (bc (cv (packWord64 0x10330 0x4345386407448489) fQ) Nz))))
theorem f1i:sFV 1632 4095 s6 6:=lk0 4095 1632 s6 6 x17
theorem fR:sFV 1888 4095 sd 6:=lk0 4095 1888 sd 6 xp
theorem f26:sFV 505216 xi so 9:=lk xi 505216 so 9 x1K 8521760 9578657 [(65535,8),(723919,7),(905459,7),(30485,5)] (bc (cv 0 f1g) (bc (cv (packWord64 0x440820851831c620 0x72482c940a44b4cc) f1i) (bc (cv x2X fR) (bc (cv (packWord64 0x8210320 0x4245286307348389) fQ) Nz))))
theorem f27:sFV 507264 xi so 9:=lk xi 507264 so 9 (packWord64 0xfffffffff 0xffffffffffffffff) 133152 149666 [(723919,7),(905459,7),(30485,5)] (bc (cv (packWord64 0x431851c620 0x72482c940a44b4cc) fR) (bc (cv x2X fR) (bc (cv (packWord64 0x8210320 0x4245286307348389) fQ) Nz)))
theorem f1j:sFV 32144 65535 si 7:=lk0 65535 32144 si 7 x10
theorem fS:sFV 3816 4095 s6 5:=lk0 4095 3816 s6 5 xp
theorem f28:sFV 507280 xi sI 9:=lk xi 507280 sI 9 x1K 545392672 596519009 [(987135,8),(1044735,8),(30583,7),(768779,6),(908557,6)] (bc (cv 71280590648528 f1j) (bc (cv (packWord64 0x4314730934b38 0xa3cc40d44f48e4d0) f1j) (bc (cv x23 fk) (bc (cv (packWord64 0xc32042452c630 0xa34b3cc4074484c9) fS) (bc (cv (packWord64 0x820c320a30 0x43853c64074884c9) fS) Nz)))))
theorem f1k:sFV 14944 32767 s8 8:=lk 32767 14944 s8 8 x1Q 2080 2145 [(29183,7),(32711,7)] (bc (cv 13056127884 f1i) (bc (cv (packWord64 0x1841c520624 0x72882c930a34b38c) fk) Nz))
theorem f29:sFV 14176 32767 s8 7:=lk0 32767 14176 s8 7 xR
theorem f1l:sFV 1896 4095 s6 5:=lk0 4095 1896 s6 5 xc
abbrev f2a_l:List (Nat×Nat):=[(xi,10),(16715775,10),(16773375,10),(16777043,10),(11582415,9),(14487029,8),(14536949,8),(11582275,7),(489235,6),(7827475,6),(14486865,6)]
def f2a_w(c:List Op):Bool:=walk 16777215 8115584 (packWord64 (packWord64 0xffff 0xffffffffffffffff) 0xffffffffffffffff) 0x20820820820820820 c 11 (starts 16777215 8115584 (packWord64 (packWord64 0xffff 0xffffffffffffffff) 0xffffffffffffffff) 0x20820820820820820 0x259659238e2861861 11 f2a_l sD)
theorem f2a_0:f2a_w [.x,.l 1]=true:=by decide +kernel
theorem f2a_1:f2a_w [.x,.r 1,.l 1]=true:=by decide +kernel
theorem f2a_2:f2a_w [.x,.r 1,.r 1,.l 1]=true:=by decide +kernel
theorem f2a_3:f2a_w [.x,.r 1,.r 1,.r 1,.l 2]=true:=by decide +kernel
theorem f2a_4:f2a_w [.x,.r 1,.r 1,.r 1,.r 2,.l 5]=true:=by decide +kernel
theorem f2a_5:f2a_w [.x,.r 1,.r 1,.r 1,.r 2,.r 5]=true:=by decide +kernel
theorem f2a:sFV 8115584 16777215 sD 11:=lkS 16777215 8115584 sD 11 (packWord64 (packWord64 0xffff 0xffffffffffffffff) 0xffffffffffffffff) 0x20820820820820820 0x259659238e2861861 f2a_l (bc (cv 0 f25) (bc (cv (packWord64 0x4340d44e48 0xf4d05115525935d4) f26) (bc (cv (packWord64 (packWord64 0x433093 0x4a38b3cc40d44e48) 0xf4d05115525935d4) f27) (bc (cv (packWord64 (packWord64 0x1041832052462 0x882c730934a38c3c) 0xb49450d54e5905cf) f28) (bc (cv (packWord64 (packWord64 0x840851 0x831c62072482c930) 0xa34b3cc50d54e5cf) f1k) (bc (cv (packWord64 (packWord64 0x841 0x021451831c620a40) 0x74884c950d58e5cf) f29) (bc (cv (packWord64 (packWord64 0x1021 0x441851c638e3cf40) 0x74884c950a58b5cc) f1h) (bc (cv (packWord64 0x1832042452c630 0x73483c950a54b5cc) fk) (bc (cv (packWord64 0x10320424528630 0x734838940a44b48c) f1l) (bc (cv (packWord64 0x10330434538640 0x744848950a54b58c) fS) (bc (cv (packWord64 (packWord64 0x1 0x031822042862c540) 0xa48c4cb5075895c8) f1l) Nz))))))))))) (.e (.s 1 .t (.s 1 .t (.s 1 .t (.s 2 .t (.s 5 .t .t)))))) (bc f2a_0 (bc f2a_1 (bc f2a_2 (bc f2a_3 (bc f2a_4 (bc f2a_5 Nz))))))
theorem fw:sFV 17 31 [10,20,24] 3:=lk0 31 17 [10,20,24] 3 63
theorem f1m:sFV 1665 2047 sw 7:=lk 2047 1665 sw 7 268435455 32 35 [(787,4)] (bc (cv 4347413061 fw) Nz)
theorem f1n:sFV 737 1023 [112,146,292,584,896] 7:=lk 1023 737 [112,146,292,584,896] 7 33554431 133152 145635 [(91,4),(391,4),(781,4)] (bc (cv 3272622469 fw) (bc (cv 1125929476 fw) (bc (cv 8936805646917 fw) Nz)))
theorem f2b:sFV 385 1023 [42,192,332,688,768] 5:=lk0 1023 385 [42,192,332,688,768] 5 2097151
theorem f1o:sFV 113 127 [24,42,84,96] 4:=lk0 127 113 [24,42,84,96] 4 4095
abbrev f2c_l:List (Nat×Nat):=[(2047,8),(14591,8),(16213,8),(6975,6),(11589,5),(13905,5),(195,4)]
def f2c_w(c:List Op):Bool:=walk 16383 11905 x1p x16 c 9 (starts 16383 11905 x1p x16 2581888637025 9 f2c_l [170,1792,2316,4656,9408,14336])
theorem f2c_0:f2c_w [.x,.l 3]=true:=by decide +kernel
theorem f2c_1:f2c_w [.x,.r 3]=true:=by decide +kernel
theorem f2c:sFV 11905 16383 [170,1792,2316,4656,9408,14336] 9:=lkS 16383 11905 [170,1792,2316,4656,9408,14336] 9 x1p x16 2581888637025 f2c_l (bc (cv 67 f1m) (bc (cv 0x430450c62ca30934b f1m) (bc (cv (packWord64 0x8210318420 0x52462872c830934a) f1n) (bc (cv 35675209241354 f2b) (bc (cv 0x821832042852c6347 f1o) (bc (cv 0x102183246287304345 f1o) (bc (cv 1585604 fm) Nz))))))) (.e (.s 3 .t .t)) (bc f2c_0 (bc f2c_1 Nz))
theorem f1p:sFV 857 4095 s7 8:=lk 4095 857 s7 8 xc 133152 149731 [(221,5),(2827,5),(1799,4)] (bc (cv 0x820c31041851c6 f5) (bc (cv 0xc32042452c6 f5) (bc (cv 4612864369285 fN) Nz)))
abbrev f1q_l:List (Nat×Nat):=[(4095,9),(32463,9),(3957,7),(28879,7),(32325,7),(20545,4)]
def f1q_w(c:List Op):Bool:=walk 32767 13160 xR xl c 10 (starts 32767 13160 xR xl 41398712417 10 f1q_l [138,304,3584,9260,18880,28672])
theorem f1q_0:f1q_w [.x,.l 2]=true:=by decide +kernel
theorem f1q_1:f1q_w [.x,.r 2,.l 2]=true:=by decide +kernel
theorem f1q_2:f1q_w [.x,.r 2,.r 2,.l 4]=true:=by decide +kernel
theorem f1q_3:f1q_w [.x,.r 2,.r 2,.r 4,.l 1]=true:=by decide +kernel
theorem f1q_4:f1q_w [.x,.r 2,.r 2,.r 4,.r 1,.l 1]=true:=by decide +kernel
theorem f1q_5:f1q_w [.x,.r 2,.r 2,.r 4,.r 1,.r 1,.l 4]=true:=by decide +kernel
theorem f1q_6:f1q_w [.x,.r 2,.r 2,.r 4,.r 1,.r 1,.r 4,.l 8]=true:=by decide +kernel
theorem f1q_7:f1q_w [.x,.r 2,.r 2,.r 4,.r 1,.r 1,.r 4,.r 8]=true:=by decide +kernel
theorem f1q:sFV 13160 32767 [138,304,3584,9260,18880,28672] 10:=lkS 32767 13160 [138,304,3584,9260,18880,28672] 10 xR xl 41398712417 f1q_l (bc (cv 27014439940551 fZ) (bc (cv (packWord64 0x1851c624 0x72882c930a34b38c) fM) (bc (cv 0x821031442082452862c9 ff) (bc (cv 0x1851c6307348389 ff) (bc (cv (packWord64 0x8218524 0x32842c6307348389) fO) (bc (cv 6479164292 fl) Nz)))))) (.e (.s 2 .t (.s 2 .t (.s 4 .t (.s 1 .t (.s 1 .t (.s 4 .t (.s 8 .t .t)))))))) (bc f1q_0 (bc f1q_1 (bc f1q_2 (bc f1q_3 (bc f1q_4 (bc f1q_5 (bc f1q_6 (bc f1q_7 Nz))))))))
theorem f1r:sFV 608 4095 sj 8:=lk 4095 608 sj 8 134217727 32 32 [(3957,8)] (bc (cv (packWord64 0x10214 0x41852062472882c9) f1) Nz)
theorem f1s:sFV 928 4095 sd 6:=lk0 4095 928 sd 6 x17
abbrev f2d_l:List (Nat×Nat):=[(48847,9),(63039,9),(56145,8),(4095,7),(29183,7)]
def f2d_w(c:List Op):Bool:=walk 65535 5024 0x7fffffffffffff 545392672 c 10 (starts 65535 5024 0x7fffffffffffff 545392672 596519009 10 f2d_l sg)
theorem f2d_0:f2d_w [.x,.l 4]=true:=by decide +kernel
theorem f2d_1:f2d_w [.x,.r 4,.l 6]=true:=by decide +kernel
theorem f2d_2:f2d_w [.x,.r 4,.r 6]=true:=by decide +kernel
theorem f2d:sFV 5024 65535 sg 10:=lkS 65535 5024 sg 10 0x7fffffffffffff 545392672 596519009 f2d_l (bc (cv (packWord64 0x1851c624 0x72882c930a34b3cc) f1r) (bc (cv 0x433073483893cc f1r) (bc (cv (packWord64 0x10318220 0x42452c63073883c9) f1) (bc (cv 1077576 f1s) (bc (cv 4617261069196 f1s) Nz))))) (.e (.s 4 .t (.s 6 .t .t))) (bc f2d_0 (bc f2d_1 (bc f2d_2 Nz)))
theorem fc:sFV 856 2047 sx 7:=lk0 2047 856 sx 7 1073741823
theorem fq:sFV 344 1023 [76,176,298,704,768] 6:=lk0 1023 344 [76,176,298,704,768] 6 16777215
abbrev f2e_l:List (Nat×Nat):=[(14847,8),(28525,8),(165595,7),(186907,7)]
def f2e_w(c:List Op):Bool:=walk 262143 43632 0x1fffffffffffffffffff 8521760 c 10 (starts 262143 43632 0x1fffffffffffffffffff 8521760 9320610 10 f2e_l sK)
theorem f2e_0:f2e_w [.x,.l 4]=true:=by decide +kernel
theorem f2e_1:f2e_w [.x,.r 4,.l 10]=true:=by decide +kernel
theorem f2e_2:f2e_w [.x,.r 4,.r 10]=true:=by decide +kernel
theorem f2e:sFV 43632 262143 sK 10:=lkS 262143 43632 sK 10 0x1fffffffffffffffffff 8521760 9320610 f2e_l (bc (cv 11982123852 fd) (bc (cv (packWord64 0x820c314418520 0x62472882c934a38b) fc) (bc (cv (packWord64 0xc310418 0x51c62472883c944a) fq) (bc (cv (packWord64 0xc310424 0x72c53063883c944a) fq) Nz)))) (.e (.s 4 .t (.s 10 .t .t))) (bc f2e_0 (bc f2e_1 (bc f2e_2 Nz)))
theorem f1t:sFV 472 1023 [41,82,284,608,896] 6:=lk0 1023 472 [41,82,284,608,896] 6 33554431
theorem f2f:sFV 84 511 sl 5:=lk0 511 84 sl 5 262143
theorem f1u:sFV 1400 8191 [92,896,1161,2322,4704,7168] 8:=lk 8191 1400 [92,896,1161,2322,4704,7168] 8 x1r 2080 2209 [(7295,7),(8099,6)] (bc (cv 0x20c51481892872c630a f1t) (bc (cv (packWord64 0x1431c 0x42052462872c8309) f2f) Nz))
theorem f2g:sFV 212 511 sl 5:=lk0 511 212 sl 5 xi
theorem fE:sFV 3444 8191 [86,896,1157,2328,4704,7168] 8:=lk 8191 3444 [86,896,1157,2328,4704,7168] 8 x1r 2080 2209 [(1023,7),(8105,6)] (bc (cv 4605347135881 f1t) (bc (cv (packWord64 0xc21431c 0x42052462872c8309) f2g) Nz))
theorem f1v:sFV 212 511 sl 6:=lk0 511 212 sl 6 xi
theorem fF:sFV 6 15 [5,10,12] 3:=lk0 15 6 [5,10,12] 3 15
theorem f2h:sFV 1620 4095 su 8:=lk 4095 1620 su 8 xp 8521760 9586785 [(3647,7),(4039,7),(54,4),(325,4)] (bc (cv 9783771849 f1v) (bc (cv 0x21851c42062482872c9 f1v) (bc (cv 4468948087108 fF) (bc (cv 2182623748 fF) Nz))))
abbrev f1w_l:List (Nat×Nat):=[(8191,9),(58367,9),(64639,9),(65443,9)]
def f1w_w(c:List Op):Bool:=walk 65535 25976 x10 8521760 c 10 (starts 65535 25976 x10 8521760 8788065 10 f1w_l sP)
theorem f1w_0:f1w_w [.x,.l 4]=true:=by decide +kernel
theorem f1w_1:f1w_w [.x,.r 4]=true:=by decide +kernel
theorem f1w:sFV 25976 65535 sP 10:=lkS 65535 25976 sP 10 x10 8521760 8788065 f1w_l (bc (cv 0 f1u) (bc (cv 0x4408234b38c3cd fE) (bc (cv (packWord64 0x404108208528 0x92c830a34c38b3cd) fE) (bc (cv (packWord64 0x1431c420524628 0x72c830934a38b3cc) f2h) Nz)))) (.e (.s 4 .t .t)) (bc f1w_0 (bc f1w_1 Nz))
theorem f2i:sFV 3416 8191 [298,704,1100,2224,4864,7168] 7:=lk0 8191 3416 [298,704,1100,2224,4864,7168] 7 x1r
theorem f2j:sFV 1640 2047 sw 6:=lk0 2047 1640 sw 6 1073741823
theorem f2k:sFV 28008 131071 sN 9:=lk 131071 28008 sN 9 0xffffffffffffffffff 133152 141473 [(122357,8),(3839,7),(106959,7)] (bc (cv (packWord64 0x8210314 0x41851c63873c840a) f2i) (bc (cv 9817334475 f2j) (bc (cv 0x431851c63473c840a fq) Nz)))
theorem f2l:sFV 7280 16383 [658,1316,2104,4544,9728,14336] 7:=lk0 16383 7280 [658,1316,2104,4544,9728,14336] 7 x1p
theorem f2m:sFV 7280 8191 [56,448,1536,2706,5412,6144] 7:=lk0 8191 7280 [56,448,1536,2706,5412,6144] 7 x1r
theorem f1x:sFV 472 1023 [106,140,304,576,896] 6:=lk0 1023 472 [106,140,304,576,896] 6 33554431
theorem f1y:sFV 56432 131071 sM 9:=lk 131071 56432 sM 9 0xffffffffffffffffff 8521760 9054305 [(16383,8),(51199,8),(88283,7),(104813,7)] (bc (cv 0 f2l) (bc (cv 3720141 f2m) (bc (cv (packWord64 0xc310418 0x51c62c830938740a) f1x) (bc (cv (packWord64 0x820c314418 0x52062c83093c740a) f1x) Nz))))
theorem f1z:sFV 1880 2047 [138,304,556,1472,1536] 6:=lk0 2047 1880 [138,304,556,1472,1536] 6 1073741823
theorem f2n:sFV 27248 32767 sS 8:=lk 32767 27248 sS 8 xR 2080 2209 [(28525,7),(3803,6)] (bc (cv (packWord64 0xc214418520 0x62472882c934a38b) f1z) (bc (cv 0xc31041851c62472882c9 fe) Nz))
theorem f2o:sFV 884 1023 [44,192,330,688,768] 6:=lk0 1023 884 [44,192,330,688,768] 6 16777215
theorem fG:sFV 116 255 [44,74,176,192] 5:=lk0 255 116 [44,74,176,192] 5 65535
theorem f2p:sFV 7880 16383 [184,1792,2322,4644,9408,14336] 8:=lk 16383 7880 [184,1792,2322,4644,9408,14336] 8 x1S 2080 2209 [(14061,7),(10459,6)] (bc (cv (packWord64 0x820c314418 0x51c624928a307348) f2o) (bc (cv 0xc31041851c62c7348 fG) Nz))
theorem f1A:sFV 11608 16383 [588,1200,2090,4288,9984,14336] 8:=lk 16383 11608 [588,1200,2090,4288,9984,14336] 8 x1S 133152 141409 [(12095,7),(6399,7),(2005,6)] (bc (cv 0x432072482892ca34b f1z) (bc (cv 2921226 fq) (bc (cv 8942174618246 fG) Nz)))
theorem f2q:sFV 2672 4095 sc 6:=lk0 4095 2672 sc 6 xp
theorem f2r:sFV 911976 4194303 sC 11:=lk 4194303 911976 sC 11 (packWord64 0x1ffffffffffffff 0xffffffffffffffff) x16 2510987864161 [(3667519,10),(4043263,10),(32767,9),(261075,9),(3051215,9),(3084149,9),(4095,7)] (bc (cv (packWord64 (packWord64 0x2 0x4728830a34b38c3c) 0xe40f45048950d551) f2k) (bc (cv (packWord64 0x8408530a34b3c 0xf41048c4cd50e551) f1y) (bc (cv 540805 f2n) (bc (cv (packWord64 (packWord64 0x1031 0x841c52062472c830) 0x934a38b3cc40d44e) f2p) (bc (cv (packWord64 0x431891ca1c52862c 0xb3c744848c4ce54d) f1A) (bc (cv (packWord64 (packWord64 0x821031 0x4418918a1852862c) 0xb40744848c4ce54d) f1A) (bc (cv 540805 f2q) Nz)))))))
theorem f2s:sFV 12 31 [10,20,24] 3:=lk0 31 12 [10,20,24] 3 63
abbrev f2t_l:List (Nat×Nat):=[(11983,7),(14911,7),(511,6),(1907,6),(6613,6),(1603,4)]
def f2t_w(c:List Op):Bool:=walk 16383 2904 x1p xl c 9 (starts 16383 2904 x1p xl 40324970658 9 f2t_l [554,1472,2188,4400,9728,14336])
theorem f2t_0:f2t_w [.x,.l 10]=true:=by decide +kernel
theorem f2t_1:f2t_w [.x,.r 10,.l 8]=true:=by decide +kernel
theorem f2t_2:f2t_w [.x,.r 10,.r 8,.l 15]=true:=by decide +kernel
theorem f2t_3:f2t_w [.x,.r 10,.r 8,.r 15]=true:=by decide +kernel
theorem f2t:sFV 2904 16383 [554,1472,2188,4400,9728,14336] 9:=lkS 16383 2904 [554,1472,2188,4400,9728,14336] 9 x1p xl 40324970658 f2t_l (bc (cv 0x431851c62472882c934a fq) (bc (cv 40212825670474 fq) (bc (cv 0 fe) (bc (cv 0x103144185206247288 fG) (bc (cv 0x821831c42062c7308 fG) (bc (cv 6495158917 f2s) Nz)))))) (.e (.s 10 .t (.s 8 .t (.s 15 .t .t)))) (bc f2t_0 (bc f2t_1 (bc f2t_2 (bc f2t_3 Nz))))
theorem f2u:sFV 6768 32767 sq 8:=lk 32767 6768 sq 8 x1Q 32 32 [(4095,8)] (bc (cv 0 fd) Nz)
theorem f2v:sFV 31344 32767 s8 8:=lk 32767 31344 s8 8 xR 32 32 [(4095,8)] (bc (cv 0 fd) Nz)
theorem f2w:sFV 14960 32767 sZ 8:=lk 32767 14960 sZ 8 xR 32 32 [(28525,8)] (bc (cv (packWord64 0x820c314418520 0x62472882c934a38b) fc) Nz)
theorem f2x:sFV 15208 32767 sY 8:=lk 32767 15208 sY 8 xR 32 32 [(24271,8)] (bc (cv (packWord64 0x1851c 0x62472882c930a38b) fc) Nz)
theorem f2y:sFV 6456 16383 ss 8:=lk 16383 6456 ss 8 x1p 32 32 [(16159,8)] (bc (cv (packWord64 0x10720 0x52462882c930a34b) fc) Nz)
theorem f2z:sFV 6968 16383 ss 8:=lk 16383 6968 ss 8 x1S 32 32 [(14591,8)] (bc (cv 74050264670184267 fc) Nz)
theorem f2A:sFV 240240 524287 sJ 10:=lk 524287 240240 sJ 10 (packWord64 0x3ffffff 0xffffffffffffffff) xl 35995916385 [(32767,9),(244223,9),(493567,9),(522815,9),(384731,9),(454509,9)] (bc (cv 40486747022027 f2u) (bc (cv 0x2ca30b34c3cd40e44f f2v) (bc (cv 66812733875343 f2w) (bc (cv (packWord64 0x850c32c730834 0x938b3cc40d44e48f) f2x) (bc (cv (packWord64 (packWord64 0xc31 0x041861c72452882c) 0x930a38b3cc40d48e) f2y) (bc (cv (packWord64 (packWord64 0x820c31 0x441862072452882c) 0x934a38b3cc44d48e) f2z) Nz))))))
theorem f2B:sFV 1304 2047 sx 6:=lk0 2047 1304 sx 6 268435455
theorem f2C:sFV 150 255 [42,76,176,192] 6:=lk0 255 150 [42,76,176,192] 6 65535
theorem f2D:sFV 17240 32767 sV 9:=lk 32767 17240 sV 9 x1Q 8521760 9054370 [(28927,7),(1855,7),(3023,7),(27985,7)] (bc (cv 0x1891ca30734838b f2B) (bc (cv 8709767817 ff) (bc (cv x1P ff) (bc (cv (packWord64 0x10318 0x52022842c6347388) f2C) Nz))))
theorem f2E:sFV 32105 65535 s4 9:=lk 65535 32105 s4 9 x1O 8521760 9054305 [(56819,8),(65365,8),(1855,7),(45263,7)] (bc (cv (packWord64 0x10314418 0x51c620a3073883c9) f1e) (bc (cv (packWord64 0x8210318420524628 0x72c830934a38b3cc) fp) (bc (cv 4612914709129 ft) (bc (cv 0x1851c63073483c9 fb) Nz))))
theorem f2F:sFV 30288 32767 sW 6:=lk0 32767 30288 sW 6 xR
theorem f2G:sFV 7760 16383 [585,1170,2076,4320,9984,14336] 6:=lk0 16383 7760 [585,1170,2076,4320,9984,14336] 6 x1p
theorem f1B:sFV 11984 16383 [533,1248,2118,4248,9984,14336] 6:=lk0 16383 11984 [533,1248,2118,4248,9984,14336] 6 x1S
theorem fr:sFV 208 255 sB 3:=lk0 255 208 sB 3 32767
theorem fH:sFV 84 127 [22,37,88,96] 3:=lk0 127 84 [22,37,88,96] 3 4095
abbrev f2H_l:List (Nat×Nat):=[(32767,7),(231423,7),(260973,7),(261558,7),(1823,4),(2019,4),(14445,4),(14518,4),(23309,4),(28066,4),(165142,4),(186628,4),(197473,4),(223520,4)]
def f2H_w(c:List Op):Bool:=walk 262143 128592 (packWord64 0x1ffff 0xffffffffffffffff) (packWord64 0x82082 0x0820820820820820) c 9 (starts 262143 128592 (packWord64 0x1ffff 0xffffffffffffffff) (packWord64 0x82082 0x0820820820820820) (packWord64 0x96596 0x59659659658a28a2) 9 f2H_l sL)
theorem f2H_0:f2H_w [.x,.l 4]=true:=by decide +kernel
theorem f2H_1:f2H_w [.x,.r 4,.l 1,.x,.l 11]=true:=by decide +kernel
theorem f2H_2:f2H_w [.x,.r 4,.l 1,.x,.r 11]=true:=by decide +kernel
theorem f2H_3:f2H_w [.x,.r 4,.r 1,.l 1]=true:=by decide +kernel
theorem f2H_4:f2H_w [.x,.r 4,.r 1,.r 1,.l 1,.x,.l 3]=true:=by decide +kernel
theorem f2H_5:f2H_w [.x,.r 4,.r 1,.r 1,.l 1,.x,.r 3,.l 5]=true:=by decide +kernel
theorem f2H_6:f2H_w [.x,.r 4,.r 1,.r 1,.l 1,.x,.r 3,.r 5,.l 1,.x,.l 23]=true:=by decide +kernel
theorem f2H_7:f2H_w [.x,.r 4,.r 1,.r 1,.l 1,.x,.r 3,.r 5,.l 1,.x,.r 23]=true:=by decide +kernel
theorem f2H_8:f2H_w [.x,.r 4,.r 1,.r 1,.l 1,.x,.r 3,.r 5,.r 1,.l 7]=true:=by decide +kernel
theorem f2H_9:f2H_w [.x,.r 4,.r 1,.r 1,.l 1,.x,.r 3,.r 5,.r 1,.r 7,.l 15]=true:=by decide +kernel
theorem f2H_10:f2H_w [.x,.r 4,.r 1,.r 1,.l 1,.x,.r 3,.r 5,.r 1,.r 7,.r 15]=true:=by decide +kernel
theorem f2H_11:f2H_w [.x,.r 4,.r 1,.r 1,.r 1,.l 1]=true:=by decide +kernel
theorem f2H_12:f2H_w [.x,.r 4,.r 1,.r 1,.r 1,.r 1,.l 1,.x,.l 13]=true:=by decide +kernel
theorem f2H_13:f2H_w [.x,.r 4,.r 1,.r 1,.r 1,.r 1,.l 1,.x,.r 13,.l 6]=true:=by decide +kernel
theorem f2H_14:f2H_w [.x,.r 4,.r 1,.r 1,.r 1,.r 1,.l 1,.x,.r 13,.r 6]=true:=by decide +kernel
theorem f2H_15:f2H_w [.x,.r 4,.r 1,.r 1,.r 1,.r 1,.r 1,.l 7]=true:=by decide +kernel
theorem f2H_16:f2H_w [.x,.r 4,.r 1,.r 1,.r 1,.r 1,.r 1,.r 7,.l 1,.x,.l 12]=true:=by decide +kernel
theorem f2H_17:f2H_w [.x,.r 4,.r 1,.r 1,.r 1,.r 1,.r 1,.r 7,.l 1,.x,.r 12]=true:=by decide +kernel
theorem f2H_18:f2H_w [.x,.r 4,.r 1,.r 1,.r 1,.r 1,.r 1,.r 7,.r 1,.l 2]=true:=by decide +kernel
theorem f2H_19:f2H_w [.x,.r 4,.r 1,.r 1,.r 1,.r 1,.r 1,.r 7,.r 1,.r 2,.l 1,.x,.l 5]=true:=by decide +kernel
theorem f2H_20:f2H_w [.x,.r 4,.r 1,.r 1,.r 1,.r 1,.r 1,.r 7,.r 1,.r 2,.l 1,.x,.r 5,.l 16]=true:=by decide +kernel
theorem f2H_21:f2H_w [.x,.r 4,.r 1,.r 1,.r 1,.r 1,.r 1,.r 7,.r 1,.r 2,.l 1,.x,.r 5,.r 16]=true:=by decide +kernel
theorem f2H_22:f2H_w [.x,.r 4,.r 1,.r 1,.r 1,.r 1,.r 1,.r 7,.r 1,.r 2,.r 1,.l 1]=true:=by decide +kernel
theorem f2H_23:f2H_w [.x,.r 4,.r 1,.r 1,.r 1,.r 1,.r 1,.r 7,.r 1,.r 2,.r 1,.r 1,.l 1]=true:=by decide +kernel
theorem f2H_24:f2H_w [.x,.r 4,.r 1,.r 1,.r 1,.r 1,.r 1,.r 7,.r 1,.r 2,.r 1,.r 1,.r 1,.l 7]=true:=by decide +kernel
theorem f2H_25:f2H_w [.x,.r 4,.r 1,.r 1,.r 1,.r 1,.r 1,.r 7,.r 1,.r 2,.r 1,.r 1,.r 1,.r 7,.l 11]=true:=by decide +kernel
theorem f2H_26:f2H_w [.x,.r 4,.r 1,.r 1,.r 1,.r 1,.r 1,.r 7,.r 1,.r 2,.r 1,.r 1,.r 1,.r 7,.r 11,.l 6]=true:=by decide +kernel
theorem f2H_27:f2H_w [.x,.r 4,.r 1,.r 1,.r 1,.r 1,.r 1,.r 7,.r 1,.r 2,.r 1,.r 1,.r 1,.r 7,.r 11,.r 6,.l 7]=true:=by decide +kernel
theorem f2H_28:f2H_w [.x,.r 4,.r 1,.r 1,.r 1,.r 1,.r 1,.r 7,.r 1,.r 2,.r 1,.r 1,.r 1,.r 7,.r 11,.r 6,.r 7]=true:=by decide +kernel
theorem f2H:sFV 128592 262143 sL 9:=lkS 262143 128592 sL 9 (packWord64 0x1ffff 0xffffffffffffffff) (packWord64 0x82082 0x0820820820820820) (packWord64 0x96596 0x59659659658a28a2) f2H_l (bc (cv 4812545208583 f2F) (bc (cv 16311702606 f2G) (bc (cv (packWord64 (packWord64 0x820c31 0x4918a1441852c630) 0x734b3883cc40e44d) f1B) (bc (cv (packWord64 (packWord64 0x4108910a1 0x421c31c42852c630) 0xb3473883ce40c44d) f1B) (bc (cv 0x2004081206247288 fr) (bc (cv 0x41411851c3206248287 fr) (bc (cv 0x820c31441852c6307348 fr) (bc (cv 0x410841421c32c6308347 fr) (bc (cv 0x820c32042452c6307388 fr) (bc (cv (packWord64 0x411421c 0x32042852c6347388) fr) (bc (cv 0x842012833c7446 fH) (bc (cv 0x842012c23053833c7446 fH) (bc (cv 0x2144185201243407446 fH) (bc (cv (packWord64 0x14420 0x12c2345383407446) fH) Nz)))))))))))))) (.e (.s 4 .t (.s 1 (.e (.s 11 .t .t)) (.s 1 .t (.s 1 (.e (.s 3 .t (.s 5 .t (.s 1 (.e (.s 23 .t .t)) (.s 7 .t (.s 15 .t .t)))))) (.s 1 .t (.s 1 (.e (.s 13 .t (.s 6 .t .t))) (.s 7 .t (.s 1 (.e (.s 12 .t .t)) (.s 2 .t (.s 1 (.e (.s 5 .t (.s 16 .t .t))) (.s 1 .t (.s 1 .t (.s 7 .t (.s 11 .t (.s 6 .t (.s 7 .t .t))))))))))))))))) (bc f2H_0 (bc f2H_1 (bc f2H_2 (bc f2H_3 (bc f2H_4 (bc f2H_5 (bc f2H_6 (bc f2H_7 (bc f2H_8 (bc f2H_9 (bc f2H_10 (bc f2H_11 (bc f2H_12 (bc f2H_13 (bc f2H_14 (bc f2H_15 (bc f2H_16 (bc f2H_17 (bc f2H_18 (bc f2H_19 (bc f2H_20 (bc f2H_21 (bc f2H_22 (bc f2H_23 (bc f2H_24 (bc f2H_25 (bc f2H_26 (bc f2H_27 (bc f2H_28 Nz)))))))))))))))))))))))))))))
theorem f2I:sFV 672 4095 s6 6:=lk0 4095 672 s6 6 134217727
theorem f1C:sFV 12960 32767 sq 8:=lk 32767 12960 sq 8 0x3ffffffffffff 32 33 [(4095,7)] (bc (cv 0 f2I) Nz)
theorem fx:sFV 70 127 [26,44,80,96] 6:=lk0 127 70 [26,44,80,96] 6 4095
theorem f2J:sFV 5852 8191 [141,304,1046,2088,4544,7680] 8:=lk 8191 5852 [141,304,1046,2088,4544,7680] 8 0xffffffffff 2080 2340 [(338,4),(2569,4)] (bc (cv 4471112868356 fF) (bc (cv 3273925316 fF) Nz))
theorem fa:sFV 108 255 sB 6:=lk0 255 108 sB 6 65535
theorem fT:sFV 952 2047 [28,224,585,1170,1792] 7:=lk0 2047 952 [28,224,585,1170,1792] 7 1073741823
theorem f1D:sFV 13712 65535 si 8:=lk 65535 13712 si 8 x1O xl 35995916385 [(4095,7),(30583,7),(48059,7),(56797,7),(61695,7),(65295,7)] (bc (cv 0 fz) (bc (cv x23 fk) (bc (cv (packWord64 0xc310714814914 0x42452c630a34b3cc) fk) (bc (cv (packWord64 0x820c310710 0x810910a3043853c6) fk) (bc (cv 0x4314730934b38a3cc fz) (bc (cv (packWord64 0x4304420524728 0x82c630934b38c3ca) fz) Nz))))))
theorem fy:sFV 57 127 [26,44,80,96] 6:=lk0 127 57 [26,44,80,96] 6 4095
theorem fU:sFV 1245 2047 [146,292,568,1472,1536] 7:=lk 2047 1245 [146,292,568,1472,1536] 7 268435455 32 34 [(455,5)] (bc (cv 6511415814 f5) Nz)
theorem f1E:sFV 13 31 [10,16,28] 3:=lk0 31 13 [10,16,28] 3 63
theorem f2K:sFV 825 1023 [120,146,292,576,896] 7:=lk 1023 825 [120,146,292,576,896] 7 16777215 133152 145635 [(91,4),(109,4),(391,4)] (bc (cv 3272622469 f1E) (bc (cv 8936804860293 f1E) (bc (cv 1851909 fw) Nz)))
theorem fV:sFV 2603 8191 [85,896,1158,2328,4704,7168] 7:=lk0 8191 2603 [85,896,1158,2328,4704,7168] 7 x1r
theorem f2L:sFV 679 4095 su 7:=lk0 4095 679 su 7 xc
theorem fW:sFV 203 511 [21,96,166,344,384] 5:=lk0 511 203 [21,96,166,344,384] 5 xi
theorem f2M:sFV 10795 65535 sO 9:=lk 65535 10795 sO 9 xQ x16 2443358640225 [(8191,8),(58367,8),(64639,8),(65450,8),(7033,6),(27679,6),(41703,6)] (bc (cv 0 fV) (bc (cv 0x440851c934c38b3cd fV) (bc (cv (packWord64 0x4408504608728 0x92ca30834c38d3cb) fV) (bc (cv (packWord64 (packWord64 0x410 0xc21431c420524628) 0x72c830934a38b3cc) f2L) (bc (cv (packWord64 0xc210314 0x41852062472c8309) fW) (bc (cv 44404714013577 fW) (bc (cv 0x1441851c62473483c9 fW) Nz)))))))
theorem f2N:sFV 105 255 [20,70,152,224] 5:=lk0 255 105 [20,70,152,224] 5 65535
theorem f2O:sFV 45 127 [10,16,92,96] 5:=lk0 127 45 [10,16,92,96] 5 4095
theorem f2P:sFV 541 1023 [82,164,312,704,768] 7:=lk 1023 541 [82,164,312,704,768] 7 33554431 2080 2145 [(255,6),(319,6)] (bc (cv 0x84086107088103 f2N) (bc (cv 0x860c3104107205 f2O) Nz))
lemma sol2015:root 2015:=killP (Ms:=63366237947) (Ks:=11) (by decide +kernel) (cv (packWord64 (packWord64 (packWord64 0x70460c8112 0x04500f0ce2502942) 0xcd48b48a54c5935c) 0x97837c28448918c1) f1G)
lemma sol2031:root 2031:=killP (Ms:=732871360) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0x18f2492c730e3 0x043c64434904cb54) 0xc5ca60d6426c5741) f11)
lemma sol2039:root 2039:=killP (Ms:=11451115) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0x80490cf14714b0 0x0c25000a30434600) 0xe4424834c554d5c1) fL)
lemma sol2043:root 2043:=killP (Ms:=732871360) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0x18e1cf2502cd2c31 0x8524744148a4cb54) 0xc5c96046466c8742) f1J)
lemma sol2045:root 2045:=killP (Ms:=11451115) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0xc0480c91471 0x4a04314530b3443c) 0x64424904ce54f5cd) f17)
lemma sol2046:root 2046:=killP (Ms:=54774205683) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0x70450431411501 0xcf28e2cd48c4cb58) 0xa5c97887c68848c2) f18)
abbrev u2047 : List Nat := [xe,xh,xk,xo,xt,xz,xE,xT,x11,x1f,70386196743184]
lemma q2:CB 12 u2047 549764988928 8388608:=clf (cv 79391469873601 f8)
lemma qv:CB 12 u2047 137438955712 2112:=clf (cv 26670726392129 f0)
lemma q1t:CB 12 u2047 0xacb0002c02cb 687196864587:=clf (cv x2m fs)
lemma q1u:CB 12 u2047 0xa5a009240240 35871585730624:=clf (cv (packWord64 (packWord64 0x18b2 0x4c4885496046c694) 0xa9c7a02a83b45bc1) fh)
abbrev q1v:=cj 45 0x8dbfffffffff x2k q1t q1u
abbrev q1w:=cj 37 0x8d9fffffffff x1e qv q1v
lemma qw:CB 12 u2047 1100098830336 x1q:=clf (cv 0x604643741a02 f0)
abbrev q1x:=cj 40 x1y x1e q1w qw
lemma q8:CB 12 u2047 68719476771 68719476739:=clf (cv 207300598018 f3)
abbrev q1y:=cj 36 xN x1e q1x q8
abbrev q1z:=cj 39 xx x8 q2 q1y
lemma q1A:CB 12 u2047 0x8cc0000c3000 4947802333184:=clf (cv (packWord64 0x3063444894c 0x89829c7a85ac3bc1) f1)
lemma qx:CB 12 u2047 274878050304 274877915136:=clf (cv 52996746779010 f0)
abbrev q1B:=cj 38 xN 4965014760783 q1A qx
abbrev q1C:=cj 39 xx xm q2 q1B
abbrev q1D:=cj 42 x1v x8 q1z q1C
lemma q1E:CB 12 u2047 0x8d80030c0000 9345865613312:=clf (cv (packWord64 0x4884c960464 0x69c7a02a83ac5bc1) f1)
abbrev q1F:=cj 40 xN 9363061271887 q1E qw
abbrev q1G:=cj 39 xx x2f q2 q1F
lemma q1H:CB 12 u2047 0x8ca0000c00c0 0xca000000040:=clf (cv (packWord64 0x1894864c 0x49479c2a85ac3bc1) f6)
abbrev q1I:=cj 37 xN 0xc8401f0ed4f qv q1H
abbrev q1J:=cj 39 xx 0xc0401f0ed4f q2 q1I
abbrev q1K:=cj 42 x1v x2f q1G q1J
abbrev q1L:=cj 43 xf x8 q1D q1K
lemma q1M:CB 12 u2047 0x8c5000003003 0x800000002003:=clf (cv (packWord64 0x804930434 0x6907982a83ac5bc1) f4)
abbrev q1N:=cj 38 x1x x9 q1M qx
abbrev q1O:=cj 36 xx x9 q1N q8
lemma q1P:CB 12 u2047 0x8d90030c0003 0x848001000003:=clf (cv (packWord64 (packWord64 0xb0 0x4648c4c860a64490) 0x59c7a03a89ac2bc1) f9)
abbrev q1Q:=cj 40 x1y x1i q1P qw
abbrev q1R:=cj 36 xN x1i q1Q q8
abbrev q1S:=cj 39 xx xZ q2 q1R
abbrev q1T:=cj 42 x1v x9 q1O q1S
lemma q1U:CB 12 u2047 0x8c30000000c3 0x882000000043:=clf (cv (packWord64 0x404618818 0x9902947a83ac5bc1) f2)
abbrev q1V:=cj 37 x1x x1j qv q1U
abbrev q1W:=cj 36 xx x1j q1V q8
lemma q1X:CB 12 u2047 0x8cd0000c3003 0x8c8000002003:=clf (cv (packWord64 (packWord64 0x70 0x4b30634a4884cc90) 0x39829c4a85ac9bc1) f7)
abbrev q1Y:=cj 38 x1y x1W q1X qx
abbrev q1Z:=cj 36 xN x1W q1Y q8
abbrev q20:=cj 39 xx 0x8c0401f0ed4f q2 q1Z
abbrev q21:=cj 42 x1v x1j q1W q20
abbrev q22:=cj 43 xf x9 q1T q21
abbrev q23:=cj 47 xc x8 q1L q22
lemma sol2047:root 2047:=extension 2047 12 u2047 (fun w : Nat => if w=63 then xe else if w=4032 then xh else if w=258048 then xk else if w=xM then xo else if w=xH then xt else if w=xG then xz else if w=xI then xE else if w=xJ then xT else if w=xK then x11 else if w=xL then x1f else if w=xF then 70386196743184 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cubeDone q23)
lemma sol3039:root 3039:=killP (Ms:=24702185495) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0x804908c1073043 0x4638b40348e4cf51) 0x058d7827c580a881) fD)
lemma sol3055:root 3055:=killP (Ms:=460175040) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0x18f24928730e3 0x043c64034904cb54) 0xc58a60d6426c5701) f11)
lemma sol3063:root 3063:=killP (Ms:=7190235) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0x80490cf10710b0 0x0c25010a30434610) 0xe4024834c554d581) fL)
lemma sol3067:root 3067:=killP (Ms:=24702185495) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0x404a08e1033021 0x0938d4014884cc51) 0x05877867cb80f885) f18)
lemma sol3069:root 3069:=killP (Ms:=7190235) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0xc0480c91071 0x0a04328130b3443c) 0x64024904ce54f58d) f17)
lemma sol3070:root 3070:=killP (Ms:=28998108891) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0xd0c910118f1 0xc624b2454904c854) 0xc58778e7c484a883) f1N)
abbrev u3071 : List Nat := [xe,xh,xk,xo,xt,xz,xE,xT,x11,x1f,xg]
lemma q9:CB 12 u3071 549760794624 4194304:=clf (cv 79391469611457 f8)
lemma qy:CB 12 u3071 137438954688 1088:=clf (cv 26670726129985 f0)
lemma qX:CB 12 u3071 2219424350208 17179869184:=clf (cv 0x7837c4882a41 f8)
lemma q24:CB 12 u3071 0xacb0002c02cb 687196864587:=clf (cv x2m fs)
lemma q25:CB 12 u3071 0xa70249000000 37383412121600:=clf (cv (packWord64 0x6046c678884 0x9a02a47a83b45bc1) f1)
abbrev q26:=cj 45 0x8fbfffffffff 2903430458703 q24 q25
lemma qY:CB 12 u3071 1099830394880 x1q:=clf (cv 0x604643701a02 f0)
abbrev q27:=cj 40 0x8ebfffffffff 2903430458703 q26 qY
abbrev q28:=cj 41 0x8cbfffffffff x2k qX q27
abbrev q29:=cj 37 x1y x1e qy q28
lemma ql:CB 12 u3071 68719476755 68719476739:=clf (cv 207300335874 f3)
abbrev q2a:=cj 36 xN x1e q29 ql
abbrev q2b:=cj 39 xx x8 q9 q2a
lemma q2c:CB 12 u3071 0x8d80030c0000 9345865613312:=clf (cv (packWord64 0x4884c960464 0x69c7a02a83ac5bc1) f1)
abbrev q2d:=cj 40 xN 9363061271887 q2c qY
abbrev q2e:=cj 39 xx x2f q9 q2d
abbrev q2f:=cj 43 x1u x8 q2b q2e
lemma q2g:CB 12 u3071 0x8cc0000c3000 4947802333184:=clf (cv (packWord64 0x3063444894c 0x89829c7a85ac3bc1) f1)
lemma qz:CB 12 u3071 274877984768 274877915136:=clf (cv 52996746516866 f0)
abbrev q2h:=cj 38 xN 4965014760783 q2g qz
abbrev q2i:=cj 39 xx xm q9 q2h
lemma q2j:CB 12 u3071 0x8ca0000c00c0 0xca000000040:=clf (cv (packWord64 0x1894864c 0x49479c2a85ac3bc1) f6)
abbrev q2k:=cj 37 xN 0xc8401f0ed4f qy q2j
abbrev q2l:=cj 39 xx 0xc0401f0ed4f q9 q2k
abbrev q2m:=cj 43 x1u xm q2i q2l
abbrev q2n:=cj 42 xf x8 q2f q2m
lemma q2o:CB 12 u3071 0x8c5000003003 0x800000002003:=clf (cv (packWord64 0x804930434 0x6907982a83ac5bc1) f4)
abbrev q2p:=cj 38 x1x x9 q2o qz
abbrev q2q:=cj 36 xx x9 q2p ql
lemma q2r:CB 12 u3071 0x8c30000000c3 0x882000000043:=clf (cv (packWord64 0x404618818 0x9902947a83ac5bc1) f2)
abbrev q2s:=cj 37 x1x x1j qy q2r
abbrev q2t:=cj 36 xx x1j q2s ql
abbrev q2u:=cj 43 x1u x9 q2q q2t
lemma q2v:CB 12 u3071 0x949000140005 0x848000100005:=clf (cv (packWord64 0x608448950 0x89029c7a85b03bc1) f2)
lemma q2w:CB 12 u3071 0x965140005005 0x960000004005:=clf (cv (packWord64 (packWord64 0x70 0x8b30638a78880c90) 0x3982a44a85b09bc1) f7)
abbrev q2x:=cj 44 0x86dfffffffff 0x868401f0ed4f q2v q2w
abbrev q2y:=cj 41 0x84dfffffffff x1i qX q2x
abbrev q2z:=cj 38 0x849fffffffff x1i q2y qz
abbrev q2A:=cj 36 0x848fffffffff x1i q2z ql
abbrev q2B:=cj 39 x1u xZ q9 q2A
abbrev q2C:=cj 42 xf x9 q2u q2B
abbrev q2D:=cj 47 xc x8 q2n q2C
lemma sol3071:root 3071:=extension 3071 12 u3071 (fun w : Nat => if w=63 then xe else if w=4032 then xh else if w=258048 then xk else if w=xM then xo else if w=xH then xt else if w=xG then xz else if w=xI then xE else if w=xJ then xT else if w=xK then x11 else if w=xL then x1f else if w=xl then xg else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cubeDone q2D)
lemma sol3551:root 3551:=killP (Ms:=27269632025) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0xe0cd10f0c83 0xc740948b54a58c60) 0x46c3706782841885) fj)
lemma sol3567:root 3567:=killP (Ms:=27269632025) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0xc0ca10b3093 0xc740848f54d58e60) 0x56c1702786843884) fj)
lemma sol3575:root 3575:=killP (Ms:=7190235) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0xf04e0cd1101 0x861c42421c924810) 0x740c4854c354158a) f1a)
lemma sol3579:root 3579:=killP (Ms:=62292471424) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0x1cc2452891c634a3 0xc14074434d054d58) 0xf5ce7cb8428888c4) f1b)
lemma sol3581:root 3581:=killP (Ms:=61203521145) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0xf0cd1101 0x4e24128a2c30c940) 0xc44678884288b8c4) f1c)
lemma sol3582:root 3582:=killP (Ms:=62292233914) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0x4a0c11071431cc0 0x452891c64d054d58) 0xf5ce7cb8428888c4) f1b)
abbrev u3583 : List Nat := [xe,xh,xk,xo,xt,xz,xE,xT,x11,xj,xg]
lemma qm:CB 12 u3583 274877952000 40960:=clf (cv 52996746258817 f0)
lemma qn:CB 12 u3583 68719476747 11:=clf (cv 50612481 f3)
lemma qA:CB 12 u3583 549758697472 2097152:=clf (cv 79391469349313 f8)
lemma q2E:CB 12 u3583 0xa4f000451451 893357392961:=clf (cv (packWord64 (packWord64 0xe10f1852863 0x0840948b58c90d94) 0x49879caa82b43bc1) fP)
abbrev q2F:=cj 39 0xa47fffffffff x2j qA q2E
abbrev q2G:=cj 36 x1n xP qn q2F
abbrev q2H:=cj 38 x14 x8 qm q2G
lemma qa:CB 12 u3583 137438954176 137438953536:=clf (cv 26670725863746 f0)
abbrev q2I:=cj 37 xd x8 q2H qa
lemma q2J:CB 12 u3583 0xa64440011000 4690104287232:=clf (cv (packWord64 0x30940878688 0x4987a42a85b43bc1) f1)
lemma qZ:CB 12 u3583 2210834415616 2199023255552:=clf (cv 0x7837c4841a42 f8)
abbrev q2K:=cj 41 xO 4690136853839 q2J qZ
abbrev q2L:=cj 38 xd xm qm q2K
abbrev q2M:=cj 42 xq x8 q2I q2L
lemma q2N:CB 12 u3583 0xa54011011000 35459266772992:=clf (cv x24 f1)
lemma q10:CB 12 u3583 1099696177152 x1q:=clf (cv 0x6046436c1a02 f0)
abbrev q2O:=cj 40 xO 35476462431567 q2N q10
abbrev q2P:=cj 38 xd xr qm q2O
lemma q2Q:CB 12 u3583 0xa45000011011 39926015983617:=clf (cv x2b f6)
abbrev q2R:=cj 36 xO x27 qn q2Q
abbrev q2S:=cj 38 xd x1I qm q2R
abbrev q2T:=cj 42 xq xr q2P q2S
abbrev q2U:=cj 45 xf x8 q2M q2T
lemma q2V:CB 12 u3583 0xa52011000440 0x800001000440:=clf (cv (packWord64 0x18928860670 0x4947a02a85b43bc1) f4)
abbrev q2W:=cj 40 x14 x9 q2V q10
abbrev q2X:=cj 37 xd x9 q2W qa
lemma q2Y:CB 12 u3583 0xa4a000440440 0x848000400440:=clf (cv (packWord64 0x18628448958 0x89429c7a85b43bc1) f2)
abbrev q2Z:=cj 39 x14 xZ qA q2Y
abbrev q30:=cj 37 xd xZ q2Z qa
abbrev q31:=cj 42 xq x9 q2X q30
lemma q32:CB 12 u3583 0xa43000000451 0xa01000000441:=clf (cv (packWord64 0x810918428 0x6907942a83b45bc1) f2)
abbrev q33:=cj 36 x14 xB qn q32
abbrev q34:=cj 37 xd xB q33 qa
lemma q35:CB 12 u3583 0xc4a000840840 0x848000800840:=clf (cv (packWord64 0x1862c44895c 0x89429c7a85b83bc1) f2)
lemma q36:CB 12 u3583 0xe23c00000c30 0xe01400000c00:=clf (cv (packWord64 (packWord64 0x1 0x0c14810788a8c690) 0x4943a42b49b85bc1) f7)
abbrev q37:=cj 46 0xa6bfffffffff x2D q35 q36
abbrev q38:=cj 41 0xa4bfffffffff x2D q37 qZ
abbrev q39:=cj 39 x2C 0xa41401f0ed4f qA q38
abbrev q3a:=cj 36 x14 x1a qn q39
abbrev q3b:=cj 37 xd x1a q3a qa
abbrev q3c:=cj 42 xq xB q34 q3b
abbrev q3d:=cj 45 xf x9 q31 q3c
abbrev q3e:=cj 47 xc x8 q2U q3d
lemma sol3583:root 3583:=extension 3583 12 u3583 (fun w : Nat => if w=63 then xe else if w=4032 then xh else if w=258048 then xk else if w=xM then xo else if w=xH then xt else if w=xG then xz else if w=xI then xE else if w=xJ then xT else if w=xK then x11 else if w=xF then xj else if w=xl then xg else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cubeDone q3e)
lemma sol3807:root 3807:=killP (Ms:=22906490901) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0xe08d10f0881 0x0740948b50a58c60) 0x4683706782801885) fj)
lemma sol3823:root 3823:=killP (Ms:=22906490901) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0xc08a10b3093 0x8740848f50d58e60) 0x5681702786803884) fj)
lemma sol3831:root 3831:=killP (Ms:=391999511) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0xf04e08d11008b0 0x4a00940c4854c350) 0x1587606644682708) f1d)
lemma sol3835:root 3835:=killP (Ms:=392000960) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0x18f1d020d28e2052 0x8728140348b4cc50) 0x958a606648682704) f1d)
lemma sol3837:root 3837:=killP (Ms:=8255455) (Ks:=11) (by decide +kernel) (cv (packWord64 (packWord64 (packWord64 0x13051090 0x0d21141841c22012) 0x4328530e30c38b24) 0xd1cf1c750654858a) f1Y)
lemma sol3838:root 3838:=killP (Ms:=59070221815) (Ks:=11) (by decide +kernel) (cv (packWord64 (packWord64 (packWord64 0x9047081 0x1430541d31502922) 0xd11cf04e50b58d5c) 0xc78a7c88028868c4) f23)
abbrev u3839 : List Nat := [xe,xh,xk,xo,xt,xz,xE,xT,xn,xj,xg]
lemma qb:CB 12 u3839 274877935616 24576:=clf (cv 52996745996673 f0)
lemma qB:CB 12 u3839 549757648896 1048576:=clf (cv 79391469087169 f8)
lemma qC:CB 12 u3839 68719476743 7:=clf (cv 207299291393 f3)
lemma q11:CB 12 u3839 137438953920 320:=clf (cv 26670725605697 f0)
lemma q3f:CB 12 u3839 0xb5f019659659 0xf001608449:=clf (cv (packWord64 (packWord64 (packWord64 (packWord64 0x100c 0xf10e19425329230c) 0x00b40a4185576086) 0xc670490d9519899d) 0x5a03a87b05b42bc1) f2a)
lemma q3g:CB 12 u3839 0xb23600000618 17815524344840:=clf (cv (packWord64 0xc910824c84688490 0x794aa42b05b43bc1) fh)
abbrev q3h:=cj 44 0xa7ffffffffff 0xf401f0ed4f q3f q3g
abbrev q3i:=cj 37 0xa7dfffffffff 910565633359 q11 q3h
abbrev q3j:=cj 36 0xa7cfffffffff x2l qC q3i
abbrev q3k:=cj 39 0xa74fffffffff xP qB q3j
abbrev q3l:=cj 38 x1B x8 qb q3k
lemma qc:CB 12 u3839 2206539448320 2199023255552:=clf (cv 0x7837c4801a42 f8)
abbrev q3m:=cj 41 x1b x8 q3l qc
lemma q3:CB 12 u3839 1099629068288 x1q:=clf (cv 0x604643681a02 f0)
abbrev q3n:=cj 40 xd x8 q3m q3
lemma q3o:CB 12 u3839 0xa64440011000 4690104287232:=clf (cv (packWord64 0x30940878688 0x4987a42a85b43bc1) f1)
abbrev q3p:=cj 38 0xa60fffffffff xm qb q3o
abbrev q3q:=cj 41 xd xm q3p qc
abbrev q3r:=cj 42 xq x8 q3n q3q
lemma q3s:CB 12 u3839 0xa54011011000 35459266772992:=clf (cv x24 f1)
abbrev q3t:=cj 38 x1b xr qb q3s
abbrev q3u:=cj 40 xd xr q3t q3
lemma q3v:CB 12 u3839 0xa45000011011 39926015983617:=clf (cv x2b f6)
abbrev q3w:=cj 36 xO x27 qC q3v
abbrev q3x:=cj 38 xd x1I qb q3w
abbrev q3y:=cj 42 xq xr q3u q3x
abbrev q3z:=cj 45 xf x8 q3r q3y
lemma q3A:CB 12 u3839 0xad00130004d3 0x800001000443:=clf (cv (packWord64 (packWord64 0xe04c10d1 0x8b1c918a60864470) 0x6a02a87ac3b45bc1) f2c)
lemma q3B:CB 12 u3839 0xaca0004c04c0 0x88a000400440:=clf (cv (packWord64 (packWord64 0x1 0x8a1cc4864c858794) 0x99c5a82ac4b43bc1) f7)
abbrev q3C:=cj 43 0xa5afffffffff 0x80a401f0ed4f q3A q3B
abbrev q3D:=cj 37 0xa58fffffffff x1s q11 q3C
abbrev q3E:=cj 39 x1b x9 qB q3D
abbrev q3F:=cj 40 xd x9 q3E q3
lemma q3G:CB 12 u3839 0xa78451440000 0x848401400000:=clf (cv (packWord64 (packWord64 0x48c5 0x8b6087057898869c) 0xaa02a43a87b44bc1) fC)
abbrev q3H:=cj 39 x1B xZ qB q3G
abbrev q3I:=cj 41 x1b xZ q3H qc
abbrev q3J:=cj 40 xd xZ q3I q3
abbrev q3K:=cj 42 xq x9 q3F q3J
lemma q3L:CB 12 u3839 0xa71451000011 0xa01401000001:=clf (cv (packWord64 (packWord64 0xb1 0x0c60670978588890) 0xaa03a42a84b47bc1) fC)
abbrev q3M:=cj 36 x1B xB qC q3L
abbrev q3N:=cj 41 x1b xB q3M qc
abbrev q3O:=cj 40 xd xB q3N q3
lemma q3P:CB 12 u3839 0xa74451011000 0xa44401000000:=clf (cv (packWord64 (packWord64 0x30c4 0x0860a70678b88798) 0x4a02a43a89b45bc1) f1p)
abbrev q3Q:=cj 38 x1B x1a qb q3P
abbrev q3R:=cj 41 x1b x1a q3Q qc
abbrev q3S:=cj 40 xd x1a q3R q3
abbrev q3T:=cj 42 xq xB q3O q3S
abbrev q3U:=cj 45 xf x9 q3K q3T
abbrev q3V:=cj 47 xc x8 q3z q3U
lemma sol3839:root 3839:=extension 3839 12 u3839 (fun w : Nat => if w=63 then xe else if w=4032 then xh else if w=258048 then xk else if w=xM then xo else if w=xH then xt else if w=xG then xz else if w=xI then xE else if w=xJ then xT else if w=xL then xn else if w=xF then xj else if w=xl then xg else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cubeDone q3V)
lemma sol3935:root 3935:=killP (Ms:=20719940819) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0xe04d10f1861 0xc528904b00a40c60) 0x46427087837c1887) f1q)
lemma sol3951:root 3951:=killP (Ms:=55630049280) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0x31034a40c44b48f4 0xc55895c660d64170) 0x774278e7c38888c4) f2d)
lemma sol3959:root 3959:=killP (Ms:=323826899) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0xe04d10f1861 0xc528904b00a40c48) 0x34c1587604642708) f1q)
lemma sol3963:root 3963:=killP (Ms:=62292471424) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0x1c524f2892c63413 0xcd4074434ca55058) 0xc5cb7c284e8888c4) fD)
lemma sol3965:root 3965:=killP (Ms:=54761045235) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0xf04d11014e1 0xc128a2c304914540) 0xc4467887c288b8c4) f1c)
lemma sol3966:root 3966:=killP (Ms:=54774205683) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0xd0411071431 0x101ca28c48f4c558) 0x95c678e7c28888c4) fD)
abbrev u3967 : List Nat := [xe,xh,xk,xo,xt,xz,xE,xu,xn,xj,xg]
lemma q4:CB 12 u3967 274877935616 24576:=clf (cv 52996712450433 f0)
lemma qo:CB 12 u3967 68719476743 7:=clf (cv 50350337 f3)
lemma q3W:CB 12 u3967 0xa47c40031c71 360777256001:=clf (cv (packWord64 (packWord64 (packWord64 0xe10d 0x14f1862852ca2894) 0x0844b7918908d290) 0xc944987a83b42bc1) f2e)
abbrev q3X:=cj 36 x1n xP qo q3W
lemma qd:CB 12 u3967 137438953920 137438953792:=clf (cv 26601972582722 f3)
abbrev q3Y:=cj 37 xO xP q3X qd
abbrev q3Z:=cj 38 xd x8 q4 q3Y
lemma q40:CB 12 u3967 0xa4c000451000 4672928612352:=clf (cv (packWord64 0x30940848658 0x49879c2a85b43bc1) f1)
lemma qp:CB 12 u3967 549757648896 549756862464:=clf (cv 79391418763714 f0)
abbrev q41:=cj 39 xO 4690136853839 q40 qp
abbrev q42:=cj 38 xd xm q4 q41
abbrev q43:=cj 42 xq x8 q3Z q42
lemma q44:CB 12 u3967 0xa54011011000 35459266772992:=clf (cv x24 f1)
lemma q45:CB 12 u3967 1099629068288 x1q:=clf (cv 0x604641683a02 f0)
abbrev q46:=cj 40 xO 35476462431567 q44 q45
abbrev q47:=cj 38 xd xr q4 q46
lemma q48:CB 12 u3967 0xa45000011011 39926015983617:=clf (cv x2b f6)
abbrev q49:=cj 36 xO x27 qo q48
abbrev q4a:=cj 38 xd x1I q4 q49
abbrev q4b:=cj 42 xq xr q47 q4a
abbrev q4c:=cj 45 xf x8 q43 q4b
lemma q4d:CB 12 u3967 0xa4a000440440 0x800000400440:=clf (cv (packWord64 0x18828948458 0x69479c2a83b45bc1) f4)
abbrev q4e:=cj 39 x14 x9 q4d qp
abbrev q4f:=cj 37 xd x9 q4e qd
lemma q4g:CB 12 u3967 0xe22c00000c00 0x800400000c00:=clf (cv (packWord64 0x2892c88868c 0x4947a42b45b83bc1) f4)
lemma q12:CB 12 u3967 2206539448320 2199023255552:=clf (cv 0x7837c1804a42 f8)
abbrev q4h:=cj 41 0xe02fffffffff x9 q4g q12
lemma q13:CB 12 u3967 0xc4e000861840 0xc44000800840:=clf (cv (packWord64 (packWord64 0x2 0xcb30844c4865ca94) 0x39849c2a85b89bc1) f7)
abbrev q4i:=cj 46 x2E x1U q4h q13
abbrev q4j:=cj 39 x1n x1U q4i qp
abbrev q4k:=cj 37 xO x1U q4j qd
abbrev q4l:=cj 38 xd xZ q4 q4k
abbrev q4m:=cj 42 xq x9 q4f q4l
lemma q4n:CB 12 u3967 0xa43000000451 0xa01000000441:=clf (cv (packWord64 0x810918428 0x6907942a83b45bc1) f2)
abbrev q4o:=cj 36 x14 xB qo q4n
abbrev q4p:=cj 37 xd xB q4o qd
lemma q4q:CB 12 u3967 0xe23c00000c30 0xa01400000c00:=clf (cv (packWord64 (packWord64 0x1 0x0c14810688a8c490) 0x7945a43b49b82bc1) f9)
abbrev q4r:=cj 41 0xe03fffffffff x1m q4q q12
abbrev q4s:=cj 46 0xa4ffffffffff 0xa45401f0ed4f q4r q13
abbrev q4t:=cj 36 x2E x1Y qo q4s
abbrev q4u:=cj 39 x1n x1Y q4t qp
abbrev q4v:=cj 37 xO x1Y q4u qd
abbrev q4w:=cj 38 xd x1a q4 q4v
abbrev q4x:=cj 42 xq xB q4p q4w
abbrev q4y:=cj 45 xf x9 q4m q4x
abbrev q4z:=cj 47 xc x8 q4c q4y
lemma sol3967:root 3967:=extension 3967 12 u3967 (fun w : Nat => if w=63 then xe else if w=4032 then xh else if w=258048 then xk else if w=xM then xo else if w=xH then xt else if w=xG then xz else if w=xI then xE else if w=xK then xu else if w=xL then xn else if w=xF then xj else if w=xl then xg else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cubeDone q4z)
lemma sol3999:root 3999:=killP (Ms:=20719940819) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0xd04e10f18a1 0xcb1cc00304440660) 0x76487097817c2885) fj)
lemma sol4015:root 4015:=killP (Ms:=255652800) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0x18d1ce2 0x1024f24c4834c450) 0xb54660164268a6c5) fD)
lemma sol4023:root 4023:=killP (Ms:=323826899) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0xd04e10f18a1 0xcb1cc00304440648) 0x14c2585607648709) fj)
lemma sol4027:root 4027:=killP (Ms:=323826899) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0xa04c10b1 0x8d1cf10e18140248) 0x34c6584607649708) fj)
lemma sol4029:root 4029:=killP (Ms:=7190235) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0xd04e0cf1101811 0xc224728a2851c628) 0x940c4834c454858b) fL)
lemma sol4030:root 4030:=killP (Ms:=7190235) (Ks:=10) (by decide +kernel) (cv (packWord64 (packWord64 0x470cd1021 0x0a1cc1100c334810) 0xe4044854c954f586) f1a)
abbrev u4031 : List Nat := [xe,xh,xk,xo,xt,xz,xA,xu,xn,xj,xg]
lemma qq:CB 12 u4031 68719476743 7:=clf (cv 137489303809 f3)
lemma qD:CB 12 u4031 1099629068288 16777216:=clf (cv 0x602643684a01 f8)
lemma qE:CB 12 u4031 137438953920 320:=clf (cv 26533286660417 f0)
lemma q4A:CB 12 u4031 0xb1b018600618 1305676350472:=clf (cv (packWord64 (packWord64 0xce10f24b24c5 0x455866c870990d94) 0xa9c4a07b02b43bc1) fP)
abbrev q4B:=cj 37 0xb19fffffffff 1185443540303 qE q4A
abbrev q4C:=cj 40 x2K xV qD q4B
abbrev q4D:=cj 36 x1o x8 qq q4C
lemma qe:CB 12 u4031 549757648896 549756862464:=clf (cv 79254013364674 f0)
abbrev q4E:=cj 39 x1c x8 q4D qe
lemma q4F:CB 12 u4031 0xb30618000000 18708877541376:=clf (cv (packWord64 0x6c970884688 0x4a07a42b05b43bc1) f1)
lemma q14:CB 12 u4031 2206539448320 2199023255552:=clf (cv 0x7817c3804a42 f8)
abbrev q4G:=cj 41 0xb10fffffffff 18708910107983 q4F q14
abbrev q4H:=cj 40 x1c 17609398480207 qD q4G
abbrev q4I:=cj 44 xq x8 q4E q4H
lemma q4J:CB 12 u4031 0xa54012012000 36283883724800:=clf (cv (packWord64 0x34440664870 0x9982a07a83b45bc1) f1)
lemma q4K:CB 12 u4031 0xa51012000012 40750649704450:=clf (cv (packWord64 0x4910864670 0x4907a02a85b43bc1) f6)
abbrev q4L:=cj 42 0xa15fffffffff x26 q4J q4K
lemma q15:CB 12 u4031 274877935616 274877931520:=clf (cv 52859290274178 f3)
abbrev q4M:=cj 38 x1X x26 q4L q15
abbrev q4N:=cj 40 x13 x1H qD q4M
abbrev q4O:=cj 36 xq xr qq q4N
abbrev q4P:=cj 45 xf x8 q4I q4O
lemma q4Q:CB 12 u4031 0xb0c000618000 0x800000608000:=clf (cv (packWord64 0x3c640454958 0x89829c7b05b43bc1) f4)
abbrev q4R:=cj 38 x1o x9 q4Q q15
abbrev q4S:=cj 39 x1c x9 q4R qe
lemma q4T:CB 12 u4031 0xb0a000600600 0x902000600400:=clf (cv (packWord64 0x24928854658 0x49479c2b05b43bc1) f2)
abbrev q4U:=cj 37 x1o x2y qE q4T
abbrev q4V:=cj 39 x1c x2y q4U qe
abbrev q4W:=cj 44 xq x9 q4S q4V
lemma q4X:CB 12 u4031 0xb09000600018 0xa01000600008:=clf (cv (packWord64 0xc810954458 0x69079c2b03b45bc1) f2)
abbrev q4Y:=cj 36 x1o xB qq q4X
abbrev q4Z:=cj 39 x1c xB q4Y qe
lemma q50:CB 12 u4031 0xd0a000a00a00 0x902000a00800:=clf (cv (packWord64 0x2492c85465c 0x49479c2b05b83bc1) f2)
lemma q51:CB 12 u4031 0xe29c00c00030 0xe01400c00000:=clf (cv (packWord64 (packWord64 0x10c1 0x4858b5c788a8c690) 0x49c3a42b49b85bc1) f7)
abbrev q52:=cj 46 0xb2bfffffffff x2J q50 q51
abbrev q53:=cj 41 0xb0bfffffffff x2J q52 q14
abbrev q54:=cj 37 x2K 0xb01401f0ed4f qE q53
abbrev q55:=cj 36 x1o x2I qq q54
abbrev q56:=cj 39 x1c x2I q55 qe
abbrev q57:=cj 44 xq xB q4Z q56
abbrev q58:=cj 45 xf x9 q4W q57
abbrev q59:=cj 47 xc x8 q4P q58
lemma sol4031:root 4031:=extension 4031 12 u4031 (fun w : Nat => if w=63 then xe else if w=4032 then xh else if w=258048 then xk else if w=xM then xo else if w=xH then xt else if w=xG then xz else if w=xJ then xA else if w=xK then xu else if w=xL then xn else if w=xF then xj else if w=xl then xg else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cubeDone q59)
abbrev u4063 : List Nat := [xe,xh,xk,xo,xt,xD,xA,xu,xn,xj,xg]
lemma q1:CB 12 u4063 35201551959056 17179870208:=clf (cv 17809157925697 f0)
lemma q5a:CB 12 u4063 46317279728981 35184388883781:=clf (cv (packWord64 (packWord64 0xe08f1101842052 0x8730808940a60b68) 0xc70d943a41ac2b46) f1w)
lemma q5b:CB 12 u4063 8800387989764 8796093022468:=clf (cv 8665438914 f3)
abbrev qF:=cj 43 37589553774591 xr q5a q5b
lemma q5c:CB 12 u4063 0xb070006db6db 35321817375819:=clf (cv (packWord64 (packWord64 (packWord64 0xe0510c610918f 0x1d224b24c0100040) 0x484954d64d359490) 0x594a982b03b47bc1) f2r)
lemma q5d:CB 12 u4063 17600775979528 17592186044424:=clf (cv 9722665730 f0)
abbrev q5e:=cj 44 0xa07fffffffff x25 q5c q5d
abbrev q5f:=cj 37 x19 xr qF q5e
abbrev q5g:=cj 45 xU x8 q1 q5f
lemma q0:CB 12 u4063 2200096997441 2199023255617:=clf (cv 212675861058 f3)
abbrev q5h:=cj 41 xw x8 q5g q0
lemma q5i:CB 12 u4063 0xa47000012492 35390530528258:=clf (cv (packWord64 0x4b10c04934440690 0xa947982a83b45bc1) fh)
abbrev q5j:=cj 37 x1A x1H qF q5i
lemma q5:CB 12 u4063 4400193994882 4398046511106:=clf (cv 4680499075714 f0)
abbrev q5k:=cj 42 x19 x1H q5j q5
abbrev q5l:=cj 45 xU xV q1 q5k
abbrev q5m:=cj 41 xw xV q5l q0
abbrev q5n:=cj 36 xY x8 q5h q5m
lemma q5o:CB 12 u4063 0xa25000011011 35459249995777:=clf (cv (packWord64 0x410630840 0x9902987a43b45bc1) f1)
abbrev q5p:=cj 45 xU xP q1 q5o
abbrev q5q:=cj 41 xw xP q5p q0
lemma q5r:CB 12 u4063 0xa34011011000 35459266772992:=clf (cv (packWord64 0x30840960470 0x6987a02a43b45bc1) f1)
lemma q5s:CB 12 u4063 0xa53012000492 36490042147842:=clf (cv (packWord64 0x4b10c04964470690 0xa947a03a82b45bc1) fg)
abbrev q5t:=cj 37 0xa71fffffffff x26 qF q5s
abbrev q5u:=cj 40 x1A 35545181908303 q5r q5t
abbrev q5v:=cj 42 x19 35545181908303 q5u q5
abbrev q5w:=cj 45 xU x2j q1 q5v
abbrev q5x:=cj 41 xw x2j q5w q0
abbrev q5y:=cj 36 xY xP q5q q5x
abbrev q5z:=cj 38 xf x8 q5n q5y
lemma q5A:CB 12 u4063 0x865000003003 0x800000002003:=clf (cv (packWord64 0x804930434 0x6907982a43a85bc1) f4)
abbrev q5B:=cj 42 xU x9 q5A q5
abbrev q5C:=cj 41 xw x9 q5B q0
lemma q5D:CB 12 u4063 x1R 0xa01000002003:=clf (cv x2V f9)
abbrev q5E:=cj 42 x19 x1m q5D q5
abbrev q5F:=cj 45 xU xW q1 q5E
abbrev q5G:=cj 41 xw xW q5F q0
abbrev q5H:=cj 36 xY x9 q5C q5G
lemma q5I:CB 12 u4063 0x871003000003 0x800001000003:=clf (cv (packWord64 0x904860664 0x4907a02a45a83bc1) f4)
lemma q5J:CB 12 u4063 0xa74013013000 0xa14001002000:=clf (cv (packWord64 (packWord64 0x3063 0x4740860a64b70c98) 0x5a09a42a83b44bc1) f1p)
abbrev q5K:=cj 40 x1A x2A q5I q5J
abbrev q5L:=cj 42 x19 x2A q5K q5
abbrev q5M:=cj 45 xU xX q1 q5L
abbrev q5N:=cj 41 xw xX q5M q0
lemma q5O:CB 12 u4063 x1R 0xa05000002003:=clf (cv x2W f7)
abbrev q5P:=cj 42 x19 x2B q5O q5
abbrev q5Q:=cj 45 xU x1h q1 q5P
abbrev q5R:=cj 41 xw x1h q5Q q0
abbrev q5S:=cj 36 xY xX q5N q5R
abbrev q5T:=cj 38 xf x9 q5H q5S
abbrev q5U:=cj 47 xc x8 q5z q5T
lemma sol4063:root 4063:=extension 4063 12 u4063 (fun w : Nat => if w=63 then xe else if w=4032 then xh else if w=258048 then xk else if w=xM then xo else if w=xH then xt else if w=xI then xD else if w=xJ then xA else if w=xK then xu else if w=xL then xn else if w=xF then xj else if w=xl then xg else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cubeDone q5U)
abbrev u4079 : List Nat := [xe,xh,xk,xo,xS,xD,xA,xu,xn,xj,xg]
lemma q6:CB 12 u4079 2199040032833 16777281:=clf (cv 212674292289 f3)
lemma q16:CB 12 u4079 46339481490752 2216208385344:=clf (cv (packWord64 (packWord64 0x20428538b4 0x0c49050e58f78a80) 0x8889943a46ac1b42) f1w)
lemma q5V:CB 12 u4079 0x9260002cb2c0 2336464347200:=clf (cv (packWord64 (packWord64 0x1891cb2483 0x0634a3c448d4ce54) 0xc947982a45b03bc1) f2t)
lemma q5W:CB 12 u4079 17592320262664 17592186044424:=clf (cv 9721092866 f0)
abbrev q5X:=cj 44 x2r 2353674644815 q5V q5W
abbrev q5Y:=cj 37 0xaa4fffffffff x1L q16 q5X
lemma qr:CB 12 u4079 35184640525328 35184372089856:=clf (cv 17809156348738 f0)
abbrev q5Z:=cj 45 0x8a4fffffffff x1L q5Y qr
abbrev q60:=cj 41 0x884fffffffff x8 q6 q5Z
lemma q7:CB 12 u4079 8796160131332 8796093022468:=clf (cv 8663866050 f3)
abbrev q61:=cj 43 xY x8 q60 q7
lemma q62:CB 12 u4079 0xa2c000451000 2473905356800:=clf (cv (packWord64 0x30940848658 0x49879c2a45b43bc1) f1)
abbrev q63:=cj 45 0x82cfffffffff x2c q62 qr
abbrev q64:=cj 41 x18 xP q6 q63
lemma q65:CB 12 u4079 0x86e0000c30c0 3161095938112:=clf (cv (packWord64 (packWord64 0x1 0x8930c34b4864c494) 0x798a9c3a45a82bc1) fg)
abbrev q66:=cj 37 0xaecfffffffff x2d q16 q65
lemma qs:CB 12 u4079 4398080065666 4398046511106:=clf (cv 4680497502850 f0)
abbrev q67:=cj 42 0xaacfffffffff x2d q66 qs
abbrev q68:=cj 45 x1w x2d q67 qr
abbrev q69:=cj 41 x1k x2l q6 q68
abbrev q6a:=cj 43 x18 x2l q69 q7
abbrev q6b:=cj 39 xY xP q64 q6a
abbrev q6c:=cj 38 xf x8 q61 q6b
lemma q6d:CB 12 u4079 0x8cc000186000 0x800000106000:=clf (cv (packWord64 0x3483894c450 0x69879c2a83ac5bc1) f4)
abbrev q6e:=cj 42 x1k x9 q6d qs
abbrev q6f:=cj 43 x18 x9 q6e q7
lemma q6g:CB 12 u4079 0xaac000555000 0x828000504000:=clf (cv (packWord64 (packWord64 0x3083 0x8640448c50b58a98) 0x29c9a47ac5b43bc1) f9)
abbrev q6h:=cj 45 x1w 0x828401f0ed4f q6g qr
abbrev q6i:=cj 41 x1k x1s q6 q6h
abbrev q6j:=cj 43 x18 x1s q6i q7
abbrev q6k:=cj 39 xY x9 q6f q6j
lemma q6l:CB 12 u4079 0x8ec0001c7000 0x824000106000:=clf (cv (packWord64 (packWord64 0x30c3 0x4a38b4884c450698) 0x99c2a47a83ac5bc1) f9)
abbrev q6m:=cj 42 x1w 0x824401f0ed4f q6l qs
abbrev q6n:=cj 41 x1k xX q6 q6m
abbrev q6o:=cj 43 x18 xX q6n q7
lemma q6p:CB 12 u4079 0x8ec0001c7000 0x82c000106000:=clf (cv (packWord64 (packWord64 0x30c3 0x4a38b4884c650798) 0x99c5a44a82ac3bc1) f7)
abbrev q6q:=cj 42 x1w 0x82c401f0ed4f q6p qs
abbrev q6r:=cj 41 x1k x2o q6 q6q
abbrev q6s:=cj 43 x18 x2o q6r q7
abbrev q6t:=cj 39 xY xX q6o q6s
abbrev q6u:=cj 38 xf x9 q6k q6t
abbrev q6v:=cj 47 xc x8 q6c q6u
lemma sol4079:root 4079:=extension 4079 12 u4079 (fun w : Nat => if w=63 then xe else if w=4032 then xh else if w=258048 then xk else if w=xM then xo else if w=xG then xS else if w=xI then xD else if w=xJ then xA else if w=xK then xu else if w=xL then xn else if w=xF then xj else if w=xl then xg else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cubeDone q6v)
abbrev u4087 : List Nat := [xe,xh,xk,x12,xS,xD,xA,xu,xn,xj,xg]
lemma qG:CB 12 u4087 35184376284176 4195328:=clf (cv 17809154779969 f0)
lemma qH:CB 12 u4087 17592188142088 2097160:=clf (cv 9719524097 f0)
lemma q6w:CB 12 u4087 0xb2b019000659 52776574911561:=clf (cv (packWord64 (packWord64 0x70cf10b0082501 0x0c6066ce70a90394) 0x49c2a45b0db49bc1) fs)
lemma q6x:CB 12 u4087 0xa49012000012 35734127902722:=clf (cv (packWord64 0x4410664870 0x99029c7a83b45bc1) f1)
abbrev q6y:=cj 39 0xb63fffffffff 52793770569039 q6w q6x
abbrev q6z:=cj 44 x2H xr qH q6y
lemma q6A:CB 12 u4087 0xb4300000069a 52913997087754:=clf (cv (packWord64 (packWord64 0x440 0x4b10810624c04990) 0x3945a82b0ab47bc1) fh)
abbrev q6B:=cj 44 x2C x25 qH q6A
abbrev q6C:=cj 37 x1Z xr q6z q6B
lemma qI:CB 12 u4087 2199023517761 2199023255617:=clf (cv 212672715330 f3)
abbrev q6D:=cj 41 x1z xr q6C qI
lemma qJ:CB 12 u4087 4398047035522 4398046511106:=clf (cv 4680495929986 f0)
abbrev q6E:=cj 42 x13 xr q6D qJ
abbrev q6F:=cj 45 xC x8 qG q6E
lemma q6G:CB 12 u4087 70368752568352 8390656:=clf (cv 22208275295105 f0)
lemma q6H:CB 12 u4087 8796094071044 1048836:=clf (cv 8662297281 f3)
lemma q6I:CB 12 u4087 0xe91d00000034 0x681400000004:=clf (cv (packWord64 0x8910c80888b8c490 0x5a02ac7b4ab83bc1) fg)
lemma q6J:CB 12 u4087 0xc91900000024 80333068304388:=clf (cv (packWord64 0x891488068c 0x4907a02ac5b83bc1) f6)
abbrev q6K:=cj 40 0xe81fffffffff 0x681401f0ed4f q6I q6J
abbrev q6L:=cj 43 0xe01fffffffff x2n q6H q6K
abbrev q6M:=cj 46 x13 x1H q6G q6L
abbrev q6N:=cj 45 xC xV qG q6M
abbrev q6O:=cj 36 xf x8 q6F q6N
lemma q6P:CB 12 u4087 0x8630000000c3 0x800000000043:=clf (cv (packWord64 0x904818604 0x4907942a45a83bc1) f4)
lemma q6Q:CB 12 u4087 0x923000000249 0x902000000049:=clf (cv (packWord64 0x400618824 0x9902947a43b05bc1) f2)
abbrev q6R:=cj 44 x2q x1T qH q6Q
abbrev q6S:=cj 37 x2w x9 q6P q6R
abbrev q6T:=cj 41 x2u x9 q6S qI
abbrev q6U:=cj 42 xC x9 q6T qJ
lemma q6V:CB 12 u4087 x1R 0xa01000002003:=clf (cv x2V f9)
lemma q6W:CB 12 u4087 x1R 0xa05000002003:=clf (cv x2W f7)
abbrev q6X:=cj 38 x1Z x1m q6V q6W
abbrev q6Y:=cj 41 x1z x1m q6X qI
abbrev q6Z:=cj 42 x13 x1m q6Y qJ
abbrev q70:=cj 45 xC xW qG q6Z
abbrev q71:=cj 36 xf x9 q6U q70
abbrev q72:=cj 47 xc x8 q6O q71
lemma sol4087:root 4087:=extension 4087 12 u4087 (fun w : Nat => if w=63 then xe else if w=4032 then xh else if w=258048 then xk else if w=xH then x12 else if w=xG then xS else if w=xI then xD else if w=xJ then xA else if w=xK then xu else if w=xL then xn else if w=xF then xj else if w=xl then xg else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cubeDone q72)
abbrev u4091 : List Nat := [xe,xh,x1g,x12,xS,xD,xA,xu,xn,xj,xg]
lemma qK:CB 12 u4091 4398046519426 8194:=clf (cv 4680494361217 f0)
lemma qL:CB 12 u4091 17592186077704 32776:=clf (cv 9717951233 f0)
lemma qM:CB 12 u4091 8796093038852 16644:=clf (cv 8660724417 f3)
lemma q73:CB 12 u4091 0xbc6780780780 30803512788224:=clf (cv (packWord64 (packWord64 (packWord64 0x21124d 0x2854c951254e5867) 0xcb81384f88a94298) 0x3a87ad0b0cb44bc1) f2A)
abbrev q74:=cj 43 0xb46fffffffff 22007444991311 qM q73
abbrev q75:=cj 44 x1n xm qL q74
lemma q76:CB 12 u4091 0x8660000c00c0 4672924418112:=clf (cv (packWord64 0x1841c64884c 0x9942987a43a85bc1) f1)
abbrev q77:=cj 38 x2G xm q75 q76
lemma qN:CB 12 u4091 35184372155408 35184372089856:=clf (cv 17809153203010 f0)
abbrev q78:=cj 45 x1V xm q77 qN
abbrev q79:=cj 42 x1t x8 qK q78
lemma q7a:CB 12 u4091 0x96a00b2c02c0 22127690383424:=clf (cv (packWord64 (packWord64 0x18a1cb18c48d4 0xce54f6046466c894) 0x99c2a43a85b07bc1) f2D)
abbrev q7b:=cj 44 0x86afffffffff x1M qL q7a
lemma q7c:CB 12 u4091 0x8ca006000180 0xca000000100:=clf (cv (packWord64 0x64468 0x69479c2a83ac5bc1) f6)
abbrev q7d:=cj 43 0x84afffffffff 5102453714255 qM q7c
abbrev q7e:=cj 39 x1V x1M q7b q7d
abbrev q7f:=cj 42 x1t x2i qK q7e
abbrev q7g:=cj 37 x2p x8 q79 q7f
lemma q7h:CB 12 u4091 0xa2a011000440 0x800001000440:=clf (cv (packWord64 0x18928860670 0x49479c2a45b43bc1) f4)
abbrev q7i:=cj 45 x2s x9 q7h qN
lemma q7j:CB 12 u4091 0x8aa005000140 0x888001000140:=clf (cv (packWord64 0x18420660868 0x99429c7a43ac5bc1) f2)
abbrev q7k:=cj 43 x2s x1s qM q7j
abbrev q7l:=cj 39 x1t x9 q7i q7k
lemma q7m:CB 12 u4091 0xb06000600600 0x902000600400:=clf (cv (packWord64 0x24928854658 0x4947982b05b43bc1) f2)
abbrev q7n:=cj 44 0xa06fffffffff x1T qL q7m
lemma q7o:CB 12 u4091 0xa660004c04c0 0x846000400440:=clf (cv (packWord64 (packWord64 0x1 0x8a1cc4864c858794) 0x9985a42a84b43bc1) f7)
abbrev q7p:=cj 38 x2G x2v q7n q7o
abbrev q7q:=cj 45 x1V x2v q7p qN
abbrev q7r:=cj 42 x1t x1T qK q7q
abbrev q7s:=cj 37 x2p x9 q7l q7r
abbrev q7t:=cj 47 2267742732287 x8 q7g q7s
lemma q7u:CB 12 u4091 2199023259713 2199023255617:=clf (cv 212671142466 f3)
abbrev q7v:=cj 41 xc x8 q7t q7u
lemma sol4091:root 4091:=extension 4091 12 u4091 (fun w : Nat => if w=63 then xe else if w=4032 then xh else if w=xM then x1g else if w=xH then x12 else if w=xG then xS else if w=xI then xD else if w=xJ then xA else if w=xK then xu else if w=xL then xn else if w=xF then xj else if w=xl then xg else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cubeDone q7v)
abbrev u4093 : List Nat := [xe,137439211520,x1g,x12,xS,xD,xA,xu,xn,xj,xg]
lemma qf:CB 12 u4093 2199023259713 65:=clf (cv 281357072961 f0)
lemma qg:CB 12 u4093 35184372155408 1024:=clf (cv 17809119660865 f8)
lemma q7w:CB 12 u4093 0xb27000659019 37383401668617:=clf (cv (packWord64 (packWord64 0xf0c710b30e3c64 0x0a49054858c90394) 0x2984a4db05b49bc1) fs)
abbrev q7x:=cj 45 0x927fffffffff x1L qg q7w
lemma q7y:CB 12 u4093 8796093038852 16644:=clf (cv 8627178177 f3)
lemma q7z:CB 12 u4093 0xaaa015015000 46316944113664:=clf (cv (packWord64 (packWord64 0x30c3 0x8940660b68870494) 0x59c2a4aac7b43bc1) fg)
lemma q7A:CB 12 u4093 0xa49012000012 35734127902722:=clf (cv (packWord64 0x4410664870 0x99029c7a83b45bc1) f1)
abbrev q7B:=cj 39 0xae3fffffffff 46334139755855 q7z q7A
abbrev q7C:=cj 43 x2H 37538046733647 q7y q7B
lemma qh:CB 12 u4093 4398046519426 4398046519298:=clf (cv 4611741338242 f3)
abbrev q7D:=cj 42 0xa23fffffffff 37538046733647 q7C qh
abbrev q17:=cj 45 x2q 2353674644815 qg q7D
abbrev q7E:=cj 37 x2z x1L q7x q17
abbrev q7F:=cj 41 x1l x8 qf q7E
lemma qi:CB 12 u4093 17592186077704 17592186077192:=clf (cv 0xc32413c4b02 f3)
abbrev q7G:=cj 44 xw x8 q7F qi
lemma q7H:CB 12 u4093 0x8660000c3000 2473901170688:=clf (cv (packWord64 0x3063444894c 0x8942987a45a83bc1) f1)
abbrev q7I:=cj 42 x2r x2c q7H qh
abbrev q7J:=cj 37 xU x2c q7I q17
abbrev q7K:=cj 41 xw xP qf q7J
abbrev q7L:=cj 38 xC x8 q7G q7K
lemma q7M:CB 12 u4093 70368744310816 2048:=clf (cv 22208240176001 f8)
lemma q7N:CB 12 u4093 0xe31c40000031 0x621400000001:=clf (cv (packWord64 0x910c78888b8c490 0x5a02a47b4ab83bc1) fg)
lemma q7O:CB 12 u4093 0xc31840000021 73735998537729:=clf (cv (packWord64 0x91487868c 0x4907a02a45b83bc1) f6)
abbrev q7P:=cj 40 0xe21fffffffff 0x621401f0ed4f q7N q7O
abbrev q7Q:=cj 46 0xa21fffffffff 37469327256911 q7M q7P
abbrev q7R:=cj 45 0x821fffffffff 2284955168079 qg q7Q
abbrev q7S:=cj 41 xC xV qf q7R
abbrev q7T:=cj 36 xf x8 q7L q7S
lemma q7U:CB 12 u4093 0x94500028000a 0x80000020000a:=clf (cv (packWord64 0x480c94c454 0x6907982a83b05bc1) f4)
abbrev q7V:=cj 42 x1l x9 q7U qh
abbrev q7W:=cj 44 xw x9 q7V qi
lemma q7X:CB 12 u4093 0x925000240009 0x824000200009:=clf (cv (packWord64 0x648954 0x8902987a45b03bc1) f2)
abbrev q7Y:=cj 41 x1l xX qf q7X
abbrev q7Z:=cj 44 xw xX q7Y qi
abbrev q80:=cj 38 xC x9 q7W q7Z
lemma q81:CB 12 u4093 0xb05000600018 0xa01000600008:=clf (cv (packWord64 0xc810954458 0x6907982b03b45bc1) f2)
abbrev q82:=cj 45 x1l xW qg q81
abbrev q83:=cj 44 xw xW q82 qi
lemma q84:CB 12 u4093 0xb4700069a01a 0xa0500060a00a:=clf (cv (packWord64 (packWord64 0x4e0cf1100441064 0x084ca54b58c90d94) 0x2989a83b05b47bc1) f2E)
abbrev q85:=cj 42 0xb07fffffffff x2B q84 qh
abbrev q86:=cj 45 0x907fffffffff x1h qg q85
lemma q87:CB 12 u4093 0x9660002cb000 0x82600020a000:=clf (cv (packWord64 (packWord64 0x30c3 0x4a3cb4884c654794) 0x9985a44a82b03bc1) f7)
abbrev q88:=cj 42 0x926fffffffff 0x826401f0ed4f q87 qh
abbrev q89:=cj 37 x2z 0x825401f0ed4f q86 q88
abbrev q8a:=cj 41 x1l x1h qf q89
abbrev q8b:=cj 44 xw x1h q8a qi
abbrev q8c:=cj 38 xC xW q83 q8b
abbrev q8d:=cj 36 xf x9 q80 q8c
abbrev q8e:=cj 47 xc x8 q7T q8d
lemma sol4093:root 4093:=extension 4093 12 u4093 (fun w : Nat => if w=63 then xe else if w=258048 then 137439211520 else if w=xM then x1g else if w=xH then x12 else if w=xG then xS else if w=xI then xD else if w=xJ then xA else if w=xK then xu else if w=xL then xn else if w=xF then xj else if w=xl then xg else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cubeDone q8e)
abbrev u4094 : List Nat := [68719480768,137439211520,x1g,x12,xS,xD,xA,xu,xn,xj,xg]
lemma qO:CB 12 u4094 4398046519426 8194:=clf (cv 7569951361 f0)
lemma qP:CB 12 u4094 2199023259713 65:=clf (cv 143951673921 f0)
lemma qQ:CB 12 u4094 17592186077704 32776:=clf (cv 0xc22433c4b01 f0)
lemma q8f:CB 12 u4094 0xb650006c06c0 24189262103616:=clf (cv (packWord64 (packWord64 0x18e24b2454 0x8f4c954c58690298) 0x3a4da87b0ab44bc1) fP)
abbrev q8g:=cj 44 x1A 6614282202447 qQ q8f
lemma q8h:CB 12 u4094 0x9650002c02c0 24464135815232:=clf (cv (packWord64 (packWord64 0x18b1 0xc424848c4c654990) 0x2985a4aa83b07bc1) fg)
abbrev q8i:=cj 44 x2x 6889160109391 qQ q8h
abbrev q8j:=cj 38 x1Z 6614282202447 q8g q8i
abbrev q8k:=cj 41 x1z xm qP q8j
abbrev q8l:=cj 42 x13 x8 qO q8k
lemma qR:CB 12 u4094 35184372155408 35184372089856:=clf (cv 17671714257730 f0)
abbrev q8m:=cj 45 xC x8 q8l qR
lemma q8n:CB 12 u4094 0x9650002c02c0 24257977385024:=clf (cv (packWord64 (packWord64 0x1891 0xc624c4884c454b90) 0x5982a47a83b0abc1) fg)
abbrev q8o:=cj 44 x2x 6683001679183 qQ q8n
lemma q8p:CB 12 u4094 0x8650000c00c0 6940667150400:=clf (cv (packWord64 0x1894864c 0x4907982a45a83bc1) f6)
abbrev q8q:=cj 38 x2w 6683001679183 q8o q8p
abbrev q8r:=cj 41 x2u x2e qP q8q
abbrev q8s:=cj 42 xC xV qO q8r
abbrev q8t:=cj 36 xf x8 q8m q8s
lemma q8u:CB 12 u4094 0xe11c00000c00 0x800400000c00:=clf (cv (packWord64 0x2892c88868c 0x4907a02b45b83bc1) f4)
lemma qS:CB 12 u4094 70368744310816 70368744179712:=clf (cv 22070834772866 f0)
abbrev q8v:=cj 46 x1X x9 q8u qS
lemma q8w:CB 12 u4094 0xa31440000440 0x830400000440:=clf (cv (packWord64 0x18628478988 0x8902a07a45b43bc1) f2)
abbrev q8x:=cj 41 x1X 0x810401f0ed4f qP q8w
abbrev q8y:=cj 40 x13 x9 q8v q8x
abbrev q8z:=cj 45 xC x9 q8y qR
lemma q8A:CB 12 u4094 0xe51c80000c80 0x841400000c00:=clf (cv (packWord64 (packWord64 0x1 0xcc1ca7c88868c490) 0x9a02a87b45b83bc1) f9)
abbrev q8B:=cj 46 x2F x2t q8A qS
lemma q8C:CB 12 u4094 0xe51c80000c80 0x851400000c00:=clf (cv (packWord64 (packWord64 0x1 0xcc1ca7c88878c690) 0x9a05a84b43b82bc1) f7)
abbrev q8D:=cj 46 x2F 0x851401f0ed4f q8C qS
abbrev q8E:=cj 40 x1z x2t q8B q8D
abbrev q8F:=cj 42 x13 xW qO q8E
abbrev q8G:=cj 45 xC xW q8F qR
abbrev q8H:=cj 36 xf x9 q8z q8G
abbrev q8I:=cj 47 xc x8 q8t q8H
lemma sol4094:root 4094:=extension 4094 12 u4094 (fun w : Nat => if w=4032 then 68719480768 else if w=258048 then 137439211520 else if w=xM then x1g else if w=xH then x12 else if w=xG then xS else if w=xI then xD else if w=xJ then xA else if w=xK then xu else if w=xL then xn else if w=xF then xj else if w=xl then xg else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cubeDone q8I)
abbrev u4095 : List Nat := [xe,xh,xk,xo,xt,xz,xE,xT,x11,x1f,70386196743184,0x800820820820]
lemma q18:CB 13 u4095 0x70b00074075d 7341389:=clf (cv (packWord64 (packWord64 (packWord64 0x1108e 0x0c71080d020d2442) 0x8549250f54a58b90) 0x69439c9b0cb41b82) f2H)
lemma q19:CB 13 u4095 92519316587840 17609382692160:=clf (cv (packWord64 (packWord64 0x1842072 0x8560b68d70c78880) 0xa889943a81b06b82) f1u)
abbrev q8J:=cj 44 0x64bfffffffff x8 q18 q19
lemma q8K:CB 13 u4095 394751937349184 35201568736320:=clf (cv (packWord64 (packWord64 0x18e24f28d6086 0xcb70578984c886a0) 0x2a43a87b4ab84c01) f1C)
lemma q1a:CB 13 u4095 318871256957696 37383395344640:=clf (cv (packWord64 0x20724 0x6805844a42b43c01) fx)
abbrev q8L:=cj 41 392594370592767 xr q8K q1a
lemma qT:CB 13 u4095 317759061754624 36283883716864:=clf (cv (packWord64 0x20724 0x66856c4a02b43c01) fx)
abbrev q8M:=cj 40 391494858964991 xr q8L qT
abbrev q8N:=cj 45 x1E x8 q8J q8M
lemma q8O:CB 13 u4095 18348102123975 549756862791:=clf (cv (packWord64 (packWord64 0xc0 0x4908518b04348d4c) 0xa5079049419c6b02) fE)
abbrev q8P:=cj 44 75591424409599 x1e q8O q19
abbrev q8Q:=cj 39 xv x8 q8N q8P
lemma q1b:CB 13 u4095 18348103959438 137442099470:=clf (cv (packWord64 (packWord64 0x490850 0xcc1ca0471cd4c850) 0x354b9049469c1b02) fE)
lemma q8R:CB 13 u4095 22196508426695 17729641775431:=clf (cv (packWord64 (packWord64 0x30440 0x0818b00c20d60564) 0x668990194aa82b07) f2J)
abbrev q8S:=cj 44 5222680231935 x2i q1b q8R
lemma q8T:CB 13 u4095 286628938252483 687194767427:=clf (cv (packWord64 0x404704a1cb4864c 0x89039499c5a82c01) fc)
abbrev q1c:=cj 39 286147901128703 x2i q8S q8T
abbrev q8U:=cj 37 xy x8 q8Q q1c
lemma q8V:CB 13 u4095 366412568801299 70368760963075:=clf (cv (packWord64 (packWord64 0xd04e10f0050 0x4840b60664970c98) 0x2a03a84ac7b8ac01) f1C)
lemma q8W:CB 13 u4095 75935307005969 71468272582657:=clf (cv 0x3607708901a06a82b84 fa)
abbrev q8X:=cj 40 365450177282047 x1J q8V q8W
lemma qj:CB 13 u4095 352118598864913 70643622084609:=clf (cv 0x7106305404982b83c01 fx)
abbrev q8Y:=cj 38 x22 x1J q8X qj
lemma q8Z:CB 13 u4095 83769042142419 79164837200963:=clf (cv (packWord64 0x404a1071c 0xb901942a83ac9b86) fT)
abbrev q90:=cj 43 xv x1J q8Y q8Z
abbrev q91:=cj 37 xy x1J q90 q1c
abbrev q92:=cj 46 x15 x8 q8U q91
lemma q93:CB 13 u4095 492839993871473 85911931969:=clf (cv (packWord64 (packWord64 (packWord64 0xd 0x10914818c2861854) 0x915905cf78e88b8c) 0xa907944b83bc2c01) f1y)
lemma q1d:CB 13 u4095 0xc03000000c30 0x801000000c00:=clf (cv (packWord64 0x14828 0x32c7904942b81bc6) fa)
abbrev q1e:=cj 47 x2P xV q93 q1d
lemma q1f:CB 13 u4095 0x60b000600618 206164722696:=clf (cv (packWord64 0xca10b0c710854458 0x59099469c3b41b82) fT)
lemma q94:CB 13 u4095 0x622600000600 35338990912512:=clf (cv (packWord64 0x24828784 0x5883946a41b44b82) fa)
abbrev q95:=cj 41 387234251407359 x25 q94 q1a
abbrev q1g:=cj 45 352668354609151 x1N q1f q95
lemma q96:CB 13 u4095 317621424136832 687196905472:=clf (cv (packWord64 0x2463473c44cb54 0xa9459839c9b42c01) fc)
lemma q1h:CB 13 u4095 44392782013056 35321811083264:=clf (cv (packWord64 0x1c524834 0x33c7944982ac1b46) fa)
abbrev q97:=cj 45 291301861883903 x2k q96 q1h
lemma q98:CB 13 u4095 358234921963537 893374169089:=clf (cv (packWord64 (packWord64 0xc10b3094084 0x8f58e60670590a98) 0x79cda04a83b82c01) f1k)
lemma q99:CB 13 u4095 366962329595904 1924166328320:=clf (cv (packWord64 (packWord64 0x30a34b40c4864c75 0x8860e64f7109899c) 0x5a0da82ac3b84c01) f1D)
abbrev q9a:=cj 40 x1G 910565633359 q98 q99
abbrev q9b:=cj 38 x1F 773126679887 q97 q9a
abbrev q9c:=cj 39 x1d x1N q1g q9b
lemma q1i:CB 13 u4095 79852036686976 8933536171008:=clf (cv (packWord64 0x2874c 0x55839469c1ac4b82) fa)
lemma q9d:CB 13 u4095 290820826333376 9345848836160:=clf (cv 0x1c64854c49c2ac3c01 fx)
abbrev q9e:=cj 39 360845972340735 8950744411471 q1i q9d
abbrev q9f:=cj 43 xv x1N q9c q9e
abbrev q9g:=cj 37 xy xV q1e q9f
lemma qU:CB 13 u4095 0x605000018018 70437463687176:=clf (cv (packWord64 0xc71083c 0x3405906981b42b84) fa)
lemma q9h:CB 13 u4095 75935307005969 70437480431617:=clf (cv (packWord64 0x710860 0x3705906a01a82b84) fa)
abbrev q9i:=cj 40 391563578441727 x2n q9h qT
abbrev q9j:=cj 45 356654084259839 x28 qU q9i
abbrev q9k:=cj 38 xy x28 q9j qj
abbrev q9l:=cj 46 x15 xV q9g q9k
abbrev q9m:=cj 36 x1D x8 q92 q9l
lemma qV:CB 13 u4095 374406263341056 22007417667584:=clf (cv (packWord64 (packWord64 0x4 0x8650a58478880b88) 0x79c2a85b09b83c01) fc)
abbrev q9n:=cj 44 392250773209087 xm q18 qV
lemma q9o:CB 13 u4095 57586921558848 39582418649408:=clf (cv (packWord64 0x18a20430b3853c 0x8941982a89b03b46) fT)
abbrev q9p:=cj 44 392456931639295 x1I q9o qV
abbrev q9q:=cj 45 357341279027199 xm q9n q9p
lemma q1j:CB 13 u4095 75179107619904 4672924419136:=clf (cv (packWord64 0x28330 0x8405942984a86b81) fa)
abbrev q9r:=cj 38 x1E xm q9q q1j
lemma qk:CB 13 u4095 286422779834368 4947802333184:=clf (cv (packWord64 0x30634 0x74844c59c2a83c01) fx)
abbrev q9s:=cj 39 xv xm q9r qk
abbrev q9t:=cj 44 x1E x1M q1b qV
abbrev q9u:=cj 39 xv x1M q9t qk
abbrev q9v:=cj 37 xy xm q9s q9u
lemma q9w:CB 13 u4095 365106579976211 74766790696963:=clf (cv (packWord64 0xa04410630b34740 0x8902a89ac3b85c01) fc)
lemma q9x:CB 13 u4095 391494859067417 74766790721545:=clf (cv (packWord64 0xa10630b3c740 0x8902a89b43b85c01) fc)
lemma q9y:CB 13 u4095 366962329595904 83562904690688:=clf (cv (packWord64 (packWord64 0x30640a4874cf5 0x8b60865070c9829c) 0x3a04a85acdb89c01) f1D)
abbrev q1k:=cj 40 401115585708031 0x6c0401f0ed4f q9y qT
abbrev q9z:=cj 45 x1G x29 q9x q1k
abbrev q9A:=cj 38 x2U x29 q9z qj
abbrev q9B:=cj 39 x22 x29 q9A qk
abbrev q9C:=cj 43 xy 74784003124559 q9w q9B
abbrev q9D:=cj 46 x15 xm q9v q9C
abbrev q9E:=cj 39 xv 4621417377103 q1g qk
abbrev q9F:=cj 37 xy x2e q1e q9E
lemma q1l:CB 13 u4095 79508434657298 70437463662594:=clf (cv (packWord64 0x4710834 0x3405906981ac2b84) fa)
abbrev q9G:=cj 38 x2S x28 q1l qj
abbrev q9H:=cj 45 x1G x2a qU q1k
abbrev q9I:=cj 38 x2U x2a q9H qj
abbrev q9J:=cj 39 x22 x2a q9I qk
abbrev q9K:=cj 43 xy 74852722601295 q9G q9J
abbrev q9L:=cj 46 x15 x2e q9F q9K
abbrev q9M:=cj 36 x1D xm q9D q9L
abbrev q9N:=cj 42 x2M x8 q9m q9M
lemma q9O:CB 13 u4095 285941742698691 281474976710723:=clf (cv 0x40451861c7902a83c01 fy)
lemma q1m:CB 13 u4095 286010462176337 281474976711745:=clf (cv 0x6107104285942a83c01 fy)
lemma q9P:CB 13 u4095 365037860422867 281474976711747:=clf (cv (packWord64 0xa04810904 0x5286a84ac2b83c01) f1n)
lemma q9Q:CB 13 u4095 365244018853075 290477228164163:=clf (cv (packWord64 (packWord64 0x70 0x4810600b04c00a90) 0x5949a83ac4b82c01) fp)
abbrev q9R:=cj 43 xv 281698347576655 q9P q9Q
abbrev q9S:=cj 37 xy x20 q1m q9R
lemma q9T:CB 13 u4095 360983411372051 352187318280195:=clf (cv (packWord64 0xb04810930a34540 0x6907984ac2b83c01) fU)
abbrev q1n:=cj 38 x2S x2O q1l q9T
lemma q9U:CB 13 u4095 365244018853075 360845972341827:=clf (cv (packWord64 (packWord64 0xa0 0x4b10c1861c704890) 0x9945a82ac3b84c01) fu)
abbrev q9V:=cj 43 xv 352067091754319 q1n q9U
abbrev q9W:=cj 37 xy x2O q1m q9V
abbrev q9X:=cj 46 x15 x20 q9S q9W
abbrev q9Y:=cj 36 x1D x2L q9O q9X
lemma qt:CB 13 u4095 290339789221891 281474976718851:=clf (cv 0x5044307346902ac3c01 fy)
lemma qW:CB 13 u4095 290614667129027 290271069741123:=clf (cv (packWord64 0x904618a1c730 0x8345903982ac4c01) f2K)
abbrev q9Z:=cj 38 x1d 294686328679759 qW q1j
abbrev qa0:=cj 43 xv x1C qt q9Z
lemma q1o:CB 13 u4095 431695762032832 290958272890944:=clf (cv (packWord64 (packWord64 0x1 0x8b1c92c848a4c65c) 0x59479c4ac3bc2c01) fU)
lemma qa1:CB 13 u4095 77533827825664 4964986388480:=clf (cv (packWord64 0x48858778 0x58839c6a41a84b82) fa)
lemma q1p:CB 13 u4095 0x8e08e38e3000 0x8e0001802000:=clf (cv (packWord64 (packWord64 0x30b34c44d4884c95 0xca60e64f7507837c) 0x58c7a41a82ac4bc6) f2M)
abbrev qa2:=cj 41 0xcc8fffffffff x1W qa1 q1p
abbrev qa3:=cj 47 365793774665727 295373523447119 q1o qa2
abbrev q1q:=cj 39 365244018851839 294823767633231 q1i qa3
abbrev qa4:=cj 43 xv 286027674611023 qt q1q
abbrev qa5:=cj 37 xy x1C qa0 qa4
lemma q1r:CB 13 u4095 422349912672320 281474985101376:=clf (cv (packWord64 0x1852c 0x44875c6942bc3c01) fy)
lemma qa6:CB 13 u4095 354336160944128 352135795441664:=clf (cv (packWord64 0x30840660a70978 0x7885983a42b84c01) f2P)
abbrev qu:=cj 41 506118946160639 506067439119695 qa6 q1p
abbrev qa7:=cj 47 365518896758783 365329950764367 q1r qu
abbrev qa8:=cj 38 x1d 365055072857423 qW qa7
abbrev qa9:=cj 43 xv x2Q qt qa8
lemma qaa:CB 13 u4095 431214716520610 290408508688386:=clf (cv (packWord64 0x460441c92c 0x8902947ac5bc3c01) fB)
abbrev qab:=cj 47 365587616235519 365467389717839 qaa qu
abbrev qac:=cj 38 x1d 365192511810895 qW qab
abbrev qad:=cj 43 xv 356396418788687 qt qac
abbrev qae:=cj 37 xy x2Q qa9 qad
abbrev qaf:=cj 46 x15 x1C qa5 qae
abbrev qag:=cj 47 x2P x20 q1r q1d
abbrev qah:=cj 45 80264348827647 x1N q1f q1h
lemma qai:CB 13 u4095 296043556122624 286147917914112:=clf (cv (packWord64 0x30934860664 0x4987a02a85ac3c01) fB)
lemma qaj:CB 13 u4095 299616923811860 281474981953540:=clf (cv 0x861075045859c2b03c01 fy)
lemma qak:CB 13 u4095 89610538450944 18691702915072:=clf (cv (packWord64 0x50758368 0x87059c2a04b06b81) fa)
abbrev qal:=cj 44 353561707806719 282591700774223 qaj qak
abbrev qam:=cj 40 365931213619199 286165113564495 qai qal
abbrev qan:=cj 38 x1F x21 qah qam
lemma qao:CB 13 u4095 392044621332505 286491504803849:=clf (cv (packWord64 (packWord64 0x80 0xc710648c54b58a90) 0x59c9a84b43b82c01) fp)
lemma qap:CB 13 u4095 392113340810816 321744596370496:=clf (cv (packWord64 (packWord64 0x18b2 0x4c18a48754858694) 0x99c5a83b44b82c01) fu)
abbrev qaq:=cj 45 x1E 286646149901647 qao qap
abbrev qar:=cj 39 x1d x21 qan qaq
abbrev qas:=cj 43 xv x21 qar q1q
abbrev qat:=cj 37 xy x2N qag qas
lemma qau:CB 13 u4095 356997686101073 356310491071553:=clf (cv (packWord64 0x810c48658a90 0x49439c2a85b89c01) fp)
lemma qav:CB 13 u4095 356997686101073 356860246885441:=clf (cv (packWord64 (packWord64 0xb1 0x0710a00648c58890) 0x39429c4a89b85c01) fu)
abbrev qaw:=cj 39 xv x2R qau qav
lemma qax:CB 13 u4095 325867761345152 325592882913280:=clf (cv (packWord64 (packWord64 0x1 0xc62493453c84ca54) 0xb943982ac4b47c01) fU)
abbrev q1s:=cj 45 361189569724415 360863184776527 qU qax
lemma qay:CB 13 u4095 0xc09000c00030 70437476237312:=clf (cv (packWord64 0x10814558 0x75c39049c2b86bc1) fa)
abbrev qaz:=cj 47 x1G 365398670241103 qay qu
abbrev qaA:=cj 38 x1F x2T q1s qaz
abbrev qaB:=cj 47 366068652572671 366017145531727 q1o qu
abbrev qaC:=cj 38 x1F 365810987101519 q1s qaB
abbrev qaD:=cj 39 x1d x2T qaA qaC
abbrev qaE:=cj 43 xv 356465138265423 q1n qaD
abbrev qaF:=cj 37 xy x2R qaw qaE
abbrev qaG:=cj 46 x15 x2N qat qaF
abbrev qaH:=cj 36 x1D x1C qaf qaG
abbrev qaI:=cj 42 x2M x2L q9Y qaH
abbrev qaJ:=cj 48 xc x8 q9N qaI
lemma sol4095:root 4095:=extension 4095 13 u4095 (fun w : Nat => if w=63 then xe else if w=4032 then xh else if w=258048 then xk else if w=xM then xo else if w=xH then xt else if w=xG then xz else if w=xI then xE else if w=xJ then xT else if w=xK then x11 else if w=xL then x1f else if w=xF then 70386196743184 else if w=xl then 0x800820820820 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cubeDone qaJ)
lemma finished : SubRefute gMF 14 := finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 Nz)))))))))))))))))))))))))))))))))))))))))))))))))
def wit125467 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or,[4,10]⟩,⟨.or,[5,6]⟩,⟨.or,[12,11]⟩,⟨.or,[7,14]⟩,⟨.and,[15,3]⟩,⟨.or,[12,0]⟩,⟨.and,[13,17]⟩,⟨.or,[14,13]⟩,⟨.or,[19,8]⟩,⟨.or,[1,16]⟩,⟨.and,[20,21]⟩,⟨.or,[22,18]⟩,⟨.or,[19,21]⟩,⟨.not,[24]⟩,⟨.or,[23,25]⟩],26⟩
abbrev up125467 : Prop := (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit x8 (6 * i.val + j.val)) C)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok125467 : up125467 := by
  exact ⟨wit125467, by simp [PEqualNP.MetaComplexity.FanInTwo, wit125467], by decide, by decide, by decide +kernel⟩
end PEqualNP.Outside.V_meta_125467__k15_aux
theorem PEqualNP.Outside.V_meta_125467__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17212435791 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17212435791 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  exact ⟨PEqualNP.Outside.V_meta_125467__k15_aux.ok125467, PEqualNP.Outside.V_meta_125467__k15_aux.lower PEqualNP.Outside.V_meta_125467__k15_aux.finished⟩
