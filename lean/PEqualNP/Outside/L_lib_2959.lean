import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Relation
import Mathlib.Order.Fin.Basic

namespace PEqualNP.Outside.L_lib_2959

abbrev Edge (v : ℕ) := {ab : Fin v × Fin v // ab.1 < ab.2}

def Inc {v : ℕ} (z : Fin v) (p : Edge v) : Prop :=
  p.val.1 = z ∨ p.val.2 = z

def Adj {v : ℕ} (E : Finset (Edge v)) (u w : Fin v) : Prop :=
  ∃ p ∈ E, (p.val.1 = u ∧ p.val.2 = w) ∨ (p.val.1 = w ∧ p.val.2 = u)

lemma adj_symm {v : ℕ} {E : Finset (Edge v)} {u w : Fin v} (h : Adj E u w) : Adj E w u := by
  rcases h with ⟨p, hp, h1 | h2⟩
  · exact ⟨p, hp, Or.inr h1⟩
  · exact ⟨p, hp, Or.inl h2⟩

lemma fin3_eq_of_ne_two {a b c d : Fin 3}
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have h1 : d.val ≠ a.val := fun h => hda (Fin.ext h)
  have h2 : d.val ≠ b.val := fun h => hdb (Fin.ext h)
  have h3 : d.val ≠ c.val := fun h => hdc (Fin.ext h)
  have h4 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h5 : a.val ≠ c.val := fun h => hac (Fin.ext h)
  omega

lemma exists_superset_card {α : Type*} [DecidableEq α] {U W : Finset α} {k : ℕ}
    (hUW : U ⊆ W) (hUk : U.card ≤ k) (hkW : k ≤ W.card) :
    ∃ S : Finset α, U ⊆ S ∧ S ⊆ W ∧ S.card = k := by
  have hdiff : k - U.card ≤ (W \ U).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUW]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨U ∪ T, Finset.subset_union_left, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hxU | hxT
    · exact hUW hxU
    · exact (Finset.mem_sdiff.mp (hTsub hxT)).1
  · have hdisj : Disjoint U T := by
      rw [Finset.disjoint_left]
      intro x hxU hxT
      exact (Finset.mem_sdiff.mp (hTsub hxT)).2 hxU
    rw [Finset.card_union_of_disjoint hdisj, hTcard]
    omega

lemma adj_forbidden_ne {m v : ℕ} {E : Finset (Edge v)} {L : Edge v → Finset (Fin m)}
    {forbidden : Fin v → Fin 3}
    (h1 : ∀ p ∈ E, (L p).card = 2 ∧ forbidden p.val.1 ≠ forbidden p.val.2)
    {u w : Fin v} (hadj : Adj E u w) : forbidden u ≠ forbidden w := by
  rcases hadj with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact (h1 p hp).2
  · exact Ne.symm (h1 p hp).2

lemma neighbor_forbidden_eq {m k v : ℕ} (hk4 : 4 ≤ k) (hkm : k < m)
    {E : Finset (Edge v)} {L : Edge v → Finset (Fin m)} {forbidden : Fin v → Fin 3}
    (h1 : ∀ p ∈ E, (L p).card = 2 ∧ forbidden p.val.1 ≠ forbidden p.val.2)
    (h3 : ∀ S : Finset (Fin m), S.card = k → ∃ col : Fin v → Fin 3,
      (∀ z, col z ≠ forbidden z) ∧ ∀ p ∈ E, (col p.val.1 = col p.val.2 ↔ L p ⊆ S))
    {z u w : Fin v} (hu : Adj E z u) (hw : Adj E z w) :
    forbidden u = forbidden w := by
  rcases hu with ⟨p, hp, hp1 | hp2⟩
  · rcases hw with ⟨q, hq, hq1 | hq2⟩
    · have hcard : (L p ∪ L q).card ≤ k := by
        have hle := Finset.card_union_le (L p) (L q)
        have hpc := (h1 p hp).1
        have hqc := (h1 q hq).1
        omega
      have hkW : k ≤ (Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨S, hUS, _, hScard⟩ := exists_superset_card (Finset.subset_univ _) hcard hkW
      obtain ⟨col, hcol_forb, hcol_iff⟩ := h3 S hScard
      have hcp : col p.val.1 = col p.val.2 :=
        (hcol_iff p hp).mpr (Finset.subset_union_left.trans hUS)
      have hcq : col q.val.1 = col q.val.2 :=
        (hcol_iff q hq).mpr (Finset.subset_union_right.trans hUS)
      have hzu : col z = col u := by rw [← hp1.1, ← hp1.2]; exact hcp
      have hzw : col z = col w := by rw [← hq1.1, ← hq1.2]; exact hcq
      have hfz_u : forbidden z ≠ forbidden u := by rw [← hp1.1, ← hp1.2]; exact (h1 p hp).2
      have hfz_w : forbidden z ≠ forbidden w := by rw [← hq1.1, ← hq1.2]; exact (h1 q hq).2
      exact fin3_eq_of_ne_two (hcol_forb z) (hzu ▸ hcol_forb u) (hzw ▸ hcol_forb w) hfz_u hfz_w
    · have hcard : (L p ∪ L q).card ≤ k := by
        have hle := Finset.card_union_le (L p) (L q)
        have hpc := (h1 p hp).1
        have hqc := (h1 q hq).1
        omega
      have hkW : k ≤ (Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨S, hUS, _, hScard⟩ := exists_superset_card (Finset.subset_univ _) hcard hkW
      obtain ⟨col, hcol_forb, hcol_iff⟩ := h3 S hScard
      have hcp : col p.val.1 = col p.val.2 :=
        (hcol_iff p hp).mpr (Finset.subset_union_left.trans hUS)
      have hcq : col q.val.1 = col q.val.2 :=
        (hcol_iff q hq).mpr (Finset.subset_union_right.trans hUS)
      have hzu : col z = col u := by rw [← hp1.1, ← hp1.2]; exact hcp
      have hzw : col z = col w := by rw [← hq2.2, ← hq2.1]; exact hcq.symm
      have hfz_u : forbidden z ≠ forbidden u := by rw [← hp1.1, ← hp1.2]; exact (h1 p hp).2
      have hfz_w : forbidden z ≠ forbidden w := by rw [← hq2.2, ← hq2.1]; exact Ne.symm (h1 q hq).2
      exact fin3_eq_of_ne_two (hcol_forb z) (hzu ▸ hcol_forb u) (hzw ▸ hcol_forb w) hfz_u hfz_w
  · rcases hw with ⟨q, hq, hq1 | hq2⟩
    · have hcard : (L p ∪ L q).card ≤ k := by
        have hle := Finset.card_union_le (L p) (L q)
        have hpc := (h1 p hp).1
        have hqc := (h1 q hq).1
        omega
      have hkW : k ≤ (Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨S, hUS, _, hScard⟩ := exists_superset_card (Finset.subset_univ _) hcard hkW
      obtain ⟨col, hcol_forb, hcol_iff⟩ := h3 S hScard
      have hcp : col p.val.1 = col p.val.2 :=
        (hcol_iff p hp).mpr (Finset.subset_union_left.trans hUS)
      have hcq : col q.val.1 = col q.val.2 :=
        (hcol_iff q hq).mpr (Finset.subset_union_right.trans hUS)
      have hzu : col z = col u := by rw [← hp2.2, ← hp2.1]; exact hcp.symm
      have hzw : col z = col w := by rw [← hq1.1, ← hq1.2]; exact hcq
      have hfz_u : forbidden z ≠ forbidden u := by rw [← hp2.2, ← hp2.1]; exact Ne.symm (h1 p hp).2
      have hfz_w : forbidden z ≠ forbidden w := by rw [← hq1.1, ← hq1.2]; exact (h1 q hq).2
      exact fin3_eq_of_ne_two (hcol_forb z) (hzu ▸ hcol_forb u) (hzw ▸ hcol_forb w) hfz_u hfz_w
    · have hcard : (L p ∪ L q).card ≤ k := by
        have hle := Finset.card_union_le (L p) (L q)
        have hpc := (h1 p hp).1
        have hqc := (h1 q hq).1
        omega
      have hkW : k ≤ (Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨S, hUS, _, hScard⟩ := exists_superset_card (Finset.subset_univ _) hcard hkW
      obtain ⟨col, hcol_forb, hcol_iff⟩ := h3 S hScard
      have hcp : col p.val.1 = col p.val.2 :=
        (hcol_iff p hp).mpr (Finset.subset_union_left.trans hUS)
      have hcq : col q.val.1 = col q.val.2 :=
        (hcol_iff q hq).mpr (Finset.subset_union_right.trans hUS)
      have hzu : col z = col u := by rw [← hp2.2, ← hp2.1]; exact hcp.symm
      have hzw : col z = col w := by rw [← hq2.2, ← hq2.1]; exact hcq.symm
      have hfz_u : forbidden z ≠ forbidden u := by rw [← hp2.2, ← hp2.1]; exact Ne.symm (h1 p hp).2
      have hfz_w : forbidden z ≠ forbidden w := by rw [← hq2.2, ← hq2.1]; exact Ne.symm (h1 q hq).2
      exact fin3_eq_of_ne_two (hcol_forb z) (hzu ▸ hcol_forb u) (hzw ▸ hcol_forb w) hfz_u hfz_w

def TwoCol {v : ℕ} (E : Finset (Edge v)) (forbidden : Fin v → Fin 3) (r0 b0 x : Fin v) : Prop :=
  (forbidden x = forbidden r0 ∧ ∃ w, Adj E x w ∧ forbidden w = forbidden b0) ∨
  (forbidden x = forbidden b0 ∧ ∃ w, Adj E x w ∧ forbidden w = forbidden r0)

lemma reach_twoCol {v : ℕ} {E : Finset (Edge v)} {forbidden : Fin v → Fin 3}
    (hnbr : ∀ z u w, Adj E z u → Adj E z w → forbidden u = forbidden w)
    {r0 b0 x : Fin v} (hrb : Adj E r0 b0) (hreach : Relation.ReflTransGen (Adj E) r0 x) :
    TwoCol E forbidden r0 b0 x := by
  induction hreach with
  | refl =>
    exact Or.inl ⟨rfl, b0, hrb, rfl⟩
  | @tail y z _ hyz ih =>
    rcases ih with ⟨hfy, w, hyw, hfw⟩ | ⟨hfy, w, hyw, hfw⟩
    · right
      refine ⟨?_, y, adj_symm hyz, hfy⟩
      have := hnbr y z w hyz hyw
      rw [this, hfw]
    · left
      refine ⟨?_, y, adj_symm hyz, hfy⟩
      have := hnbr y z w hyz hyw
      rw [this, hfw]

lemma reach_symm {v : ℕ} {E : Finset (Edge v)} {u w : Fin v}
    (h : Relation.ReflTransGen (Adj E) u w) : Relation.ReflTransGen (Adj E) w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z _ hyz ih =>
    exact Relation.ReflTransGen.head (adj_symm hyz) ih

lemma exists_side {v : ℕ} (E : Finset (Edge v)) (forbidden : Fin v → Fin 3)
    (hneq : ∀ p ∈ E, forbidden p.val.1 ≠ forbidden p.val.2)
    (hnbr : ∀ z u w, Adj E z u → Adj E z w → forbidden u = forbidden w) :
    ∃ side : Fin v → Bool, ∀ p ∈ E, side p.val.1 ≠ side p.val.2 := by
  classical
  let comp : Fin v → Finset (Fin v) := fun z =>
    Finset.univ.filter (fun y : Fin v => Relation.ReflTransGen (Adj E) z y)
  have hmem : ∀ z : Fin v, z ∈ comp z := fun z =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ z, Relation.ReflTransGen.refl⟩
  let rep : Fin v → Fin v := fun z => (comp z).min' ⟨z, hmem z⟩
  refine ⟨fun z => decide (forbidden z = forbidden (rep z)), ?_⟩
  intro p hp
  have hadj : Adj E p.val.1 p.val.2 := ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩
  have hcomp_eq : comp p.val.1 = comp p.val.2 := by
    ext y
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact Relation.ReflTransGen.head (adj_symm hadj) h
    · intro h
      exact Relation.ReflTransGen.head hadj h
  have hrep_eq : rep p.val.1 = rep p.val.2 := by
    simp only [rep, hcomp_eq]
  set r0 := rep p.val.1 with hr0_def
  have hr0_mem : r0 ∈ comp p.val.1 := Finset.min'_mem (comp p.val.1) ⟨p.val.1, hmem p.val.1⟩
  have hr0_reach1 : Relation.ReflTransGen (Adj E) r0 p.val.1 := by
    have h1 : Relation.ReflTransGen (Adj E) p.val.1 r0 := by
      simpa [comp] using hr0_mem
    exact reach_symm h1
  have hr0_reach2 : Relation.ReflTransGen (Adj E) r0 p.val.2 :=
    Relation.ReflTransGen.tail hr0_reach1 hadj
  have hb0_ex : ∃ b0, Adj E r0 b0 := by
    rcases Relation.ReflTransGen.cases_head hr0_reach1 with heq | ⟨b0, hrb, _⟩
    · exact ⟨p.val.2, heq ▸ hadj⟩
    · exact ⟨b0, hrb⟩
  obtain ⟨b0, hrb⟩ := hb0_ex
  have htc1 := reach_twoCol hnbr hrb hr0_reach1
  have htc2 := reach_twoCol hnbr hrb hr0_reach2
  have hne12 : forbidden p.val.1 ≠ forbidden p.val.2 := hneq p hp
  have hne_rb : forbidden r0 ≠ forbidden b0 := by
    rcases hrb with ⟨q, hq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [← h1, ← h2]; exact hneq q hq
    · rw [← h2, ← h1]; exact Ne.symm (hneq q hq)
  dsimp only
  rw [← hrep_eq, ← hr0_def]
  rcases htc1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases htc2 with ⟨h2, _⟩ | ⟨h2, _⟩
  · exact absurd (h1.trans h2.symm) hne12
  · rw [h1, h2]
    simp [hne_rb.symm]
  · rw [h1, h2]
    simp [hne_rb.symm]
  · exact absurd (h1.trans h2.symm) hne12

lemma bridge_subset {m k v : ℕ} (hk4 : 4 ≤ k) (hkm : k < m)
    {E : Finset (Edge v)} {L : Edge v → Finset (Fin m)} {forbidden : Fin v → Fin 3}
    (h1 : ∀ p ∈ E, (L p).card = 2 ∧ forbidden p.val.1 ≠ forbidden p.val.2)
    (h3 : ∀ S : Finset (Fin m), S.card = k → ∃ col : Fin v → Fin 3,
      (∀ z, col z ≠ forbidden z) ∧ ∀ p ∈ E, (col p.val.1 = col p.val.2 ↔ L p ⊆ S))
    {p e1 e2 : Edge v} (hp : p ∈ E) (he1 : e1 ∈ E) (he2 : e2 ∈ E)
    (hi1 : Inc p.val.1 e1) (hi2 : Inc p.val.2 e2) :
    L p ⊆ L e1 ∪ L e2 := by
  have hnbr : ∀ z u w, Adj E z u → Adj E z w → forbidden u = forbidden w :=
    fun z u w hu hw => neighbor_forbidden_eq hk4 hkm h1 h3 hu hw
  intro x hxp
  by_contra hxnot
  set U := L e1 ∪ L e2
  set W := (Finset.univ : Finset (Fin m)).erase x
  have hUW : U ⊆ W := by
    intro y hy
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ y⟩
    intro hyx
    subst hyx
    exact hxnot hy
  have hUk : U.card ≤ k := by
    change (L e1 ∪ L e2).card ≤ k
    have hle := Finset.card_union_le (L e1) (L e2)
    have hc1 := (h1 e1 he1).1
    have hc2 := (h1 e2 he2).1
    omega
  have hkW : k ≤ W.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, hUS, hSW, hScard⟩ := exists_superset_card hUW hUk hkW
  obtain ⟨col, hcol_forb, hcol_iff⟩ := h3 S hScard
  have hce1 : col e1.val.1 = col e1.val.2 :=
    (hcol_iff e1 he1).mpr (Finset.subset_union_left.trans hUS)
  have hce2 : col e2.val.1 = col e2.val.2 :=
    (hcol_iff e2 he2).mpr (Finset.subset_union_right.trans hUS)
  have hAdj_pw : Adj E p.val.1 p.val.2 := ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩
  have hAdj_wp : Adj E p.val.2 p.val.1 := adj_symm hAdj_pw
  have hcol_u_ne_w : col p.val.1 ≠ forbidden p.val.2 := by
    rcases hi1 with hi1 | hi1
    · have hAdj_a : Adj E p.val.1 e1.val.2 := ⟨e1, he1, Or.inl ⟨hi1, rfl⟩⟩
      have hfa : forbidden e1.val.2 = forbidden p.val.2 := hnbr p.val.1 e1.val.2 p.val.2 hAdj_a hAdj_pw
      rw [← hfa, ← hi1, hce1]
      exact hcol_forb e1.val.2
    · have hAdj_a : Adj E p.val.1 e1.val.1 := ⟨e1, he1, Or.inr ⟨rfl, hi1⟩⟩
      have hfa : forbidden e1.val.1 = forbidden p.val.2 := hnbr p.val.1 e1.val.1 p.val.2 hAdj_a hAdj_pw
      rw [← hfa, ← hi1, ← hce1]
      exact hcol_forb e1.val.1
  have hcol_w_ne_u : col p.val.2 ≠ forbidden p.val.1 := by
    rcases hi2 with hi2 | hi2
    · have hAdj_b : Adj E p.val.2 e2.val.2 := ⟨e2, he2, Or.inl ⟨hi2, rfl⟩⟩
      have hfb : forbidden e2.val.2 = forbidden p.val.1 := hnbr p.val.2 e2.val.2 p.val.1 hAdj_b hAdj_wp
      rw [← hfb, ← hi2, hce2]
      exact hcol_forb e2.val.2
    · have hAdj_b : Adj E p.val.2 e2.val.1 := ⟨e2, he2, Or.inr ⟨rfl, hi2⟩⟩
      have hfb : forbidden e2.val.1 = forbidden p.val.1 := hnbr p.val.2 e2.val.1 p.val.1 hAdj_b hAdj_wp
      rw [← hfb, ← hi2, ← hce2]
      exact hcol_forb e2.val.1
  have hcol_pw : col p.val.1 = col p.val.2 :=
    fin3_eq_of_ne_two (h1 p hp).2 (Ne.symm (hcol_forb p.val.1)) (Ne.symm hcol_w_ne_u)
      (Ne.symm hcol_u_ne_w) (Ne.symm (hcol_forb p.val.2))
  have hLpS : L p ⊆ S := (hcol_iff p hp).mp hcol_pw
  have hxS : x ∈ S := hLpS hxp
  have hxW : x ∈ W := hSW hxS
  exact (Finset.mem_erase.mp hxW).1 rfl

lemma card2_split {α : Type*} [DecidableEq α] {A B C : Finset α}
    (hA : A.card = 2) (hB : B.card = 2) (hC : C.card = 2)
    (hAB : A ≠ B) (hAC : A ≠ C) (hsub : A ⊆ B ∪ C) :
    ∃ a b : α, A = {a, b} ∧ A ∩ B = {a} ∧ A ∩ C = {b} ∧ A \ C = {a} ∧ A \ B = {b} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hA
  have hx_mem : x ∈ B ∪ C := hsub (by simp)
  have hy_mem : y ∈ B ∪ C := hsub (by simp)
  have hnotB : ¬ (x ∈ B ∧ y ∈ B) := by
    rintro ⟨hxB, hyB⟩
    have hsubB : ({x, y} : Finset α) ⊆ B := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hxB
      · rw [Finset.mem_singleton.mp hz']; exact hyB
    have hcard_eq : ({x, y} : Finset α).card = 2 := Finset.card_pair hxy
    exact hAB (Finset.eq_of_subset_of_card_le hsubB (by omega))
  have hnotC : ¬ (x ∈ C ∧ y ∈ C) := by
    rintro ⟨hxC, hyC⟩
    have hsubC : ({x, y} : Finset α) ⊆ C := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hxC
      · rw [Finset.mem_singleton.mp hz']; exact hyC
    have hcard_eq : ({x, y} : Finset α).card = 2 := Finset.card_pair hxy
    exact hAC (Finset.eq_of_subset_of_card_le hsubC (by omega))
  by_cases hxB : x ∈ B
  · have hyB : y ∉ B := fun h => hnotB ⟨hxB, h⟩
    have hyC : y ∈ C := (Finset.mem_union.mp hy_mem).resolve_left hyB
    have hxC : x ∉ C := fun h => hnotC ⟨h, hyC⟩
    refine ⟨x, y, rfl, ?_, ?_, ?_, ?_⟩
    · ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hzB⟩
        · rfl
        · exact absurd hzB hyB
      · rintro rfl; exact ⟨Or.inl rfl, hxB⟩
    · ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hzC⟩
        · exact absurd hzC hxC
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hyC⟩
    · ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hzC⟩
        · rfl
        · exact absurd hyC hzC
      · rintro rfl; exact ⟨Or.inl rfl, hxC⟩
    · ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hzB⟩
        · exact absurd hxB hzB
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hyB⟩
  · have hxC : x ∈ C := (Finset.mem_union.mp hx_mem).resolve_left hxB
    have hyC : y ∉ C := fun h => hnotC ⟨hxC, h⟩
    have hyB : y ∈ B := (Finset.mem_union.mp hy_mem).resolve_right hyC
    refine ⟨y, x, Finset.pair_comm x y, ?_, ?_, ?_, ?_⟩
    · ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hzB⟩
        · exact absurd hzB hxB
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hyB⟩
    · ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hzC⟩
        · rfl
        · exact absurd hzC hyC
      · rintro rfl; exact ⟨Or.inl rfl, hxC⟩
    · ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hzC⟩
        · exact absurd hxC hzC
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hyC⟩
    · ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hzB⟩
        · rfl
        · exact absurd hyB hzB
      · rintro rfl; exact ⟨Or.inl rfl, hxB⟩

def Deg {v : ℕ} (E : Finset (Edge v)) (z : Fin v) : ℕ :=
  (E.filter (fun p => p.val.1 = z ∨ p.val.2 = z)).card

def Internal {v : ℕ} (E : Finset (Edge v)) (p : Edge v) : Prop :=
  2 ≤ Deg E p.val.1 ∧ 2 ≤ Deg E p.val.2

lemma exists_other_inc {v : ℕ} {E : Finset (Edge v)} {u : Fin v} {p : Edge v}
    (hp : p ∈ E) (hi : Inc u p) (hdeg : 2 ≤ Deg E u) :
    ∃ e ∈ E, Inc u e ∧ e ≠ p := by
  set S := E.filter (fun q => q.val.1 = u ∨ q.val.2 = u)
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp, hi⟩
  have hpos : 0 < (S.erase p).card := by
    rw [Finset.card_erase_of_mem hpS]
    change 0 < Deg E u - 1
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  have he_ne : e ≠ p := (Finset.mem_erase.mp he).1
  have heS : e ∈ S := (Finset.mem_erase.mp he).2
  have heE : e ∈ E := (Finset.mem_filter.mp heS).1
  have hei : Inc u e := (Finset.mem_filter.mp heS).2
  exact ⟨e, heE, hei, he_ne⟩

def IsTag {m v : ℕ} (E : Finset (Edge v)) (L : Edge v → Finset (Fin m))
    (u : Fin v) (a : Fin m) : Prop :=
  ∃ p ∈ E, Internal E p ∧ Inc u p ∧ ∀ e ∈ E, Inc u e → e ≠ p → L p ∩ L e = {a}

lemma isTag_unique {m v : ℕ} {E : Finset (Edge v)} {L : Edge v → Finset (Fin m)}
    {u : Fin v} {a b : Fin m}
    (ha : IsTag E L u a) (hb : IsTag E L u b) : a = b := by
  rcases ha with ⟨p, hpE, hpInt, hpu, hpa⟩
  rcases hb with ⟨q, hqE, _, hqu, hqb⟩
  by_cases hpq : p = q
  · subst hpq
    have hdeg : 2 ≤ Deg E u := by
      rcases hpu with rfl | rfl
      · exact hpInt.1
      · exact hpInt.2
    obtain ⟨e, heE, heu, hep⟩ := exists_other_inc hpE hpu hdeg
    have h1 := hpa e heE heu hep
    have h2 := hqb e heE heu hep
    have hsing : ({a} : Finset (Fin m)) = {b} := h1.symm.trans h2
    exact Finset.singleton_injective hsing
  · have h1 := hpa q hqE hqu (Ne.symm hpq)
    have h2 := hqb p hpE hpu hpq
    have hsing : ({a} : Finset (Fin m)) = {b} := by
      rw [← h1, Finset.inter_comm, h2]
    exact Finset.singleton_injective hsing

lemma internal_edge_tags {m k v : ℕ} (hk4 : 4 ≤ k) (hkm : k < m)
    {E : Finset (Edge v)} {L : Edge v → Finset (Fin m)} {forbidden : Fin v → Fin 3}
    (h1 : ∀ p ∈ E, (L p).card = 2 ∧ forbidden p.val.1 ≠ forbidden p.val.2)
    (h2 : ∀ p ∈ E, ∀ q ∈ E, L p = L q → p = q)
    (h3 : ∀ S : Finset (Fin m), S.card = k → ∃ col : Fin v → Fin 3,
      (∀ z, col z ≠ forbidden z) ∧ ∀ p ∈ E, (col p.val.1 = col p.val.2 ↔ L p ⊆ S))
    {p : Edge v} (hp : p ∈ E) (hInt : Internal E p) :
    ∃ a b : Fin m, IsTag E L p.val.1 a ∧ IsTag E L p.val.2 b ∧ L p = {a, b} := by
  obtain ⟨e10, he10E, he10i, he10ne⟩ := exists_other_inc hp (Or.inl rfl) hInt.1
  obtain ⟨e20, he20E, he20i, he20ne⟩ := exists_other_inc hp (Or.inr rfl) hInt.2
  have hsub0 : L p ⊆ L e10 ∪ L e20 := bridge_subset hk4 hkm h1 h3 hp he10E he20E he10i he20i
  have hne10 : L p ≠ L e10 := fun heq => he10ne (h2 p hp e10 he10E heq).symm
  have hne20 : L p ≠ L e20 := fun heq => he20ne (h2 p hp e20 he20E heq).symm
  obtain ⟨a, b, hLp, _, _, hdiff20, hdiff10⟩ :=
    card2_split (h1 p hp).1 (h1 e10 he10E).1 (h1 e20 he20E).1 hne10 hne20 hsub0
  refine ⟨a, b, ?_, ?_, hLp⟩
  · refine ⟨p, hp, hInt, Or.inl rfl, ?_⟩
    intro e1 he1E he1i he1ne
    have hsub1 : L p ⊆ L e1 ∪ L e20 := bridge_subset hk4 hkm h1 h3 hp he1E he20E he1i he20i
    have hne1 : L p ≠ L e1 := fun heq => he1ne (h2 p hp e1 he1E heq).symm
    obtain ⟨a', _, _, hinter1, _, hdiff20', _⟩ :=
      card2_split (h1 p hp).1 (h1 e1 he1E).1 (h1 e20 he20E).1 hne1 hne20 hsub1
    have hsing : ({a'} : Finset (Fin m)) = {a} := hdiff20'.symm.trans hdiff20
    rw [hinter1, hsing]
  · refine ⟨p, hp, hInt, Or.inr rfl, ?_⟩
    intro e2 he2E he2i he2ne
    have hsub2 : L p ⊆ L e10 ∪ L e2 := bridge_subset hk4 hkm h1 h3 hp he10E he2E he10i he2i
    have hne2 : L p ≠ L e2 := fun heq => he2ne (h2 p hp e2 he2E heq).symm
    obtain ⟨_, b', _, _, hinter2, _, hdiff10'⟩ :=
      card2_split (h1 p hp).1 (h1 e10 he10E).1 (h1 e2 he2E).1 hne10 hne2 hsub2
    have hsing : ({b'} : Finset (Fin m)) = {b} := hdiff10'.symm.trans hdiff10
    rw [hinter2, hsing]

lemma main_theorem (m k v : ℕ) (hk4 : 4 ≤ k) (hkm : k < m)
    (E : Finset (Edge v)) (L : Edge v → Finset (Fin m)) (forbidden : Fin v → Fin 3)
    (h1 : ∀ p ∈ E, (L p).card = 2 ∧ forbidden p.val.1 ≠ forbidden p.val.2)
    (h2 : ∀ p ∈ E, ∀ q ∈ E, L p = L q → p = q)
    (h3 : ∀ S : Finset (Fin m), S.card = k → ∃ col : Fin v → Fin 3,
      (∀ z, col z ≠ forbidden z) ∧ ∀ p ∈ E, (col p.val.1 = col p.val.2 ↔ L p ⊆ S)) :
    ∃ (side : Fin v → Bool) (name : Fin v → Fin m), ∀ p ∈ E,
      side p.val.1 ≠ side p.val.2 ∧
      (2 ≤ Deg E p.val.1 → 2 ≤ Deg E p.val.2 → L p = {name p.val.1, name p.val.2}) := by
  classical
  have hnbr : ∀ z u w, Adj E z u → Adj E z w → forbidden u = forbidden w :=
    fun z u w hu hw => neighbor_forbidden_eq hk4 hkm h1 h3 hu hw
  obtain ⟨side, hside⟩ := exists_side E forbidden (fun p hp => (h1 p hp).2) hnbr
  have hm0 : 0 < m := by omega
  let name : Fin v → Fin m := fun u =>
    if h : ∃ a, IsTag E L u a then h.choose else ⟨0, hm0⟩
  refine ⟨side, name, ?_⟩
  intro p hp
  refine ⟨hside p hp, ?_⟩
  intro hd1 hd2
  obtain ⟨a, b, ha, hb, hLp⟩ := internal_edge_tags hk4 hkm h1 h2 h3 hp ⟨hd1, hd2⟩
  have hname1 : name p.val.1 = a := by
    have hex : ∃ x, IsTag E L p.val.1 x := ⟨a, ha⟩
    simp only [name, hex, ↓reduceDIte]
    exact isTag_unique hex.choose_spec ha
  have hname2 : name p.val.2 = b := by
    have hex : ∃ x, IsTag E L p.val.2 x := ⟨b, hb⟩
    simp only [name, hex, ↓reduceDIte]
    exact isTag_unique hex.choose_spec hb
  rw [hname1, hname2]
  exact hLp

end PEqualNP.Outside.L_lib_2959

theorem PEqualNP.Outside.L_lib_2959 : (
  ∀ m k v : ℕ, 4 ≤ k → k < m →
    let P := {ab : Fin v × Fin v // ab.1 < ab.2}
    ∀ (E : Finset P) (L : P → Finset (Fin m)) (forbidden : Fin v → Fin 3),
      (∀ p ∈ E, (L p).card = 2 ∧ forbidden p.val.1 ≠ forbidden p.val.2) →
      (∀ p ∈ E, ∀ q ∈ E, L p = L q → p = q) →
      (∀ S : Finset (Fin m), S.card = k → ∃ col : Fin v → Fin 3,
        (∀ z, col z ≠ forbidden z) ∧ ∀ p ∈ E, (col p.val.1 = col p.val.2 ↔ L p ⊆ S)) →
      let deg := fun z : Fin v => (E.filter (fun p => p.val.1 = z ∨ p.val.2 = z)).card
      ∃ (side : Fin v → Bool) (name : Fin v → Fin m), ∀ p ∈ E,
        side p.val.1 ≠ side p.val.2 ∧
        (2 ≤ deg p.val.1 → 2 ≤ deg p.val.2 → L p = {name p.val.1, name p.val.2})
  ) := by
  intro m k v hk4 hkm P E L forbidden h1 h2 h3 deg
  exact PEqualNP.Outside.L_lib_2959.main_theorem m k v hk4 hkm E L forbidden h1 h2 h3
