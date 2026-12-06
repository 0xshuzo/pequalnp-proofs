import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_076

open PEqualNP.ProofComplexity

abbrev Vec (n : ℕ) := Fin n → ZMod 2

def ind {n : ℕ} (f : Finset (Fin n)) : Vec n :=
  fun v => if v ∈ f then (1 : ZMod 2) else 0

theorem linRank_eq_ind {n : ℕ} (C : LinClause (Fin n)) :
    linRank C = Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) ((fun q : LinEq (Fin n) => ind q.1) '' (C : Set (LinEq (Fin n))))) :=
  rfl

theorem ind_empty {n : ℕ} : ind (∅ : Finset (Fin n)) = 0 := by
  ext v
  simp [ind]

theorem ind_symmDiff {n : ℕ} (f g : Finset (Fin n)) :
    ind (symmDiff f g) = ind f + ind g := by
  ext v
  simp only [ind, Pi.add_apply, Finset.mem_symmDiff]
  by_cases hf : v ∈ f <;> by_cases hg : v ∈ g <;> simp [hf, hg]
  decide

theorem linRank_le_of_subset {n : ℕ} {C D : LinClause (Fin n)} (h : C ⊆ D) :
    linRank C ≤ linRank D := by
  rw [linRank_eq_ind, linRank_eq_ind]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  exact Set.image_mono (Finset.coe_subset.mpr h)

theorem linRank_empty {n : ℕ} : linRank (∅ : LinClause (Fin n)) = 0 := by
  rw [linRank_eq_ind]
  simp

theorem linRank_insert_le {n : ℕ} (q : LinEq (Fin n)) (C : LinClause (Fin n)) :
    linRank (insert q C) ≤ linRank C + 1 := by
  rw [linRank_eq_ind, linRank_eq_ind]
  set S : Submodule (ZMod 2) (Vec n) :=
    Submodule.span (ZMod 2) ((fun p : LinEq (Fin n) => ind p.1) '' (C : Set (LinEq (Fin n))))
  set v : Vec n := ind q.1
  have hEq :
      Submodule.span (ZMod 2)
        ((fun p : LinEq (Fin n) => ind p.1) '' ((insert q C : LinClause (Fin n)) : Set (LinEq (Fin n))))
      = Submodule.span (ZMod 2) ({v} : Set (Vec n)) ⊔ S := by
    rw [Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union, Submodule.span_union]
  rw [hEq]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span (ZMod 2) ({v} : Set (Vec n))) S
  have h2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({v} : Set (Vec n))) ≤ 1 := by
    rw [← Finset.coe_singleton]
    exact (finrank_span_finset_le_card ({v} : Finset (Vec n))).trans (by simp)
  omega

theorem linRank_le_card_forms {n : ℕ} (C : LinClause (Fin n)) :
    linRank C ≤ (C.image Prod.fst).card := by
  rw [linRank_eq_ind]
  have hEq :
      ((fun q : LinEq (Fin n) => ind q.1) '' (C : Set (LinEq (Fin n)))) =
      ((C.image Prod.fst).image ind : Finset (Vec n)) := by
    ext x
    simp
  rw [hEq]
  exact (finrank_span_finset_le_card _).trans Finset.card_image_le

theorem linRank_le_card {n : ℕ} (C : LinClause (Fin n)) : linRank C ≤ C.card :=
  (linRank_le_card_forms C).trans Finset.card_image_le

theorem linRank_linOfClause {n : ℕ} (C : Clause (Fin n)) : linRank (linOfClause C) ≤ C.card :=
  (linRank_le_card (linOfClause C)).trans Finset.card_image_le

theorem linRank_erase_empty {n : ℕ} (C : LinClause (Fin n)) (b : Bool) :
    linRank (C.erase (∅, b)) = linRank C := by
  apply le_antisymm
  · exact linRank_le_of_subset (Finset.erase_subset _ _)
  · rw [linRank_eq_ind, linRank_eq_ind]
    apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro x ⟨q, hq, rfl⟩
    by_cases he : q = (∅, b)
    · subst he
      change ind (∅ : Finset (Fin n)) ∈ _
      rw [ind_empty]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨q, Finset.mem_erase.mpr ⟨he, hq⟩, rfl⟩

theorem card_symmDiff_parity {n : ℕ} (s t : Finset (Fin n)) :
    (symmDiff s t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have h1 := Finset.card_union_add_card_inter s t
  have h2 : s ∪ t = symmDiff s t ∪ (s ∩ t) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
    tauto
  have h3 : Disjoint (symmDiff s t) (s ∩ t) := by
    rw [Finset.disjoint_left]
    intro x
    simp only [Finset.mem_symmDiff, Finset.mem_inter]
    tauto
  rw [h2, Finset.card_union_of_disjoint h3] at h1
  omega

theorem odd_symmDiff_filter {n : ℕ} (a : Fin n → Bool) (f g : Finset (Fin n)) :
    Odd ((symmDiff f g).filter (fun v => a v = true)).card ↔
      ¬ (Odd (f.filter (fun v => a v = true)).card ↔ Odd (g.filter (fun v => a v = true)).card) := by
  have hf : (symmDiff f g).filter (fun v => a v = true) =
      symmDiff (f.filter (fun v => a v = true)) (g.filter (fun v => a v = true)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [hf]
  have h := card_symmDiff_parity (f.filter (fun v => a v = true)) (g.filter (fun v => a v = true))
  simp only [Nat.odd_iff]
  omega

def substForm {n : ℕ} (f : Finset (Fin n)) (v0 : Fin n) (g : Finset (Fin n)) : Finset (Fin n) :=
  if v0 ∈ g then symmDiff g f else g

def substEq {n : ℕ} (f : Finset (Fin n)) (c : Bool) (v0 : Fin n) (q : LinEq (Fin n)) : LinEq (Fin n) :=
  if v0 ∈ q.1 then (symmDiff q.1 f, xor q.2 c) else q

def substClause {n : ℕ} (f : Finset (Fin n)) (c : Bool) (v0 : Fin n) (C : LinClause (Fin n)) :
    LinClause (Fin n) :=
  (C.image (substEq f c v0)).erase (∅, true)

def substLinMap {n : ℕ} (f : Finset (Fin n)) (v0 : Fin n) : Vec n →ₗ[ZMod 2] Vec n where
  toFun u := u + u v0 • ind f
  map_add' u w := by
    ext v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' r u := by
    ext v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem substLinMap_ind {n : ℕ} (f : Finset (Fin n)) (v0 : Fin n) (g : Finset (Fin n)) :
    substLinMap f v0 (ind g) = ind (substForm f v0 g) := by
  unfold substForm
  by_cases hv : v0 ∈ g
  · rw [ite_eq_left hv, ind_symmDiff]
    ext v
    simp [substLinMap, ind, hv]
  · rw [ite_eq_right hv]
    ext v
    simp [substLinMap, ind, hv]

theorem linRank_substClause_le {n : ℕ} (f : Finset (Fin n)) (c : Bool) (v0 : Fin n)
    (C : LinClause (Fin n)) : linRank (substClause f c v0 C) ≤ linRank C := by
  unfold substClause
  rw [linRank_erase_empty, linRank_eq_ind, linRank_eq_ind]
  set S : Submodule (ZMod 2) (Vec n) :=
    Submodule.span (ZMod 2) ((fun q : LinEq (Fin n) => ind q.1) '' (C : Set (LinEq (Fin n))))
  set T : Submodule (ZMod 2) (Vec n) :=
    Submodule.span (ZMod 2)
      ((fun q : LinEq (Fin n) => ind q.1) '' ((C.image (substEq f c v0) : LinClause (Fin n)) : Set (LinEq (Fin n))))
  have hSub : T ≤ S.map (substLinMap f v0) := by
    rw [Submodule.span_le]
    rintro x ⟨q, hq, rfl⟩
    rw [Finset.coe_image] at hq
    rcases hq with ⟨p, hp, rfl⟩
    change ind (substEq f c v0 p).1 ∈ S.map (substLinMap f v0)
    have h1 : ind (substEq f c v0 p).1 = substLinMap f v0 (ind p.1) := by
      rw [substLinMap_ind]
      unfold substEq substForm
      by_cases hv : v0 ∈ p.1 <;> simp [hv]
    rw [h1]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨p, hp, rfl⟩)
  exact (Submodule.finrank_mono hSub).trans (Submodule.finrank_map_le _ _)

noncomputable def projAsg {n : ℕ} (f : Finset (Fin n)) (c : Bool) (v0 : Fin n)
    (a : Fin n → Bool) : Fin n → Bool :=
  let needFlip : Bool := xor (decide (Odd (f.filter (fun v => a v = true)).card)) c
  fun v => if v = v0 then xor (a v) needFlip else a v

theorem filter_flip_v0 {n : ℕ} (a : Fin n → Bool) (v0 : Fin n) (g : Finset (Fin n)) :
    Odd (g.filter (fun v => (if v = v0 then !a v else a v) = true)).card ↔
      if v0 ∈ g then ¬ Odd (g.filter (fun v => a v = true)).card
      else Odd (g.filter (fun v => a v = true)).card := by
  by_cases hv : v0 ∈ g
  · rw [ite_eq_left hv]
    have hEq :
        g.filter (fun v => (if v = v0 then !a v else a v) = true) =
        symmDiff (g.filter (fun v => a v = true)) {v0} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases hvv : v = v0
      · subst hvv
        cases a v <;> simp [hv]
      · simp [hvv]
    rw [hEq]
    have h := card_symmDiff_parity (g.filter (fun v => a v = true)) {v0}
    simp only [Finset.card_singleton, Nat.odd_iff] at h ⊢
    omega
  · rw [ite_eq_right hv]
    have hEq :
        g.filter (fun v => (if v = v0 then !a v else a v) = true) =
        g.filter (fun v => a v = true) := by
      apply Finset.filter_congr
      intro v hvg
      have hne : v ≠ v0 := fun he => hv (he ▸ hvg)
      simp [hne]
    rw [hEq]

theorem linEqSat_projAsg {n : ℕ} {f : Finset (Fin n)} {v0 : Fin n} (hv0 : v0 ∈ f)
    (c : Bool) (a : Fin n → Bool) (q : LinEq (Fin n)) :
    LinEqSat (projAsg f c v0 a) q ↔ LinEqSat a (substEq f c v0 q) := by
  have _ := hv0
  unfold projAsg substEq LinEqSat
  dsimp only
  by_cases hpf : Odd (f.filter (fun v => a v = true)).card
  · have hd : decide (Odd (f.filter (fun v => a v = true)).card) = true := decide_eq_true hpf
    rw [hd]
    cases c
    · simp only [Bool.xor_true, Bool.xor_false]
      have hf := filter_flip_v0 a v0 q.1
      rw [hf]
      by_cases hq : v0 ∈ q.1
      · rw [ite_eq_left hq, ite_eq_left hq, odd_symmDiff_filter]
        simp [hpf]
      · rw [ite_eq_right hq, ite_eq_right hq]
    · simp only [Bool.xor_self, Bool.xor_false, ite_self]
      by_cases hq : v0 ∈ q.1
      · rw [ite_eq_left hq, odd_symmDiff_filter]
        cases q.2 <;> simp [hpf]
      · rw [ite_eq_right hq]
  · have hd : decide (Odd (f.filter (fun v => a v = true)).card) = false := decide_eq_false hpf
    rw [hd]
    cases c
    · simp only [Bool.xor_self, Bool.xor_false, ite_self]
      by_cases hq : v0 ∈ q.1
      · rw [ite_eq_left hq, odd_symmDiff_filter]
        simp [hpf]
      · rw [ite_eq_right hq]
    · simp only [Bool.not_false, Bool.xor_true]
      have hf := filter_flip_v0 a v0 q.1
      rw [hf]
      by_cases hq : v0 ∈ q.1
      · rw [ite_eq_left hq, ite_eq_left hq, odd_symmDiff_filter]
        cases q.2 <;> simp [hpf]
      · rw [ite_eq_right hq, ite_eq_right hq]

theorem linClauseSat_substClause {n : ℕ} {f : Finset (Fin n)} {v0 : Fin n} (hv0 : v0 ∈ f)
    (c : Bool) (a : Fin n → Bool) (C : LinClause (Fin n)) :
    LinClauseSat a (substClause f c v0 C) ↔ LinClauseSat (projAsg f c v0 a) C := by
  unfold substClause LinClauseSat
  constructor
  · rintro ⟨q, hq, hs⟩
    have hmem := Finset.mem_of_mem_erase hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨p, hp, (linEqSat_projAsg hv0 c a p).mpr hs⟩
  · rintro ⟨p, hp, hs⟩
    have hs' := (linEqSat_projAsg hv0 c a p).mp hs
    refine ⟨substEq f c v0 p, Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ hp⟩, hs'⟩
    intro heq
    rw [heq] at hs'
    simp [LinEqSat] at hs'

theorem linEqSat_subst_on_hyperplane {n : ℕ} {f : Finset (Fin n)} {v0 : Fin n}
    (c : Bool) (a : Fin n → Bool) (ha : LinEqSat a (f, c)) (q : LinEq (Fin n)) :
    LinEqSat a (substEq f c v0 q) ↔ LinEqSat a q := by
  unfold LinEqSat at ha
  unfold substEq LinEqSat
  by_cases hq : v0 ∈ q.1
  · rw [ite_eq_left hq, odd_symmDiff_filter]
    cases c <;> cases q.2 <;> simp_all [-Nat.not_odd_iff_even]
  · rw [ite_eq_right hq]

theorem linClauseSat_subst_on_hyperplane {n : ℕ} {f : Finset (Fin n)} {v0 : Fin n}
    (c : Bool) (a : Fin n → Bool) (ha : LinEqSat a (f, c)) (C : LinClause (Fin n)) :
    LinClauseSat a (substClause f c v0 C) ↔ LinClauseSat a C := by
  unfold substClause LinClauseSat
  constructor
  · rintro ⟨q, hq, hs⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hq)
    exact ⟨p, hp, (linEqSat_subst_on_hyperplane (v0 := v0) c a ha p).mp hs⟩
  · rintro ⟨p, hp, hs⟩
    have hs' := (linEqSat_subst_on_hyperplane (v0 := v0) c a ha p).mpr hs
    refine ⟨substEq f c v0 p, Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ hp⟩, hs'⟩
    intro heq
    rw [heq] at hs'
    simp [LinEqSat] at hs'

theorem substClause_taut_of_mem {n : ℕ} {f : Finset (Fin n)} {v0 : Fin n} (hv0 : v0 ∈ f)
    (c : Bool) {C : LinClause (Fin n)} (hmem : (f, c) ∈ C) :
    ∀ a : Fin n → Bool, LinClauseSat a (substClause f c v0 C) := by
  intro a
  refine ⟨(∅, false), ?_, by simp [LinEqSat]⟩
  unfold substClause
  have hne : ((∅ : Finset (Fin n)), false) ≠ (∅, true) := by intro h; cases h
  refine Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr ⟨(f, c), hmem, ?_⟩⟩
  unfold substEq
  simp [hv0]

theorem substClause_empty {n : ℕ} (f : Finset (Fin n)) (c : Bool) (v0 : Fin n) :
    substClause f c v0 ∅ = ∅ := by
  simp [substClause]

def IsTaut {n : ℕ} (C : LinClause (Fin n)) : Prop :=
  ∀ a : Fin n → Bool, LinClauseSat a C

noncomputable def badCount {n : ℕ} (d : ℕ) (π : List (LinClause (Fin n))) : ℕ :=
  (π.filter (fun L => decide (d < linRank L))).length

noncomputable def hitCount {n : ℕ} (d : ℕ) (q : LinEq (Fin n)) (π : List (LinClause (Fin n))) : ℕ :=
  (π.filter (fun L => decide (d < linRank L ∧ q ∈ L))).length

theorem hitCount_le_badCount {n : ℕ} (d : ℕ) (q : LinEq (Fin n)) (π : List (LinClause (Fin n))) :
    hitCount d q π ≤ badCount d π := by
  unfold hitCount badCount
  induction π with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases hx : d < linRank x
    · have h2 : decide (d < linRank x) = true := decide_eq_true hx
      by_cases hm : q ∈ x
      · have h1 : decide (d < linRank x ∧ q ∈ x) = true := decide_eq_true ⟨hx, hm⟩
        rw [h1, h2, ite_eq_left rfl, ite_eq_left rfl, List.length_cons, List.length_cons]
        omega
      · have h1 : decide (d < linRank x ∧ q ∈ x) = false := decide_eq_false (fun h => hm h.2)
        rw [h1, h2, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, List.length_cons]
        omega
    · have h1 : decide (d < linRank x ∧ q ∈ x) = false := decide_eq_false (fun h => hx h.1)
      have h2 : decide (d < linRank x) = false := decide_eq_false hx
      rw [h1, h2, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      exact ih

theorem badCount_cons_drop {n : ℕ} (d : ℕ) (q : LinEq (Fin n))
    (L : LinClause (Fin n)) (π π' : List (LinClause (Fin n)))
    (hbad : badCount d π' ≤ badCount d π - hitCount d q π) :
    badCount d π' ≤ badCount d (L :: π) - hitCount d q (L :: π) := by
  have hle_hit := hitCount_le_badCount d q π
  simp only [badCount, hitCount, List.filter_cons] at hbad hle_hit ⊢
  by_cases h1 : d < linRank L
  · have hb : decide (d < linRank L) = true := decide_eq_true h1
    by_cases h2 : q ∈ L
    · have hh : decide (d < linRank L ∧ q ∈ L) = true := decide_eq_true ⟨h1, h2⟩
      rw [hb, hh, ite_eq_left rfl, ite_eq_left rfl, List.length_cons, List.length_cons]
      omega
    · have hh : decide (d < linRank L ∧ q ∈ L) = false := decide_eq_false (fun h => h2 h.2)
      rw [hb, hh, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, List.length_cons]
      omega
  · have hb : decide (d < linRank L) = false := decide_eq_false h1
    have hh : decide (d < linRank L ∧ q ∈ L) = false := decide_eq_false (fun h => h1 h.1)
    rw [hb, hh, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    exact hbad

theorem badCount_cons_keep {n : ℕ} (d : ℕ) (q : LinEq (Fin n))
    (L L' : LinClause (Fin n)) (π π' : List (LinClause (Fin n)))
    (hbad : badCount d π' ≤ badCount d π - hitCount d q π)
    (hle : linRank L' ≤ linRank L)
    (hnotmem : q ∉ L) :
    badCount d (L' :: π') ≤ badCount d (L :: π) - hitCount d q (L :: π) := by
  have hle_hit := hitCount_le_badCount d q π
  simp only [badCount, hitCount, List.filter_cons] at hbad hle_hit ⊢
  have hh : decide (d < linRank L ∧ q ∈ L) = false := decide_eq_false (fun h => hnotmem h.2)
  rw [hh, ite_eq_right Bool.false_ne_true]
  by_cases h1 : d < linRank L'
  · have h2 : d < linRank L := lt_of_lt_of_le h1 hle
    rw [decide_eq_true h1, decide_eq_true h2, ite_eq_left rfl, ite_eq_left rfl, List.length_cons, List.length_cons]
    omega
  · rw [decide_eq_false h1, ite_eq_right Bool.false_ne_true]
    by_cases h2 : d < linRank L
    · rw [decide_eq_true h2, ite_eq_left rfl, List.length_cons]
      omega
    · rw [decide_eq_false h2, ite_eq_right Bool.false_ne_true]
      exact hbad

theorem substClause_mem_Q {n : ℕ} {f : Finset (Fin n)} {v0 : Fin n} (c : Bool)
    {Q : Finset (Finset (Fin n))} {C R' : LinClause (Fin n)}
    (hQ_C : ∀ q ∈ C, q.1 ∈ Q)
    (htaut : ¬ IsTaut (substClause f c v0 C))
    (hsub : R' ⊆ substClause f c v0 C) :
    ∀ q ∈ R', q.1 ∈ (Q.image (substForm f v0)).erase ∅ := by
  intro q hq'
  have hq := hsub hq'
  unfold substClause at hq
  have hne_t : q ≠ (∅, true) := (Finset.mem_erase.mp hq).1
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hq)
  have hform : (substEq f c v0 p).1 = substForm f v0 p.1 := by
    unfold substEq substForm
    by_cases hv : v0 ∈ p.1 <;> simp [hv]
  rw [hform]
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ (hQ_C p hp)⟩
  intro hze
  have hne_f : substEq f c v0 p ≠ (∅, false) := by
    intro hzf
    apply htaut
    intro a
    refine ⟨(∅, false), ?_, by simp [LinEqSat]⟩
    unfold substClause
    rw [← hzf]
    have hneq : substEq f c v0 p ≠ (∅, true) := by
      rw [hzf]
      intro h; cases h
    exact Finset.mem_erase.mpr ⟨hneq, Finset.mem_image_of_mem _ hp⟩
  have h2 : (substEq f c v0 p).1 = ∅ := hform.trans hze
  rcases hb : (substEq f c v0 p).2 with _ | _
  · exact hne_f (Prod.ext h2 hb)
  · exact hne_t (Prod.ext h2 hb)

theorem subst_derivation {n : ℕ} {f : Finset (Fin n)} {v0 : Fin n} (hv0 : v0 ∈ f) (c : Bool)
    {F : Set (LinClause (Fin n))} {Q : Finset (Finset (Fin n))} {d : ℕ}
    {π : List (LinClause (Fin n))}
    (hder : IsLinDerivation F π)
    (hQ : ∀ L ∈ π, ∀ q ∈ L, q.1 ∈ Q) :
    ∃ π' : List (LinClause (Fin n)),
      IsLinDerivation (substClause f c v0 '' F) π' ∧
      (∀ L ∈ π, ¬ IsTaut (substClause f c v0 L) → ∃ L' ∈ π', L' ⊆ substClause f c v0 L) ∧
      (∀ L' ∈ π', ∀ q ∈ L', q.1 ∈ (Q.image (substForm f v0)).erase ∅) ∧
      badCount d π' ≤ badCount d π - hitCount d (f, c) π := by
  classical
  induction hder with
  | nil =>
    exact ⟨[], IsLinDerivation.nil, by simp, by simp, by simp [badCount, hitCount]⟩
  | @ax π C _ hCF ih =>
    have hQ_tail : ∀ L ∈ π, ∀ q ∈ L, q.1 ∈ Q := fun L hL => hQ L (List.mem_cons_of_mem _ hL)
    have hQ_C : ∀ q ∈ C, q.1 ∈ Q := hQ C (List.mem_cons_self ..)
    obtain ⟨π', hder', hcov, hQ', hbad⟩ := ih hQ_tail
    by_cases htaut : IsTaut (substClause f c v0 C)
    · refine ⟨π', hder', ?_, hQ', badCount_cons_drop d (f, c) C π π' hbad⟩
      intro L hL hnt
      rcases List.mem_cons.mp hL with rfl | hL
      · exact (hnt htaut).elim
      · exact hcov L hL hnt
    · have hnotmem : (f, c) ∉ C := fun hm => htaut (substClause_taut_of_mem hv0 c hm)
      refine ⟨substClause f c v0 C :: π', IsLinDerivation.ax hder' ⟨C, hCF, rfl⟩, ?_, ?_,
        badCount_cons_keep d (f, c) C (substClause f c v0 C) π π' hbad (linRank_substClause_le f c v0 C) hnotmem⟩
      · intro L hL hnt
        rcases List.mem_cons.mp hL with hLC | hL
        · rw [hLC]
          exact ⟨substClause f c v0 C, List.mem_cons_self .., Finset.Subset.refl _⟩
        · obtain ⟨L', hL', hsub⟩ := hcov L hL hnt
          exact ⟨L', List.mem_cons_of_mem _ hL', hsub⟩
      · intro L' hL' q hq
        rcases List.mem_cons.mp hL' with hLE | hL'
        · subst hLE
          exact substClause_mem_Q c hQ_C htaut (Finset.Subset.refl _) q hq
        · exact hQ' L' hL' q hq
  | @weak π C D _ hC hCD ih =>
    have hQ_tail : ∀ L ∈ π, ∀ q ∈ L, q.1 ∈ Q := fun L hL => hQ L (List.mem_cons_of_mem _ hL)
    have hQ_D : ∀ q ∈ D, q.1 ∈ Q := hQ D (List.mem_cons_self ..)
    obtain ⟨π', hder', hcov, hQ', hbad⟩ := ih hQ_tail
    by_cases htaut : IsTaut (substClause f c v0 D)
    · refine ⟨π', hder', ?_, hQ', badCount_cons_drop d (f, c) D π π' hbad⟩
      intro L hL hnt
      rcases List.mem_cons.mp hL with rfl | hL
      · exact (hnt htaut).elim
      · exact hcov L hL hnt
    · have hnotmem : (f, c) ∉ D := fun hm => htaut (substClause_taut_of_mem hv0 c hm)
      have hntC : ¬ IsTaut (substClause f c v0 C) := by
        intro htC
        apply htaut
        intro a
        rw [linClauseSat_substClause hv0 c a D]
        exact hCD (projAsg f c v0 a) ((linClauseSat_substClause hv0 c a C).mp (htC a))
      obtain ⟨C', hC'mem, hC'sub⟩ := hcov C hC hntC
      have hwk : ∀ a : Fin n → Bool, LinClauseSat a C' → LinClauseSat a (substClause f c v0 D) := by
        intro a ⟨q, hq, hs⟩
        rw [linClauseSat_substClause hv0 c a D]
        exact hCD (projAsg f c v0 a)
          ((linClauseSat_substClause hv0 c a C).mp ⟨q, hC'sub hq, hs⟩)
      refine ⟨substClause f c v0 D :: π', IsLinDerivation.weak hder' hC'mem hwk, ?_, ?_,
        badCount_cons_keep d (f, c) D (substClause f c v0 D) π π' hbad (linRank_substClause_le f c v0 D) hnotmem⟩
      · intro L hL hnt
        rcases List.mem_cons.mp hL with hLD | hL
        · rw [hLD]
          exact ⟨substClause f c v0 D, List.mem_cons_self .., Finset.Subset.refl _⟩
        · obtain ⟨L', hL', hsub⟩ := hcov L hL hnt
          exact ⟨L', List.mem_cons_of_mem _ hL', hsub⟩
      · intro L' hL' q hq
        rcases List.mem_cons.mp hL' with hLE | hL'
        · subst hLE
          exact substClause_mem_Q c hQ_D htaut (Finset.Subset.refl _) q hq
        · exact hQ' L' hL' q hq
  | @res π C D R _ hC hD hres ih =>
    have hQ_tail : ∀ L ∈ π, ∀ q ∈ L, q.1 ∈ Q := fun L hL => hQ L (List.mem_cons_of_mem _ hL)
    have hQ_R : ∀ q ∈ R, q.1 ∈ Q := hQ R (List.mem_cons_self ..)
    obtain ⟨π', hder', hcov, hQ', hbad⟩ := ih hQ_tail
    obtain ⟨g, hgC, hgD, rfl⟩ := hres
    set R := C.erase (g, false) ∪ D.erase (g, true)
    by_cases htaut : IsTaut (substClause f c v0 R)
    · refine ⟨π', hder', ?_, hQ', badCount_cons_drop d (f, c) R π π' hbad⟩
      intro L hL hnt
      rcases List.mem_cons.mp hL with rfl | hL
      · exact (hnt htaut).elim
      · exact hcov L hL hnt
    · have hnotmem : (f, c) ∉ R := fun hm => htaut (substClause_taut_of_mem hv0 c hm)
      have hsemC : ∀ a : Fin n → Bool, ¬ LinClauseSat a (substClause f c v0 R) →
          Odd (g.filter (fun v => projAsg f c v0 a v = true)).card →
          ¬ LinClauseSat a (substClause f c v0 C) := by
        intro a hR hodd hsatC
        rw [linClauseSat_substClause hv0 c a C] at hsatC
        obtain ⟨q, hq, hsq⟩ := hsatC
        apply hR
        rw [linClauseSat_substClause hv0 c a R]
        refine ⟨q, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hq⟩), hsq⟩
        rintro rfl
        simp [LinEqSat, hodd] at hsq
      have hsemD : ∀ a : Fin n → Bool, ¬ LinClauseSat a (substClause f c v0 R) →
          ¬ Odd (g.filter (fun v => projAsg f c v0 a v = true)).card →
          ¬ LinClauseSat a (substClause f c v0 D) := by
        intro a hR heven hsatD
        rw [linClauseSat_substClause hv0 c a D] at hsatD
        obtain ⟨q, hq, hsq⟩ := hsatD
        apply hR
        rw [linClauseSat_substClause hv0 c a R]
        refine ⟨q, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hq⟩), hsq⟩
        rintro rfl
        simp [LinEqSat, heven] at hsq
      by_cases htC : IsTaut (substClause f c v0 C)
      · have hntD : ¬ IsTaut (substClause f c v0 D) := by
          intro htD
          apply htaut
          intro a
          by_contra hR
          by_cases hodd : Odd (g.filter (fun v => projAsg f c v0 a v = true)).card
          · exact hsemC a hR hodd (htC a)
          · exact hsemD a hR hodd (htD a)
        obtain ⟨D', hD'mem, hD'sub⟩ := hcov D hD hntD
        have hwk : ∀ a : Fin n → Bool, LinClauseSat a D' → LinClauseSat a (substClause f c v0 R) := by
          intro a ⟨q, hq, hs⟩
          by_contra hR
          by_cases hodd : Odd (g.filter (fun v => projAsg f c v0 a v = true)).card
          · exact hsemC a hR hodd (htC a)
          · exact hsemD a hR hodd ⟨q, hD'sub hq, hs⟩
        refine ⟨substClause f c v0 R :: π', IsLinDerivation.weak hder' hD'mem hwk, ?_, ?_,
          badCount_cons_keep d (f, c) R (substClause f c v0 R) π π' hbad (linRank_substClause_le f c v0 R) hnotmem⟩
        · intro L hL hnt
          rcases List.mem_cons.mp hL with hLR | hL
          · subst hLR
            exact ⟨substClause f c v0 R, List.mem_cons_self .., Finset.Subset.refl _⟩
          · obtain ⟨L', hL', hsub⟩ := hcov L hL hnt
            exact ⟨L', List.mem_cons_of_mem _ hL', hsub⟩
        · intro L' hL' q hq
          rcases List.mem_cons.mp hL' with hLE | hL'
          · subst hLE
            exact substClause_mem_Q c hQ_R htaut (Finset.Subset.refl _) q hq
          · exact hQ' L' hL' q hq
      · by_cases htD : IsTaut (substClause f c v0 D)
        · obtain ⟨C', hC'mem, hC'sub⟩ := hcov C hC htC
          have hwk : ∀ a : Fin n → Bool, LinClauseSat a C' → LinClauseSat a (substClause f c v0 R) := by
            intro a ⟨q, hq, hs⟩
            by_contra hR
            by_cases hodd : Odd (g.filter (fun v => projAsg f c v0 a v = true)).card
            · exact hsemC a hR hodd ⟨q, hC'sub hq, hs⟩
            · exact hsemD a hR hodd (htD a)
          refine ⟨substClause f c v0 R :: π', IsLinDerivation.weak hder' hC'mem hwk, ?_, ?_,
            badCount_cons_keep d (f, c) R (substClause f c v0 R) π π' hbad (linRank_substClause_le f c v0 R) hnotmem⟩
          · intro L hL hnt
            rcases List.mem_cons.mp hL with hLR | hL
            · subst hLR
              exact ⟨substClause f c v0 R, List.mem_cons_self .., Finset.Subset.refl _⟩
            · obtain ⟨L', hL', hsub⟩ := hcov L hL hnt
              exact ⟨L', List.mem_cons_of_mem _ hL', hsub⟩
          · intro L' hL' q hq
            rcases List.mem_cons.mp hL' with hLE | hL'
            · subst hLE
              exact substClause_mem_Q c hQ_R htaut (Finset.Subset.refl _) q hq
            · exact hQ' L' hL' q hq
        · obtain ⟨C', hC'mem, hC'sub⟩ := hcov C hC htC
          obtain ⟨D', hD'mem, hD'sub⟩ := hcov D hD htD
          set pC := substEq f c v0 (g, false)
          set pD := substEq f c v0 (g, true)
          by_cases hpC : pC ∈ C'
          · by_cases hpD : pD ∈ D'
            · set g' := substForm f v0 g
              have hopp : (pC = (g', false) ∧ pD = (g', true)) ∨ (pC = (g', true) ∧ pD = (g', false)) := by
                unfold pC pD g' substEq substForm
                by_cases hv : v0 ∈ g
                · cases c <;> simp [hv]
                · simp [hv]
              have hsub_union : C'.erase pC ∪ D'.erase pD ⊆ substClause f c v0 R := by
                intro q hq
                rcases Finset.mem_union.mp hq with hq | hq
                · obtain ⟨hne, hqC'⟩ := Finset.mem_erase.mp hq
                  have hqC := hC'sub hqC'
                  unfold substClause at hqC ⊢
                  obtain ⟨hne_t, hqimg⟩ := Finset.mem_erase.mp hqC
                  obtain ⟨p, hpC0, rfl⟩ := Finset.mem_image.mp hqimg
                  refine Finset.mem_erase.mpr ⟨hne_t, Finset.mem_image.mpr ⟨p, ?_, rfl⟩⟩
                  refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hpC0⟩)
                  rintro rfl
                  exact hne rfl
                · obtain ⟨hne, hqD'⟩ := Finset.mem_erase.mp hq
                  have hqD := hD'sub hqD'
                  unfold substClause at hqD ⊢
                  obtain ⟨hne_t, hqimg⟩ := Finset.mem_erase.mp hqD
                  obtain ⟨p, hpD0, rfl⟩ := Finset.mem_image.mp hqimg
                  refine Finset.mem_erase.mpr ⟨hne_t, Finset.mem_image.mpr ⟨p, ?_, rfl⟩⟩
                  refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hpD0⟩)
                  rintro rfl
                  exact hne rfl
              rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · set R' := C'.erase (g', false) ∪ D'.erase (g', true)
                have hR'sub : R' ⊆ substClause f c v0 R := by simpa [R', h1, h2] using hsub_union
                have hres' : IsLinResolvent C' D' R' := ⟨g', h1 ▸ hpC, h2 ▸ hpD, rfl⟩
                refine ⟨R' :: π', IsLinDerivation.res hder' hC'mem hD'mem hres', ?_, ?_,
                  badCount_cons_keep d (f, c) R R' π π' hbad
                    ((linRank_le_of_subset hR'sub).trans (linRank_substClause_le f c v0 R)) hnotmem⟩
                · intro L hL hnt
                  rcases List.mem_cons.mp hL with hLR | hL
                  · subst hLR
                    exact ⟨R', List.mem_cons_self .., hR'sub⟩
                  · obtain ⟨L', hL', hsub⟩ := hcov L hL hnt
                    exact ⟨L', List.mem_cons_of_mem _ hL', hsub⟩
                · intro L' hL' q hq
                  rcases List.mem_cons.mp hL' with hLE | hL'
                  · subst hLE
                    exact substClause_mem_Q c hQ_R htaut hR'sub q hq
                  · exact hQ' L' hL' q hq
              · set R' := D'.erase (g', false) ∪ C'.erase (g', true)
                have hR'sub : R' ⊆ substClause f c v0 R := by
                  have hsw : D'.erase pD ∪ C'.erase pC ⊆ substClause f c v0 R := by
                    rw [Finset.union_comm]; exact hsub_union
                  simpa [R', h1, h2] using hsw
                have hres' : IsLinResolvent D' C' R' := ⟨g', h2 ▸ hpD, h1 ▸ hpC, rfl⟩
                refine ⟨R' :: π', IsLinDerivation.res hder' hD'mem hC'mem hres', ?_, ?_,
                  badCount_cons_keep d (f, c) R R' π π' hbad
                    ((linRank_le_of_subset hR'sub).trans (linRank_substClause_le f c v0 R)) hnotmem⟩
                · intro L hL hnt
                  rcases List.mem_cons.mp hL with hLR | hL
                  · subst hLR
                    exact ⟨R', List.mem_cons_self .., hR'sub⟩
                  · obtain ⟨L', hL', hsub⟩ := hcov L hL hnt
                    exact ⟨L', List.mem_cons_of_mem _ hL', hsub⟩
                · intro L' hL' q hq
                  rcases List.mem_cons.mp hL' with hLE | hL'
                  · subst hLE
                    exact substClause_mem_Q c hQ_R htaut hR'sub q hq
                  · exact hQ' L' hL' q hq
            · have hD'subR : D' ⊆ substClause f c v0 R := by
                intro q hqD'
                have hne : q ≠ pD := fun he => hpD (he ▸ hqD')
                have hqD := hD'sub hqD'
                unfold substClause at hqD ⊢
                obtain ⟨hne_t, hqimg⟩ := Finset.mem_erase.mp hqD
                obtain ⟨p, hpD0, rfl⟩ := Finset.mem_image.mp hqimg
                refine Finset.mem_erase.mpr ⟨hne_t, Finset.mem_image.mpr ⟨p, ?_, rfl⟩⟩
                refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hpD0⟩)
                rintro rfl
                exact hne rfl
              refine ⟨π', hder', ?_, hQ', badCount_cons_drop d (f, c) R π π' hbad⟩
              intro L hL hnt
              rcases List.mem_cons.mp hL with hLR | hL
              · subst hLR
                exact ⟨D', hD'mem, hD'subR⟩
              · exact hcov L hL hnt
          · have hC'subR : C' ⊆ substClause f c v0 R := by
              intro q hqC'
              have hne : q ≠ pC := fun he => hpC (he ▸ hqC')
              have hqC := hC'sub hqC'
              unfold substClause at hqC ⊢
              obtain ⟨hne_t, hqimg⟩ := Finset.mem_erase.mp hqC
              obtain ⟨p, hpC0, rfl⟩ := Finset.mem_image.mp hqimg
              refine Finset.mem_erase.mpr ⟨hne_t, Finset.mem_image.mpr ⟨p, ?_, rfl⟩⟩
              refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hpC0⟩)
              rintro rfl
              exact hne rfl
            refine ⟨π', hder', ?_, hQ', badCount_cons_drop d (f, c) R π π' hbad⟩
            intro L hL hnt
            rcases List.mem_cons.mp hL with hLR | hL
            · subst hLR
              exact ⟨C', hC'mem, hC'subR⟩
            · exact hcov L hL hnt

theorem lift_derivation_insert {n : ℕ} {f : Finset (Fin n)} {v0 : Fin n} (c : Bool)
    {F : Set (LinClause (Fin n))} {w R : ℕ}
    (hFw : ∀ C ∈ F, linRank C ≤ w)
    (hwR : w + 1 ≤ R)
    {π : List (LinClause (Fin n))}
    (hder : IsLinDerivation (substClause f c v0 '' F) π)
    (hrank : ∀ L ∈ π, linRank L + 1 ≤ R) :
    ∃ π' : List (LinClause (Fin n)),
      IsLinDerivation F π' ∧
      (∀ L ∈ π, insert (f, !c) L ∈ π') ∧
      (∀ L ∈ π', linRank L ≤ R) := by
  classical
  induction hder with
  | nil => exact ⟨[], IsLinDerivation.nil, by simp, by simp⟩
  | @ax π C _ hC ih =>
    obtain ⟨π', hder', hcov, hrank'⟩ := ih (fun L hL => hrank L (List.mem_cons_of_mem _ hL))
    obtain ⟨A, hAF, rfl⟩ := hC
    have hwk : ∀ a : Fin n → Bool, LinClauseSat a A → LinClauseSat a (insert (f, !c) (substClause f c v0 A)) := by
      intro a ha
      by_cases hfc : LinEqSat a (f, c)
      · obtain ⟨q, hq, hsq⟩ := (linClauseSat_subst_on_hyperplane (v0 := v0) c a hfc A).mpr ha
        exact ⟨q, Finset.mem_insert_of_mem hq, hsq⟩
      · refine ⟨(f, !c), Finset.mem_insert_self _ _, ?_⟩
        unfold LinEqSat at hfc ⊢
        cases c <;> simp_all
    have h1 := IsLinDerivation.ax hder' hAF
    have h2 := IsLinDerivation.weak h1 (List.mem_cons_self ..) hwk
    have hArk : linRank A ≤ R := le_trans (hFw A hAF) (by omega)
    refine ⟨insert (f, !c) (substClause f c v0 A) :: A :: π', h2, ?_, ?_⟩
    · intro L hL
      rcases List.mem_cons.mp hL with hLA | hL
      · subst hLA
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hcov L hL))
    · intro L hL
      rcases List.mem_cons.mp hL with hL1 | hL
      · subst hL1
        exact (linRank_insert_le _ _).trans (hrank _ (List.mem_cons_self ..))
      · rcases List.mem_cons.mp hL with hL2 | hL
        · subst hL2
          exact hArk
        · exact hrank' L hL
  | @weak π C D _ hC hCD ih =>
    obtain ⟨π', hder', hcov, hrank'⟩ := ih (fun L hL => hrank L (List.mem_cons_of_mem _ hL))
    have hwk : ∀ a : Fin n → Bool, LinClauseSat a (insert (f, !c) C) → LinClauseSat a (insert (f, !c) D) := by
      intro a ⟨q, hq, hsq⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨(f, !c), Finset.mem_insert_self _ _, hsq⟩
      · obtain ⟨p, hp, hsp⟩ := hCD a ⟨q, hq, hsq⟩
        exact ⟨p, Finset.mem_insert_of_mem hp, hsp⟩
    refine ⟨insert (f, !c) D :: π', IsLinDerivation.weak hder' (hcov C hC) hwk, ?_, ?_⟩
    · intro L hL
      rcases List.mem_cons.mp hL with hLD | hL
      · subst hLD
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hcov L hL)
    · intro L hL
      rcases List.mem_cons.mp hL with hLD | hL
      · subst hLD
        exact (linRank_insert_le _ _).trans (hrank _ (List.mem_cons_self ..))
      · exact hrank' L hL
  | @res π C D E _ hC hD hres ih =>
    obtain ⟨π', hder', hcov, hrank'⟩ := ih (fun L hL => hrank L (List.mem_cons_of_mem _ hL))
    obtain ⟨g, hgC, hgD, rfl⟩ := hres
    set E := C.erase (g, false) ∪ D.erase (g, true)
    set E' := (insert (f, !c) C).erase (g, false) ∪ (insert (f, !c) D).erase (g, true)
    have hE'sub : E' ⊆ insert (f, !c) E := by
      intro q hq
      rcases Finset.mem_union.mp hq with hq | hq
      · obtain ⟨hne, hqC⟩ := Finset.mem_erase.mp hq
        rcases Finset.mem_insert.mp hqC with rfl | hqC
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hqC⟩))
      · obtain ⟨hne, hqD⟩ := Finset.mem_erase.mp hq
        rcases Finset.mem_insert.mp hqD with rfl | hqD
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hqD⟩))
    have hres' : IsLinResolvent (insert (f, !c) C) (insert (f, !c) D) E' :=
      ⟨g, Finset.mem_insert_of_mem hgC, Finset.mem_insert_of_mem hgD, rfl⟩
    have h1 := IsLinDerivation.res hder' (hcov C hC) (hcov D hD) hres'
    have hwk : ∀ a : Fin n → Bool, LinClauseSat a E' → LinClauseSat a (insert (f, !c) E) :=
      fun a ⟨q, hq, hs⟩ => ⟨q, hE'sub hq, hs⟩
    have h2 := IsLinDerivation.weak h1 (List.mem_cons_self ..) hwk
    have hE_rk : linRank (insert (f, !c) E) ≤ R :=
      (linRank_insert_le _ _).trans (hrank E (List.mem_cons_self ..))
    refine ⟨insert (f, !c) E :: E' :: π', h2, ?_, ?_⟩
    · intro L hL
      rcases List.mem_cons.mp hL with hLE | hL
      · subst hLE
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hcov L hL))
    · intro L hL
      rcases List.mem_cons.mp hL with hL1 | hL
      · subst hL1
        exact hE_rk
      · rcases List.mem_cons.mp hL with hL2 | hL
        · subst hL2
          exact (linRank_le_of_subset hE'sub).trans hE_rk
        · exact hrank' L hL

theorem lift_derivation_unit {n : ℕ} {f : Finset (Fin n)} {v0 : Fin n} (c : Bool)
    {F : Set (LinClause (Fin n))} {w R : ℕ}
    (hFw : ∀ C ∈ F, linRank C ≤ w)
    (hwR : w + 1 ≤ R)
    {π0 : List (LinClause (Fin n))}
    (hder0 : IsLinDerivation F π0)
    (hunit : ({(f, !c)} : LinClause (Fin n)) ∈ π0)
    (hrank0 : ∀ L ∈ π0, linRank L ≤ R)
    {π : List (LinClause (Fin n))}
    (hder : IsLinDerivation (substClause f (!c) v0 '' F) π)
    (hrank : ∀ L ∈ π, linRank L ≤ R) :
    ∃ π' : List (LinClause (Fin n)),
      IsLinDerivation F π' ∧
      ({(f, !c)} : LinClause (Fin n)) ∈ π' ∧
      (∀ L ∈ π, L ∈ π') ∧
      (∀ L ∈ π', linRank L ≤ R) := by
  classical
  induction hder with
  | nil => exact ⟨π0, hder0, hunit, by simp, hrank0⟩
  | @ax π C _ hC ih =>
    obtain ⟨π', hder', hunit', hcov, hrank'⟩ := ih (fun L hL => hrank L (List.mem_cons_of_mem _ hL))
    obtain ⟨A, hAF, rfl⟩ := hC
    set S := substClause f (!c) v0 A
    have hwk1 : ∀ a : Fin n → Bool, LinClauseSat a A → LinClauseSat a (insert (f, c) S) := by
      intro a ha
      by_cases hfc : LinEqSat a (f, !c)
      · obtain ⟨q, hq, hsq⟩ := (linClauseSat_subst_on_hyperplane (v0 := v0) (!c) a hfc A).mpr ha
        exact ⟨q, Finset.mem_insert_of_mem hq, hsq⟩
      · refine ⟨(f, c), Finset.mem_insert_self _ _, ?_⟩
        unfold LinEqSat at hfc ⊢
        cases c <;> simp_all
    have h1 := IsLinDerivation.ax hder' hAF
    have h2 := IsLinDerivation.weak h1 (List.mem_cons_self ..) hwk1
    set U : LinClause (Fin n) := {(f, !c)}
    have hUmem : U ∈ insert (f, c) S :: A :: π' :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hunit')
    have hArk : linRank A ≤ R := le_trans (hFw A hAF) (by omega)
    have hS_rk : linRank S ≤ w := (linRank_substClause_le f (!c) v0 A).trans (hFw A hAF)
    have hIS_rk : linRank (insert (f, c) S) ≤ R :=
      (linRank_insert_le _ _).trans (by omega)
    set E := (insert (f, c) S).erase (f, c)
    have hEsub : E ⊆ S := by
      intro q hq
      obtain ⟨hne, hq'⟩ := Finset.mem_erase.mp hq
      exact (Finset.mem_insert.mp hq').resolve_left hne
    have h3 : IsLinDerivation F (E :: insert (f, c) S :: A :: π') := by
      cases hc : c
      · have hres : IsLinResolvent (insert (f, false) S) U E := by
          refine ⟨f, Finset.mem_insert_self _ _, by simp [U, hc], ?_⟩
          simp [E, U, hc]
        simpa [hc] using IsLinDerivation.res (by simpa [hc] using h2) (List.mem_cons_self ..) (by simpa [hc] using hUmem) hres
      · have hres : IsLinResolvent U (insert (f, true) S) E := by
          refine ⟨f, by simp [U, hc], Finset.mem_insert_self _ _, ?_⟩
          simp [E, U, hc]
        simpa [hc] using IsLinDerivation.res (by simpa [hc] using h2) (by simpa [hc] using hUmem) (List.mem_cons_self ..) hres
    have hwk2 : ∀ a : Fin n → Bool, LinClauseSat a E → LinClauseSat a S :=
      fun a ⟨q, hq, hs⟩ => ⟨q, hEsub hq, hs⟩
    have h4 := IsLinDerivation.weak h3 (List.mem_cons_self ..) hwk2
    refine ⟨S :: E :: insert (f, c) S :: A :: π', h4,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hunit'))), ?_, ?_⟩
    · intro L hL
      rcases List.mem_cons.mp hL with hLS | hL
      · subst hLS
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hcov L hL))))
    · intro L hL
      rcases List.mem_cons.mp hL with hL1 | hL
      · subst hL1
        exact hS_rk.trans (by omega)
      · rcases List.mem_cons.mp hL with hL2 | hL
        · subst hL2
          exact (linRank_le_of_subset hEsub).trans (hS_rk.trans (by omega))
        · rcases List.mem_cons.mp hL with hL3 | hL
          · subst hL3
            exact hIS_rk
          · rcases List.mem_cons.mp hL with hL4 | hL
            · subst hL4
              exact hArk
            · exact hrank' L hL
  | @weak π C D _ hC hCD ih =>
    obtain ⟨π', hder', hunit', hcov, hrank'⟩ := ih (fun L hL => hrank L (List.mem_cons_of_mem _ hL))
    have hDrk : linRank D ≤ R := hrank D (List.mem_cons_self ..)
    refine ⟨D :: π', IsLinDerivation.weak hder' (hcov C hC) hCD, List.mem_cons_of_mem _ hunit', ?_, ?_⟩
    · intro L hL
      rcases List.mem_cons.mp hL with hLD | hL
      · subst hLD
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hcov L hL)
    · intro L hL
      rcases List.mem_cons.mp hL with hLD | hL
      · subst hLD
        exact hDrk
      · exact hrank' L hL
  | @res π C D E _ hC hD hres ih =>
    obtain ⟨π', hder', hunit', hcov, hrank'⟩ := ih (fun L hL => hrank L (List.mem_cons_of_mem _ hL))
    have hErk : linRank E ≤ R := hrank E (List.mem_cons_self ..)
    refine ⟨E :: π', IsLinDerivation.res hder' (hcov C hC) (hcov D hD) hres, List.mem_cons_of_mem _ hunit', ?_, ?_⟩
    · intro L hL
      rcases List.mem_cons.mp hL with hLE | hL
      · subst hLE
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hcov L hL)
    · intro L hL
      rcases List.mem_cons.mp hL with hLE | hL
      · subst hLE
        exact hErk
      · exact hrank' L hL

theorem bernoulli_nat (a : ℕ) : ∀ k : ℕ, 1 ≤ k → a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := bernoulli_nat a (k + 1) (by omega)
    have h1 : (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) ≤ (a + 1) ^ (k + 1) * (a + 1) :=
      Nat.mul_le_mul_right (a + 1) ih
    have h2 : (a + 1) ^ (k + 2) = (a + 1) ^ (k + 1) * (a + 1) := by rw [pow_succ]
    have h3 : a ^ (k + 2) = a ^ (k + 1) * a := by rw [pow_succ]
    rw [h2]
    calc
      a ^ (k + 2) + (k + 2) * a ^ (k + 1)
          = a ^ (k + 1) * a + (k + 1) * a ^ (k + 1) + a ^ (k + 1) := by rw [h3]; ring
      _ ≤ a ^ (k + 1) * a + a ^ (k + 1) + (k + 1) * a ^ k * a + (k + 1) * a ^ k := by
          have : (k + 1) * a ^ (k + 1) = (k + 1) * a ^ k * a := by rw [pow_succ]; ring
          omega
      _ = (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) := by ring
      _ ≤ (a + 1) ^ (k + 1) * (a + 1) := h1

theorem two_mul_pow_le_succ_pow (k q : ℕ) (hk : 1 ≤ k) (hkq : k + 1 ≤ q) :
    2 * k ^ q ≤ (k + 1) ^ q := by
  have hb := bernoulli_nat k k hk
  have hkk : k * k ^ (k - 1) = k ^ k := by
    cases k with
    | zero => omega
    | succ m => simp [pow_succ, Nat.mul_comm]
  rw [hkk] at hb
  have h2k : 2 * k ^ k ≤ (k + 1) ^ k := by omega
  have hsub : k + (q - k) = q := by omega
  have hpow : k ^ (q - k) ≤ (k + 1) ^ (q - k) := Nat.pow_le_pow_left (Nat.le_succ k) _
  have hkq_eq : k ^ q = k ^ k * k ^ (q - k) := by rw [← pow_add, hsub]
  calc
    2 * k ^ q = (2 * k ^ k) * k ^ (q - k) := by rw [hkq_eq]; ring
    _ ≤ (k + 1) ^ k * (k + 1) ^ (q - k) := Nat.mul_le_mul h2k hpow
    _ = (k + 1) ^ q := by rw [← pow_add, hsub]

theorem pow_two_mul_sub_pow_le (q : ℕ) (hq : 1 ≤ q) :
    ∀ d : ℕ, d ≤ q → 2 ^ d * (q - d) ^ q ≤ q ^ q
  | 0, _ => by simp
  | d + 1, hd => by
    have ih := pow_two_mul_sub_pow_le q hq d (by omega)
    by_cases hzero : q - (d + 1) = 0
    · rw [hzero, zero_pow (by omega : q ≠ 0), mul_zero]
      exact Nat.zero_le _
    · have hk : 1 ≤ q - (d + 1) := by omega
      have hkq : q - (d + 1) + 1 ≤ q := by omega
      have hstep := two_mul_pow_le_succ_pow (q - (d + 1)) q hk hkq
      have heq : q - (d + 1) + 1 = q - d := by omega
      rw [heq] at hstep
      calc
        2 ^ (d + 1) * (q - (d + 1)) ^ q
            = 2 ^ d * (2 * (q - (d + 1)) ^ q) := by rw [pow_succ]; ring
        _ ≤ 2 ^ d * (q - d) ^ q := Nat.mul_le_mul_left _ hstep
        _ ≤ q ^ q := ih

theorem bsw_nat_bound {q d b t : ℕ} (hd : 1 ≤ d) (hdq : d ≤ q) (hqt : q * t ≤ b * d) :
    2 ^ t * (q - d) ^ b ≤ q ^ b := by
  have hq1 : 1 ≤ q := le_trans hd hdq
  have hbase := pow_two_mul_sub_pow_le q hq1 d hdq
  have hpowt : (2 ^ d * (q - d) ^ q) ^ t ≤ (q ^ q) ^ t := Nat.pow_le_pow_left hbase t
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpowt
  have hrem : (q - d) ^ (b * d - q * t) ≤ q ^ (b * d - q * t) :=
    Nat.pow_le_pow_left (Nat.sub_le q d) _
  have hsum : q * t + (b * d - q * t) = b * d := by omega
  have hfull : (2 ^ t * (q - d) ^ b) ^ d ≤ (q ^ b) ^ d := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    calc
      2 ^ (t * d) * (q - d) ^ (b * d)
          = (2 ^ (d * t) * (q - d) ^ (q * t)) * (q - d) ^ (b * d - q * t) := by
            rw [Nat.mul_comm t d, mul_assoc, ← pow_add, hsum]
      _ ≤ q ^ (q * t) * q ^ (b * d - q * t) := Nat.mul_le_mul hpowt hrem
      _ = q ^ (b * d) := by rw [← pow_add, hsum]
  exact (Nat.pow_le_pow_iff_left (by omega : d ≠ 0)).mp hfull

theorem bsw_mono_q {q1 q2 d b s : ℕ} (hq : q1 ≤ q2) (hd : d ≤ q1) (hq1 : 1 ≤ q1)
    (h : s * (q2 - d) ^ b < q2 ^ b) : s * (q1 - d) ^ b < q1 ^ b := by
  have hstep : (q1 - d) * q2 ≤ (q2 - d) * q1 := by
    have h1 : q1 * q2 = (q1 - d) * q2 + d * q2 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hd]
    have h2 : q2 * q1 = (q2 - d) * q1 + d * q1 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_trans hd hq)]
    have h3 : d * q1 ≤ d * q2 := Nat.mul_le_mul_left d hq
    nlinarith
  have hpow : (q1 - d) ^ b * q2 ^ b ≤ (q2 - d) ^ b * q1 ^ b := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hstep b
  have hq1_pos : 0 < q1 ^ b := Nat.pow_pos (by omega : 0 < q1)
  have hmul : s * (q1 - d) ^ b * q2 ^ b < q1 ^ b * q2 ^ b := by
    calc
      s * (q1 - d) ^ b * q2 ^ b = s * ((q1 - d) ^ b * q2 ^ b) := by ring
      _ ≤ s * ((q2 - d) ^ b * q1 ^ b) := Nat.mul_le_mul_left s hpow
      _ = (s * (q2 - d) ^ b) * q1 ^ b := by ring
      _ < q2 ^ b * q1 ^ b := Nat.mul_lt_mul_of_pos_right h hq1_pos
      _ = q1 ^ b * q2 ^ b := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

theorem exists_heavy_eq {n : ℕ} (Q : Finset (Finset (Fin n))) (d : ℕ)
    (π : List (LinClause (Fin n)))
    (hQ : ∀ L ∈ π, ∀ q ∈ L, q.1 ∈ Q)
    (hpos : 0 < badCount d π) :
    ∃ f ∈ Q, ∃ c : Bool, d * badCount d π ≤ 2 * Q.card * hitCount d (f, c) π := by
  classical
  set B := π.filter (fun L => decide (d < linRank L))
  set P : Finset (LinEq (Fin n)) := Q.product (Finset.univ : Finset Bool)
  have hPcard : P.card = 2 * Q.card := by
    simp [P, Finset.card_product, Nat.mul_comm]
  have hsum_ge : d * B.length ≤ ∑ q ∈ P, hitCount d q π := by
    have hhit_eq : ∀ q : LinEq (Fin n), hitCount d q π = (B.filter (fun L => decide (q ∈ L))).length := by
      intro q
      unfold hitCount B
      rw [List.filter_filter]
      congr 1
      apply List.filter_congr
      intro L _
      by_cases h1 : d < linRank L <;> by_cases h2 : q ∈ L <;> simp [h1, h2]
    simp_rw [hhit_eq]
    have hswap : ∀ (bs : List (LinClause (Fin n))),
        (∀ L ∈ bs, ∀ q ∈ L, q.1 ∈ Q) →
        (∀ L ∈ bs, d < linRank L) →
        d * bs.length ≤ ∑ q ∈ P, (bs.filter (fun L => decide (q ∈ L))).length := by
      intro bs
      induction bs with
      | nil => intro _ _; simp
      | cons L ls ih =>
        intro hQbs hdb
        have hL_rk : d < linRank L := hdb L (List.mem_cons_self ..)
        have hL_card : d ≤ L.card := le_trans (Nat.le_of_lt hL_rk) (linRank_le_card L)
        have hL_sub : L ⊆ P := by
          intro q hq
          exact Finset.mem_product.mpr ⟨hQbs L (List.mem_cons_self ..) q hq, Finset.mem_univ _⟩
        have hL_sum : ∑ q ∈ P, (if q ∈ L then 1 else 0) = L.card := by
          rw [← Finset.sum_filter]
          simp [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hL_sub]
        have ih' := ih (fun x hx => hQbs x (List.mem_cons_of_mem _ hx))
                       (fun x hx => hdb x (List.mem_cons_of_mem _ hx))
        have hcons :
            ∑ q ∈ P, ((L :: ls).filter (fun X => decide (q ∈ X))).length =
            (∑ q ∈ P, (if q ∈ L then 1 else 0)) + ∑ q ∈ P, (ls.filter (fun X => decide (q ∈ X))).length := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro q _
          simp only [List.filter_cons]
          by_cases hq : q ∈ L <;> simp [hq, Nat.add_comm]
        rw [hcons, hL_sum, List.length_cons, Nat.mul_succ]
        omega
    exact hswap B (fun L hL => hQ L (List.mem_of_mem_filter hL))
                  (fun L hL => of_decide_eq_true (List.mem_filter.mp hL).2)
  have hPne : P.Nonempty := by
    have hBne : B ≠ [] := by
      intro he
      have : badCount d π = 0 := by unfold badCount; change B.length = 0; simp [he]
      omega
    obtain ⟨L, hL⟩ := List.exists_mem_of_ne_nil B hBne
    have hLrk : d < linRank L := of_decide_eq_true (List.mem_filter.mp hL).2
    have hLcard : 0 < L.card := lt_of_le_of_lt (Nat.zero_le d) (lt_of_lt_of_le hLrk (linRank_le_card L))
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hLcard
    exact ⟨q, Finset.mem_product.mpr ⟨hQ L (List.mem_of_mem_filter hL) q hq, Finset.mem_univ _⟩⟩
  obtain ⟨q, hqP, hqmax⟩ := Finset.exists_max_image P (fun q => hitCount d q π) hPne
  have hsum_le : ∑ x ∈ P, hitCount d x π ≤ P.card * hitCount d q π := by
    calc
      ∑ x ∈ P, hitCount d x π ≤ ∑ _ ∈ P, hitCount d q π := Finset.sum_le_sum (fun x hx => hqmax x hx)
      _ = P.card * hitCount d q π := by simp
  rw [hPcard] at hsum_le
  exact ⟨q.1, (Finset.mem_product.mp hqP).1, q.2, le_trans hsum_ge hsum_le⟩

theorem bsw_induction {n : ℕ} :
    ∀ (m : ℕ) (Q : Finset (Finset (Fin n))) (F : Set (LinClause (Fin n))) (w d b : ℕ)
      (π : List (LinClause (Fin n))),
      Q.card ≤ m →
      (∅ : Finset (Fin n)) ∉ Q →
      (∀ C ∈ F, linRank C ≤ w) →
      IsLinDerivation F π →
      (∅ : LinClause (Fin n)) ∈ π →
      (∀ L ∈ π, ∀ q ∈ L, q.1 ∈ Q) →
      1 ≤ d →
      (Q.card ≤ d ∨ badCount d π * (2 * Q.card - d) ^ b < (2 * Q.card) ^ b) →
      ∃ π' : List (LinClause (Fin n)),
        IsLinDerivation F π' ∧ (∅ : LinClause (Fin n)) ∈ π' ∧
        ∀ L ∈ π', linRank L ≤ max d (w + 1) + b := by
  intro m
  induction m with
  | zero =>
    intro Q F w d b π hQm _ _ hder hem hQ _ _
    have hQ0 : Q = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hQm)
    refine ⟨π, hder, hem, fun L hL => ?_⟩
    have hL0 : L = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      have := hQ L hL q hq
      simp [hQ0] at this
    rw [hL0, linRank_empty]
    exact Nat.zero_le _
  | succ m ih =>
    intro Q F w d b π hQm hneQ hFw hder hem hQ hd hcond
    by_cases hbad0 : badCount d π = 0
    · refine ⟨π, hder, hem, fun L hL => ?_⟩
      have hnot : ¬ (d < linRank L) := by
        intro hgt
        have hmem : L ∈ π.filter (fun X => decide (d < linRank X)) :=
          List.mem_filter.mpr ⟨hL, decide_eq_true hgt⟩
        have hpos : 0 < badCount d π := List.length_pos_of_mem hmem
        omega
      omega
    · have hbadpos : 0 < badCount d π := Nat.pos_of_ne_zero hbad0
      have hdltQ : d < Q.card := by
        by_contra hle
        have hQle : Q.card ≤ d := by omega
        have hmem : ∃ L ∈ π, d < linRank L := by
          have hne : π.filter (fun X => decide (d < linRank X)) ≠ [] := by
            intro he; unfold badCount at hbadpos; simp [he] at hbadpos
          obtain ⟨L, hL⟩ := List.exists_mem_of_ne_nil _ hne
          exact ⟨L, List.mem_of_mem_filter hL, of_decide_eq_true (List.mem_filter.mp hL).2⟩
        obtain ⟨L, hL, hLgt⟩ := hmem
        have hsub : L.image Prod.fst ⊆ Q := by
          intro g hg
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hg
          exact hQ L hL q hq
        have hcard := (linRank_le_card_forms L).trans (Finset.card_le_card hsub)
        omega
      have hineq : badCount d π * (2 * Q.card - d) ^ b < (2 * Q.card) ^ b :=
        hcond.resolve_left (by omega)
      have hbpos : 1 ≤ b := by
        by_contra hb0
        have hb : b = 0 := by omega
        subst hb
        simp at hineq
        omega
      obtain ⟨f, hfQ, c, hheavy⟩ := exists_heavy_eq Q d π hQ hbadpos
      have hfne : f.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun he => hneQ (he ▸ hfQ))
      obtain ⟨v0, hv0⟩ := hfne
      set Q' := (Q.image (substForm f v0)).erase ∅
      have hQ'lt : Q'.card < Q.card := by
        have hmem0 : (∅ : Finset (Fin n)) ∈ Q.image (substForm f v0) := by
          refine Finset.mem_image.mpr ⟨f, hfQ, ?_⟩
          unfold substForm
          simp [hv0]
        have h1 : Q'.card + 1 = (Q.image (substForm f v0)).card := Finset.card_erase_add_one hmem0
        have h2 : (Q.image (substForm f v0)).card ≤ Q.card := Finset.card_image_le
        omega
      have hQ'le : Q'.card ≤ m := by omega
      have hneQ' : (∅ : Finset (Fin n)) ∉ Q' := Finset.notMem_erase _ _
      obtain ⟨π1, hder1, hcov1, hQ1, hbad1⟩ := subst_derivation (d := d) hv0 c hder hQ
      have hem1 : (∅ : LinClause (Fin n)) ∈ π1 := by
        have hnt : ¬ IsTaut (substClause f c v0 ∅) := by
          rw [substClause_empty]
          intro ht
          obtain ⟨q, hq, _⟩ := ht (fun _ => false)
          exact Finset.notMem_empty q hq
        obtain ⟨L', hL'mem, hL'sub⟩ := hcov1 ∅ hem hnt
        rw [substClause_empty, Finset.subset_empty] at hL'sub
        exact hL'sub ▸ hL'mem
      have hFw1 : ∀ C ∈ substClause f c v0 '' F, linRank C ≤ w := by
        rintro _ ⟨A, hAF, rfl⟩
        exact (linRank_substClause_le f c v0 A).trans (hFw A hAF)
      have hcond1 : Q'.card ≤ d ∨ badCount d π1 * (2 * Q'.card - d) ^ (b - 1) < (2 * Q'.card) ^ (b - 1) := by
        by_cases hq1 : Q'.card ≤ d
        · exact Or.inl hq1
        · right
          have hstep1 : 2 * Q.card * badCount d π1 ≤ (2 * Q.card - d) * badCount d π := by
            have hle_hit := hitCount_le_badCount d (f, c) π
            have h1 : 2 * Q.card * badCount d π1 ≤ 2 * Q.card * (badCount d π - hitCount d (f, c) π) :=
              Nat.mul_le_mul_left _ hbad1
            have h2 : 2 * Q.card * (badCount d π - hitCount d (f, c) π) + 2 * Q.card * hitCount d (f, c) π =
                2 * Q.card * badCount d π := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hle_hit]
            have h3 : (2 * Q.card - d) * badCount d π + d * badCount d π = 2 * Q.card * badCount d π := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : d ≤ 2 * Q.card)]
            omega
          have hmul1 : 2 * Q.card * (badCount d π1 * (2 * Q.card - d) ^ (b - 1)) < 2 * Q.card * (2 * Q.card) ^ (b - 1) := by
            have hb_eq : (b - 1) + 1 = b := by omega
            have hpow1 : (2 * Q.card - d) ^ b = (2 * Q.card - d) * (2 * Q.card - d) ^ (b - 1) := by
              calc
                (2 * Q.card - d) ^ b = (2 * Q.card - d) ^ (b - 1 + 1) := by rw [hb_eq]
                _ = (2 * Q.card - d) * (2 * Q.card - d) ^ (b - 1) := by rw [pow_succ, Nat.mul_comm]
            have hpow2 : (2 * Q.card) ^ b = 2 * Q.card * (2 * Q.card) ^ (b - 1) := by
              calc
                (2 * Q.card) ^ b = (2 * Q.card) ^ (b - 1 + 1) := by rw [hb_eq]
                _ = 2 * Q.card * (2 * Q.card) ^ (b - 1) := by rw [pow_succ, Nat.mul_comm]
            calc
              2 * Q.card * (badCount d π1 * (2 * Q.card - d) ^ (b - 1))
                  = (2 * Q.card * badCount d π1) * (2 * Q.card - d) ^ (b - 1) := by ring
              _ ≤ ((2 * Q.card - d) * badCount d π) * (2 * Q.card - d) ^ (b - 1) :=
                  Nat.mul_le_mul_right _ hstep1
              _ = badCount d π * (2 * Q.card - d) ^ b := by rw [hpow1]; ring
              _ < (2 * Q.card) ^ b := hineq
              _ = 2 * Q.card * (2 * Q.card) ^ (b - 1) := hpow2
          have hQ_bound : badCount d π1 * (2 * Q.card - d) ^ (b - 1) < (2 * Q.card) ^ (b - 1) :=
            Nat.lt_of_mul_lt_mul_left hmul1
          exact bsw_mono_q (by omega : 2 * Q'.card ≤ 2 * Q.card) (by omega : d ≤ 2 * Q'.card)
            (by omega : 1 ≤ 2 * Q'.card) hQ_bound
      obtain ⟨π1', hder1', hem1', hrank1'⟩ :=
        ih Q' (substClause f c v0 '' F) w d (b - 1) π1 hQ'le hneQ' hFw1 hder1 hem1 hQ1 hd hcond1
      have hrank1_lift : ∀ L ∈ π1', linRank L + 1 ≤ max d (w + 1) + b := by
        intro L hL
        have := hrank1' L hL
        omega
      obtain ⟨π0, hder0, hcov0, hrank0⟩ :=
        lift_derivation_insert (v0 := v0) c hFw (by omega : w + 1 ≤ max d (w + 1) + b) hder1' hrank1_lift
      have hunit0 : ({(f, !c)} : LinClause (Fin n)) ∈ π0 := by
        simpa using hcov0 ∅ hem1'
      obtain ⟨π2, hder2, hcov2, hQ2, hbad2⟩ := subst_derivation (d := d) hv0 (!c) hder hQ
      have hem2 : (∅ : LinClause (Fin n)) ∈ π2 := by
        have hnt : ¬ IsTaut (substClause f (!c) v0 ∅) := by
          rw [substClause_empty]
          intro ht
          obtain ⟨q, hq, _⟩ := ht (fun _ => false)
          exact Finset.notMem_empty q hq
        obtain ⟨L', hL'mem, hL'sub⟩ := hcov2 ∅ hem hnt
        rw [substClause_empty, Finset.subset_empty] at hL'sub
        exact hL'sub ▸ hL'mem
      have hFw2 : ∀ C ∈ substClause f (!c) v0 '' F, linRank C ≤ w := by
        rintro _ ⟨A, hAF, rfl⟩
        exact (linRank_substClause_le f (!c) v0 A).trans (hFw A hAF)
      have hcond2 : Q'.card ≤ d ∨ badCount d π2 * (2 * Q'.card - d) ^ b < (2 * Q'.card) ^ b := by
        by_cases hq2 : Q'.card ≤ d
        · exact Or.inl hq2
        · right
          have hbad2_le : badCount d π2 ≤ badCount d π := le_trans hbad2 (Nat.sub_le _ _)
          have hQ_bound2 : badCount d π2 * (2 * Q.card - d) ^ b < (2 * Q.card) ^ b :=
            lt_of_le_of_lt (Nat.mul_le_mul_right _ hbad2_le) hineq
          exact bsw_mono_q (by omega : 2 * Q'.card ≤ 2 * Q.card) (by omega : d ≤ 2 * Q'.card)
            (by omega : 1 ≤ 2 * Q'.card) hQ_bound2
      obtain ⟨π2', hder2', hem2', hrank2'⟩ :=
        ih Q' (substClause f (!c) v0 '' F) w d b π2 hQ'le hneQ' hFw2 hder2 hem2 hQ2 hd hcond2
      obtain ⟨πfinal, hderF, _, hcovF, hrankF⟩ :=
        lift_derivation_unit (v0 := v0) c hFw (by omega : w + 1 ≤ max d (w + 1) + b)
          hder0 hunit0 hrank0 hder2' hrank2'
      exact ⟨πfinal, hderF, hcovF ∅ hem2', hrankF⟩

theorem strip_empty_form {n : ℕ} {F : Set (LinClause (Fin n))} {Q : Finset (Finset (Fin n))}
    (hFne : ∀ C ∈ F, ∀ q ∈ C, q.1 ≠ ∅)
    {π : List (LinClause (Fin n))}
    (hder : IsLinDerivation F π)
    (hQ : ∀ L ∈ π, ∀ q ∈ L, q.1 ∈ Q) :
    ∃ π' : List (LinClause (Fin n)),
      IsLinDerivation F π' ∧
      (∀ L ∈ π, ¬ IsTaut L → ∃ L' ∈ π', L' ⊆ L.erase (∅, true)) ∧
      (∀ L' ∈ π', ∀ q ∈ L', q.1 ∈ Q.erase ∅) ∧
      π'.length ≤ π.length := by
  classical
  have hQ_er : ∀ (L : LinClause (Fin n)), (∀ q ∈ L, q.1 ∈ Q) → ¬ IsTaut L →
      ∀ q ∈ L.erase (∅, true), q.1 ∈ Q.erase ∅ := by
    intro L hQL hnt q hq
    obtain ⟨hne_t, hqL⟩ := Finset.mem_erase.mp hq
    refine Finset.mem_erase.mpr ⟨?_, hQL q hqL⟩
    intro h0
    rcases q with ⟨f, b⟩
    simp only at h0
    subst h0
    cases b
    · exact hnt (fun a => ⟨(∅, false), hqL, by simp [LinEqSat]⟩)
    · exact hne_t rfl
  have hsat_er : ∀ (a : Fin n → Bool) (L : LinClause (Fin n)),
      LinClauseSat a (L.erase (∅, true)) ↔ LinClauseSat a L := by
    intro a L
    constructor
    · rintro ⟨q, hq, hs⟩
      exact ⟨q, Finset.mem_of_mem_erase hq, hs⟩
    · rintro ⟨q, hq, hs⟩
      refine ⟨q, Finset.mem_erase.mpr ⟨?_, hq⟩, hs⟩
      rintro rfl
      simp [LinEqSat] at hs
  induction hder with
  | nil => exact ⟨[], IsLinDerivation.nil, by simp, by simp, by simp⟩
  | @ax π C _ hCF ih =>
    have hQ_tail : ∀ L ∈ π, ∀ q ∈ L, q.1 ∈ Q := fun L hL => hQ L (List.mem_cons_of_mem _ hL)
    have hQ_C : ∀ q ∈ C, q.1 ∈ Q := hQ C (List.mem_cons_self ..)
    obtain ⟨π', hder', hcov, hQ', hlen⟩ := ih hQ_tail
    by_cases htaut : IsTaut C
    · refine ⟨π', hder', ?_, hQ', le_trans hlen (Nat.le_succ _)⟩
      intro L hL hnt
      rcases List.mem_cons.mp hL with rfl | hL
      · exact (hnt htaut).elim
      · exact hcov L hL hnt
    · have hCer : C.erase (∅, true) = C := by
        apply Finset.erase_eq_of_notMem
        intro hm
        exact hFne C hCF (∅, true) hm rfl
      refine ⟨C :: π', IsLinDerivation.ax hder' hCF, ?_, ?_, by simp [hlen]⟩
      · intro L hL hnt
        rcases List.mem_cons.mp hL with hLC | hL
        · rw [hLC]
          exact ⟨C, List.mem_cons_self .., by rw [hCer]⟩
        · obtain ⟨L', hL', hsub⟩ := hcov L hL hnt
          exact ⟨L', List.mem_cons_of_mem _ hL', hsub⟩
      · intro L' hL' q hq
        rcases List.mem_cons.mp hL' with hLC | hL'
        · rw [hLC] at hq
          exact hQ_er C hQ_C htaut q (hCer.symm ▸ hq)
        · exact hQ' L' hL' q hq
  | @weak π C D _ hC hCD ih =>
    have hQ_tail : ∀ L ∈ π, ∀ q ∈ L, q.1 ∈ Q := fun L hL => hQ L (List.mem_cons_of_mem _ hL)
    have hQ_D : ∀ q ∈ D, q.1 ∈ Q := hQ D (List.mem_cons_self ..)
    obtain ⟨π', hder', hcov, hQ', hlen⟩ := ih hQ_tail
    by_cases htaut : IsTaut D
    · refine ⟨π', hder', ?_, hQ', le_trans hlen (Nat.le_succ _)⟩
      intro L hL hnt
      rcases List.mem_cons.mp hL with rfl | hL
      · exact (hnt htaut).elim
      · exact hcov L hL hnt
    · have hntC : ¬ IsTaut C := fun htC => htaut (fun a => hCD a (htC a))
      obtain ⟨C', hC'mem, hC'sub⟩ := hcov C hC hntC
      have hwk : ∀ a : Fin n → Bool, LinClauseSat a C' → LinClauseSat a (D.erase (∅, true)) := by
        intro a ⟨q, hq, hs⟩
        rw [hsat_er]
        exact hCD a ((hsat_er a C).mp ⟨q, hC'sub hq, hs⟩)
      refine ⟨D.erase (∅, true) :: π', IsLinDerivation.weak hder' hC'mem hwk, ?_, ?_, by simp [hlen]⟩
      · intro L hL hnt
        rcases List.mem_cons.mp hL with hLD | hL
        · rw [hLD]
          exact ⟨D.erase (∅, true), List.mem_cons_self .., Finset.Subset.refl _⟩
        · obtain ⟨L', hL', hsub⟩ := hcov L hL hnt
          exact ⟨L', List.mem_cons_of_mem _ hL', hsub⟩
      · intro L' hL' q hq
        rcases List.mem_cons.mp hL' with hLD | hL'
        · rw [hLD] at hq
          exact hQ_er D hQ_D htaut q hq
        · exact hQ' L' hL' q hq
  | @res π C D E _ hC hD hres ih =>
    have hQ_tail : ∀ L ∈ π, ∀ q ∈ L, q.1 ∈ Q := fun L hL => hQ L (List.mem_cons_of_mem _ hL)
    have hQ_E : ∀ q ∈ E, q.1 ∈ Q := hQ E (List.mem_cons_self ..)
    obtain ⟨π', hder', hcov, hQ', hlen⟩ := ih hQ_tail
    obtain ⟨g, hgC, hgD, rfl⟩ := hres
    set E := C.erase (g, false) ∪ D.erase (g, true)
    by_cases htaut : IsTaut E
    · refine ⟨π', hder', ?_, hQ', le_trans hlen (Nat.le_succ _)⟩
      intro L hL hnt
      rcases List.mem_cons.mp hL with rfl | hL
      · exact (hnt htaut).elim
      · exact hcov L hL hnt
    · have hsemC : ∀ a : Fin n → Bool, ¬ LinClauseSat a E →
          Odd (g.filter (fun v => a v = true)).card → ¬ LinClauseSat a C := by
        intro a hE hodd ⟨q, hq, hsq⟩
        apply hE
        refine ⟨q, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hq⟩), hsq⟩
        rintro rfl
        simp [LinEqSat, hodd] at hsq
      have hsemD : ∀ a : Fin n → Bool, ¬ LinClauseSat a E →
          ¬ Odd (g.filter (fun v => a v = true)).card → ¬ LinClauseSat a D := by
        intro a hE heven ⟨q, hq, hsq⟩
        apply hE
        refine ⟨q, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hq⟩), hsq⟩
        rintro rfl
        simp [LinEqSat, heven] at hsq
      by_cases htC : IsTaut C
      · have hntD : ¬ IsTaut D := by
          intro htD
          apply htaut
          intro a
          by_contra hE
          by_cases hodd : Odd (g.filter (fun v => a v = true)).card
          · exact hsemC a hE hodd (htC a)
          · exact hsemD a hE hodd (htD a)
        obtain ⟨D', hD'mem, hD'sub⟩ := hcov D hD hntD
        have hwk : ∀ a : Fin n → Bool, LinClauseSat a D' → LinClauseSat a (E.erase (∅, true)) := by
          intro a ⟨q, hq, hs⟩
          rw [hsat_er]
          by_contra hE
          by_cases hodd : Odd (g.filter (fun v => a v = true)).card
          · exact hsemC a hE hodd (htC a)
          · exact hsemD a hE hodd ((hsat_er a D).mp ⟨q, hD'sub hq, hs⟩)
        refine ⟨E.erase (∅, true) :: π', IsLinDerivation.weak hder' hD'mem hwk, ?_, ?_, by simp [hlen]⟩
        · intro L hL hnt
          rcases List.mem_cons.mp hL with hLE | hL
          · subst hLE
            exact ⟨E.erase (∅, true), List.mem_cons_self .., Finset.Subset.refl _⟩
          · obtain ⟨L', hL', hsub⟩ := hcov L hL hnt
            exact ⟨L', List.mem_cons_of_mem _ hL', hsub⟩
        · intro L' hL' q hq
          rcases List.mem_cons.mp hL' with hLE | hL'
          · subst hLE
            exact hQ_er E hQ_E htaut q hq
          · exact hQ' L' hL' q hq
      · by_cases htD : IsTaut D
        · obtain ⟨C', hC'mem, hC'sub⟩ := hcov C hC htC
          have hwk : ∀ a : Fin n → Bool, LinClauseSat a C' → LinClauseSat a (E.erase (∅, true)) := by
            intro a ⟨q, hq, hs⟩
            rw [hsat_er]
            by_contra hE
            by_cases hodd : Odd (g.filter (fun v => a v = true)).card
            · exact hsemC a hE hodd ((hsat_er a C).mp ⟨q, hC'sub hq, hs⟩)
            · exact hsemD a hE hodd (htD a)
          refine ⟨E.erase (∅, true) :: π', IsLinDerivation.weak hder' hC'mem hwk, ?_, ?_, by simp [hlen]⟩
          · intro L hL hnt
            rcases List.mem_cons.mp hL with hLE | hL
            · subst hLE
              exact ⟨E.erase (∅, true), List.mem_cons_self .., Finset.Subset.refl _⟩
            · obtain ⟨L', hL', hsub⟩ := hcov L hL hnt
              exact ⟨L', List.mem_cons_of_mem _ hL', hsub⟩
          · intro L' hL' q hq
            rcases List.mem_cons.mp hL' with hLE | hL'
            · subst hLE
              exact hQ_er E hQ_E htaut q hq
            · exact hQ' L' hL' q hq
        · obtain ⟨C', hC'mem, hC'sub⟩ := hcov C hC htC
          obtain ⟨D', hD'mem, hD'sub⟩ := hcov D hD htD
          by_cases hpC : (g, false) ∈ C'
          · by_cases hpD : (g, true) ∈ D'
            · set E' := C'.erase (g, false) ∪ D'.erase (g, true)
              have hE'sub : E' ⊆ E.erase (∅, true) := by
                intro q hq
                rcases Finset.mem_union.mp hq with hq | hq
                · obtain ⟨hne, hqC'⟩ := Finset.mem_erase.mp hq
                  obtain ⟨hne_t, hqC⟩ := Finset.mem_erase.mp (hC'sub hqC')
                  exact Finset.mem_erase.mpr ⟨hne_t, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hqC⟩)⟩
                · obtain ⟨hne, hqD'⟩ := Finset.mem_erase.mp hq
                  obtain ⟨hne_t, hqD⟩ := Finset.mem_erase.mp (hD'sub hqD')
                  exact Finset.mem_erase.mpr ⟨hne_t, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hqD⟩)⟩
              refine ⟨E' :: π', IsLinDerivation.res hder' hC'mem hD'mem ⟨g, hpC, hpD, rfl⟩, ?_, ?_, by simp [hlen]⟩
              · intro L hL hnt
                rcases List.mem_cons.mp hL with hLE | hL
                · subst hLE
                  exact ⟨E', List.mem_cons_self .., hE'sub⟩
                · obtain ⟨L', hL', hsub⟩ := hcov L hL hnt
                  exact ⟨L', List.mem_cons_of_mem _ hL', hsub⟩
              · intro L' hL' q hq
                rcases List.mem_cons.mp hL' with hLE | hL'
                · subst hLE
                  exact hQ_er E hQ_E htaut q (hE'sub hq)
                · exact hQ' L' hL' q hq
            · have hD'subE : D' ⊆ E.erase (∅, true) := by
                intro q hqD'
                have hne : q ≠ (g, true) := fun he => hpD (he ▸ hqD')
                obtain ⟨hne_t, hqD⟩ := Finset.mem_erase.mp (hD'sub hqD')
                exact Finset.mem_erase.mpr ⟨hne_t, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hqD⟩)⟩
              refine ⟨π', hder', ?_, hQ', le_trans hlen (Nat.le_succ _)⟩
              intro L hL hnt
              rcases List.mem_cons.mp hL with hLE | hL
              · subst hLE
                exact ⟨D', hD'mem, hD'subE⟩
              · exact hcov L hL hnt
          · have hC'subE : C' ⊆ E.erase (∅, true) := by
              intro q hqC'
              have hne : q ≠ (g, false) := fun he => hpC (he ▸ hqC')
              obtain ⟨hne_t, hqC⟩ := Finset.mem_erase.mp (hC'sub hqC')
              exact Finset.mem_erase.mpr ⟨hne_t, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hqC⟩)⟩
            refine ⟨π', hder', ?_, hQ', le_trans hlen (Nat.le_succ _)⟩
            intro L hL hnt
            rcases List.mem_cons.mp hL with hLE | hL
            · subst hLE
              exact ⟨C', hC'mem, hC'subE⟩
            · exact hcov L hL hnt

theorem main_proof :
    ∀ (n : ℕ) (F : Set (PEqualNP.ProofComplexity.Clause (Fin n))) (w : ℕ) (Q : Finset (Finset (Fin n))) (π : List (PEqualNP.ProofComplexity.LinClause (Fin n))) (d b : ℕ),
      (∀ C ∈ F, C.card ≤ w) →
      PEqualNP.ProofComplexity.IsLinRefutation F π →
      (∀ L ∈ π, ∀ q ∈ L, q.1 ∈ Q) →
      1 ≤ d →
      2 * Q.card * (Nat.log 2 π.length + 1) ≤ b * d →
      ∃ π' : List (PEqualNP.ProofComplexity.LinClause (Fin n)),
        PEqualNP.ProofComplexity.IsLinRefutation F π' ∧
        ∀ L ∈ π', PEqualNP.ProofComplexity.linRank L ≤ max d (w + 1) + b := by
  intro n F w Q π d b hFw href hQ hd hbd
  rcases href with ⟨hder, hem⟩
  have hFne : ∀ C ∈ (fun C => linOfClause C) '' F, ∀ q ∈ C, q.1 ≠ ∅ := by
    rintro _ ⟨C0, _, rfl⟩ q hq
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.singleton_ne_empty l.1
  obtain ⟨π0, hder0, hcov0, hQ0, hlen0⟩ := strip_empty_form hFne hder hQ
  have hem0 : (∅ : LinClause (Fin n)) ∈ π0 := by
    have hnt : ¬ IsTaut (∅ : LinClause (Fin n)) := by
      intro ht
      obtain ⟨q, hq, _⟩ := ht (fun _ => false)
      exact Finset.notMem_empty q hq
    obtain ⟨L', hL'mem, hL'sub⟩ := hcov0 ∅ hem hnt
    simp only [Finset.erase_empty, Finset.subset_empty] at hL'sub
    exact hL'sub ▸ hL'mem
  have hFw' : ∀ C ∈ (fun C => linOfClause C) '' F, linRank C ≤ w := by
    rintro _ ⟨C0, hC0, rfl⟩
    exact (linRank_linOfClause C0).trans (hFw C0 hC0)
  set Q0 := Q.erase ∅
  have hQ0_le : Q0.card ≤ Q.card := Finset.card_erase_le
  have hcond : Q0.card ≤ d ∨ badCount d π0 * (2 * Q0.card - d) ^ b < (2 * Q0.card) ^ b := by
    by_cases hq : Q0.card ≤ d
    · exact Or.inl hq
    · right
      have hbad_le : badCount d π0 ≤ π.length :=
        le_trans (List.length_filter_le _ _) hlen0
      have hlt2 : π.length < 2 ^ (Nat.log 2 π.length + 1) :=
        Nat.lt_pow_succ_log_self (by decide) π.length
      have hbad_lt : badCount d π0 < 2 ^ (Nat.log 2 π.length + 1) := lt_of_le_of_lt hbad_le hlt2
      have hq_t : 2 * Q0.card * (Nat.log 2 π.length + 1) ≤ b * d :=
        le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hQ0_le)) hbd
      have hbsw := bsw_nat_bound (q := 2 * Q0.card) (d := d) (b := b) (t := Nat.log 2 π.length + 1)
        hd (by omega) hq_t
      have hpos_pow : 0 < (2 * Q0.card - d) ^ b := Nat.pow_pos (by omega)
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hbad_lt hpos_pow) hbsw
  obtain ⟨π', hder', hem', hrank'⟩ :=
    bsw_induction Q0.card Q0 ((fun C => linOfClause C) '' F) w d b π0
      le_rfl (Finset.notMem_erase _ _) hFw' hder0 hem0 hQ0 hd hcond
  exact ⟨π', ⟨hder', hem'⟩, hrank'⟩

end PEqualNP.Outside.L_pcx_076

theorem PEqualNP.Outside.L_pcx_076 : ∀ (n : ℕ) (F : Set (PEqualNP.ProofComplexity.Clause (Fin n))) (w : ℕ) (Q : Finset (Finset (Fin n))) (π : List (PEqualNP.ProofComplexity.LinClause (Fin n))) (d b : ℕ), (∀ C ∈ F, C.card ≤ w) → PEqualNP.ProofComplexity.IsLinRefutation F π → (∀ L ∈ π, ∀ q ∈ L, q.1 ∈ Q) → 1 ≤ d → 2 * Q.card * (Nat.log 2 π.length + 1) ≤ b * d → ∃ π' : List (PEqualNP.ProofComplexity.LinClause (Fin n)), PEqualNP.ProofComplexity.IsLinRefutation F π' ∧ ∀ L ∈ π', PEqualNP.ProofComplexity.linRank L ≤ max d (w + 1) + b :=
  PEqualNP.Outside.L_pcx_076.main_proof
