import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_213

open PEqualNP.ProofComplexity

def posFn (n w : ℕ) (hn : 0 < n) (start : Fin n) (offset : Fin (w + 1)) : Fin n :=
  ⟨(start.val + offset.val) % n, Nat.mod_lt _ hn⟩

def patClause (n w : ℕ) (hn : 0 < n) (i : Fin n) (pat : Fin (w + 1) → Bool) : Clause (Fin n) :=
  Finset.univ.image (fun j : Fin (w + 1) => (posFn n w hn i j, !(pat j)))

def tableCNF (n w : ℕ) (hn : 0 < n) (table : Fin n → (Fin (w + 1) → Bool) → Bool) :
    Finset (Clause (Fin n)) :=
  Finset.univ.biUnion (fun i : Fin n =>
    ((Finset.univ : Finset (Fin (w + 1) → Bool)).filter (fun p => table i p = false)).image
      (patClause n w hn i))

theorem resolvent_sound {V : Type} [DecidableEq V] {a : V → Bool} {C D R : Clause V}
    (hres : IsResolvent C D R) (hC : ClauseSat a C) (hD : ClauseSat a D) :
    ClauseSat a R := by
  obtain ⟨v, hvC, hvD, rfl⟩ := hres
  cases hv : a v
  · obtain ⟨l, hlC, hla⟩ := hC
    have hne : l ≠ (v, true) := by
      intro heq
      rw [heq] at hla
      simp [hv] at hla
    exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hlC⟩), hla⟩
  · obtain ⟨l, hlD, hla⟩ := hD
    have hne : l ≠ (v, false) := by
      intro heq
      rw [heq] at hla
      simp [hv] at hla
    exact ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hlD⟩), hla⟩

theorem derivation_steps {V : Type} [DecidableEq V] {F : Set (Clause V)}
    {π : List (Clause V)} (hder : IsDerivation F π) :
    ∀ k : Fin π.length,
      π[k] ∈ F ∨
      ∃ (i j : Fin π.length), k.val < i.val ∧ k.val < j.val ∧ IsResolvent π[i] π[j] π[k] := by
  induction hder with
  | nil =>
    intro k
    exact Fin.elim0 k
  | @ax π C _ hCF ih =>
    intro k
    cases k using Fin.cases with
    | zero =>
      left
      simpa using hCF
    | succ k' =>
      rcases ih k' with hax | ⟨i, j, hi, hj, hres⟩
      · left; simpa using hax
      · right
        exact ⟨i.succ, j.succ, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, by simpa using hres⟩
  | @res π C D R _ hC hD hres ih =>
    intro k
    cases k using Fin.cases with
    | zero =>
      right
      obtain ⟨i, hi, hCi⟩ := List.mem_iff_getElem.mp hC
      obtain ⟨j, hj, hDj⟩ := List.mem_iff_getElem.mp hD
      refine ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, ⟨j + 1, Nat.succ_lt_succ hj⟩,
        Nat.zero_lt_succ i, Nat.zero_lt_succ j, ?_⟩
      simpa [hCi, hDj] using hres
    | succ k' =>
      rcases ih k' with hax | ⟨i, j, hi, hj, hres'⟩
      · left; simpa using hax
      · right
        exact ⟨i.succ, j.succ, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, by simpa using hres'⟩

theorem refutation_length_lower {V : Type} [DecidableEq V] (F : Finset (Clause V))
    (hmin : ∀ C ∈ F, Satisfiable (↑(F.erase C) : Set (Clause V)))
    (π : List (Clause V)) (href : IsRefutation (↑F : Set (Clause V)) π) :
    2 * F.card ≤ π.length + 1 := by
  classical
  obtain ⟨hder, hempty⟩ := href
  obtain ⟨k0_val, hk0_lt, hk0_eq⟩ := List.mem_iff_getElem.mp hempty
  let k0 : Fin π.length := ⟨k0_val, hk0_lt⟩
  have hsteps := derivation_steps hder
  let Closed (R : Finset (Fin π.length)) : Prop :=
    k0 ∈ R ∧ ∀ k ∈ R, π[k] ∈ F ∨
      ∃ i ∈ R, ∃ j ∈ R, k.val < i.val ∧ k.val < j.val ∧ IsResolvent π[i] π[j] π[k]
  have huniv_closed : Closed Finset.univ := by
    refine ⟨Finset.mem_univ k0, fun k _ => ?_⟩
    rcases hsteps k with hax | ⟨i, j, hi, hj, hres⟩
    · exact Or.inl hax
    · exact Or.inr ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hi, hj, hres⟩
  have hex : ∃ m : ℕ, ∃ R : Finset (Fin π.length), Closed R ∧ R.card = m :=
    ⟨Finset.univ.card, Finset.univ, huniv_closed, rfl⟩
  let m := Nat.find hex
  obtain ⟨R, hRclosed, hRcard⟩ := Nat.find_spec hex
  have hRmin : ∀ R' : Finset (Fin π.length), Closed R' → R.card ≤ R'.card := by
    intro R' hR'
    rw [hRcard]
    exact Nat.find_min' hex ⟨R', hR', rfl⟩
  let Rax : Finset (Fin π.length) := R.filter (fun k => π[k] ∈ F)
  let Rres : Finset (Fin π.length) := R.filter (fun k => π[k] ∉ F)
  have hdisj : Disjoint Rax Rres := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    exact (Finset.mem_filter.mp hk2).2 (Finset.mem_filter.mp hk1).2
  have hunion : Rax ∪ Rres = R := by
    ext k
    simp only [Rax, Rres, Finset.mem_union, Finset.mem_filter]
    tauto
  have hcard_split : Rax.card + Rres.card = R.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Soundness on R: any assignment satisfying all lines in Rax satisfies every line in R
  have hR_sound : ∀ (a : V → Bool), (∀ k ∈ Rax, ClauseSat a π[k]) → ∀ k ∈ R, ClauseSat a π[k] := by
    intro a ha
    have hstrong : ∀ d : ℕ, ∀ k : Fin π.length, π.length - k.val ≤ d → k ∈ R → ClauseSat a π[k] := by
      intro d
      induction d with
      | zero =>
        intro k hk
        omega
      | succ d ih =>
        intro k hle hkR
        rcases hRclosed.2 k hkR with hax | ⟨i, hiR, j, hjR, hi, hj, hres⟩
        · exact ha k (Finset.mem_filter.mpr ⟨hkR, hax⟩)
        · have hci := ih i (by omega) hiR
          have hcj := ih j (by omega) hjR
          exact resolvent_sound hres hci hcj
    intro k hkR
    exact hstrong π.length k (Nat.sub_le _ _) hkR
  -- Every C ∈ F must appear in Rax
  have hF_sub : F ⊆ Rax.image (fun k => π[k]) := by
    intro C hCF
    by_contra hnot
    obtain ⟨a, ha⟩ := hmin C hCF
    have haRax : ∀ k ∈ Rax, ClauseSat a π[k] := by
      intro k hk
      have hkF : π[k] ∈ F := (Finset.mem_filter.mp hk).2
      have hne : π[k] ≠ C := fun heq => hnot (Finset.mem_image.mpr ⟨k, hk, heq⟩)
      exact ha π[k] (Finset.mem_erase.mpr ⟨hne, hkF⟩)
    have hem := hR_sound a haRax k0 hRclosed.1
    change ClauseSat a π[k0_val] at hem
    rw [hk0_eq] at hem
    obtain ⟨l, hl, _⟩ := hem
    exact Finset.notMem_empty l hl
  have hF_le_Rax : F.card ≤ Rax.card :=
    (Finset.card_le_card hF_sub).trans Finset.card_image_le
  -- Choose parents p1, p2 for each k ∈ Rres
  have hex_par : ∀ k : Fin π.length, k ∈ Rres →
      ∃ p : Fin π.length × Fin π.length,
        p.1 ∈ R ∧ p.2 ∈ R ∧ k.val < p.1.val ∧ k.val < p.2.val ∧ IsResolvent π[p.1] π[p.2] π[k] := by
    intro k hk
    have hkR := (Finset.mem_filter.mp hk).1
    have hkNotF := (Finset.mem_filter.mp hk).2
    rcases hRclosed.2 k hkR with hF | ⟨i, hiR, j, hjR, hi, hj, hres⟩
    · exact (hkNotF hF).elim
    · exact ⟨(i, j), hiR, hjR, hi, hj, hres⟩
  let p1 : Fin π.length → Fin π.length := fun k =>
    if hk : k ∈ Rres then (Classical.choose (hex_par k hk)).1 else k0
  let p2 : Fin π.length → Fin π.length := fun k =>
    if hk : k ∈ Rres then (Classical.choose (hex_par k hk)).2 else k0
  -- Every u ∈ R.erase k0 must be p1 k or p2 k for some k ∈ Rres (else R.erase u is Closed!)
  have hcover : R.erase k0 ⊆ Rres.image p1 ∪ Rres.image p2 := by
    intro u hu
    obtain ⟨hune, huR⟩ := Finset.mem_erase.mp hu
    by_contra hnot
    have hnot1 : ∀ k ∈ Rres, p1 k ≠ u := by
      intro k hk heq
      exact hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hk, heq⟩))
    have hnot2 : ∀ k ∈ Rres, p2 k ≠ u := by
      intro k hk heq
      exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hk, heq⟩))
    have hcl_er : Closed (R.erase u) := by
      refine ⟨Finset.mem_erase.mpr ⟨Ne.symm hune, hRclosed.1⟩, ?_⟩
      intro k hk
      have hkR := Finset.mem_of_mem_erase hk
      by_cases hkF : π[k] ∈ F
      · exact Or.inl hkF
      · right
        have hkRes : k ∈ Rres := Finset.mem_filter.mpr ⟨hkR, hkF⟩
        have hspec := Classical.choose_spec (hex_par k hkRes)
        have hp1_eq : p1 k = (Classical.choose (hex_par k hkRes)).1 := dite_eq_left hkRes
        have hp2_eq : p2 k = (Classical.choose (hex_par k hkRes)).2 := dite_eq_left hkRes
        refine ⟨p1 k, Finset.mem_erase.mpr ⟨hnot1 k hkRes, hp1_eq ▸ hspec.1⟩,
                p2 k, Finset.mem_erase.mpr ⟨hnot2 k hkRes, hp2_eq ▸ hspec.2.1⟩,
                hp1_eq ▸ hspec.2.2.1, hp2_eq ▸ hspec.2.2.2.1,
                hp1_eq ▸ hp2_eq ▸ hspec.2.2.2.2⟩
    have hle := hRmin (R.erase u) hcl_er
    have hlt : (R.erase u).card < R.card := Finset.card_erase_lt_of_mem huR
    omega
  have hcard_er : R.card - 1 ≤ 2 * Rres.card := by
    have h1 : (R.erase k0).card = R.card - 1 := Finset.card_erase_of_mem hRclosed.1
    have h2 : (R.erase k0).card ≤ (Rres.image p1 ∪ Rres.image p2).card :=
      Finset.card_le_card hcover
    have h3 : (Rres.image p1 ∪ Rres.image p2).card ≤ (Rres.image p1).card + (Rres.image p2).card :=
      Finset.card_union_le _ _
    have h4 : (Rres.image p1).card ≤ Rres.card := Finset.card_image_le
    have h5 : (Rres.image p2).card ≤ Rres.card := Finset.card_image_le
    omega
  have hR_le_len : R.card ≤ π.length := by
    calc R.card ≤ (Finset.univ : Finset (Fin π.length)).card := Finset.card_le_univ R
      _ = π.length := by simp
  have hRpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨k0, hRclosed.1⟩
  omega

-- Helper: full-clause construction for w = n and w + 1 = n
def fullClause (n : ℕ) (a : Fin n → Bool) : Clause (Fin n) :=
  Finset.univ.image (fun j : Fin n => (j, !(a j)))

theorem fullClause_inj (n : ℕ) : Function.Injective (fullClause n) := by
  intro a b hab
  funext j
  have hmem : (j, !(a j)) ∈ fullClause n b := by
    rw [← hab]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
  have hjk : k = j := congrArg Prod.fst hk
  have hbv : (!b k) = (!a j) := congrArg Prod.snd hk
  subst hjk
  cases h1 : a k <;> cases h2 : b k <;> simp_all

theorem fullClause_not_sat (n : ℕ) (a : Fin n → Bool) : ¬ ClauseSat a (fullClause n a) := by
  rintro ⟨l, hl, hla⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
  simp only at hla
  cases ha : a j <;> simp [ha] at hla

theorem fullClause_sat_of_ne (n : ℕ) {a b : Fin n → Bool} (hne : a ≠ b) :
    ClauseSat a (fullClause n b) := by
  have hex : ∃ j : Fin n, a j ≠ b j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨j, hj⟩ := hex
  refine ⟨(j, !(b j)), Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩
  cases ha : a j <;> cases hb : b j <;> simp_all

theorem case_eq (n w : ℕ) (hw : 0 < w) (heq : w = n) :
    ∃ table : Fin n → (Fin (w + 1) → Bool) → Bool,
      let hn : 0 < n := heq ▸ hw
      let F := tableCNF n w hn table
      (n - w + 2) * 2 ^ (w - 1) ≤ F.card ∧
      ¬ Satisfiable (↑F : Set (Clause (Fin n))) ∧
      (∀ C ∈ F, Satisfiable (↑(F.erase C) : Set (Clause (Fin n)))) := by
  subst heq
  have hn : 0 < w := hw
  let table : Fin w → (Fin (w + 1) → Bool) → Bool := fun i pat =>
    if i.val = 0 then (pat ⟨0, Nat.zero_lt_succ w⟩ != pat ⟨w, Nat.lt_succ_self w⟩) else true
  refine ⟨table, ?_⟩
  dsimp only
  have hF_eq : tableCNF w w hn table = Finset.univ.image (fullClause w) := by
    ext C
    simp only [tableCNF, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨i, pat, htab, rfl⟩
      have hi0 : i.val = 0 := by
        by_contra hne
        simp [table, hne] at htab
      have hpat0w : pat ⟨0, Nat.zero_lt_succ w⟩ = pat ⟨w, Nat.lt_succ_self w⟩ := by
        simp only [table, hi0, ↓reduceIte, bne_eq_false_iff_eq] at htab
        exact htab
      refine ⟨fun j : Fin w => pat ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
      ext ⟨v, b⟩
      simp only [fullClause, patClause, posFn, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hjb⟩
        refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
        have hmod : (i.val + j.val) % w = j.val := by rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt j.isLt]
        simpa [Fin.ext_iff, hmod] using hjb
      · rintro ⟨j, hjb⟩
        by_cases hjlt : j.val < w
        · refine ⟨⟨j.val, hjlt⟩, ?_⟩
          have hmod : (i.val + j.val) % w = j.val := by rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt hjlt]
          simpa [Fin.ext_iff, hmod] using hjb
        · have hjw : j = ⟨w, Nat.lt_succ_self w⟩ := Fin.ext (by dsimp only; omega)
          subst hjw
          refine ⟨⟨0, hn⟩, ?_⟩
          have hmod : (i.val + w) % w = 0 := by rw [hi0, Nat.zero_add, Nat.mod_self]
          have h00 : pat ⟨w, Nat.lt_succ_self w⟩ = pat ⟨0, Nat.zero_lt_succ w⟩ := hpat0w.symm
          simpa [Fin.ext_iff, hmod, h00] using hjb
    · rintro ⟨a, rfl⟩
      let i0 : Fin w := ⟨0, hn⟩
      let pat : Fin (w + 1) → Bool := fun j => a ⟨j.val % w, Nat.mod_lt _ hn⟩
      refine ⟨i0, pat, ?_, ?_⟩
      · simp [table, i0, pat, Nat.mod_eq_of_lt hn]
      · ext ⟨v, b⟩
        simp only [fullClause, patClause, posFn, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hjb⟩
          refine ⟨⟨j.val % w, Nat.mod_lt _ hn⟩, ?_⟩
          simpa [i0, pat, Fin.ext_iff] using hjb
        · rintro ⟨j, hjb⟩
          refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
          have hmod : j.val % w = j.val := Nat.mod_eq_of_lt j.isLt
          simpa [i0, pat, Fin.ext_iff, hmod] using hjb
  rw [hF_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fullClause_inj w)]
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.sub_self, Nat.zero_add]
    have hpow : 2 * 2 ^ (w - 1) = 2 ^ w := by
      have hw1 : (w - 1) + 1 = w := by omega
      calc 2 * 2 ^ (w - 1) = 2 ^ ((w - 1) + 1) := by rw [pow_succ, Nat.mul_comm]
        _ = 2 ^ w := by rw [hw1]
    omega
  · rintro ⟨a, ha⟩
    have hmem : fullClause w a ∈ Finset.univ.image (fullClause w) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ a)
    exact fullClause_not_sat w a (ha (fullClause w a) hmem)
  · intro C hC
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC
    refine ⟨a, ?_⟩
    intro D hD
    obtain ⟨hne, hDmem⟩ := Finset.mem_erase.mp hD
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hDmem
    exact fullClause_sat_of_ne w (fun heq => hne (by rw [heq]))

theorem case_succ (n w : ℕ) (hw : 0 < w) (heq : n = w + 1) :
    ∃ table : Fin n → (Fin (w + 1) → Bool) → Bool,
      let hn : 0 < n := by omega
      let F := tableCNF n w hn table
      (n - w + 2) * 2 ^ (w - 1) ≤ F.card ∧
      ¬ Satisfiable (↑F : Set (Clause (Fin n))) ∧
      (∀ C ∈ F, Satisfiable (↑(F.erase C) : Set (Clause (Fin n)))) := by
  subst heq
  have hn : 0 < w + 1 := Nat.zero_lt_succ w
  let table : Fin (w + 1) → (Fin (w + 1) → Bool) → Bool := fun i _ =>
    if i.val = 0 then false else true
  refine ⟨table, ?_⟩
  dsimp only
  have hF_eq : tableCNF (w + 1) w hn table = Finset.univ.image (fullClause (w + 1)) := by
    ext C
    simp only [tableCNF, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨i, pat, htab, rfl⟩
      have hi0 : i.val = 0 := by
        by_contra hne
        simp [table] at htab
        exact hne (congrArg Fin.val htab)
      refine ⟨pat, ?_⟩
      ext ⟨v, b⟩
      simp only [fullClause, patClause, posFn, Finset.mem_image, Finset.mem_univ, true_and]
      refine exists_congr fun j => ?_
      have hmod : (i.val + j.val) % (w + 1) = j.val := by
        rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt j.isLt]
      simp [Fin.ext_iff, hmod]
    · rintro ⟨pat, rfl⟩
      let i0 : Fin (w + 1) := ⟨0, hn⟩
      refine ⟨i0, pat, by simp [table, i0], ?_⟩
      ext ⟨v, b⟩
      simp only [fullClause, patClause, posFn, Finset.mem_image, Finset.mem_univ, true_and]
      refine exists_congr fun j => ?_
      have hmod : j.val % (w + 1) = j.val := Nat.mod_eq_of_lt j.isLt
      simp [i0, Fin.ext_iff, hmod]
  rw [hF_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fullClause_inj (w + 1))]
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpow : 4 * 2 ^ (w - 1) = 2 ^ (w + 1) := by
      have hw1 : (w - 1) + 2 = w + 1 := by omega
      calc 4 * 2 ^ (w - 1) = 2 ^ 2 * 2 ^ (w - 1) := by norm_num
        _ = 2 ^ ((w - 1) + 2) := by rw [pow_add, Nat.mul_comm]
        _ = 2 ^ (w + 1) := by rw [hw1]
    have hsub : w + 1 - w + 2 = 3 := by omega
    rw [hsub]
    have hpos : 0 < 2 ^ (w - 1) := Nat.pow_pos (by omega : 0 < 2)
    omega
  · rintro ⟨a, ha⟩
    have hmem : fullClause (w + 1) a ∈ Finset.univ.image (fullClause (w + 1)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ a)
    exact fullClause_not_sat (w + 1) a (ha (fullClause (w + 1) a) hmem)
  · intro C hC
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC
    refine ⟨a, ?_⟩
    intro D hD
    obtain ⟨hne, hDmem⟩ := Finset.mem_erase.mp hD
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hDmem
    exact fullClause_sat_of_ne (w + 1) (fun heq => hne (by rw [heq]))

-- XOR fold helpers for the general case n ≥ w + 2
def xorList : List Bool → Bool
  | [] => false
  | b :: l => xor b (xorList l)

theorem xorList_append (l1 l2 : List Bool) :
    xorList (l1 ++ l2) = xor (xorList l1) (xorList l2) := by
  induction l1 with
  | nil => simp [xorList]
  | cons b l ih =>
    simp only [List.cons_append, xorList, ih, Bool.xor_assoc]

def xorRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => false
  | start, m + 1 => xor (f start) (xorRange f (start + 1) m)

theorem xorRange_congr {f g : ℕ → Bool} {start m : ℕ}
    (h : ∀ t < m, f (start + t) = g (start + t)) :
    xorRange f start m = xorRange g start m := by
  induction m generalizing start with
  | zero => rfl
  | succ m ih =>
    simp only [xorRange]
    have h0 : f start = g start := by simpa using h 0 (Nat.zero_lt_succ m)
    have hrest : xorRange f (start + 1) m = xorRange g (start + 1) m := by
      apply ih
      intro t ht
      have := h (t + 1) (Nat.succ_lt_succ ht)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    rw [h0, hrest]

theorem xorRange_succ_last (f : ℕ → Bool) (start m : ℕ) :
    xorRange f start (m + 1) = xor (xorRange f start m) (f (start + m)) := by
  induction m generalizing start with
  | zero => simp [xorRange]
  | succ m ih =>
    change xor (f start) (xorRange f (start + 1) (m + 1)) =
      xor (xor (f start) (xorRange f (start + 1) m)) (f (start + (m + 1)))
    rw [ih (start + 1), Bool.xor_assoc]
    have hadd : start + 1 + m = start + (m + 1) := by omega
    rw [hadd]

theorem xorRange_pos_head (f : ℕ → Bool) (start m : ℕ) (hm : 0 < m) :
    xorRange f start m = xor (f start) (xorRange f (start + 1) (m - 1)) := by
  cases m with
  | zero => omega
  | succ m => rfl

theorem xorRange_pos_last (f : ℕ → Bool) (start m : ℕ) (hm : 0 < m) :
    xorRange f start m = xor (xorRange f start (m - 1)) (f (start + (m - 1))) := by
  cases m with
  | zero => omega
  | succ m => exact xorRange_succ_last f start m

def patLeftPar (w : ℕ) (pat : Fin (w + 1) → Bool) : Bool :=
  xorRange (fun t => if h : t < w + 1 then pat ⟨t, h⟩ else false) 0 w

def patRightPar (w : ℕ) (pat : Fin (w + 1) → Bool) : Bool :=
  xorRange (fun t => if h : t < w + 1 then pat ⟨t, h⟩ else false) 1 w

def patMidPar (w : ℕ) (pat : Fin (w + 1) → Bool) : Bool :=
  xorRange (fun t => if h : t < w + 1 then pat ⟨t, h⟩ else false) 1 (w - 1)

theorem patLeftPar_eq (w : ℕ) (hw : 0 < w) (pat : Fin (w + 1) → Bool) :
    patLeftPar w pat = xor (pat ⟨0, Nat.zero_lt_succ w⟩) (patMidPar w pat) := by
  unfold patLeftPar patMidPar
  rw [xorRange_pos_head _ 0 w hw]
  simp

theorem patRightPar_eq (w : ℕ) (hw : 0 < w) (pat : Fin (w + 1) → Bool) :
    patRightPar w pat = xor (patMidPar w pat) (pat ⟨w, Nat.lt_succ_self w⟩) := by
  unfold patRightPar patMidPar
  rw [xorRange_pos_last _ 1 w hw]
  have h1w : 1 + (w - 1) = w := by omega
  simp [h1w]

theorem patMidPar_congr {w : ℕ} {p1 p2 : Fin (w + 1) → Bool}
    (h : ∀ t : Fin (w - 1), p1 ⟨t.val + 1, by omega⟩ = p2 ⟨t.val + 1, by omega⟩) :
    patMidPar w p1 = patMidPar w p2 := by
  unfold patMidPar
  apply xorRange_congr
  intro t ht
  have hlt : 1 + t < w + 1 := by omega
  simp only [hlt, ↓reduceDIte]
  have heq := h ⟨t, ht⟩
  simpa [Nat.add_comm] using heq

def mkPat (w : ℕ) (hw : 0 < w) (b0 bw : Bool) (mid : Fin (w - 1) → Bool) : Fin (w + 1) → Bool :=
  fun j =>
    if h0 : j.val = 0 then b0
    else if hwj : j.val = w then bw
    else mid ⟨j.val - 1, by omega⟩

theorem mkPat_zero (w : ℕ) (hw : 0 < w) (b0 bw : Bool) (mid : Fin (w - 1) → Bool) :
    mkPat w hw b0 bw mid ⟨0, Nat.zero_lt_succ w⟩ = b0 := by
  simp [mkPat]

theorem mkPat_last (w : ℕ) (hw : 0 < w) (b0 bw : Bool) (mid : Fin (w - 1) → Bool) :
    mkPat w hw b0 bw mid ⟨w, Nat.lt_succ_self w⟩ = bw := by
  have hne : w ≠ 0 := by omega
  simp [mkPat, hne]

theorem mkPat_mid (w : ℕ) (hw : 0 < w) (b0 bw : Bool) (mid : Fin (w - 1) → Bool)
    (t : Fin (w - 1)) :
    mkPat w hw b0 bw mid ⟨t.val + 1, by omega⟩ = mid t := by
  have h2 : t.val + 1 ≠ w := by omega
  simp [mkPat, h2]

theorem mkPat_inj_mid (w : ℕ) (hw : 0 < w) (f0 fw : (Fin (w - 1) → Bool) → Bool) :
    Function.Injective (fun mid : Fin (w - 1) → Bool => mkPat w hw (f0 mid) (fw mid) mid) := by
  intro m1 m2 h
  funext t
  have hval := congrFun h ⟨t.val + 1, by omega⟩
  dsimp only at hval
  rw [mkPat_mid, mkPat_mid] at hval
  exact hval

theorem mkPat_inj_pair0 (w : ℕ) (hw : 0 < w) (fw : Bool × (Fin (w - 1) → Bool) → Bool) :
    Function.Injective (fun x : Bool × (Fin (w - 1) → Bool) => mkPat w hw x.1 (fw x) x.2) := by
  intro x y h
  have h0 : x.1 = y.1 := by
    have hv := congrFun h ⟨0, Nat.zero_lt_succ w⟩
    dsimp only at hv
    rw [mkPat_zero, mkPat_zero] at hv
    exact hv
  have hm : x.2 = y.2 := by
    funext t
    have hv := congrFun h ⟨t.val + 1, by omega⟩
    dsimp only at hv
    rw [mkPat_mid, mkPat_mid] at hv
    exact hv
  exact Prod.ext h0 hm

theorem mkPat_inj_pairw (w : ℕ) (hw : 0 < w) (f0 : Bool × (Fin (w - 1) → Bool) → Bool) :
    Function.Injective (fun x : Bool × (Fin (w - 1) → Bool) => mkPat w hw (f0 x) x.1 x.2) := by
  intro x y h
  have hwv : x.1 = y.1 := by
    have hv := congrFun h ⟨w, Nat.lt_succ_self w⟩
    dsimp only at hv
    rw [mkPat_last, mkPat_last] at hv
    exact hv
  have hm : x.2 = y.2 := by
    funext t
    have hv := congrFun h ⟨t.val + 1, by omega⟩
    dsimp only at hv
    rw [mkPat_mid, mkPat_mid] at hv
    exact hv
  exact Prod.ext hwv hm

def midParOf (w : ℕ) (mid : Fin (w - 1) → Bool) : Bool :=
  xorRange (fun t => if h : t < w - 1 then mid ⟨t, h⟩ else false) 0 (w - 1)

theorem patMidPar_mkPat (w : ℕ) (hw : 0 < w) (b0 bw : Bool) (mid : Fin (w - 1) → Bool) :
    patMidPar w (mkPat w hw b0 bw mid) = midParOf w mid := by
  unfold patMidPar midParOf
  have hshift : ∀ (m s : ℕ), s + m ≤ w - 1 →
      xorRange (fun t => if h : t < w + 1 then mkPat w hw b0 bw mid ⟨t, h⟩ else false) (s + 1) m =
      xorRange (fun t => if h : t < w - 1 then mid ⟨t, h⟩ else false) s m := by
    intro m
    induction m with
    | zero => intro s _; rfl
    | succ m ih =>
      intro s hs
      simp only [xorRange]
      have h1 : s + 1 < w + 1 := by omega
      have h2 : s < w - 1 := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hm := mkPat_mid w hw b0 bw mid ⟨s, h2⟩
      rw [hm, ih (s + 1) (by omega)]
  exact hshift (w - 1) 0 (by omega)

-- Recursive extension functions for the deletion witness when n ≥ w + 2
def goRight (w : ℕ) (pat0 : Fin (w + 1) → Bool) : ℕ → Bool
  | d =>
    if h : d ≤ w then pat0 ⟨d, Nat.lt_succ_of_le h⟩
    else
      (List.finRange (w - 1)).foldl (fun acc t =>
        xor acc (goRight w pat0 (d - 1 - t.val))) false
termination_by d => d
decreasing_by
  omega

def goLeft (w : ℕ) (pat0 : Fin (w + 1) → Bool) : ℕ → Bool
  | 0 => pat0 ⟨0, Nat.zero_lt_succ w⟩
  | d + 1 =>
    !( (List.finRange (w - 1)).foldl (fun acc t =>
        xor acc (if h : t.val + 1 < d + 1 then goLeft w pat0 (d + 1 - (t.val + 1))
                 else if h2 : t.val + 1 - (d + 1) < w + 1 then pat0 ⟨t.val + 1 - (d + 1), h2⟩
                 else false)) false )
termination_by d => d
decreasing_by
  omega

theorem foldl_xor_init (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun acc x => xor acc (f x)) init = xor init (l.foldl (fun acc x => xor acc (f x)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor init (f a)), ih (f a), Bool.xor_assoc]

theorem foldl_finRange_eq_xorRange (f : ℕ → Bool) (m : ℕ) :
    (List.finRange m).foldl (fun acc t => xor acc (f t.val)) false = xorRange f 0 m := by
  have hgen : ∀ (k s : ℕ),
      (List.finRange k).foldl (fun acc t => xor acc (f (s + t.val))) false = xorRange f s k := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      rw [List.finRange_succ, List.foldl_cons, Bool.false_xor, List.foldl_map]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, xorRange]
      rw [foldl_xor_init]
      congr 1
      have harg : (fun acc (x : Fin k) => xor acc (f (s + (x.val + 1)))) =
          (fun acc (x : Fin k) => xor acc (f ((s + 1) + x.val))) := by
        funext acc x
        congr 2
        omega
      rw [harg]
      exact ih (s + 1)
  simpa using hgen m 0

theorem xorRange_rev (f : ℕ → Bool) (s m : ℕ) :
    xorRange (fun t => f (s + m - 1 - t)) 0 m = xorRange f s m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [xorRange_succ_last, Nat.zero_add]
    have hlast : s + (m + 1) - 1 - m = s := by omega
    rw [hlast]
    simp only [xorRange]
    rw [Bool.xor_comm]
    congr 1
    have hcongr : xorRange (fun t => f (s + (m + 1) - 1 - t)) 0 m =
        xorRange (fun t => f ((s + 1) + m - 1 - t)) 0 m := by
      apply xorRange_congr
      intro t ht
      congr 1
      omega
    rw [hcongr]
    exact ih (s + 1)

theorem goRight_le (w : ℕ) (pat0 : Fin (w + 1) → Bool) {d : ℕ} (hd : d ≤ w) :
    goRight w pat0 d = pat0 ⟨d, Nat.lt_succ_of_le hd⟩ := by
  rw [goRight]
  simp [hd]

theorem goRight_gt (w : ℕ) (hw : 0 < w) (pat0 : Fin (w + 1) → Bool) {d : ℕ} (hd : w < d) :
    goRight w pat0 d = xorRange (goRight w pat0) (d - (w - 1)) (w - 1) := by
  rw [goRight]
  have hnot : ¬ d ≤ w := by omega
  simp only [hnot, ↓reduceDIte]
  rw [foldl_finRange_eq_xorRange (fun t => goRight w pat0 (d - 1 - t)) (w - 1)]
  have hcongr : xorRange (fun t => goRight w pat0 (d - 1 - t)) 0 (w - 1) =
      xorRange (fun t => goRight w pat0 ((d - (w - 1)) + (w - 1) - 1 - t)) 0 (w - 1) := by
    apply xorRange_congr
    intro t ht
    congr 1
    omega
  rw [hcongr, xorRange_rev]

theorem goLeft_succ (w : ℕ) (pat0 : Fin (w + 1) → Bool) (d : ℕ) :
    goLeft w pat0 (d + 1) =
      !(xorRange (fun t => if _h : t + 1 < d + 1 then goLeft w pat0 (d + 1 - (t + 1))
                           else if h2 : t + 1 - (d + 1) < w + 1 then pat0 ⟨t + 1 - (d + 1), h2⟩
                           else false) 0 (w - 1)) := by
  rw [goLeft]
  congr 1
  exact foldl_finRange_eq_xorRange (fun t =>
    if _h : t + 1 < d + 1 then goLeft w pat0 (d + 1 - (t + 1))
    else if h2 : t + 1 - (d + 1) < w + 1 then pat0 ⟨t + 1 - (d + 1), h2⟩
    else false) (w - 1)

theorem case_ge2 (n w : ℕ) (hw : 0 < w) (hge : w + 2 ≤ n) :
    ∃ table : Fin n → (Fin (w + 1) → Bool) → Bool,
      let hn : 0 < n := by omega
      let F := tableCNF n w hn table
      (n - w + 2) * 2 ^ (w - 1) ≤ F.card ∧
      ¬ Satisfiable (↑F : Set (Clause (Fin n))) ∧
      (∀ C ∈ F, Satisfiable (↑(F.erase C) : Set (Clause (Fin n)))) := by
  have hn : 0 < n := by omega
  let m : ℕ := n - w - 1
  have hm_pos : 1 ≤ m := by omega
  have hm_add : m + w = n - 1 := by omega
  let table : Fin n → (Fin (w + 1) → Bool) → Bool := fun i pat =>
    if i.val = 0 then patRightPar w pat
    else if i.val < m then !(patLeftPar w pat) || patRightPar w pat
    else if i.val = m then !(patLeftPar w pat)
    else true
  refine ⟨table, ?_⟩
  dsimp only
  let F := tableCNF n w hn table
  -- Helper: active window i has i.val ≤ m, so i.val + j.val < n
  have hpos_eq : ∀ (i : Fin n), i.val ≤ m → ∀ j : Fin (w + 1),
      (posFn n w hn i j).val = i.val + j.val := by
    intro i hi j
    simp only [posFn]
    exact Nat.mod_eq_of_lt (by omega)
  have htable_active : ∀ (i : Fin n) (pat : Fin (w + 1) → Bool),
      table i pat = false → i.val ≤ m := by
    intro i pat ht
    by_contra hgt
    have h1 : i.val ≠ 0 := by omega
    have h2 : ¬ i.val < m := by omega
    have h3 : i.val ≠ m := by omega
    simp [table, h1, h2, h3] at ht
  -- Injectivity of patClause on active windows (both i and pat uniquely recovered!)
  have hcl_inj : ∀ {i1 i2 : Fin n} {p1 p2 : Fin (w + 1) → Bool},
      i1.val ≤ m → i2.val ≤ m →
      patClause n w hn i1 p1 = patClause n w hn i2 p2 → i1 = i2 ∧ p1 = p2 := by
    intro i1 i2 p1 p2 hi1 hi2 heq
    have hi_le : ∀ {a b : Fin n} {pa pb : Fin (w + 1) → Bool},
        a.val ≤ m → b.val ≤ m →
        patClause n w hn a pa = patClause n w hn b pb → b.val ≤ a.val := by
      intro a b pa pb ha hb hab
      have hmem : (posFn n w hn a ⟨0, Nat.zero_lt_succ w⟩, !(pa ⟨0, Nat.zero_lt_succ w⟩)) ∈
          patClause n w hn b pb := by
        rw [← hab]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have hv := congrArg (fun x : Fin n × Bool => x.1.val) hj
      rw [hpos_eq b hb j, hpos_eq a ha ⟨0, Nat.zero_lt_succ w⟩] at hv
      dsimp only at hv
      omega
    have hi_eq : i1 = i2 := Fin.ext (le_antisymm (hi_le hi2 hi1 heq.symm) (hi_le hi1 hi2 heq))
    subst hi_eq
    refine ⟨rfl, ?_⟩
    funext j
    have hmem : (posFn n w hn i1 j, !(p1 j)) ∈ patClause n w hn i1 p2 := by
      rw [← heq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hmem
    have hv := congrArg (fun x : Fin n × Bool => x.1.val) hj'
    rw [hpos_eq i1 hi1 j', hpos_eq i1 hi1 j] at hv
    have hjj : j' = j := Fin.ext (by omega)
    subst hjj
    have hb : (!p2 j') = (!p1 j') := congrArg Prod.snd hj'
    cases h1 : p1 j' <;> cases h2 : p2 j' <;> simp_all
  -- Exact satisfaction criterion for patClause
  have hsat_iff : ∀ (a : Fin n → Bool) (i : Fin n) (pat : Fin (w + 1) → Bool),
      ClauseSat a (patClause n w hn i pat) ↔ ∃ j : Fin (w + 1), a (posFn n w hn i j) ≠ pat j := by
    intro a i pat
    unfold ClauseSat patClause
    constructor
    · rintro ⟨l, hl, hla⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
      refine ⟨j, ?_⟩
      simp only at hla
      cases ha : a (posFn n w hn i j) <;> cases hp : pat j <;> simp_all
    · rintro ⟨j, hj⟩
      refine ⟨(posFn n w hn i j, !(pat j)), Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩
      cases ha : a (posFn n w hn i j) <;> cases hp : pat j <;> simp_all
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Cardinality bound (n - w + 2) * 2^(w - 1) ≤ F.card
    let active : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val ≤ m)
    let block (i : Fin n) : Finset (Clause (Fin n)) :=
      ((Finset.univ : Finset (Fin (w + 1) → Bool)).filter (fun p => table i p = false)).image
        (patClause n w hn i)
    have hF_bi : active.biUnion block ⊆ F := by
      intro C hC
      obtain ⟨i, _, hCb⟩ := Finset.mem_biUnion.mp hC
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hCb⟩
    have hdisj : (active : Set (Fin n)).PairwiseDisjoint block := by
      intro i1 hi1 i2 hi2 hne
      change Disjoint (block i1) (block i2)
      rw [Finset.disjoint_left]
      intro C hC1 hC2
      obtain ⟨p1, _, rfl⟩ := Finset.mem_image.mp hC1
      obtain ⟨p2, _, hEq⟩ := Finset.mem_image.mp hC2
      have := (hcl_inj (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2 hEq.symm).1
      exact hne this
    have hcard_bi : (active.biUnion block).card = ∑ i ∈ active, (block i).card :=
      Finset.card_biUnion hdisj
    have hblock_card : ∀ i ∈ active,
        (block i).card = ((Finset.univ : Finset (Fin (w + 1) → Bool)).filter (fun p => table i p = false)).card := by
      intro i hi
      apply Finset.card_image_of_injOn
      intro p1 _ p2 _ heq
      exact (hcl_inj (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi).2 heq).2
    -- Lower bound each block's size
    have hcnt0 : ∀ i ∈ active, i.val = 0 → 2 * 2 ^ (w - 1) ≤ (block i).card := by
      intro i hi hi0
      rw [hblock_card i hi]
      let g : Bool × (Fin (w - 1) → Bool) → (Fin (w + 1) → Bool) :=
        fun x => mkPat w hw x.1 (midParOf w x.2) x.2
      have hsub : Finset.univ.image g ⊆ Finset.univ.filter (fun p => table i p = false) := by
        intro p hp
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [table, hi0, ↓reduceIte, g]
        rw [patRightPar_eq w hw, patMidPar_mkPat, mkPat_last, Bool.xor_self]
      have hcard_im : (Finset.univ.image g).card = 2 * 2 ^ (w - 1) := by
        rw [Finset.card_image_of_injective _ (mkPat_inj_pair0 w hw (fun x => midParOf w x.2))]
        simp [Fintype.card_prod]
      rw [← hcard_im]
      exact Finset.card_le_card hsub
    have hcntM : ∀ i ∈ active, i.val = m → 2 * 2 ^ (w - 1) ≤ (block i).card := by
      intro i hi him
      rw [hblock_card i hi]
      let g : Bool × (Fin (w - 1) → Bool) → (Fin (w + 1) → Bool) :=
        fun x => mkPat w hw (!(midParOf w x.2)) x.1 x.2
      have hsub : Finset.univ.image g ⊆ Finset.univ.filter (fun p => table i p = false) := by
        intro p hp
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hm0 : m ≠ 0 := by omega
        have hmlt : ¬ m < m := Nat.lt_irrefl m
        simp only [table, him, hm0, hmlt, ↓reduceIte, g]
        rw [patLeftPar_eq w hw, patMidPar_mkPat, mkPat_zero]
        cases midParOf w x.2 <;> rfl
      have hcard_im : (Finset.univ.image g).card = 2 * 2 ^ (w - 1) := by
        rw [Finset.card_image_of_injective _ (mkPat_inj_pairw w hw (fun x => !(midParOf w x.2)))]
        simp [Fintype.card_prod]
      rw [← hcard_im]
      exact Finset.card_le_card hsub
    have hcntMid : ∀ i ∈ active, i.val ≠ 0 → i.val ≠ m → 2 ^ (w - 1) ≤ (block i).card := by
      intro i hi h0 hne_m
      rw [hblock_card i hi]
      let g : (Fin (w - 1) → Bool) → (Fin (w + 1) → Bool) :=
        fun mid => mkPat w hw (!(midParOf w mid)) (midParOf w mid) mid
      have hsub : Finset.univ.image g ⊆ Finset.univ.filter (fun p => table i p = false) := by
        intro p hp
        obtain ⟨mid, _, rfl⟩ := Finset.mem_image.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hlt : i.val < m := by
          have := (Finset.mem_filter.mp hi).2
          omega
        simp only [table, h0, hlt, ↓reduceIte, g]
        rw [patLeftPar_eq w hw, patRightPar_eq w hw, patMidPar_mkPat, mkPat_zero, mkPat_last, Bool.xor_self]
        cases midParOf w mid <;> rfl
      have hcard_im : (Finset.univ.image g).card = 2 ^ (w - 1) := by
        rw [Finset.card_image_of_injective _ (mkPat_inj_mid w hw _ _)]
        simp
      rw [← hcard_im]
      exact Finset.card_le_card hsub
    -- Sum over active = {0, m} ∪ middle
    let i0 : Fin n := ⟨0, hn⟩
    let im : Fin n := ⟨m, by omega⟩
    have hi0_mem : i0 ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i0]⟩
    have him_mem : im ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [im]⟩
    have hi0_ne_im : i0 ≠ im := by
      intro h
      have := congrArg Fin.val h
      simp [i0, im] at this
      omega
    have hactive_card : active.card = m + 1 := by
      have hbij : active = (Finset.range (m + 1)).attach.image
          (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin n)) := by
        ext i
        simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi
          exact ⟨i.val, by omega, Fin.ext rfl⟩
        · rintro ⟨k, hk, rfl⟩
          dsimp only; omega
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro x y h
        exact Subtype.ext (congrArg Fin.val h)
    let rest : Finset (Fin n) := (active.erase i0).erase im
    have hrest_card : rest.card = m - 1 := by
      have him_in : im ∈ active.erase i0 := Finset.mem_erase.mpr ⟨Ne.symm hi0_ne_im, him_mem⟩
      rw [Finset.card_erase_of_mem him_in, Finset.card_erase_of_mem hi0_mem, hactive_card]
      omega
    have hsum_split : ∑ i ∈ active, (block i).card =
        (block i0).card + (block im).card + ∑ i ∈ rest, (block i).card := by
      have him_in : im ∈ active.erase i0 := Finset.mem_erase.mpr ⟨Ne.symm hi0_ne_im, him_mem⟩
      rw [← Finset.add_sum_erase active (fun i => (block i).card) hi0_mem]
      rw [← Finset.add_sum_erase (active.erase i0) (fun i => (block i).card) him_in]
      dsimp only [rest]
      omega
    have hsum_rest : rest.card * 2 ^ (w - 1) ≤ ∑ i ∈ rest, (block i).card := by
      calc rest.card * 2 ^ (w - 1) = ∑ _i ∈ rest, 2 ^ (w - 1) := by simp
        _ ≤ ∑ i ∈ rest, (block i).card := by
          apply Finset.sum_le_sum
          intro i hi
          have hne_m : i ≠ im := (Finset.mem_erase.mp hi).1
          have hi1 := Finset.mem_of_mem_erase hi
          have hne_0 : i ≠ i0 := (Finset.mem_erase.mp hi1).1
          have hiA := Finset.mem_of_mem_erase hi1
          exact hcntMid i hiA (fun hv => hne_0 (Fin.ext hv)) (fun hv => hne_m (Fin.ext hv))
    have h1 := hcnt0 i0 hi0_mem rfl
    have h2 := hcntM im him_mem rfl
    have hle_F : (active.biUnion block).card ≤ F.card := Finset.card_le_card hF_bi
    rw [hcard_bi, hsum_split] at hle_F
    rw [hrest_card] at hsum_rest
    have hm_eq : 2 + 2 + (m - 1) = n - w + 2 := by omega
    calc (n - w + 2) * 2 ^ (w - 1)
        = 2 * 2 ^ (w - 1) + 2 * 2 ^ (w - 1) + (m - 1) * 2 ^ (w - 1) := by
          rw [← hm_eq]; ring
      _ ≤ (block i0).card + (block im).card + ∑ i ∈ rest, (block i).card := by omega
      _ ≤ F.card := hle_F
  · -- Part 2: ¬ Satisfiable F
    rintro ⟨a, ha⟩
    let aNat : ℕ → Bool := fun k => if h : k < n then a ⟨k, h⟩ else false
    let P : ℕ → Bool := fun k => xorRange aNat k w
    have hwin_ok : ∀ (i : Fin n), i.val ≤ m →
        table i (fun j : Fin (w + 1) => a (posFn n w hn i j)) = true := by
      intro i hi
      by_contra hne
      have hfalse : table i (fun j : Fin (w + 1) => a (posFn n w hn i j)) = false := by
        cases h : table i (fun j : Fin (w + 1) => a (posFn n w hn i j)) <;> simp_all
      have hmem : patClause n w hn i (fun j => a (posFn n w hn i j)) ∈ F := by
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr
          ⟨fun j => a (posFn n w hn i j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfalse⟩, rfl⟩⟩
      have hsat := (hsat_iff a i (fun j => a (posFn n w hn i j))).mp (ha _ hmem)
      obtain ⟨j, hj⟩ := hsat
      exact hj rfl
    have hleft_eq : ∀ (i : Fin n), i.val ≤ m →
        patLeftPar w (fun j : Fin (w + 1) => a (posFn n w hn i j)) = P i.val := by
      intro i hi
      unfold patLeftPar P
      have hshift : ∀ (k s : ℕ), s + k ≤ w →
          xorRange (fun t => if h : t < w + 1 then a (posFn n w hn i ⟨t, h⟩) else false) s k =
          xorRange aNat (i.val + s) k := by
        intro k
        induction k with
        | zero => intro s _; rfl
        | succ k ih =>
          intro s hs
          simp only [xorRange]
          have h1 : s < w + 1 := by omega
          have h2 : i.val + s < n := by omega
          simp only [h1, ↓reduceDIte, aNat, h2]
          have hpos : posFn n w hn i ⟨s, h1⟩ = ⟨i.val + s, h2⟩ := Fin.ext (hpos_eq i hi ⟨s, h1⟩)
          rw [hpos]
          have := ih (s + 1) (by omega)
          have hadd : i.val + (s + 1) = i.val + s + 1 := by omega
          rw [hadd] at this
          rw [this]
      simpa using hshift w 0 (by omega)
    have hright_eq : ∀ (i : Fin n), i.val ≤ m →
        patRightPar w (fun j : Fin (w + 1) => a (posFn n w hn i j)) = P (i.val + 1) := by
      intro i hi
      unfold patRightPar P
      have hshift : ∀ (k s : ℕ), 1 ≤ s → s + k ≤ w + 1 →
          xorRange (fun t => if h : t < w + 1 then a (posFn n w hn i ⟨t, h⟩) else false) s k =
          xorRange aNat (i.val + s) k := by
        intro k
        induction k with
        | zero => intro s _ _; rfl
        | succ k ih =>
          intro s hs1 hs2
          simp only [xorRange]
          have h1 : s < w + 1 := by omega
          have h2 : i.val + s < n := by omega
          simp only [h1, ↓reduceDIte, aNat, h2]
          have hpos : posFn n w hn i ⟨s, h1⟩ = ⟨i.val + s, h2⟩ := Fin.ext (hpos_eq i hi ⟨s, h1⟩)
          rw [hpos]
          have := ih (s + 1) (by omega) (by omega)
          have hadd : i.val + (s + 1) = i.val + s + 1 := by omega
          rw [hadd] at this
          rw [this]
      exact hshift w 1 (le_refl 1) (by omega)
    have hP1 : P 1 = true := by
      have h0 := hwin_ok ⟨0, hn⟩ (Nat.zero_le m)
      simp only [table, ↓reduceIte] at h0
      rw [hright_eq ⟨0, hn⟩ (Nat.zero_le m)] at h0
      exact h0
    have hPstep : ∀ k : ℕ, 1 ≤ k → k < m → P k = true → P (k + 1) = true := by
      intro k hk1 hkm hPk
      have hok := hwin_ok ⟨k, by omega⟩ (by dsimp only; omega)
      have hne0 : k ≠ 0 := by omega
      simp only [table, hne0, hkm, ↓reduceIte] at hok
      rw [hleft_eq ⟨k, by omega⟩ (by dsimp only; omega), hright_eq ⟨k, by omega⟩ (by dsimp only; omega)] at hok
      simp [hPk] at hok
      exact hok
    have hPall : ∀ k : ℕ, 1 ≤ k → k ≤ m → P k = true := by
      intro k hk1 hkm
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; exact hP1
        · exact hPstep k (by omega) (by omega) (ih (by omega) (by omega))
    have hPm_true : P m = true := hPall m hm_pos (le_refl m)
    have hPm_false : P m = false := by
      have hok := hwin_ok ⟨m, by omega⟩ (le_refl m)
      have hne0 : m ≠ 0 := by omega
      have hnotlt : ¬ m < m := Nat.lt_irrefl m
      simp only [table, hne0, hnotlt, ↓reduceIte] at hok
      rw [hleft_eq ⟨m, by omega⟩ (le_refl m)] at hok
      simpa using hok
    rw [hPm_true] at hPm_false
    cases hPm_false
  · -- Part 3: Minimal unsatisfiability (deletion witness for every C ∈ F)
    intro C hCF
    obtain ⟨i0, _, hCim⟩ := Finset.mem_biUnion.mp hCF
    obtain ⟨pat0, hpat0f, rfl⟩ := Finset.mem_image.mp hCim
    have htab0 : table i0 pat0 = false := (Finset.mem_filter.mp hpat0f).2
    have hi0_le : i0.val ≤ m := htable_active i0 pat0 htab0
    let aNat : ℕ → Bool := fun k =>
      if k < i0.val then goLeft w pat0 (i0.val - k)
      else goRight w pat0 (k - i0.val)
    let a : Fin n → Bool := fun k => aNat k.val
    have ha_win0 : ∀ j : Fin (w + 1), a (posFn n w hn i0 j) = pat0 j := by
      intro j
      simp only [a, aNat]
      rw [hpos_eq i0 hi0_le j]
      have hnot : ¬ i0.val + j.val < i0.val := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
      exact goRight_le w pat0 (Nat.le_of_lt_succ j.isLt)
    have ha_in_win0 : ∀ (k : ℕ), i0.val ≤ k → (hk2 : k ≤ i0.val + w) →
        aNat k = pat0 ⟨k - i0.val, by omega⟩ := by
      intro k hk1 hk2
      have hnot : ¬ k < i0.val := by omega
      simp only [aNat, hnot, ↓reduceIte]
      have hsub : k - i0.val ≤ w := Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact hk2)
      exact goRight_le w pat0 hsub
    let P : ℕ → Bool := fun k => xorRange aNat k w
    -- Compute P(i0) and P(i0 + 1) from pat0
    have hP_i0 : P i0.val = patLeftPar w pat0 := by
      unfold P patLeftPar
      have hshift : ∀ (k s : ℕ), s + k ≤ w →
          xorRange aNat (i0.val + s) k =
          xorRange (fun t => if h : t < w + 1 then pat0 ⟨t, h⟩ else false) s k := by
        intro k
        induction k with
        | zero => intro s _; rfl
        | succ k ih =>
          intro s hs
          simp only [xorRange]
          have h1 : s < w + 1 := by omega
          simp only [h1, ↓reduceDIte]
          rw [ha_in_win0 (i0.val + s) (by omega) (by omega)]
          have hsub : i0.val + s - i0.val = s := by omega
          simp only [hsub]
          have := ih (s + 1) (by omega)
          have hadd : i0.val + (s + 1) = i0.val + s + 1 := by omega
          rw [hadd] at this
          rw [this]
      simpa using hshift w 0 (by omega)
    have hP_i0_succ : P (i0.val + 1) = patRightPar w pat0 := by
      unfold P patRightPar
      have hshift : ∀ (k s : ℕ), 1 ≤ s → s + k ≤ w + 1 →
          xorRange aNat (i0.val + s) k =
          xorRange (fun t => if h : t < w + 1 then pat0 ⟨t, h⟩ else false) s k := by
        intro k
        induction k with
        | zero => intro s _ _; rfl
        | succ k ih =>
          intro s hs1 hs2
          simp only [xorRange]
          have h1 : s < w + 1 := by omega
          simp only [h1, ↓reduceDIte]
          rw [ha_in_win0 (i0.val + s) (by omega) (by omega)]
          have hsub : i0.val + s - i0.val = s := by omega
          simp only [hsub]
          have := ih (s + 1) (by omega) (by omega)
          have hadd : i0.val + (s + 1) = i0.val + s + 1 := by omega
          rw [hadd] at this
          rw [this]
      exact hshift w 1 (le_refl 1) (by omega)
    -- For k < i0.val: P k = true
    have hP_left : ∀ k : ℕ, k < i0.val → P k = true := by
      intro k hk
      unfold P
      have hw1 : (w - 1) + 1 = w := by omega
      conv_lhs => rw [← hw1]
      simp only [xorRange]
      have ha_k : aNat k = goLeft w pat0 (i0.val - k) := by simp [aNat, hk]
      have hd_eq : i0.val - k = (i0.val - k - 1) + 1 := by omega
      rw [ha_k, hd_eq, goLeft_succ w pat0 (i0.val - k - 1)]
      have htail : xorRange (fun t =>
          if h : t + 1 < (i0.val - k - 1) + 1 then goLeft w pat0 ((i0.val - k - 1) + 1 - (t + 1))
          else if h2 : t + 1 - ((i0.val - k - 1) + 1) < w + 1 then
            pat0 ⟨t + 1 - ((i0.val - k - 1) + 1), h2⟩
          else false) 0 (w - 1) =
          xorRange aNat (k + 1) (w - 1) := by
        have hshift : ∀ (len s : ℕ), s + len ≤ w - 1 →
            xorRange (fun t =>
              if h : t + 1 < (i0.val - k - 1) + 1 then goLeft w pat0 ((i0.val - k - 1) + 1 - (t + 1))
              else if h2 : t + 1 - ((i0.val - k - 1) + 1) < w + 1 then
                pat0 ⟨t + 1 - ((i0.val - k - 1) + 1), h2⟩
              else false) s len =
            xorRange aNat (k + 1 + s) len := by
          intro len
          induction len with
          | zero => intro s _; rfl
          | succ len ih =>
            intro s hs
            simp only [xorRange]
            have hstep : (if h : s + 1 < (i0.val - k - 1) + 1 then
                goLeft w pat0 ((i0.val - k - 1) + 1 - (s + 1))
              else if h2 : s + 1 - ((i0.val - k - 1) + 1) < w + 1 then
                pat0 ⟨s + 1 - ((i0.val - k - 1) + 1), h2⟩
              else false) = aNat (k + 1 + s) := by
              by_cases hlt : s + 1 < (i0.val - k - 1) + 1
              · have hklt : k + 1 + s < i0.val := by omega
                simp only [hlt, ↓reduceDIte, aNat, hklt, ↓reduceIte]
                congr 1; omega
              · have hkge : i0.val ≤ k + 1 + s := by omega
                have hkle : k + 1 + s ≤ i0.val + w := by omega
                have h2 : s + 1 - ((i0.val - k - 1) + 1) < w + 1 := by omega
                simp only [hlt, h2, ↓reduceDIte]
                rw [ha_in_win0 (k + 1 + s) hkge hkle]
                congr 1; ext; dsimp only; omega
            rw [hstep]
            have := ih (s + 1) (by omega)
            have hadd : k + 1 + (s + 1) = k + 1 + s + 1 := by omega
            rw [hadd] at this
            rw [this]
        simpa using hshift (w - 1) 0 (by omega)
      rw [htail]
      cases xorRange aNat (k + 1) (w - 1) <;> rfl
    -- For k ≥ i0.val + 2: P k = false
    have hP_right : ∀ k : ℕ, i0.val + 2 ≤ k → P k = false := by
      intro k hk
      unfold P
      have hw1 : (w - 1) + 1 = w := by omega
      conv_lhs => rw [← hw1]
      rw [xorRange_succ_last]
      have hd_gt : w < k + (w - 1) - i0.val := by omega
      have ha_last : aNat (k + (w - 1)) = goRight w pat0 (k + (w - 1) - i0.val) := by
        have hnot : ¬ k + (w - 1) < i0.val := by omega
        simp [aNat, hnot]
      rw [ha_last, goRight_gt w hw pat0 hd_gt]
      have hhead : xorRange aNat k (w - 1) =
          xorRange (goRight w pat0) (k + (w - 1) - i0.val - (w - 1)) (w - 1) := by
        have hshift : ∀ (len s : ℕ),
            xorRange aNat (k + s) len =
            xorRange (goRight w pat0) (k - i0.val + s) len := by
          intro len
          induction len with
          | zero => intro s; rfl
          | succ len ih =>
            intro s
            simp only [xorRange]
            have hnot : ¬ k + s < i0.val := by omega
            have heq1 : aNat (k + s) = goRight w pat0 (k - i0.val + s) := by
              simp only [aNat, hnot, ↓reduceIte]
              congr 1; omega
            rw [heq1]
            have := ih (s + 1)
            have h1 : k + (s + 1) = k + s + 1 := by omega
            have h2 : k - i0.val + (s + 1) = k - i0.val + s + 1 := by omega
            rw [h1, h2] at this
            rw [this]
        have hbase : k + (w - 1) - i0.val - (w - 1) = k - i0.val := by omega
        rw [hbase]
        simpa using hshift (w - 1) 0
      rw [hhead, Bool.xor_self]
    -- Also relate patLeftPar / patRightPar of a's window at any i ≤ m to P
    have hleft_a : ∀ (i : Fin n), i.val ≤ m →
        patLeftPar w (fun j : Fin (w + 1) => a (posFn n w hn i j)) = P i.val := by
      intro i hi
      unfold patLeftPar P
      have hshift : ∀ (k s : ℕ), s + k ≤ w →
          xorRange (fun t => if h : t < w + 1 then a (posFn n w hn i ⟨t, h⟩) else false) s k =
          xorRange aNat (i.val + s) k := by
        intro k
        induction k with
        | zero => intro s _; rfl
        | succ k ih =>
          intro s hs
          simp only [xorRange]
          have h1 : s < w + 1 := by omega
          simp only [h1, ↓reduceDIte, a, hpos_eq i hi ⟨s, h1⟩]
          have := ih (s + 1) (by omega)
          have hadd : i.val + (s + 1) = i.val + s + 1 := by omega
          rw [hadd] at this
          rw [this]
      simpa using hshift w 0 (by omega)
    have hright_a : ∀ (i : Fin n), i.val ≤ m →
        patRightPar w (fun j : Fin (w + 1) => a (posFn n w hn i j)) = P (i.val + 1) := by
      intro i hi
      unfold patRightPar P
      have hshift : ∀ (k s : ℕ), 1 ≤ s → s + k ≤ w + 1 →
          xorRange (fun t => if h : t < w + 1 then a (posFn n w hn i ⟨t, h⟩) else false) s k =
          xorRange aNat (i.val + s) k := by
        intro k
        induction k with
        | zero => intro s _ _; rfl
        | succ k ih =>
          intro s hs1 hs2
          simp only [xorRange]
          have h1 : s < w + 1 := by omega
          simp only [h1, ↓reduceDIte, a, hpos_eq i hi ⟨s, h1⟩]
          have := ih (s + 1) (by omega) (by omega)
          have hadd : i.val + (s + 1) = i.val + s + 1 := by omega
          rw [hadd] at this
          rw [this]
      exact hshift w 1 (le_refl 1) (by omega)
    -- Show a satisfies every clause D ∈ F.erase (patClause i0 pat0)
    refine ⟨a, ?_⟩
    intro D hD
    obtain ⟨hDne, hDF⟩ := Finset.mem_erase.mp hD
    obtain ⟨i, _, hDim⟩ := Finset.mem_biUnion.mp hDF
    obtain ⟨pat, hpatf, rfl⟩ := Finset.mem_image.mp hDim
    have htab : table i pat = false := (Finset.mem_filter.mp hpatf).2
    have hi_le : i.val ≤ m := htable_active i pat htab
    rw [hsat_iff]
    by_contra hall
    push Not at hall
    have hpat_eq : pat = fun j => a (posFn n w hn i j) := funext (fun j => (hall j).symm)
    by_cases hi_eq : i = i0
    · subst hi_eq
      have hp0 : pat = pat0 := by
        rw [hpat_eq]
        exact funext ha_win0
      subst hp0
      exact hDne rfl
    · have htab_a : table i (fun j => a (posFn n w hn i j)) = false := hpat_eq ▸ htab
      rcases lt_or_gt_of_ne (fun hv => hi_eq (Fin.ext hv)) with hlt | hgt
      · -- i.val < i0.val: then i0.val ≥ 1, so patLeftPar w pat0 = true, so P i0.val = true,
        -- and P (i.val + 1) = true (either i.val + 1 < i0.val or i.val + 1 = i0.val)
        have hPi0 : P i0.val = true := by
          rw [hP_i0]
          have hi0_ne0 : i0.val ≠ 0 := by omega
          by_cases hi0_lt : i0.val < m
          · simp only [table, hi0_ne0, hi0_lt, ↓reduceIte, Bool.or_eq_false_iff, Bool.not_eq_false'] at htab0
            exact htab0.1
          · have hi0_eq_m : i0.val = m := by omega
            have hm0 : m ≠ 0 := by omega
            have hmlt : ¬ m < m := Nat.lt_irrefl m
            simp only [table, hi0_eq_m, hm0, hmlt, ↓reduceIte, Bool.not_eq_false'] at htab0
            exact htab0
        have hPi_succ : P (i.val + 1) = true := by
          by_cases h1 : i.val + 1 < i0.val
          · exact hP_left (i.val + 1) h1
          · have : i.val + 1 = i0.val := by omega
            rw [this]; exact hPi0
        have hi_lt_m : i.val < m := by omega
        by_cases hi0' : i.val = 0
        · simp only [table, hi0', ↓reduceIte] at htab_a
          rw [hright_a i hi_le, hPi_succ] at htab_a
          cases htab_a
        · simp only [table, hi0', hi_lt_m, ↓reduceIte] at htab_a
          rw [hright_a i hi_le, hPi_succ] at htab_a
          simp at htab_a
      · -- i0.val < i.val: then i0.val < m, so patRightPar w pat0 = false, so P (i0.val + 1) = false,
        -- and P i.val = false (either i.val = i0.val + 1 or i.val ≥ i0.val + 2)
        have hPi0_succ : P (i0.val + 1) = false := by
          rw [hP_i0_succ]
          by_cases hi0_0 : i0.val = 0
          · simp only [table, hi0_0, ↓reduceIte] at htab0
            exact htab0
          · have hi0_lt_m : i0.val < m := by omega
            simp only [table, hi0_0, hi0_lt_m, ↓reduceIte, Bool.or_eq_false_iff] at htab0
            exact htab0.2
        have hPi : P i.val = false := by
          by_cases h1 : i.val = i0.val + 1
          · rw [h1]; exact hPi0_succ
          · exact hP_right i.val (by omega)
        have hi_ne0 : i.val ≠ 0 := by omega
        by_cases hi_lt : i.val < m
        · simp only [table, hi_ne0, hi_lt, ↓reduceIte] at htab_a
          rw [hleft_a i hi_le, hPi] at htab_a
          simp at htab_a
        · have hi_eq_m : i.val = m := by omega
          have hm0 : m ≠ 0 := by omega
          have hmlt : ¬ m < m := Nat.lt_irrefl m
          simp only [table, hi_eq_m, hm0, hmlt, ↓reduceIte] at htab_a
          rw [hleft_a i hi_le, hPi] at htab_a
          simp at htab_a

end PEqualNP.Outside.L_pcx_213

theorem PEqualNP.Outside.L_pcx_213 :
    ∀ (n w : ℕ) (hw : 0 < w) (hwn : w ≤ n),
      ∃ table : Fin n → (Fin (w + 1) → Bool) → Bool,
        let pos := fun (start : Fin n) (offset : Fin (w + 1)) =>
          (⟨(start.val + offset.val) % n, Nat.mod_lt _ (lt_of_lt_of_le hw hwn)⟩ : Fin n)
        let F : Finset (PEqualNP.ProofComplexity.Clause (Fin n)) :=
          Finset.univ.biUnion (fun i : Fin n =>
            ((Finset.univ : Finset (Fin (w + 1) → Bool)).filter
              (fun p => table i p = false)).image (fun pat =>
                Finset.univ.image (fun j : Fin (w + 1) => (pos i j, !(pat j)))))
        (n - w + 2) * 2 ^ (w - 1) ≤ F.card ∧
        ¬ PEqualNP.ProofComplexity.Satisfiable (↑F : Set (PEqualNP.ProofComplexity.Clause (Fin n))) ∧
        (∀ C ∈ F, PEqualNP.ProofComplexity.Satisfiable
          (↑(F.erase C) : Set (PEqualNP.ProofComplexity.Clause (Fin n)))) ∧
        ∀ π : List (PEqualNP.ProofComplexity.Clause (Fin n)),
          PEqualNP.ProofComplexity.IsRefutation (↑F : Set _) π →
          2 * F.card ≤ π.length + 1 := by
  intro n w hw hwn
  by_cases h1 : w = n
  · obtain ⟨table, hcard, hunsat, hmin⟩ := PEqualNP.Outside.L_pcx_213.case_eq n w hw h1
    refine ⟨table, hcard, hunsat, hmin, ?_⟩
    intro π href
    exact PEqualNP.Outside.L_pcx_213.refutation_length_lower _ hmin π href
  · by_cases h2 : n = w + 1
    · obtain ⟨table, hcard, hunsat, hmin⟩ := PEqualNP.Outside.L_pcx_213.case_succ n w hw h2
      refine ⟨table, hcard, hunsat, hmin, ?_⟩
      intro π href
      exact PEqualNP.Outside.L_pcx_213.refutation_length_lower _ hmin π href
    · obtain ⟨table, hcard, hunsat, hmin⟩ :=
        PEqualNP.Outside.L_pcx_213.case_ge2 n w hw (by omega)
      refine ⟨table, hcard, hunsat, hmin, ?_⟩
      intro π href
      exact PEqualNP.Outside.L_pcx_213.refutation_length_lower _ hmin π href
