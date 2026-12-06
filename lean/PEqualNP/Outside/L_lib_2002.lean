import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2002

open scoped BigOperators Classical
open Finset

lemma trace_mass {X : Type*} [Fintype X] [Nonempty X] (n : ℕ)
    (K : Fin n → (Fin n → X) → X → ℚ)
    (hc : ∀ i s t, (∀ j < i, s j = t j) → K i s = K i t)
    (hm : ∀ i s, ∑ x, K i s x = 1) :
    ∑ t, ∏ i, K i t (t i) = 1 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have h0 (x : X) (t : Fin n → X) :
        K 0 (Fin.cons x t) = K 0 (fun _ => x) :=
      hc _ _ _ (by intro j hj; exact (Fin.not_lt_zero j hj).elim)
    simp_rw [h0, ← Finset.mul_sum]
    have ht (x : X) : (∑ t : Fin n → X,
        ∏ i : Fin n, K i.succ (Fin.cons x t) (t i)) = 1 := by
      apply ih
      · intro i s t hst
        apply hc
        intro j hj
        revert hj
        refine Fin.cases (fun _ => rfl) (fun j hj => ?_) j
        exact hst j (Fin.succ_lt_succ_iff.mp hj)
      · intro i s
        exact hm _ _
    simp only [ht, mul_one]
    let x : X := Classical.choice inferInstance
    have he (y : X) : K 0 (fun _ => y) = K 0 (fun _ => x) :=
      hc _ _ _ (by intro j hj; exact (Fin.not_lt_zero j hj).elim)
    simp_rw [he]
    exact hm _ _

lemma cut_sum {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (q : X → ℚ) (p : X → Y) :
    (∑ y, ∑ x, if p x = y then q x else 0) = ∑ x, q x := by
  classical
  rw [Finset.sum_comm]
  simp

lemma masked_bound {J X O : Type*} [Fintype J] [Fintype X]
    (n : ℕ) (emb : Finset J → O) (hem : Function.Injective emb)
    (g : (Fin n → X) → O) (H : Finset J)
    (K : Finset J → Fin n → (Fin n → X) → X → ℚ)
    (hk : ∀ b i t x, 0 ≤ K b i t x)
    (he : ∀ b i t, K b i t = K (b ∩ H) i t)
    (hs : ∀ b, ∑ t, ∏ i, K b i t (t i) = 1) :
    (∑ b : Finset J, ∑ t, if g t = emb b then ∏ i, K b i t (t i) else 0)
      ≤ (2 : ℚ) ^ H.card := by
  classical
  have hmem : ∀ b ∈ (univ : Finset (Finset J)), b ∩ H ∈ H.powerset := by
    simp
  rw [← Finset.sum_fiberwise_of_maps_to hmem]
  have hr : (2 : ℚ) ^ H.card = ∑ _ ∈ H.powerset, (1 : ℚ) := by simp
  rw [hr]
  apply Finset.sum_le_sum
  intro a ha
  rw [Finset.sum_comm, ← hs a]
  apply Finset.sum_le_sum
  intro t ht
  by_cases hx : ∃ b ∈ (univ.filter fun b : Finset J => b ∩ H = a), g t = emb b
  · obtain ⟨b, hb, hg⟩ := hx
    rw [Finset.sum_eq_single_of_mem b hb]
    · simp only [hg, ite_true]
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro i hi
      rw [he b i t, (Finset.mem_filter.mp hb).2]
    · intro c hc hcb
      have hne : g t ≠ emb c := fun h => hcb (hem (h.symm.trans hg))
      simp [hne]
  · have hz : (∑ b ∈ univ.filter (fun b : Finset J => b ∩ H = a),
        if g t = emb b then ∏ i, K b i t (t i) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      exact ite_eq_right (fun h => hx ⟨b, hb, h⟩)
    rw [hz]
    exact Finset.prod_nonneg (fun i _ => hk a i t (t i))

noncomputable def hits {J : Type*} [Fintype J] {n : ℕ} (u : Fin n → J × J) : Finset J :=
  open Classical in univ.filter (fun j => ∃ i, (u i).1 = j ∨ (u i).2 = j)

lemma label_bound {J X O : Type*} [Fintype J] [Fintype X] [Nonempty X]
    (n : ℕ) (emb : Finset J → O) (hem : Function.Injective emb)
    (g : (Fin n → X) → O)
    (K : Finset J → Fin n → (Fin n → X) → J × J → X → ℚ)
    (hk : ∀ b i t p x, 0 ≤ K b i t p x)
    (hc : ∀ b i s t, (∀ j < i, s j = t j) → K b i s = K b i t)
    (hm : ∀ b i t p, ∑ x, K b i t p x = 1)
    (he : ∀ b c i t (p : J × J), (p.1 ∈ b ↔ p.1 ∈ c) → (p.2 ∈ b ↔ p.2 ∈ c) →
      K b i t p = K c i t p) :
    (∑ b : Finset J, ∑ t, if g t = emb b then
      ∏ i, (∑ p, (Fintype.card (J × J) : ℚ)⁻¹ * K b i t p (t i)) else 0)
    ≤ ∑ u : Fin n → J × J, ((Fintype.card (J × J) : ℚ)⁻¹)^n * (2 : ℚ) ^ (hits u).card := by
  classical
  let a := ((Fintype.card (J × J) : ℚ)⁻¹)^n
  have expand (b : Finset J) (t : Fin n → X) :
      (if g t = emb b then
        ∏ i, (∑ p, (Fintype.card (J × J) : ℚ)⁻¹ * K b i t p (t i)) else 0) =
      ∑ u : Fin n → J × J, a * (if g t = emb b then
        ∏ i, K b i t (u i) (t i) else 0) := by
    by_cases hg : g t = emb b
    · simp only [hg, ite_true, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, a]
    · simp [hg]
  simp_rw [expand,
    Finset.sum_comm (s := (univ : Finset (Fin n → X))) (t := (univ : Finset (Fin n → J × J)))]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u hu
  simp_rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply masked_bound n emb hem g (hits u) (fun b i t => K b i t (u i))
  · intro b i t x
    exact hk b i t (u i) x
  · intro b i t
    apply he
    · simp [hits, show ∃ j, (u j).1 = (u i).1 ∨ (u j).2 = (u i).1 from ⟨i, Or.inl rfl⟩]
    · simp [hits, show ∃ j, (u j).1 = (u i).2 ∨ (u j).2 = (u i).2 from ⟨i, Or.inr rfl⟩]
  · intro b
    apply trace_mass
    · intro i s t h
      rw [hc b i s t h]
    · exact fun i t => hm b i t (u i)

abbrev Block (k : ℕ) := Fin (k/4)
abbrev Cut (k : ℕ) := Fin (k+1)

def base {k : ℕ} (j : Block k) : ℕ := k/4 + 2*j.val

def middle {k : ℕ} (j : Block k) : Cut k :=
  ⟨base j + 1, by unfold base; have := j.isLt; omega⟩

lemma middle_inj {k : ℕ} : Function.Injective (middle (k := k)) := by
  intro j j' h
  have hh := congrArg Fin.val h
  apply Fin.ext
  change base j + 1 = base j' + 1 at hh
  unfold base at hh
  omega

def block {k : ℕ} (x : Fin k) : Option (Block k) :=
  if h : k/4 ≤ x.val ∧ x.val < 3*(k/4) then
    some ⟨(x.val-k/4)/2, by omega⟩
  else none

lemma block_eq {k : ℕ} {x : Fin k} {j : Block k} :
    block x = some j ↔ x.val = base j ∨ x.val = base j + 1 := by
  unfold block
  split
  · rename_i h
    simp only [Option.some.injEq, Fin.ext_iff]
    unfold base
    omega
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    unfold base
    have := j.isLt
    omega

def move {k : ℕ} (b : Finset (Block k)) (x : Fin k) : Fin k :=
  (block x).elim x fun j =>
    if j ∈ b then
      if x.val = base j then ⟨base j + 1, by unfold base; have := j.isLt; omega⟩
      else ⟨base j, by unfold base; have := j.isLt; omega⟩
    else x

lemma move_none {k : ℕ} {b : Finset (Block k)} {x : Fin k} (h : block x = none) :
    move b x = x := by simp [move, h]

lemma move_some {k : ℕ} {b : Finset (Block k)} {x : Fin k} {j : Block k}
    (h : block x = some j) :
    (move b x).val = if j ∈ b then
      if x.val = base j then base j + 1 else base j
    else x.val := by
  simp only [move, h, Option.elim_some]
  by_cases hj : j ∈ b <;> by_cases hx : x.val = base j <;> simp [hj, hx]

lemma move_involutive {k : ℕ} (b : Finset (Block k)) : Function.Involutive (move b) := by
  intro x
  cases h : block x with
  | none => rw [move_none h, move_none h]
  | some j =>
    have hv := move_some (b := b) h
    have hx := block_eq.mp h
    have hm : block (move b x) = some j := by
      apply block_eq.mpr
      split at hv
      · split at hv <;> simp_all
      · omega
    apply Fin.ext
    rw [move_some hm, hv]
    by_cases hj : j ∈ b <;> rcases hx with hx | hx <;> simp [hj, hx]

def perm {k : ℕ} (b : Finset (Block k)) : Equiv.Perm (Fin k) :=
  (move_involutive b).toPerm _

lemma perm_injective {k : ℕ} : Function.Injective (perm (k := k)) := by
  intro b c h
  ext j
  let x : Fin k := ⟨base j, by unfold base; have := j.isLt; omega⟩
  have hb : block x = some j := block_eq.mpr (Or.inl rfl)
  have he : (move b x).val = (move c x).val := congrArg (fun p : Equiv.Perm (Fin k) =>
    (p x).val) h
  rw [move_some hb, move_some hb] at he
  change (if j ∈ b then (if base j = base j then base j + 1 else base j) else base j) =
    (if j ∈ c then (if base j = base j then base j + 1 else base j) else base j) at he
  by_cases h₁ : j ∈ b <;> by_cases h₂ : j ∈ c <;> simp_all

lemma move_lt {k : ℕ} {b : Finset (Block k)} {x : Fin k} {l : Cut k}
    (h : ∀ j, block x = some j → l ≠ middle j) :
    (move b x).val < l.val ↔ x.val < l.val := by
  cases hx : block x with
  | none => rw [move_none hx]
  | some j =>
    have hs : l.val ≠ base j + 1 := fun he => h j hx (Fin.ext he)
    have hv := block_eq.mp hx
    rw [move_some hx]
    by_cases hj : j ∈ b <;> rcases hv with hv | hv <;> simp [hj, hv] <;> omega

lemma move_lt_congr {k : ℕ} {b c : Finset (Block k)} {x : Fin k} {l : Cut k}
    (h : ∀ j, l = middle j → (j ∈ b ↔ j ∈ c)) :
    (move b x).val < l.val ↔ (move c x).val < l.val := by
  by_cases hn : ∀ j, block x = some j → l ≠ middle j
  · rw [move_lt hn, move_lt hn]
  · obtain ⟨j, hj⟩ := not_forall.mp hn
    obtain ⟨hx, hn'⟩ := not_imp.mp hj
    have hl := not_not.mp hn'
    rw [move_some hx, move_some hx]
    simp [h j hl]

def cutPrefix {k : ℕ} (p : Equiv.Perm (Fin k)) (l : Cut k) : Finset (Fin k) :=
  univ.filter fun x => (p x).val < l.val

lemma prefix_congr {k : ℕ} {b c : Finset (Block k)} {l : Cut k}
    (h : ∀ j, l = middle j → (j ∈ b ↔ j ∈ c)) :
    cutPrefix (perm b) l = cutPrefix (perm c) l := by
  ext x
  simp only [cutPrefix, mem_filter, mem_univ, true_and]
  exact move_lt_congr (b := b) (c := c) (x := x) h

abbrev Pin (k : ℕ) := Option (Fin k × Bool)

def pinFit {k : ℕ} (u : Pin k) (X : Finset (Fin k)) : Prop :=
  u.elim True (fun v => decide (v.1 ∈ X) = v.2)

noncomputable def validCuts {k : ℕ} (p : Equiv.Perm (Fin k)) (u : Pin k) : Finset (Cut k) :=
  univ.filter (fun l => pinFit u (cutPrefix p l))

def stable {k : ℕ} (u : Pin k) (l : Cut k) : Prop :=
  u.elim True (fun v => decide (v.1.val < l.val) = v.2 ∧
    ∀ j, block v.1 = some j → l ≠ middle j)

noncomputable def common {k : ℕ} (u : Pin k) : Finset (Cut k) :=
  univ.filter (stable u)

noncomputable def ordinary {k : ℕ} (u : Pin k) : Finset (Cut k) :=
  (common u).filter fun l => ∀ j : Block k, l ≠ middle j

lemma stable_iff_valid {k : ℕ} {b : Finset (Block k)} {u : Pin k} {l : Cut k}
    (h : ∀ v, u = some v → ∀ j, block v.1 = some j → l ≠ middle j) :
    l ∈ common u ↔ l ∈ validCuts (perm b) u := by
  cases u with
  | none =>
    constructor <;> intro hl <;> exact mem_filter.mpr ⟨mem_univ _, trivial⟩
  | some v =>
    have hv := h v rfl
    have hm := move_lt (b := b) hv
    simp only [common, validCuts, mem_filter, mem_univ, true_and, stable, pinFit,
      Option.elim_some, cutPrefix]
    rw [and_iff_left hv]
    change (decide (v.1.val < l.val) = v.2) ↔ (decide ((move b v.1).val < l.val) = v.2)
    rw [decide_eq_decide.mpr hm]

lemma common_subset {k : ℕ} (b : Finset (Block k)) (u : Pin k) :
    common u ⊆ validCuts (perm b) u := by
  intro l hl
  apply (stable_iff_valid (b := b) ?_).mp hl
  intro v hv
  subst u
  exact ((Finset.mem_filter.mp hl).2 : _ ∧ _).2

lemma exceptional {k : ℕ} {b : Finset (Block k)} {u : Pin k} {l : Cut k}
    (hl : l ∈ validCuts (perm b) u \ common u) :
    ∃ v j, u = some v ∧ block v.1 = some j ∧ l = middle j := by
  by_contra! hn
  obtain ⟨hv, hc⟩ := mem_sdiff.mp hl
  exact hc ((stable_iff_valid (b := b) (fun v hv j hj => hn v j hv hj)).mpr hv)

lemma ordinary_nonempty {k : ℕ} (u : Pin k) : (ordinary u).Nonempty := by
  have h₀ (j : Block k) : (0 : Cut k) ≠ middle j := by
    intro h
    have hh : 0 = base j + 1 := congrArg Fin.val h
    omega
  have hk (j : Block k) : (⟨k, by omega⟩ : Cut k) ≠ middle j := by
    intro h
    have hh : k = base j + 1 := congrArg Fin.val h
    have := j.isLt
    unfold base at hh
    omega
  cases u with
  | none => exact ⟨0, by simp [ordinary, common, stable, h₀]⟩
  | some v =>
    obtain ⟨x, s⟩ := v
    cases s
    · exact ⟨⟨0, by omega⟩, by simp [ordinary, common, stable, h₀]⟩
    · exact ⟨⟨k, by omega⟩, by simp [ordinary, common, stable, hk]⟩

lemma common_nonempty {k : ℕ} (u : Pin k) : (common u).Nonempty :=
  (ordinary_nonempty u).mono (filter_subset _ _)

lemma common_large {k : ℕ} (u : Pin k) (j : Block k)
    (h : middle j ∈ common u ∨ ∃ v, u = some v ∧ block v.1 = some j) :
    k/4 ≤ (common u).card := by
  let low : Block k ↪ Cut k :=
    ⟨fun i => ⟨i.val, by have := i.isLt; omega⟩, fun i j h => Fin.ext (congrArg (fun t : Cut k => t.val) h)⟩
  let high : Block k ↪ Cut k :=
    ⟨fun i => ⟨3*(k/4)+i.val, by have := i.isLt; omega⟩, by
      intro i j h
      have hh : 3*(k/4)+i.val = 3*(k/4)+j.val := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  have hn₀ (i z : Block k) : low i ≠ middle z := by
    intro h
    have hh : i.val = base z + 1 := congrArg Fin.val h
    have := i.isLt
    unfold base at hh
    omega
  have hn₁ (i z : Block k) : high i ≠ middle z := by
    intro h
    have hh : 3*(k/4)+i.val = base z + 1 := congrArg Fin.val h
    have := z.isLt
    unfold base at hh
    omega
  have cardLower (e : Block k ↪ Cut k) (he : ∀ i, e i ∈ common u) :
      k/4 ≤ (common u).card := by
    simpa using card_le_card (show (univ : Finset (Block k)).map e ⊆ common u by
      intro l hl
      obtain ⟨i, _, rfl⟩ := mem_map.mp hl
      exact he i)
  cases u with
  | none =>
    exact cardLower low (by intro i; simp [common, stable])
  | some v =>
    obtain ⟨x, s⟩ := v
    have hc (i : Block k) (h : decide (x.val < (middle i).val) = s) :
        if s then x.val < 3*(k/4) else k/4 ≤ x.val := by
      have hi := i.isLt
      change decide (x.val < base i+1) = s at h
      unfold base at h
      cases s
      · simp only [Bool.false_eq_true, ite_false, decide_eq_false_iff_not] at h ⊢
        omega
      · simp only [ite_true, decide_eq_true_eq] at h ⊢
        omega
    have hx : if s then x.val < 3*(k/4) else k/4 ≤ x.val := by
      rcases h with h | ⟨v, hv, hj⟩
      · exact hc j ((mem_filter.mp h).2 : _ ∧ _).1
      · have hv' : (x,s) = v := Option.some.inj hv
        subst v
        have hh : x.val = base j ∨ x.val = base j + 1 := block_eq.mp hj
        have := j.isLt
        unfold base at hh
        cases s <;> simp <;> omega
    cases s
    · apply cardLower low
      intro i
      have hi := i.isLt
      have hle : ¬ x.val < (low i).val := by
        change ¬ x.val < i.val
        simp at hx
        omega
      simp [common, stable, hle, hn₀]
    · apply cardLower high
      intro i
      have hlt : x.val < (high i).val := by
        change x.val < 3*(k/4)+i.val
        simp at hx
        omega
      simp [common, stable, hlt, hn₁]

noncomputable def uniform {X : Type*} [DecidableEq X] (S : Finset X) (x : X) : ℚ :=
  if x ∈ S then (S.card : ℚ)⁻¹ else 0

noncomputable def atom {X : Type*} [DecidableEq X] (y x : X) : ℚ :=
  if x = y then 1 else 0

lemma uniform_mass {X : Type*} [Fintype X] [DecidableEq X] {S : Finset X}
    (h : S.Nonempty) : ∑ x, uniform S x = 1 := by
  have hn : (S.card : ℚ) ≠ 0 := by exact_mod_cast h.card_ne_zero
  simp [uniform, hn]

lemma atom_mass {X : Type*} [Fintype X] [DecidableEq X] (y : X) :
    ∑ x, atom y x = 1 := by simp [atom]

lemma uniform_nonneg {X : Type*} [DecidableEq X] (S : Finset X) (x : X) :
    0 ≤ uniform S x := by unfold uniform; split <;> positivity

lemma atom_nonneg {X : Type*} [DecidableEq X] (y x : X) : 0 ≤ atom y x := by
  unfold atom
  split <;> positivity

noncomputable def extra {k : ℕ} (b : Finset (Block k)) (u : Pin k) : Finset (Cut k) :=
  validCuts (perm b) u \ common u

noncomputable def specialPart {k : ℕ} (S : Finset (Cut k)) : Finset (Cut k) :=
  S.filter fun l => ∃ j : Block k, l = middle j

lemma sum_special {k : ℕ} (S : Finset (Cut k)) (f : Cut k → ℚ) :
    (∑ j : Block k, if middle j ∈ S then f (middle j) else 0) =
      ∑ l ∈ specialPart S, f l := by
  let e : Block k ↪ Cut k := ⟨middle, middle_inj⟩
  rw [← Finset.sum_filter]
  change (∑ j ∈ (univ.filter fun j : Block k => middle j ∈ S), f (e j)) = _
  rw [← Finset.sum_map]
  congr 1
  ext l
  simp only [mem_map, mem_filter, mem_univ, true_and, specialPart]
  change (∃ j, middle j ∈ S ∧ middle j = l) ↔ l ∈ S ∧ ∃ j : Block k, l = middle j
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨hj, j, rfl⟩
  · rintro ⟨_, j, rfl⟩
    exact ⟨j, ‹_›, rfl⟩

lemma extra_special {k : ℕ} (b : Finset (Block k)) (u : Pin k) :
    specialPart (extra b u) = extra b u := by
  ext l
  simp only [specialPart, mem_filter, and_iff_left_iff_imp]
  intro hl
  obtain ⟨_, j, _, _, hj⟩ := exceptional hl
  exact ⟨j, hj⟩

lemma extra_card {k : ℕ} (b : Finset (Block k)) (u : Pin k) :
    (extra b u).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha l hl
  obtain ⟨v, j, hu, hj, rfl⟩ := exceptional ha
  obtain ⟨w, i, hw, hi, rfl⟩ := exceptional hl
  have hv : v = w := Option.some.inj (hu.symm.trans hw)
  subst w
  have hji : j = i := Option.some.inj (hj.symm.trans hi)
  rw [hji]

lemma split_card {k : ℕ} (u : Pin k) :
    (ordinary u).card + (specialPart (common u)).card = (common u).card := by
  simpa only [ordinary, specialPart, not_exists, ne_eq, add_comm] using
    (Finset.card_filter_add_card_filter_not (s := common u)
      (p := fun l => ∃ j : Block k, l = middle j))

noncomputable def alpha {k : ℕ} (u : Pin k) (j : Block k) : ℚ :=
  if middle j ∈ common u then (k/4 : ℕ) / ((common u).card : ℚ) else 0

noncomputable def beta {k : ℕ} (b : Finset (Block k)) (u : Pin k) (j : Block k) : ℚ :=
  if middle j ∈ extra b u then (k/4 : ℕ) / ((common u).card + 1 : ℚ) else 0

noncomputable def draw {k : ℕ} (u : Pin k) (j : Block k) (l : Cut k) : ℚ :=
  (1 - alpha u j) * uniform (ordinary u) l + alpha u j * atom (middle j) l

noncomputable def cutKernel {k : ℕ} (b : Finset (Block k)) (u : Pin k)
    (p : Block k × Block k) (l : Cut k) : ℚ :=
  (1 - beta b u p.1) * draw u p.2 l + beta b u p.1 * atom (middle p.1) l

lemma alpha_bounds {k : ℕ} (u : Pin k) (j : Block k) :
    0 ≤ alpha u j ∧ alpha u j ≤ 1 := by
  unfold alpha
  split
  · rename_i h
    have hh := common_large u j (Or.inl h)
    have hp : (0 : ℚ) < (common u).card := by exact_mod_cast (common_nonempty u).card_pos
    exact ⟨by positivity, (div_le_one hp).mpr (by exact_mod_cast hh)⟩
  · norm_num

lemma beta_bounds {k : ℕ} (b : Finset (Block k)) (u : Pin k) (j : Block k) :
    0 ≤ beta b u j ∧ beta b u j ≤ 1 := by
  unfold beta
  split
  · rename_i h
    obtain ⟨v, i, hu, hi, hj⟩ := exceptional h
    have he := middle_inj hj
    subst i
    have hh := common_large u j (Or.inr ⟨v, hu, hi⟩)
    have hc : ((k/4 : ℕ) : ℚ) ≤ (common u).card := by exact_mod_cast hh
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  · norm_num

lemma cutKernel_nonneg {k : ℕ} (b : Finset (Block k)) (u : Pin k)
    (p : Block k × Block k) (l : Cut k) : 0 ≤ cutKernel b u p l := by
  obtain ⟨ha, ha'⟩ := alpha_bounds u p.2
  obtain ⟨hb, hb'⟩ := beta_bounds b u p.1
  have ho := uniform_nonneg (ordinary u) l
  have h₁ := atom_nonneg (middle p.1) l
  have h₂ := atom_nonneg (middle p.2) l
  unfold cutKernel draw
  positivity

lemma cutKernel_mass {k : ℕ} (b : Finset (Block k)) (u : Pin k)
    (p : Block k × Block k) : ∑ l, cutKernel b u p l = 1 := by
  simp only [cutKernel, draw, Finset.sum_add_distrib, ← Finset.mul_sum,
    uniform_mass (ordinary_nonempty u), atom_mass, mul_one, sub_add_cancel]

lemma sum_draw {k : ℕ} (u : Pin k) (l : Cut k) :
    (∑ j, draw u j l) = ((k/4 : ℕ) : ℚ) * uniform (common u) l := by
  let d : ℚ := (k/4 : ℕ)
  let C := common u
  let O := ordinary u
  let S := specialPart C
  have hc : (C.card : ℚ) ≠ 0 := by exact_mod_cast (common_nonempty u).card_ne_zero
  have ho : (O.card : ℚ) ≠ 0 := by exact_mod_cast (ordinary_nonempty u).card_ne_zero
  have hcs : (O.card : ℚ) + S.card = C.card := by exact_mod_cast split_card u
  have ha : (∑ j, alpha u j) = S.card * (d / C.card) := by
    unfold alpha
    rw [sum_special C (fun _ => d / C.card)]
    simp [S, C, d, nsmul_eq_mul]
  have hs : (∑ j, alpha u j * atom (middle j) l) =
      (if l ∈ S then d / C.card else 0) := by
    have hp (j : Block k) : alpha u j * atom (middle j) l =
        if middle j ∈ C then d / C.card * atom (middle j) l else 0 := by
      by_cases h : middle j ∈ C <;> simp [alpha, d, C, h]
    simp only [hp]
    rw [sum_special C (fun x => d / C.card * atom x l)]
    simp only [atom, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
  simp only [draw, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ha, hs]
  change (d - ↑S.card * (d / ↑C.card)) * uniform O l +
      (if l ∈ S then d / ↑C.card else 0) = d * uniform C l
  by_cases hl : l ∈ C
  · by_cases hS : l ∈ S
    · have hO : l ∉ O := by
        simp only [S, O, specialPart, ordinary, mem_filter] at hS ⊢
        obtain ⟨j, hj⟩ := hS.2
        exact fun h => h.2 j hj
      simp [uniform, hS, hO, hl, div_eq_mul_inv]
    · have hO : l ∈ O := by
        apply mem_filter.mpr
        refine ⟨hl, ?_⟩
        intro j hj
        exact hS (mem_filter.mpr ⟨hl, j, hj⟩)
      simp only [uniform, hS, hO, hl, ite_true, ite_false, add_zero]
      field_simp
      linear_combination d * (-hcs)
  · have hS : l ∉ S := fun h => (mem_filter.mp h).1 |> hl
    have hO : l ∉ O := fun h => (mem_filter.mp h).1 |> hl
    simp [uniform, hl, hO, hS]

lemma sum_kernel {k : ℕ} (b : Finset (Block k)) (u : Pin k) (l : Cut k) :
    (∑ p : Block k × Block k, cutKernel b u p l) =
      (((k/4 : ℕ) : ℚ) * ((k/4 : ℕ) : ℚ)) * uniform (validCuts (perm b) u) l := by
  let d : ℚ := (k/4 : ℕ)
  let C := common u
  let E := extra b u
  let V := validCuts (perm b) u
  have hd (r : Block k) : (∑ s : Block k, cutKernel b u (r,s) l) =
      d * ((1 - beta b u r) * uniform C l + beta b u r * atom (middle r) l) := by
    simp only [cutKernel, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_draw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d, C]
    ring
  have hb : (∑ j, beta b u j) = E.card * (d / (C.card + 1)) := by
    unfold beta
    rw [sum_special E (fun _ => d / (C.card + 1)), show specialPart E = E from extra_special b u]
    simp [E, C, d, nsmul_eq_mul]
  have hs : (∑ j, beta b u j * atom (middle j) l) =
      (if l ∈ E then d / (C.card + 1) else 0) := by
    have hp (j : Block k) : beta b u j * atom (middle j) l =
        if middle j ∈ E then d / (C.card + 1) * atom (middle j) l else 0 := by
      by_cases h : middle j ∈ E <;> simp [beta, d, C, E, h]
    simp only [hp]
    rw [sum_special E (fun x => d / (C.card + 1) * atom x l),
      show specialPart E = E from extra_special b u]
    simp only [atom, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
  simp only [Fintype.sum_prod_type, hd, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, hb, hs]
  change d * ((d - ↑E.card * (d / (↑C.card + 1))) * uniform C l +
    (if l ∈ E then d / (↑C.card + 1) else 0)) = d * d * uniform V l
  rw [mul_assoc d d]
  congr 1
  have hsub : C ⊆ V := common_subset b u
  have he : E.card ≤ 1 := extra_card b u
  have hcard : E.card + C.card = V.card := by
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hC : (C.card : ℚ) ≠ 0 := by exact_mod_cast (common_nonempty u).card_ne_zero
  have hC1 : (C.card : ℚ) + 1 ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos E.card with h0 | h1
  · have hE : E = ∅ := Finset.card_eq_zero.mp h0
    have hV : V = C := by
      apply Subset.antisymm _ hsub
      intro x hx
      by_contra hn
      have hx' : x ∈ E := mem_sdiff.mpr ⟨hx, hn⟩
      simp [hE] at hx'
    simp [hE, hV]
  · have h1' : E.card = 1 := by omega
    have hV : (V.card : ℚ) = (C.card : ℚ) + 1 := by
      rw [h1', Nat.add_comm] at hcard
      exact_mod_cast hcard.symm
    by_cases hl : l ∈ C
    · have hle : l ∉ E := fun h => (mem_sdiff.mp h).2 hl
      have hlv := hsub hl
      simp [h1', hle, uniform, hl, hlv, hV]
      field_simp
      ring
    · by_cases hlv : l ∈ V
      · have hle : l ∈ E := mem_sdiff.mpr ⟨hlv, hl⟩
        simp [hle, uniform, hl, hlv, hV, div_eq_mul_inv]
      · have hle : l ∉ E := fun h => hlv (mem_sdiff.mp h).1
        simp [hle, uniform, hl, hlv]

noncomputable def observe {k : ℕ} (b : Finset (Block k)) (u : Pin k)
    (p : Block k × Block k) (X : Finset (Fin k)) : ℚ :=
  ∑ l, if cutPrefix (perm b) l = X then cutKernel b u p l else 0

lemma observe_nonneg {k : ℕ} (b : Finset (Block k)) (u : Pin k)
    (p : Block k × Block k) (X : Finset (Fin k)) : 0 ≤ observe b u p X := by
  unfold observe
  apply Finset.sum_nonneg
  intro l hl
  split
  · exact cutKernel_nonneg b u p l
  · rfl

lemma observe_mass {k : ℕ} (b : Finset (Block k)) (u : Pin k)
    (p : Block k × Block k) : ∑ X, observe b u p X = 1 := by
  unfold observe
  exact (cut_sum (cutKernel b u p) (cutPrefix (perm b))).trans (cutKernel_mass b u p)

lemma observe_congr {k : ℕ} {b c : Finset (Block k)} (u : Pin k) (p : Block k × Block k)
    (h₁ : p.1 ∈ b ↔ p.1 ∈ c) (h₂ : p.2 ∈ b ↔ p.2 ∈ c) :
    observe b u p = observe c u p := by
  have hp₁ : cutPrefix (perm b) (middle p.1) = cutPrefix (perm c) (middle p.1) := by
    apply prefix_congr
    intro j hj
    rwa [← middle_inj hj]
  have hb : beta b u p.1 = beta c u p.1 := by
    simp [beta, extra, validCuts, hp₁]
  funext X
  unfold observe
  apply Finset.sum_congr rfl
  intro l hl
  by_cases hp : cutPrefix (perm b) l = cutPrefix (perm c) l
  · simp [hp, cutKernel, hb]
  · have hn₁ : l ≠ middle p.1 := fun h => hp (h ▸ hp₁)
    have hn₂ : l ≠ middle p.2 := by
      intro h
      apply hp
      apply prefix_congr
      intro j hj
      rw [← middle_inj (h.symm.trans hj)]
      exact h₂
    have ho : l ∉ ordinary u := by
      intro ho
      apply hp
      apply prefix_congr
      intro j hj
      exact ((mem_filter.mp ho).2 j hj).elim
    simp [cutKernel, draw, uniform, atom, hn₁, hn₂, ho]

noncomputable def outProb {k : ℕ} (p : Equiv.Perm (Fin k)) (u : Pin k) (X : Finset (Fin k)) : ℚ :=
  (((validCuts p u).filter (fun l => cutPrefix p l = X)).card : ℚ) / ((validCuts p u).card : ℚ)

lemma observe_avg {k : ℕ} (hd : 0 < k/4) (b : Finset (Block k)) (u : Pin k)
    (X : Finset (Fin k)) :
    (∑ p, (Fintype.card (Block k × Block k) : ℚ)⁻¹ * observe b u p X) =
      outProb (perm b) u X := by
  let d : ℚ := (k/4 : ℕ)
  have hd' : d ≠ 0 := by
    dsimp [d]
    exact_mod_cast (Nat.ne_of_gt hd)
  let V := validCuts (perm b) u
  calc
    _ = ∑ l, if cutPrefix (perm b) l = X then uniform V l else 0 := by
      unfold observe
      simp only [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l hl
      by_cases h : cutPrefix (perm b) l = X
      · simp only [h, ite_true, ← Finset.mul_sum, sum_kernel,
          Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        change (d*d)⁻¹ * ((d*d) * uniform V l) = uniform V l
        rw [inv_mul_cancel_left₀ (mul_ne_zero hd' hd')]
      · simp [h]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp only [uniform, ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
      unfold outProb
      rw [div_eq_mul_inv]
      have hset : univ.filter (fun l => cutPrefix (perm b) l = X ∧ l ∈ V) =
          V.filter (fun l => cutPrefix (perm b) l = X) := by
        ext l
        simp [and_comm]
      rw [hset]

abbrev History (k n : ℕ) := Fin n → Finset (Fin k)
abbrev Policy (k n : ℕ) := Fin n → History k n → Pin k

noncomputable def recoveryScore {k n : ℕ} (f : Policy k n)
    (g : History k n → Equiv.Perm (Fin k)) (p : Equiv.Perm (Fin k)) : ℚ :=
  (univ.filter (fun t => g t = p)).sum (fun t => ∏ i, outProb p (f i t) (t i))

lemma plan_bound {k n : ℕ} (hd : 0 < k/4) (f : Policy k n)
    (g : History k n → Equiv.Perm (Fin k))
    (hf : ∀ (i : Fin n) (s t : History k n),
      (∀ j : Fin n, j < i → s j = t j) → f i s = f i t) :
    (∑ b : Finset (Block k), recoveryScore f g (perm b)) ≤
      ∑ u : Fin n → Block k × Block k,
        ((Fintype.card (Block k × Block k) : ℚ)⁻¹)^n * (2 : ℚ) ^ (hits u).card := by
  have hb := label_bound n (perm (k := k)) perm_injective g
    (fun b i t p => observe b (f i t) p)
    (fun b i t p x => observe_nonneg b (f i t) p x)
    (fun b i s t hs => by rw [hf i s t hs])
    (fun b i t p => observe_mass b (f i t) p)
    (fun b c i t p h₁ h₂ => observe_congr (f i t) p h₁ h₂)
  simp only [observe_avg hd] at hb
  simpa only [recoveryScore, Finset.sum_filter] using hb

lemma weighted_bound {k n m : ℕ} (hd : 0 < k/4) (ε : ℚ)
    (w : Fin m → ℚ) (f : Fin m → Policy k n)
    (g : Fin m → History k n → Equiv.Perm (Fin k))
    (hf : ∀ h, 0 ≤ w h ∧ ∀ (i : Fin n) (s t : History k n),
      (∀ j : Fin n, j < i → s j = t j) → f h i s = f h i t)
    (hw : ∑ h, w h = 1)
    (hs : ∀ π, 1-ε ≤ ∑ h, w h * recoveryScore (f h) (g h) π) :
    1-ε ≤ (1/2 : ℚ)^(k/4) * ∑ u : Fin n → Block k × Block k,
      ((Fintype.card (Block k × Block k) : ℚ)⁻¹)^n * (2 : ℚ) ^ (hits u).card := by
  let d := k/4
  let R := ∑ u : Fin n → Block k × Block k,
    ((Fintype.card (Block k × Block k) : ℚ)⁻¹)^n * (2 : ℚ) ^ (hits u).card
  have hb : (∑ _ : Finset (Block k), (1-ε)) ≤ R := calc
    _ ≤ ∑ b : Finset (Block k), ∑ h, w h * recoveryScore (f h) (g h) (perm b) :=
      Finset.sum_le_sum fun b _ => hs (perm b)
    _ = ∑ h, w h * ∑ b : Finset (Block k), recoveryScore (f h) (g h) (perm b) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ h, w h * R := Finset.sum_le_sum fun h _ =>
      mul_le_mul_of_nonneg_left (plan_bound hd (f h) (g h) (hf h).2) (hf h).1
    _ = R := by rw [← Finset.sum_mul, hw, one_mul]
  have hnorm : (1/2 : ℚ)^d * (∑ _ : Finset (Block k), (1-ε)) = 1-ε := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    change (1/2 : ℚ)^d * (2^d * (1-ε)) = _
    rw [← mul_assoc, ← mul_pow]
    norm_num
  rw [← hnorm]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

noncomputable def statedPrefix {k : ℕ} (π : Equiv.Perm (Fin k)) (l : Cut k) : Finset (Fin k) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ : Finset (Fin k)).filter (fun x => (π x).val < l.val)

noncomputable def statedFit {k : ℕ} (u : Pin k) (X : Finset (Fin k)) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  u.elim True (fun v => decide (v.1 ∈ X) = v.2)

noncomputable def statedValid {k : ℕ} (π : Equiv.Perm (Fin k)) (u : Pin k) : Finset (Cut k) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ : Finset (Cut k)).filter (fun l => statedFit u (statedPrefix π l))

noncomputable def statedProb {k : ℕ} (π : Equiv.Perm (Fin k)) (u : Pin k)
    (X : Finset (Fin k)) : ℚ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (((statedValid π u).filter (fun l => statedPrefix π l = X)).card : ℚ) /
    ((statedValid π u).card : ℚ)

noncomputable def statedScore {k n : ℕ} (f : Policy k n)
    (g : History k n → Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin k)) : ℚ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Finset.univ : Finset (History k n)).filter (fun t => g t = π)).sum
    (fun t => Finset.univ.prod (fun i => statedProb π (f i t) (t i)))

lemma statedPrefix_eq {k : ℕ} (π : Equiv.Perm (Fin k)) (l : Cut k) :
    statedPrefix π l = cutPrefix π l := by
  ext x
  simp only [statedPrefix, cutPrefix, mem_filter]

lemma statedFit_iff {k : ℕ} (u : Pin k) (X : Finset (Fin k)) :
    statedFit u X ↔ pinFit u X := by
  cases u with
  | none => rfl
  | some v =>
    obtain ⟨x,s⟩ := v
    cases s <;> simp [statedFit, pinFit]

lemma statedValid_eq {k : ℕ} (π : Equiv.Perm (Fin k)) (u : Pin k) :
    statedValid π u = validCuts π u := by
  ext l
  simp only [statedValid, validCuts, mem_filter, statedPrefix_eq, statedFit_iff]

lemma statedProb_eq {k : ℕ} (π : Equiv.Perm (Fin k)) (u : Pin k) (X : Finset (Fin k)) :
    statedProb π u X = outProb π u X := by
  unfold statedProb outProb
  apply congrArg₂ (fun a b : ℚ => a / b)
  · apply congrArg (fun S : Finset (Cut k) => (S.card : ℚ))
    ext l
    simp only [mem_filter, statedPrefix_eq, statedValid_eq]
  · exact congrArg (fun S : Finset (Cut k) => (S.card : ℚ)) (statedValid_eq π u)

lemma statedScore_eq {k n : ℕ} (f : Policy k n) (g : History k n → Equiv.Perm (Fin k))
    (π : Equiv.Perm (Fin k)) :
    statedScore f g π = recoveryScore f g π := by
  unfold statedScore recoveryScore
  apply Finset.sum_congr
  · ext t
    simp only [mem_filter, mem_univ, true_and]
  · intro t ht
    simp only [statedProb_eq]

private lemma moment_avoid (d n : ℕ) (hd : 0 < d) (s : Finset (Fin d)) :
    (∑ u : Fin n → Fin d × Fin d, ((Fintype.card (Fin d × Fin d) : ℚ)⁻¹)^n *
      (if ∀ j ∈ s, j ∉ hits u then 1 else 0)) =
    (1-(s.card : ℚ)/(d : ℚ))^(2*n) := by
  classical
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  let good : Fin d × Fin d → ℚ := fun p => if p.1 ∉ s ∧ p.2 ∉ s then 1 else 0
  have he (u : Fin n → Fin d × Fin d) :
      (if ∀ j ∈ s, j ∉ hits u then (1 : ℚ) else 0) = ∏ i, good (u i) := by
    have iff' : (∀ j ∈ s, j ∉ hits u) ↔ ∀ i, (u i).1 ∉ s ∧ (u i).2 ∉ s := by
      simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i
        exact ⟨fun h1 => h _ h1 ⟨i, Or.inl rfl⟩, fun h2 => h _ h2 ⟨i, Or.inr rfl⟩⟩
      · rintro h j hj ⟨i, hi | hi⟩
        · exact (h i).1 (hi ▸ hj)
        · exact (h i).2 (hi ▸ hj)
    simp only [iff']
    split_ifs with h
    · simp [good, h]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (show good (u i) = 0 from ite_eq_right hi)).symm
  simp_rw [he, ← Finset.mul_sum, ← Fintype.sum_pow good n]
  have hcount : (∑ p, good p) = ((d : ℚ) - s.card)^2 := by
    have hfilter : (univ.filter (fun j : Fin d => j ∉ s)) = sᶜ := by ext j; simp
    have hp (p : Fin d × Fin d) : good p =
        (if p.1 ∉ s then 1 else 0) * (if p.2 ∉ s then 1 else 0) := by
      by_cases h1 : p.1 ∈ s <;> by_cases h2 : p.2 ∈ s <;> simp [good,h1,h2]
    have hone : (∑ j : Fin d, if j ∉ s then (1 : ℚ) else 0) = (d : ℚ) - s.card := by
      rw [← Finset.sum_filter, hfilter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_compl, Fintype.card_fin]
      exact Nat.cast_sub (by simpa using s.card_le_univ)
    simp_rw [hp]
    rw [Fintype.sum_prod_type, ← hone, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
  rw [hcount]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hbase : (((d : ℚ) * d)⁻¹ * ((d : ℚ) - s.card)^2) =
      (1-(s.card : ℚ)/(d : ℚ))^2 := by field_simp [hdq]
  rw [← mul_pow, hbase, ← pow_mul]

lemma moment_bound (d n : ℕ) (hd : 2 ≤ d) (ε : ℚ)
    (h : 1-ε ≤ (1/2 : ℚ)^d * ∑ u : Fin n → Fin d × Fin d,
      ((Fintype.card (Fin d × Fin d) : ℚ)⁻¹)^n * (2 : ℚ)^(hits u).card) :
    (1-2*ε)*((d : ℚ)*(1-1/(d : ℚ))^(2*n)) ≤ 2*ε := by
  classical
  let U := Fin n → Fin d × Fin d
  let a := ((Fintype.card (Fin d × Fin d) : ℚ)⁻¹)^n
  let I (j : Fin d) (u : U) : ℚ := if j ∉ hits u then 1 else 0
  let Z (u : U) := ∑ j, I j u
  let B (u : U) : ℚ := if (hits u).card < d then 1 else 0
  let p := (1-1/(d : ℚ))^(2*n)
  let m := (d : ℚ)*p
  have hd' : 0 < d := by omega
  have hdq : (2 : ℚ) ≤ d := by exact_mod_cast hd
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : (0 : ℚ) ≤ 1-2/(d : ℚ) := by
    apply sub_nonneg.mpr
    exact (div_le_one (by positivity)).mpr hdq
  have hp : 0 ≤ p := pow_nonneg (sub_nonneg.mpr ((div_le_one (by positivity : (0:ℚ)<d)).mpr
    (by linarith : (1:ℚ) ≤ d))) _
  have hm : 0 ≤ m := mul_nonneg (by positivity) hp
  have mass : (∑ _u : U, a) = 1 := by
    simpa only [Finset.notMem_empty, false_implies, implies_true, ite_true, mul_one,
      Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, one_pow] using moment_avoid d n hd' ∅
  have single (j : Fin d) : (∑ u, a * I j u) = p := by
    simpa only [Finset.mem_singleton, forall_eq, Finset.card_singleton, Nat.cast_one, I,p] using
      moment_avoid d n hd' {j}
  have first : (∑ u, a * Z u) = m := by
    simp only [Z,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [single,m]
  have pair (j k : Fin d) : (∑ u, a * (I j u * I k u)) ≤
      (if j = k then p else 0) + p^2 := by
    by_cases e : j = k
    · subst k
      have idemp (u : U) : I j u * I j u = I j u := by dsimp [I]; split <;> norm_num
      simp only [idemp, single, ite_true]
      linarith [sq_nonneg p]
    · have fac (u : U) : I j u * I k u =
          (if ∀ l ∈ ({j,k} : Finset (Fin d)), l ∉ hits u then 1 else 0) := by
        by_cases hj : j ∈ hits u <;> by_cases hk : k ∈ hits u <;> simp [I,hj,hk]
      simp only [fac, ite_eq_right e, zero_add]
      rw [moment_avoid d n hd']
      simp only [Finset.card_insert_of_notMem (by simpa using e : j ∉ ({k} : Finset _)),
        Finset.card_singleton, Nat.cast_add, Nat.cast_one]
      have hbase : 1-(1+1)/(d : ℚ) ≤ (1-1/(d : ℚ))^2 := by
        rw [add_div]
        nlinarith [sq_nonneg (1/(d : ℚ))]
      calc
        _ ≤ ((1-1/(d : ℚ))^2)^(2*n) :=
          pow_le_pow_left₀ (by norm_num at hb ⊢; exact hb) hbase _
        _ = _ := by dsimp [p]; rw [← pow_mul, ← pow_mul, Nat.mul_comm 2]
  have second : (∑ u, a * (Z u)^2) ≤ m + m^2 := by
    simp only [Z,pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (univ : Finset U))]
    calc
      _ ≤ ∑ j : Fin d, ∑ k : Fin d, ((if j = k then p else 0) + p^2) := by
        exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
          simpa only [mul_comm (I j _) (I k _)] using pair j k
      _ = _ := by simp [Finset.sum_add_distrib,m]; ring
  have failure : (∑ u, a * B u) ≤ 2*ε := by
    have point (u : U) :
        (1/2 : ℚ)^d * 2^(hits u).card + B u/2 ≤ 1 := by
      have hc : (hits u).card ≤ d := by simpa using (hits u).card_le_univ
      have hex : (1/2 : ℚ)^d * 2^(hits u).card = (1/2 : ℚ)^(d-(hits u).card) := by
        conv_lhs => lhs; rw [← Nat.sub_add_cancel hc, pow_add]
        rw [mul_assoc, ← mul_pow]; norm_num
      rw [hex]
      by_cases hh : (hits u).card < d
      · have hpow : (1/2 : ℚ)^(d-(hits u).card) ≤ (1/2 : ℚ)^1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        norm_num [B,hh] at hpow ⊢
        linarith
      · have hh' : (hits u).card = d := by omega
        simp [B,hh']
    have hh := Finset.sum_le_sum (s := (univ : Finset U))
      (fun u _ => mul_le_mul_of_nonneg_left (point u) ha)
    simp only [mul_one, mass, mul_add, Finset.sum_add_distrib, mul_div_assoc',
      mul_left_comm a ((1/2 : ℚ)^d)] at hh
    rw [← Finset.mul_sum, show (∑ u, a * B u / 2) = (∑ u, a * B u)/2 by
      simp only [div_eq_mul_inv, Finset.sum_mul]] at hh
    change 1-ε ≤ (1/2 : ℚ)^d * ∑ u : U, a * 2^(hits u).card at h
    linarith
  have point (u : U) : 2*(1+m)*Z u ≤ (Z u)^2 + (1+m)^2 * B u := by
    by_cases h' : (hits u).card < d
    · simp only [B,ite_eq_left h',mul_one]
      nlinarith [sq_nonneg (Z u - (1+m))]
    · have he : hits u = univ := by
        apply Finset.eq_univ_of_card
        simp only [Fintype.card_fin]
        have hc : (hits u).card ≤ d := by simpa using (hits u).card_le_univ
        omega
      simp [Z,I,B,he]
  have hh := Finset.sum_le_sum (s := (univ : Finset U))
    (fun u _ => mul_le_mul_of_nonneg_left (point u) ha)
  simp only [mul_add a, Finset.sum_add_distrib, mul_left_comm a (2*(1+m)),
    mul_left_comm a ((1+m)^2)] at hh
  rw [← Finset.mul_sum, first, ← Finset.mul_sum (a := (1+m)^2)] at hh
  have hh' := mul_le_mul_of_nonneg_left failure (sq_nonneg (1+m))
  have hfinal : (1+m) * m ≤ (1+m) * (2*ε*(1+m)) := by linarith only [hh,hh',second]
  have hcancel := (mul_le_mul_iff_right₀ (by linarith : 0 < 1+m)).mp hfinal
  change (1-2*ε)*m ≤ 2*ε
  linarith

private lemma passive_card {k : ℕ} (p : Equiv.Perm (Fin k)) (l : Cut k) :
    (statedPrefix p l).card = l.val := by
  classical
  rw [← Fintype.card_fin l.val, ← Finset.card_univ]
  apply card_bij (s := statedPrefix p l) (t := univ) (fun x hx =>
    (⟨(p x).val, (Finset.mem_filter.mp (show x ∈ univ.filter (fun x => (p x).val < l.val)
      from by simpa only [statedPrefix, mem_filter] using hx)).2⟩ : Fin l.val))
  · simp
  · intro x hx y hy e
    exact p.injective (Fin.ext (congrArg (fun v : Fin l.val => v.val) e))
  · intro y _
    let z : Fin k := ⟨y.val, by have := y.isLt; have := l.isLt; omega⟩
    refine ⟨p.symm z, ?_, ?_⟩
    · simp only [statedPrefix, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
      exact y.isLt
    · simp [z]

private def passiveCut {k : ℕ} (j : Fin (k-1)) : Cut k :=
  ⟨j.val+1, by have := j.isLt; omega⟩

private lemma passive_identify {k n : ℕ} (p q : Equiv.Perm (Fin k)) (l m : Fin n → Cut k)
    (he : ∀ i, statedPrefix p (l i) = statedPrefix q (m i))
    (hh : ∀ j : Fin (k-1), ∃ i, l i = passiveCut j) : p = q := by
  have hcut (i) : l i = m i := Fin.ext (by simpa only [passive_card] using congrArg Finset.card (he i))
  have cmp (x : Fin k) (j : Fin (k-1)) :
      (p x).val < j.val+1 ↔ (q x).val < j.val+1 := by
    obtain ⟨i, hi⟩ := hh j
    have e := he i
    rw [← hcut, hi] at e
    simpa [statedPrefix, passiveCut] using (show x ∈ statedPrefix p (passiveCut j) ↔
        x ∈ statedPrefix q (passiveCut j) from e ▸ Iff.rfl)
  ext x
  rcases lt_trichotomy (p x).val (q x).val with h | h | h
  · have := cmp x ⟨(p x).val, by have := (q x).isLt; omega⟩
    simp only at this
    omega
  · exact h
  · have := cmp x ⟨(q x).val, by have := (p x).isLt; omega⟩
    simp only at this
    omega

private lemma passive_score {k n : ℕ} (p : Equiv.Perm (Fin k))
    (g : History k n → Equiv.Perm (Fin k)) :
    statedScore (fun _ _ => none) g p = ∑ l : Fin n → Cut k,
      if g (fun i => statedPrefix p (l i)) = p then ((k : ℚ)+1)⁻¹ ^ n else 0 := by
  classical
  let c : ℚ := ((k : ℚ)+1)⁻¹
  have hp (X : Finset (Fin k)) : statedProb p none X =
      ∑ l, if statedPrefix p l = X then c else 0 := by
    have hv : statedValid p none = univ := by
      apply Finset.ext
      intro l
      exact ⟨fun _ => mem_univ _, fun _ => Finset.mem_filter.mpr ⟨mem_univ _, trivial⟩⟩
    unfold statedProb
    rw [hv, ← Finset.sum_filter]
    simp [c, div_eq_mul_inv]
    left
    congr 1
    ext
    simp only [mem_filter]
  unfold statedScore
  simp_rw [hp, Fintype.prod_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro l _
  simp_rw [Finset.prod_ite_zero]
  simp only [mem_univ, forall_true_left, prod_const, card_univ, Fintype.card_fin]
  have he (t : History k n) : (∀ i, statedPrefix p (l i) = t i) ↔
      (fun i => statedPrefix p (l i)) = t := ⟨funext, fun e i => congrFun e i⟩
  simp_rw [he]
  rw [Finset.sum_ite_eq]
  simp [c]

lemma passive_bound {k n : ℕ} (hk : 8 ≤ k) (ε : ℚ)
    (h : ((k-1 : ℕ) : ℚ) * ((k : ℚ)/((k : ℚ)+1))^n ≤ ε) :
    ∃ g : History k n → Equiv.Perm (Fin k), ∀ π,
      1-ε ≤ statedScore (fun _ _ => none) g π := by
  classical
  let fits (t : History k n) (p : Equiv.Perm (Fin k)) :=
    ∃ l : Fin n → Cut k, ∀ i, statedPrefix p (l i) = t i
  let g (t : History k n) : Equiv.Perm (Fin k) :=
    if e : ∃ p, fits t p then e.choose else Equiv.refl _
  refine ⟨g, fun p => ?_⟩
  let obs (l : Fin n → Cut k) : History k n := fun i => statedPrefix p (l i)
  let c : ℚ := ((k : ℚ)+1)⁻¹
  have hc : 0 ≤ c^n := by dsimp [c]; positivity
  have good (l : Fin n → Cut k) (hl : ∀ j : Fin (k-1), ∃ i, l i = passiveCut j) :
      g (obs l) = p := by
    have e : ∃ q, fits (obs l) q := ⟨p, l, fun _ => rfl⟩
    obtain ⟨m, hm⟩ := e.choose_spec
    simp only [g, dite_eq_left e]
    exact (passive_identify p _ l m (fun i => (hm i).symm) hl).symm
  let miss (l : Fin n → Cut k) (j : Fin (k-1)) : ℚ :=
    if ∀ i, l i ≠ passiveCut j then c^n else 0
  have one (l : Fin n → Cut k) : c^n ≤
      (if g (obs l) = p then c^n else 0) + ∑ j, miss l j := by
    have hn (j : Fin (k-1)) : 0 ≤ miss l j := by dsimp [miss]; split <;> simp [hc]
    by_cases e : g (obs l) = p
    · simp only [e, ite_true, le_add_iff_nonneg_right]
      exact sum_nonneg (fun j _ => hn j)
    · simp only [e, ite_false, zero_add]
      have z := mt (good l) e
      push Not at z
      obtain ⟨j, hj⟩ := z
      simpa [miss, hj] using single_le_sum (fun a (_ : a ∈ univ) => hn a) (mem_univ j)
  have missingMass (j : Fin (k-1)) : (∑ l, miss l j) = ((k : ℚ)/((k : ℚ)+1))^n := by
    have row : (∑ x : Cut k, if x ≠ passiveCut j then c else 0) =
        (k : ℚ)/((k : ℚ)+1) := by
      rw [← Finset.sum_filter]
      have ef : univ.filter (fun x => x ≠ passiveCut j) = univ.erase (passiveCut j) := by
        ext x; simp
      rw [ef]
      simp [card_erase_of_mem, c, div_eq_mul_inv]
    calc
      _ = ∑ l : Fin n → Cut k, ∏ i, if l i ≠ passiveCut j then c else 0 := by
        apply sum_congr rfl
        intro l _
        simp only [miss, Finset.prod_ite_zero, mem_univ, forall_true_left, prod_const,
          card_univ, Fintype.card_fin]
      _ = _ := by
        rw [← Fintype.prod_sum (fun (_ : Fin n) (x : Cut k) => if x ≠ passiveCut j then c else 0)]
        simp only [row, prod_const, card_univ, Fintype.card_fin]
  have tot : (∑ _ : Fin n → Cut k, c^n) = 1 := by
    simp [c, Fintype.card_pi]
    exact mul_inv_cancel₀ (by positivity)
  have hsum := Finset.sum_le_sum (fun l (_ : l ∈ univ) => one l)
  rw [tot, sum_add_distrib, Finset.sum_comm (f := miss)] at hsum
  simp only [missingMass, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [passive_score]
  change 1 - ε ≤ ∑ l, if g (obs l) = p then c^n else 0
  linarith

end PEqualNP.Outside.L_lib_2002

open PEqualNP.Outside.L_lib_2002 in
set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_lib_2002 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k n : Nat, 8 ≤ k →
let V := Fin k
let Order := Equiv.Perm V
let A := Finset V
let Cut := Fin (k+1)
let pref := fun (π : Order) (l : Cut) => (Finset.univ : A).filter (fun x => (π x).val < l.val)
let Pin := Option (V × Bool)
let fits := fun (u : Pin) (X : A) => u.elim True (fun v => decide (v.1 ∈ X) = v.2)
let valid := fun h u => (Finset.univ : Finset Cut).filter (fun l => fits u (pref h l))
let P := fun h u (X : A) =>
  (((valid h u).filter (fun l => pref h l = X)).card : ℚ) / ((valid h u).card : ℚ)
let Trace := Fin n → A
let Plan := Fin n → Trace → Pin
let causal := fun (f : Plan) => ∀ (i : Fin n) (s t : Trace),
  (∀ j : Fin n, j < i → s j = t j) → f i s = f i t
let score := fun (f : Plan) (g : Trace → Order) (π : Order) =>
  ((Finset.univ : Finset Trace).filter (fun t => g t = π)).sum
    (fun t => Finset.univ.prod (fun i => P π (f i t) (t i)))
∀ ε : ℚ, 0 ≤ ε → ε < 1/2 →
let adaptive := ∃ (m : Nat) (w : Fin m → ℚ) (f : Fin m → Plan) (g : Fin m → Trace → Order),
  (∀ h, 0 ≤ w h ∧ causal (f h)) ∧ Finset.univ.sum w = 1 ∧
  ∀ π, 1-ε ≤ Finset.univ.sum (fun h => w h * score (f h) (g h) π)
let passive := ∃ g, ∀ π, 1-ε ≤ score (fun _ _ => none) g π
let d := k/4
let μ := (d : ℚ) * (1-1/(d : ℚ))^(2*n)
(adaptive → (1-2*ε)*μ ≤ 2*ε) ∧
(((k-1 : Nat) : ℚ) * ((k : ℚ)/((k : ℚ)+1))^n ≤ ε → passive)) := by
  classical
  intro k n hk
  dsimp only
  intro ε _ _
  constructor
  · rintro ⟨m, w, f, g, hf, hw, hs⟩
    apply moment_bound (k/4) n (by omega) ε
    apply weighted_bound (by omega) ε w f g hf hw
    have hs' : ∀ π, 1-ε ≤ Finset.univ.sum (fun h => w h * statedScore (f h) (g h) π) := hs
    simpa only [statedScore_eq] using hs'
  · exact passive_bound hk ε
