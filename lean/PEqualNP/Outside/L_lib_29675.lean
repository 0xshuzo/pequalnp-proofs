import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Finset.Nat

namespace PEqualNP.Outside.L_lib_29675

abbrev Cl := Finset (ℕ × Bool)

def ringGraph (k m : ℕ) : List (List ℕ) :=
  (List.range (k * m)).map fun (v : ℕ) =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else []) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else []))

def clsList (N : List (List ℕ)) (s t : ℕ) : List Cl :=
  ([{(s, true)}, {(t, false)}] : List Cl) ++
    (List.range N.length).map (fun w =>
      (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Cl)) ++
    (List.range N.length).map (fun w =>
      (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Cl))

def tail (k m : ℕ) (i : Fin (k * m)) : Finset ℕ :=
  ((ringGraph k m).getD i.val []).toFinset

def supp (k m : ℕ) (i : Fin (k * m)) : Finset ℕ :=
  insert i.val (tail k m i)

def units (t : ℕ) (a : ℕ → Bool) : Prop := a 0 = true ∧ a t = false

def rowOK (k m : ℕ) (a : ℕ → Bool) (i : Fin (k * m)) : Prop :=
  ∃ y ∈ tail k m i, a y = a i.val

def models (k m t : ℕ) (a : ℕ → Bool) (S : Finset (Fin (k * m))) : Prop :=
  units t a ∧ ∀ i ∈ S, rowOK k m a i

def satCl (a : ℕ → Bool) (C : Cl) : Prop :=
  ∃ p ∈ C, a p.1 = p.2

def entails (k m t : ℕ) (S : Finset (Fin (k * m))) (C : Cl) : Prop :=
  ∀ a, models k m t a S → satCl a C

def small (k m t s0 : ℕ) (C : Cl) : Prop :=
  ∃ S : Finset (Fin (k * m)), S.card ≤ s0 ∧ entails k m t S C

lemma ringGraph_length (k m : ℕ) : (ringGraph k m).length = k * m := by
  simp [ringGraph]

private lemma sub_div_self {m : ℕ} (a : ℕ) (hm : 0 < m) (hle : m ≤ a) : (a - m) / m = a / m - 1 := by
  have h := Nat.add_div_right (a - m) hm
  rw [Nat.sub_add_cancel hle] at h; rw [h]; exact (Nat.add_sub_cancel _ 1).symm

lemma div_lt_of_fin {k m : ℕ} (i : Fin (k * m)) : i.val / m < k :=
  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm k m))

lemma mem_tail_iff (k m : ℕ) (i : Fin (k * m)) (y : ℕ) :
    y ∈ tail k m i ↔
      y = (i.val / m) * m + (i.val % m + 1) % m ∨
      ((i.val % m) % 2 = 0 ∧ i.val / m + 1 < k ∧ y = i.val + m) ∨
      ((i.val % m) % 2 = 1 ∧ 1 ≤ i.val / m ∧ y = i.val - m) := by
  unfold tail ringGraph
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
  simp only [Option.map_some, Option.getD_some, List.mem_toFinset, List.mem_cons, List.mem_append]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · split_ifs at h with hc
      · simp only [List.mem_singleton] at h; exact Or.inr (Or.inl ⟨hc.1, hc.2, h⟩)
      · simp at h
    · split_ifs at h with hc
      · simp only [List.mem_singleton] at h; exact Or.inr (Or.inr ⟨hc.1, hc.2, h⟩)
      · simp at h
  · rintro (h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · right; left; rw [if_pos ⟨h1, h2⟩]; simp [h3]
    · right; right; rw [if_pos ⟨h1, h2⟩]; simp [h3]

lemma tail_nonempty (k m : ℕ) (i : Fin (k * m)) : (tail k m i).Nonempty :=
  ⟨(i.val / m) * m + (i.val % m + 1) % m, (mem_tail_iff k m i _).mpr (Or.inl rfl)⟩

lemma mem_tail_lt (k m : ℕ) (hm : 0 < m) (i : Fin (k * m)) {y : ℕ} (hy : y ∈ tail k m i) :
    y < k * m := by
  have hi := i.isLt
  have hdiv : i.val / m < k := div_lt_of_fin i
  have hmod : i.val % m < m := Nat.mod_lt _ hm
  have hdiv_mul : i.val / m * m + i.val % m = i.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i.val m
  rcases (mem_tail_iff k m i y).mp hy with rfl | ⟨_, h2, rfl⟩ | ⟨_, h2, rfl⟩
  · have h1 : (i.val % m + 1) % m < m := Nat.mod_lt _ hm
    have h2 : (i.val / m + 1) * m ≤ k * m := Nat.mul_le_mul_right m hdiv
    nlinarith
  · have h3 : (i.val / m + 1) * m + i.val % m = i.val + m := by linarith
    have h4 : (i.val / m + 2) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
    nlinarith
  · omega

/-! ## Part 1: Resolution Width Engine (Consequence, Peel, Repair, Compress) -/

theorem consequence (k m t : ℕ) (S T : Finset (Fin (k * m))) (A B : Cl) (x : ℕ)
    (ha : entails k m t S A) (hb : entails k m t T B) :
    entails k m t (S ∪ T) (A.erase (x, true) ∪ B.erase (x, false)) := by
  intro a h
  have l := ha a ⟨h.1, fun i hi => h.2 i (Finset.mem_union_left _ hi)⟩
  have r := hb a ⟨h.1, fun i hi => h.2 i (Finset.mem_union_right _ hi)⟩
  cases hx : a x with
  | false =>
    obtain ⟨p, hp, he⟩ := l
    exact ⟨p, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by rintro rfl; simp_all, hp⟩), he⟩
  | true =>
    obtain ⟨p, hp, he⟩ := r
    exact ⟨p, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by rintro rfl; simp_all, hp⟩), he⟩

theorem peelRows {ι V : Type*} [DecidableEq ι] [DecidableEq V]
    (S : Finset ι) (N : ι → Finset V) (P : Finset V)
    (hne : S.Nonempty) (hs : S.card ≤ (S.biUnion N \ P).card) :
    ∃ T : Finset ι, T.Nonempty ∧ T ⊆ S ∧ ∃ f : T → V,
      Function.Injective f ∧ ∀ i : T, f i ∈ N i ∧ f i ∉ P ∧
        ∀ j ∈ S \ T, f i ∉ N j := by
  classical
  let U (A : Finset ι) := A.biUnion N \ P
  let deficit (A : Finset ι) : ℤ := (A.card : ℤ) - ((U A).card : ℤ)
  let proper := S.powerset.filter (· ≠ S)
  have he : ∅ ∈ proper := by simp [proper, hne.ne_empty.symm]
  obtain ⟨A, ha, hmax⟩ := proper.exists_max_image deficit ⟨∅, he⟩
  obtain ⟨haS', hne'⟩ := Finset.mem_filter.mp ha
  have haS := Finset.mem_powerset.mp haS'
  have hmax' (B : Finset ι) (hB : B ⊆ S) : deficit B ≤ deficit A := by
    by_cases e : B = S
    · subst B
      have h0 := hmax ∅ he
      have : deficit ∅ = 0 := by simp [deficit, U]
      have : deficit S ≤ 0 := by dsimp [deficit, U]; omega
      omega
    · exact hmax B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB, e⟩)
  let T := S \ A
  have ht : T.Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    exact fun h => hne' (Finset.Subset.antisymm haS h)
  let Q (i : T) := (N i \ P) \ U A
  have hall (X : Finset T) : X.card ≤ (X.biUnion Q).card := by
    let B := X.image Subtype.val
    have hb : B ⊆ T := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact j.property
    have hdisj : Disjoint A B :=
      Finset.disjoint_left.mpr fun _ hi h => (Finset.mem_sdiff.mp (hb h)).2 hi
    have hsB : A ∪ B ⊆ S :=
      Finset.union_subset haS (fun _ h => (Finset.mem_sdiff.mp (hb h)).1)
    have hr := hmax' (A ∪ B) hsB
    have hc := Finset.card_union_of_disjoint hdisj
    have hcb : B.card = X.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hu : U A ⊆ U (A ∪ B) := by
      intro v hv
      obtain ⟨hh, hp⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.mp hh
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_union_left _ hj, hv⟩, hp⟩
    have hdiff : U (A ∪ B) \ U A = X.biUnion Q := by
      ext v
      simp only [U, Q, B, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image]
      aesop
    have hadd := Finset.card_sdiff_add_card_eq_card hu
    rw [hdiff] at hadd
    dsimp only [deficit] at hr
    omega
  obtain ⟨f, hf, hq⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' Q).mp hall
  refine ⟨T, ht, Finset.sdiff_subset, f, hf, ?_⟩
  intro i
  obtain ⟨hp, ha⟩ := Finset.mem_sdiff.mp (hq i)
  obtain ⟨hn, hp⟩ := Finset.mem_sdiff.mp hp
  refine ⟨hn, hp, ?_⟩
  intro j hj hv
  have hjA : j ∈ A := by
    obtain ⟨hjS, hjt⟩ := Finset.mem_sdiff.mp hj
    by_contra h
    exact hjt (Finset.mem_sdiff.mpr ⟨hjS, h⟩)
  exact ha (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j, hjA, hv⟩, hp⟩)

theorem repair {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (head : ι → ℕ) (tl : ι → Finset ℕ)
    (nonempty : ∀ i ∈ T, (tl i).Nonempty)
    (f : T → ℕ) (inj : Function.Injective f)
    (incident : ∀ i : T, f i ∈ insert (head i) (tl i)) (a : ℕ → Bool) :
    ∃ b : ℕ → Bool, (∀ x, x ∉ Set.range f → b x = a x) ∧
      ∀ i ∈ T, ∃ y ∈ tl i, b y = b (head i) := by
  classical
  let neighbor (i : T) := (nonempty i i.property).choose
  let dest (i : T) := if f i = head i then neighbor i else head i
  let step (x : ℕ) := if h : x ∈ Set.range f then dest h.choose else x
  have atMate (i : T) : step (f i) = dest i := by
    have h : f i ∈ Set.range f := ⟨i, rfl⟩
    simp only [step, dite_eq_left h]
    rw [inj h.choose_spec]
  let good (x : ℕ) := ∃ n : ℕ, step^[n] x ∉ Set.range f ∧ a (step^[n] x) = true
  let b (x : ℕ) := decide (good x)
  refine ⟨b, ?_, ?_⟩
  · intro x hx
    have eqstep : step x = x := dite_eq_right hx
    have eqiter (n : ℕ) : step^[n] x = x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, eqstep]
    simp only [b, good]
    cases hax : a x with
    | false =>
      simp only [decide_eq_false_iff_not]
      rintro ⟨n, _, h⟩; rw [eqiter n] at h; simp [hax] at h
    | true =>
      simp only [decide_eq_true_eq]
      exact ⟨0, hx, hax⟩
  · have same (i : T) : b (f i) = b (dest i) := by
      have hiff : good (f i) ↔ good (dest i) := by
        constructor
        · rintro ⟨n, hn, ha⟩
          cases n with
          | zero => exact (hn ⟨i, rfl⟩).elim
          | succ n =>
            rw [Function.iterate_succ_apply, atMate i] at hn ha
            exact ⟨n, hn, ha⟩
        · rintro ⟨n, hn, ha⟩
          refine ⟨n + 1, ?_, ?_⟩ <;> rwa [Function.iterate_succ_apply, atMate i]
      simp [b, hiff]
    intro row hr
    let i : T := ⟨row, hr⟩
    rcases eq_or_ne (f i) (head i) with h | h
    · refine ⟨neighbor i, (nonempty i i.property).choose_spec, ?_⟩
      simpa only [dest, ite_eq_left h, h] using (same i).symm
    · refine ⟨f i, (Finset.mem_insert.mp (incident i)).resolve_left h, ?_⟩
      simpa only [dest, ite_eq_right h] using same i

def HallBound (k m t w s0 : ℕ) : Prop :=
  ∀ S : Finset (Fin (k * m)), s0 + 1 ≤ S.card → S.card ≤ 2 * s0 →
    S.card + w ≤ (S.biUnion (supp k m) \ {0, t}).card

theorem compress (k m t w s0 : ℕ) (hall : HallBound k m t w s0)
    (S : Finset (Fin (k * m))) (C : Cl) (hwidth : C.card ≤ w) (hsize : S.card ≤ 2 * s0)
    (h : entails k m t S C) : small k m t s0 C := by
  classical
  let pool := S.powerset.filter (fun T => entails k m t T C)
  have hS : S ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, h⟩
  obtain ⟨U, hU, hmin⟩ := Finset.exists_min_image pool Finset.card ⟨S, hS⟩
  have hu := (Finset.mem_filter.mp hU).2
  have sub : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  by_cases sz : U.card ≤ s0
  · exact ⟨U, sz, hu⟩
  have ne : U.Nonempty := Finset.card_pos.mp (by omega)
  let V := C.image Prod.fst
  let P : Finset ℕ := {0, t} ∪ V
  have hb := hall U (by omega) ((Finset.card_le_card sub).trans hsize)
  have hv : V.card ≤ w := Finset.card_image_le.trans hwidth
  have bound : U.card ≤ (U.biUnion (supp k m) \ P).card := by
    have eqn : U.biUnion (supp k m) \ P = (U.biUnion (supp k m) \ {0, t}) \ V := by
      ext; simp [P]; tauto
    rw [eqn]
    have := Finset.le_card_sdiff V (U.biUnion (supp k m) \ {0, t})
    omega
  obtain ⟨T, ht, htU, f, hf, hmate⟩ := peelRows U (supp k m) P ne bound
  have keep : entails k m t (U \ T) C := by
    intro a ha
    obtain ⟨b, hfix, hgood⟩ := repair T (fun i : Fin (k * m) => i.val) (tail k m)
      (fun i _ => tail_nonempty k m i) f hf (fun i => (hmate i).1) a
    have fixed (x : ℕ) (hx : x ∈ P) : b x = a x := hfix _ (by
      rintro ⟨i, rfl⟩; exact (hmate i).2.1 hx)
    have keepRow (j : Fin (k * m)) (hj : j ∈ U \ T) (y : ℕ) (hy : y ∈ supp k m j) :
        b y = a y := by
      apply hfix
      rintro ⟨i, rfl⟩
      exact (hmate i).2.2 j hj hy
    have modB : models k m t b U := by
      refine ⟨⟨(fixed 0 (by simp [P])).trans ha.1.1, (fixed t (by simp [P])).trans ha.1.2⟩, ?_⟩
      intro j hj
      by_cases jt : j ∈ T
      · exact hgood j jt
      · have hj' := Finset.mem_sdiff.mpr ⟨hj, jt⟩
        obtain ⟨y, hy, hey⟩ := ha.2 j hj'
        exact ⟨y, hy, (keepRow j hj' y (Finset.mem_insert_of_mem hy)).trans
          (hey.trans (keepRow j hj' j (Finset.mem_insert_self ..)).symm)⟩
    obtain ⟨p, hp, he⟩ := hu b modB
    exact ⟨p, hp, (fixed p.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))).symm.trans he⟩
  have hp : U \ T ∈ pool := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans sub), keep⟩
  have hle := hmin _ hp
  have hlt : (U \ T).card < U.card := by
    rw [Finset.card_sdiff_of_subset htU]
    have := Finset.card_pos.mpr ht
    have := Finset.card_le_card htU
    omega
  omega

theorem small_inputs (k m t s0 : ℕ) (hs0 : 1 ≤ s0) :
    ∀ D ∈ clsList (ringGraph k m) 0 t, small k m t s0 D := by
  intro D hd
  simp only [clsList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range, ringGraph_length] at hd
  rcases hd with ((rfl | rfl) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
  · exact ⟨∅, by simp, fun a h => ⟨(0, true), by simp, h.1.1⟩⟩
  · exact ⟨∅, by simp, fun a h => ⟨(t, false), by simp, h.1.2⟩⟩
  · let i : Fin (k * m) := ⟨w, hw⟩
    refine ⟨{i}, by simp [hs0], ?_⟩
    intro a h
    obtain ⟨y, hy, ey⟩ := h.2 i (by simp)
    cases hw' : a w with
    | false => exact ⟨(w, false), Finset.mem_insert_self .., hw'⟩
    | true => exact ⟨(y, true), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy), ey.trans hw'⟩
  · let i : Fin (k * m) := ⟨w, hw⟩
    refine ⟨{i}, by simp [hs0], ?_⟩
    intro a h
    obtain ⟨y, hy, ey⟩ := h.2 i (by simp)
    cases hw' : a w with
    | true => exact ⟨(w, true), Finset.mem_insert_self .., hw'⟩
    | false => exact ⟨(y, false), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy), ey.trans hw'⟩

/-! ## Part 2: Analytical Single-Defect Models (Zero `decide`) -/

def fam1 (m dr dc : ℕ) (x : ℕ) : Bool :=
  decide (x / m > dr ∨ x % m = 0 ∨ x % m > dc)

lemma fam1_rowOK (k m dr dc : ℕ) (hm : 0 < m) (hdr : dr + 1 < k)
    (hdc_even : dc % 2 = 0) (hdc_pos : 0 < dc) (hdc_lt : dc < m)
    (i : Fin (k * m)) (hne : i.val ≠ dr * m + dc) :
    rowOK k m (fam1 m dr dc) i := by
  have hi := i.isLt
  have hr_lt : i.val / m < k := div_lt_of_fin i
  have hc_lt : i.val % m < m := Nat.mod_lt _ hm
  have hdm : i.val / m * m + i.val % m = i.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i.val m
  by_cases ha : i.val / m > dr ∨ i.val % m = 0 ∨ i.val % m > dc
  · have hval : fam1 m dr dc i.val = true := by simp [fam1, ha]
    rcases ha with hr | hc0 | hgt
    · -- horizontal neighbor has same ring > dr
      refine ⟨(i.val / m) * m + (i.val % m + 1) % m, (mem_tail_iff k m i _).mpr (Or.inl rfl), ?_⟩
      rw [hval]; simp only [fam1, decide_eq_true_eq]; left
      have h1 : (i.val % m + 1) % m < m := Nat.mod_lt _ hm
      have hdiv : ((i.val / m) * m + (i.val % m + 1) % m) / m = i.val / m := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt h1]; omega
      omega
    · -- col = 0 (even)
      by_cases hrtop : i.val / m + 1 < k
      · refine ⟨i.val + m, (mem_tail_iff k m i _).mpr (Or.inr (Or.inl ⟨by omega, hrtop, rfl⟩)), ?_⟩
        rw [hval]; simp only [fam1, decide_eq_true_eq]; right; left
        rw [Nat.add_mod_right]; exact hc0
      · -- top ring: r = k - 1 > dr
        refine ⟨(i.val / m) * m + (i.val % m + 1) % m, (mem_tail_iff k m i _).mpr (Or.inl rfl), ?_⟩
        rw [hval]; simp only [fam1, decide_eq_true_eq]; left
        have h1 : (i.val % m + 1) % m < m := Nat.mod_lt _ hm
        have hdiv : ((i.val / m) * m + (i.val % m + 1) % m) / m = i.val / m := by
          rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt h1]; omega
        omega
    · -- col > dc: horizontal neighbor has col = c+1 > dc or 0
      refine ⟨(i.val / m) * m + (i.val % m + 1) % m, (mem_tail_iff k m i _).mpr (Or.inl rfl), ?_⟩
      rw [hval]; simp only [fam1, decide_eq_true_eq]
      have h1 : (i.val % m + 1) % m < m := Nat.mod_lt _ hm
      have hmod : ((i.val / m) * m + (i.val % m + 1) % m) % m = (i.val % m + 1) % m := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
      rw [hmod]
      by_cases hwrap : i.val % m + 1 < m
      · right; right; rw [Nat.mod_eq_of_lt hwrap]; omega
      · right; left; have : i.val % m + 1 = m := by omega
        rw [this, Nat.mod_self]
  · -- fam1 = false: r <= dr, 0 < c <= dc
    have hval : fam1 m dr dc i.val = false := by simp [fam1, ha]
    push_neg at ha
    obtain ⟨hrle, hcne0, hcle⟩ := ha
    by_cases hclt : i.val % m < dc
    · -- horizontal neighbor has r <= dr and 0 < c+1 <= dc
      refine ⟨(i.val / m) * m + (i.val % m + 1) % m, (mem_tail_iff k m i _).mpr (Or.inl rfl), ?_⟩
      rw [hval]; simp only [fam1, decide_eq_false_iff_not]; push_neg
      have hwrap : i.val % m + 1 < m := by omega
      have hmod : ((i.val / m) * m + (i.val % m + 1) % m) % m = i.val % m + 1 := by
        rw [Nat.mod_eq_of_lt hwrap, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
      have hdiv : ((i.val / m) * m + (i.val % m + 1) % m) / m = i.val / m := by
        rw [Nat.mod_eq_of_lt hwrap, Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hwrap]; omega
      rw [hdiv, hmod]; omega
    · -- c = dc (even) and r < dr (since i != dr*m + dc)
      have hceq : i.val % m = dc := by omega
      have hrlt : i.val / m < dr := by
        by_contra h
        have hreq : i.val / m = dr := by omega
        exact hne (by rw [← hdm, hreq, hceq])
      refine ⟨i.val + m, (mem_tail_iff k m i _).mpr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)), ?_⟩
      rw [hval]; simp only [fam1, decide_eq_false_iff_not]; push_neg
      have hdiv : (i.val + m) / m = i.val / m + 1 := Nat.add_div_right i.val hm
      have hmod : (i.val + m) % m = i.val % m := Nat.add_mod_right i.val m
      rw [hdiv, hmod]; omega

def fam2 (m t0 dr dc : ℕ) (x : ℕ) : Bool :=
  !fam1 m dr ((dc + m - t0) % m) ((x / m) * m + (x % m + m - t0) % m)

lemma shift_div (m t0 x : ℕ) (hm : 0 < m) :
    ((x / m) * m + (x % m + m - t0) % m) / m = x / m := by
  have h1 : (x % m + m - t0) % m < m := Nat.mod_lt _ hm
  rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt h1]; omega

lemma shift_mod (m t0 x : ℕ) (hm : 0 < m) :
    ((x / m) * m + (x % m + m - t0) % m) % m = (x % m + m - t0) % m := by
  have h1 : (x % m + m - t0) % m < m := Nat.mod_lt _ hm
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]

lemma fam2_rowOK (k m t0 dr dc : ℕ) (hm : 0 < m) (hm_even : m % 2 = 0)
    (ht0_even : t0 % 2 = 0) (ht0_lt : t0 < m) (hdr : dr + 1 < k)
    (hdc_even : dc % 2 = 0) (hdc_lt : dc < m) (hdc_ne : dc ≠ t0)
    (i : Fin (k * m)) (hne : i.val ≠ dr * m + dc) :
    rowOK k m (fam2 m t0 dr dc) i := by
  let shift (x : ℕ) : ℕ := (x / m) * m + (x % m + m - t0) % m
  have hi := i.isLt
  have hr_lt : i.val / m < k := div_lt_of_fin i
  have hc_lt : i.val % m < m := Nat.mod_lt _ hm
  have hdm : i.val / m * m + i.val % m = i.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i.val m
  have hsi_lt : shift i.val < k * m := by
    dsimp [shift]
    have h1 : (i.val % m + m - t0) % m < m := Nat.mod_lt _ hm
    have h2 : (i.val / m + 1) * m ≤ k * m := Nat.mul_le_mul_right m hr_lt
    nlinarith
  let dc' := (dc + m - t0) % m
  have hdc'_even : dc' % 2 = 0 := by
    dsimp [dc']
    have hmod2 : ∀ a, (a % m) % 2 = a % 2 := fun a => by
      have : 2 ∣ m := Nat.dvd_of_mod_eq_zero hm_even
      exact Nat.mod_mod_of_dvd a this
    rw [hmod2]; omega
  have hdc'_pos : 0 < dc' := by
    dsimp [dc']
    by_cases h : dc < t0
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have : dc + m - t0 = (dc - t0) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have hdc'_lt : dc' < m := Nat.mod_lt _ hm
  have hsi_ne : shift i.val ≠ dr * m + dc' := by
    intro heq
    have h1 : (shift i.val) / m = dr := by
      rw [heq, Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hdc'_lt]; omega
    have h2 : (shift i.val) % m = dc' := by
      rw [heq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hdc'_lt]
    rw [shift_div m t0 i.val hm] at h1
    rw [shift_mod m t0 i.val hm] at h2
    have hc_eq : i.val % m = dc := by
      have hA : (i.val % m + m - t0) % m = (dc + m - t0) % m := h2
      have hB : ((i.val % m + m - t0) + t0) % m = ((dc + m - t0) + t0) % m := by
        rw [Nat.add_mod, hA, ← Nat.add_mod]
      have hL : (i.val % m + m - t0) + t0 = i.val % m + m := by omega
      have hR : (dc + m - t0) + t0 = dc + m := by omega
      rw [hL, hR, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hc_lt,
        Nat.mod_eq_of_lt hdc_lt] at hB
      exact hB
    exact hne (by rw [← hdm, h1, hc_eq])
  obtain ⟨y', hy', hey'⟩ := fam1_rowOK k m dr dc' hm hdr hdc'_even hdc'_pos hdc'_lt ⟨shift i.val, hsi_lt⟩ hsi_ne
  -- Map y' back to a neighbor y ∈ tail k m i with shift y = y'
  have hmod2 : ∀ a, (a % m) % 2 = a % 2 := fun a =>
    Nat.mod_mod_of_dvd a (Nat.dvd_of_mod_eq_zero hm_even)
  have hsd := shift_div m t0 i.val hm
  have hsm := shift_mod m t0 i.val hm
  rcases (mem_tail_iff k m ⟨shift i.val, hsi_lt⟩ y').mp hy' with rfl | ⟨he1, he2, rfl⟩ | ⟨he1, he2, rfl⟩
  · refine ⟨(i.val / m) * m + (i.val % m + 1) % m, (mem_tail_iff k m i _).mpr (Or.inl rfl), ?_⟩
    dsimp only [fam2]; congr 1
    have hshift_eq : shift ((i.val / m) * m + (i.val % m + 1) % m) =
        shift i.val / m * m + (shift i.val % m + 1) % m := by
      dsimp [shift]; rw [hsd, hsm]
      have h1 : (i.val % m + 1) % m < m := Nat.mod_lt _ hm
      have hd1 : ((i.val / m) * m + (i.val % m + 1) % m) / m = i.val / m := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt h1]; omega
      have hm1 : ((i.val / m) * m + (i.val % m + 1) % m) % m = (i.val % m + 1) % m := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
      rw [hd1, hm1]
      congr 1
      by_cases hw : i.val % m + 1 < m
      · rw [Nat.mod_eq_of_lt hw]
        have : i.val % m + 1 + m - t0 = (i.val % m + m - t0) + 1 := by omega
        rw [this]
        conv_lhs => rw [Nat.add_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      · have hcm : i.val % m + 1 = m := by omega
        rw [hcm, Nat.mod_self]
        rw [show i.val % m = m - 1 by omega]
        have hlt1 : m - 1 - t0 < m := by omega
        have heq1 : m - 1 + m - t0 = (m - 1 - t0) + m := by omega
        rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
        have heq2 : 0 + m - t0 = m - 1 - t0 + 1 := by omega
        rw [heq2]
    have := hey'; rw [← hshift_eq] at this; exact this
  · have hc_even : (i.val % m) % 2 = 0 := by rw [hsm, hmod2] at he1; omega
    have hr_up : i.val / m + 1 < k := by rw [hsd] at he2; exact he2
    refine ⟨i.val + m, (mem_tail_iff k m i _).mpr (Or.inr (Or.inl ⟨hc_even, hr_up, rfl⟩)), ?_⟩
    dsimp only [fam2]; congr 1
    have hshift_eq : shift (i.val + m) = shift i.val + m := by
      dsimp [shift]
      rw [Nat.add_div_right i.val hm, Nat.add_mod_right i.val m]
      ring
    have := hey'; rw [← hshift_eq] at this; exact this
  · have hc_odd : (i.val % m) % 2 = 1 := by rw [hsm, hmod2] at he1; omega
    have hr_dn : 1 ≤ i.val / m := by rw [hsd] at he2; exact he2
    refine ⟨i.val - m, (mem_tail_iff k m i _).mpr (Or.inr (Or.inr ⟨hc_odd, hr_dn, rfl⟩)), ?_⟩
    dsimp only [fam2]; congr 1
    have hle : m ≤ i.val := by
      have : 1 * m ≤ i.val / m * m := Nat.mul_le_mul_right m hr_dn
      omega
    have hshift_eq : shift (i.val - m) = shift i.val - m := by
      dsimp [shift]
      have hdiv_sub : (i.val - m) / m = i.val / m - 1 := by
        have := sub_div_self i.val hm hle; omega
      have hmod_sub : (i.val - m) % m = i.val % m := by
        have h1 : i.val - m + m = i.val := Nat.sub_add_cancel hle
        conv_rhs => rw [← h1, Nat.add_mod_right]
      rw [hdiv_sub, hmod_sub]
      have : m ≤ (i.val / m) * m := by
        have := Nat.mul_le_mul_right m hr_dn; omega
      have hsub : (i.val / m - 1) * m = i.val / m * m - m := by
        rw [Nat.sub_mul, one_mul]
      omega
    have := hey'; rw [← hshift_eq] at this; exact this

theorem sourceModel (k m t s0 : ℕ) (hm_even : m % 2 = 0) (hm4 : 4 ≤ m) (hk2 : 2 ≤ k)
    (ht_pos : 0 < t) (ht_lt : t + 1 < m) (hholes : s0 < (k - 1) * (m / 2 - 1))
    (S : Finset (Fin (k * m))) (hs : S.card ≤ s0) :
    ∃ a, models k m t a S := by
  have hm : 0 < m := by omega
  let holes : Finset (Fin (k * m)) := Finset.univ.filter fun i : Fin (k * m) =>
    i.val / m + 1 < k ∧ 0 < i.val % m ∧ (i.val % m) % 2 = 0
  have hcard : holes.card = (k - 1) * (m / 2 - 1) := by
    let f : Fin (k - 1) × Fin (m / 2 - 1) → Fin (k * m) := fun p =>
      ⟨p.1.val * m + 2 * (p.2.val + 1), by
        have h1 : p.1.val + 1 ≤ k - 1 := p.1.isLt
        have h2 : 2 * (p.2.val + 1) < m := by omega
        have h3 : (p.1.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
        nlinarith⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨r1, c1⟩ ⟨r2, c2⟩ heq
      have hval : r1.val * m + 2 * (c1.val + 1) = r2.val * m + 2 * (c2.val + 1) :=
        congrArg Fin.val heq
      have hc1 : 2 * (c1.val + 1) < m := by omega
      have hc2 : 2 * (c2.val + 1) < m := by omega
      have hd := congrArg (· / m) hval
      simp only [Nat.mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt hc1, Nat.div_eq_of_lt hc2, add_zero] at hd
      have hce : c1.val = c2.val := by rw [hd] at hval; omega
      exact Prod.ext (Fin.ext hd) (Fin.ext hce)
    have hholes_eq : holes = Finset.univ.image f := by
      ext i
      simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hcm : i.val % m < m := Nat.mod_lt _ hm
        refine ⟨(⟨i.val / m, by omega⟩, ⟨i.val % m / 2 - 1, by omega⟩), ?_⟩
        apply Fin.ext; dsimp [f]
        have hdm : i.val / m * m + i.val % m = i.val := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod i.val m
        omega
      · rintro ⟨⟨r, c⟩, rfl⟩
        have hc : 2 * (c.val + 1) < m := by omega
        have hdiv : (r.val * m + 2 * (c.val + 1)) / m = r.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hc]; omega
        have hmod : (r.val * m + 2 * (c.val + 1)) % m = 2 * (c.val + 1) := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
        dsimp [f]; rw [hdiv, hmod]; omega
    rw [hholes_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  obtain ⟨d, hd, hds⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := holes) (by omega)
  obtain ⟨hdr, hdc_pos, hdc_even⟩ := (Finset.mem_filter.mp hd).2
  have hdc_lt : d.val % m < m := Nat.mod_lt _ hm
  have hdm_d : d.val / m * m + d.val % m = d.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod d.val m
  have htm : t < m := by omega
  by_cases hge : t ≤ d.val % m
  · refine ⟨fam1 m (d.val / m) (d.val % m), ⟨?_, ?_⟩, fun i hi => ?_⟩
    · simp [fam1]
    · simp only [fam1, decide_eq_false_iff_not]
      rw [Nat.div_eq_of_lt htm, Nat.mod_eq_of_lt htm]
      rintro (h | h | h)
      · exact Nat.not_lt_zero _ h
      · omega
      · omega
    · exact fam1_rowOK k m (d.val / m) (d.val % m) hm hdr hdc_even hdc_pos hdc_lt i
        (fun he => hds (Fin.ext (he.trans hdm_d) ▸ hi))
  · let t0 := if t % 2 = 0 then t else t + 1
    have ht0_even : t0 % 2 = 0 := by dsimp [t0]; split_ifs <;> omega
    have ht0_lt : t0 < m := by dsimp [t0]; split_ifs <;> omega
    have ht0_pos : 0 < t0 := by dsimp [t0]; split_ifs <;> omega
    have ht0_ge : t ≤ t0 := by dsimp [t0]; split_ifs <;> omega
    have hdc_lt_t0 : d.val % m < t0 := by omega
    have hdc_ne : d.val % m ≠ t0 := by omega
    refine ⟨fam2 m t0 (d.val / m) (d.val % m), ⟨?_, ?_⟩, fun i hi => ?_⟩
    · simp only [fam2, Bool.not_eq_true', fam1, decide_eq_false_iff_not]
      rw [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, zero_add, zero_add]
      have h1 : (m - t0) % m = m - t0 := Nat.mod_eq_of_lt (by omega)
      have h1lt : m - t0 < m := by omega
      rw [h1, Nat.div_eq_of_lt h1lt, Nat.mod_eq_of_lt h1lt]
      have h2 : (d.val % m + m - t0) % m = d.val % m + m - t0 := Nat.mod_eq_of_lt (by omega)
      rw [h2]
      rintro (h | h | h)
      · exact Nat.not_lt_zero _ h
      · omega
      · omega
    · simp only [fam2, Bool.not_eq_false', fam1, decide_eq_true_eq]
      rw [Nat.div_eq_of_lt htm, Nat.mod_eq_of_lt htm, Nat.zero_mul, zero_add]
      have hmod_lt : (t + m - t0) % m < m := Nat.mod_lt _ hm
      rw [Nat.div_eq_of_lt hmod_lt, Nat.mod_eq_of_lt hmod_lt]
      by_cases hte : t % 2 = 0
      · have ht0e : t0 = t := if_pos hte
        rw [ht0e, show t + m - t = m by omega, Nat.mod_self]; right; left; rfl
      · have ht0e : t0 = t + 1 := if_neg hte
        rw [ht0e, show t + m - (t + 1) = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        have h2 : (d.val % m + m - (t + 1)) % m = d.val % m + m - (t + 1) :=
          Nat.mod_eq_of_lt (by omega)
        rw [h2]; right; right; omega
    · exact fam2_rowOK k m t0 (d.val / m) (d.val % m) hm hm_even ht0_even ht0_lt hdr
        hdc_even hdc_lt hdc_ne i
        (fun he => hds (Fin.ext (he.trans hdm_d) ▸ hi))

/-! ## Part 3: General Inductive Isoperimetric `HallBound` (Zero `fin_cases`) -/

private lemma layerCost {a v b W area d m2 : ℕ} (h : a ≤ 2 * v + b) (hv : v ≤ W)
    (hzero : b = 0 → v < m2 → a = 0) (hW : W ≤ d) (hdm : d < m2) (harea : area ≤ W ^ 2) :
    area + a ≤ (W + b) ^ 2 := by
  by_cases hb : b = 0
  · have := hzero hb (by omega)
    subst b; simp_all
  · have hb1 : 1 ≤ b := by omega
    have hmul := Nat.mul_le_mul_left W hb1
    have hsquare := Nat.mul_le_mul_left b hb1
    nlinarith

private lemma numBound_down {k d m2 : ℕ} (hdm : d < m2)
    (a b p bp : ℕ → ℕ)
    (hbp : ∀ i, bp i ≤ b i)
    (aper : ∀ i < k, a i ≤ 2 * p i + b i)
    (pzero : ∀ i < k, b i = 0 → p i < m2 → a i = 0)
    (pvert : ∀ i, i + 1 < k → p i ≤ p (i + 1) + bp (i + 1))
    (r0 : ℕ) (hr0 : r0 < k) (hp0 : p r0 = 0)
    (htot : bp r0 + ∑ i ∈ Finset.range r0, b i ≤ d) :
    ∀ t ≤ r0,
      p (r0 - t) ≤ bp r0 + ∑ i ∈ Finset.Ico (r0 - t + 1) r0, b i ∧
      ∑ i ∈ Finset.Ico (r0 - t) r0, a i ≤ (bp r0 + ∑ i ∈ Finset.Ico (r0 - t) r0, b i) ^ 2 := by
  intro t ht
  induction t with
  | zero =>
    simp [hp0]
  | succ t ih =>
    have ht' : t ≤ r0 := by omega
    obtain ⟨ihp, iha⟩ := ih ht'
    let j := r0 - (t + 1)
    have hj_succ : j + 1 = r0 - t := by omega
    have hj_lt : j < r0 := by omega
    have hIco_step : ∀ f : ℕ → ℕ, ∑ i ∈ Finset.Ico j r0, f i = f j + ∑ i ∈ Finset.Ico (j + 1) r0, f i := by
      intro f
      have : Finset.Ico j r0 = insert j (Finset.Ico (j + 1) r0) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp)]
    let W := bp r0 + ∑ i ∈ Finset.Ico (j + 1) r0, b i
    have hW_le : W ≤ d := by
      have hsub : Finset.Ico (j + 1) r0 ⊆ Finset.range r0 := by
        intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
      have := Finset.sum_le_sum_of_subset (f := b) hsub
      omega
    have hpj : p j ≤ W := by
      have h1 := pvert j (by omega)
      rw [hj_succ] at h1
      by_cases ht0 : t = 0
      · subst ht0
        have : r0 - 0 = r0 := by omega
        have : j + 1 = r0 := by omega
        simp only [W, this, Finset.Ico_self, Finset.sum_empty, add_zero]
        rw [‹r0 - 0 = r0›, hp0] at h1; omega
      · have hsplit := hIco_step b
        have hIco2 : ∑ i ∈ Finset.Ico (j + 1) r0, b i =
            b (j + 1) + ∑ i ∈ Finset.Ico (j + 2) r0, b i := by
          have : Finset.Ico (j + 1) r0 = insert (j + 1) (Finset.Ico (j + 2) r0) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [this, Finset.sum_insert (by simp)]
        have hbp1 := hbp (r0 - t)
        have hidx : r0 - t + 1 = j + 2 := by omega
        rw [hidx] at ihp
        dsimp only [W]; rw [hIco2, hj_succ]; omega
    have harea : ∑ i ∈ Finset.Ico j r0, a i ≤ (W + b j) ^ 2 := by
      rw [hIco_step a, add_comm]
      have iha' : ∑ i ∈ Finset.Ico (j + 1) r0, a i ≤ W ^ 2 := by dsimp only [W]; rw [hj_succ]; exact iha
      exact layerCost (aper j (by omega)) hpj (pzero j (by omega)) hW_le hdm iha'
    refine ⟨?_, ?_⟩
    · simpa only [j, W] using hpj
    · have hsum_b : bp r0 + ∑ i ∈ Finset.Ico j r0, b i = W + b j := by
        rw [hIco_step b]; dsimp only [W]; omega
      rw [hsum_b]; exact harea

private lemma numBound_up {k d m2 : ℕ} (hdm : d < m2)
    (a b q bq : ℕ → ℕ)
    (hbq : ∀ i, bq i ≤ b i)
    (aqer : ∀ i < k, a i ≤ 2 * q i + b i)
    (qzero : ∀ i < k, b i = 0 → q i < m2 → a i = 0)
    (qvert : ∀ i, i + 1 < k → q (i + 1) ≤ q i + bq i)
    (r0 : ℕ) (hr0 : r0 < k) (hq0 : q r0 = 0)
    (htot : bq r0 + ∑ i ∈ Finset.Ico (r0 + 1) k, b i ≤ d) :
    ∀ t, r0 + t < k →
      q (r0 + t) ≤ bq r0 + ∑ i ∈ Finset.Ico (r0 + 1) (r0 + t), b i ∧
      ∑ i ∈ Finset.Ico (r0 + 1) (r0 + t + 1), a i ≤ (bq r0 + ∑ i ∈ Finset.Ico (r0 + 1) (r0 + t + 1), b i) ^ 2 := by
  intro t ht
  induction t with
  | zero =>
    simp [hq0]
  | succ t ih =>
    obtain ⟨ihq, iha⟩ := ih (by omega)
    let j := r0 + t + 1
    have hIco_step : ∀ f : ℕ → ℕ, ∑ i ∈ Finset.Ico (r0 + 1) (j + 1), f i =
        (∑ i ∈ Finset.Ico (r0 + 1) j, f i) + f j := by
      intro f
      have : Finset.Ico (r0 + 1) (j + 1) = insert j (Finset.Ico (r0 + 1) j) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp), add_comm]
    let W := bq r0 + ∑ i ∈ Finset.Ico (r0 + 1) j, b i
    have hW_le : W ≤ d := by
      have hsub : Finset.Ico (r0 + 1) j ⊆ Finset.Ico (r0 + 1) k := by
        intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega
      have := Finset.sum_le_sum_of_subset (f := b) hsub
      omega
    have hqj : q j ≤ W := by
      have h1 := qvert (r0 + t) (by omega)
      by_cases ht0 : t = 0
      · subst ht0
        simp only [j, W, add_zero, Finset.Ico_self, Finset.sum_empty]
        rw [add_zero, hq0] at h1; omega
      · have hIco2 : ∑ i ∈ Finset.Ico (r0 + 1) j, b i =
            (∑ i ∈ Finset.Ico (r0 + 1) (r0 + t), b i) + b (r0 + t) := by
          have : Finset.Ico (r0 + 1) j = insert (r0 + t) (Finset.Ico (r0 + 1) (r0 + t)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [this, Finset.sum_insert (by simp), add_comm]
        have hbq1 := hbq (r0 + t)
        dsimp only [j, W] at *; rw [hIco2]; omega
    have harea : ∑ i ∈ Finset.Ico (r0 + 1) (j + 1), a i ≤ (W + b j) ^ 2 := by
      rw [hIco_step a]
      exact layerCost (aqer j (by omega)) hqj (qzero j (by omega)) hW_le hdm iha
    have hadd : r0 + (t + 1) = j := by omega
    refine ⟨?_, ?_⟩
    · rw [hadd]; exact hqj
    · rw [hadd]
      have hsum_b : bq r0 + ∑ i ∈ Finset.Ico (r0 + 1) (j + 1), b i = W + b j := by
        rw [hIco_step b]; dsimp only [W]; omega
      rw [hsum_b]; exact harea

-- Clean helper to avoid out-of-range bp/bq assumptions:
private lemma numBound {k d m2 : ℕ} (hdm : d < m2)
    (a b p q bp bq : ℕ → ℕ)
    (hsplit : ∀ i < k, bp i + bq i = b i)
    (aper : ∀ i < k, a i ≤ 2 * p i + b i)
    (aqer : ∀ i < k, a i ≤ 2 * q i + b i)
    (pzero : ∀ i < k, b i = 0 → p i < m2 → a i = 0)
    (qzero : ∀ i < k, b i = 0 → q i < m2 → a i = 0)
    (pvert : ∀ i, i + 1 < k → p i ≤ p (i + 1) + bp (i + 1))
    (qvert : ∀ i, i + 1 < k → q (i + 1) ≤ q i + bq i)
    (r0 : ℕ) (hr0 : r0 < k) (ha0 : a r0 = 0) (hp0 : p r0 = 0) (hq0 : q r0 = 0)
    (htotal : ∑ i ∈ Finset.range k, b i ≤ d) :
    ∑ i ∈ Finset.range k, a i ≤ d ^ 2 := by
  let bp' (i : ℕ) := if i < k then bp i else 0
  let bq' (i : ℕ) := if i < k then bq i else 0
  let b' (i : ℕ) := if i < k then b i else 0
  have hsp' : ∀ i < k, bp' i + bq' i = b' i := fun i hi => by
    simp only [bp', bq', b', if_pos hi]; exact hsplit i hi
  have hsum_eq : ∑ i ∈ Finset.range k, b' i = ∑ i ∈ Finset.range k, b i :=
    Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
  have hsum_split : ∀ f : ℕ → ℕ, ∑ i ∈ Finset.range k, f i =
      (∑ i ∈ Finset.range r0, f i) + f r0 + ∑ i ∈ Finset.Ico (r0 + 1) k, f i := by
    intro f
    have h1 : Finset.range k = Finset.range (r0 + 1) ∪ Finset.Ico (r0 + 1) k := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd1 : Disjoint (Finset.range (r0 + 1)) (Finset.Ico (r0 + 1) k) := by
      rw [Finset.disjoint_left]; intro x hx hy
      simp only [Finset.mem_range, Finset.mem_Ico] at hx hy; omega
    rw [h1, Finset.sum_union hd1, Finset.sum_range_succ]
  have hb_split := hsum_split b'
  have hsp0 := hsp' r0 hr0
  let W1 := bp' r0 + ∑ i ∈ Finset.range r0, b' i
  let W2 := bq' r0 + ∑ i ∈ Finset.Ico (r0 + 1) k, b' i
  have hWsum : W1 + W2 ≤ d := by dsimp only [W1, W2]; omega
  have hdown := (numBound_down hdm a b' p bp'
    (fun i => by by_cases hi : i < k <;> simp [bp', b', hi]; have := hsplit i hi; omega)
    (fun i hi => by simpa [b', hi] using aper i hi)
    (fun i hi => by simpa [b', hi] using pzero i hi)
    (fun i hi => by simpa [bp', hi] using pvert i hi)
    r0 hr0 hp0 (by omega) r0 le_rfl).2
  have hup := (numBound_up hdm a b' q bq'
    (fun i => by by_cases hi : i < k <;> simp [bq', b', hi]; have := hsplit i hi; omega)
    (fun i hi => by simpa [b', hi] using aqer i hi)
    (fun i hi => by simpa [b', hi] using qzero i hi)
    (fun i hi => by
      have hi' : i < k := by omega
      simpa [bq', hi'] using qvert i hi)
    r0 hr0 hq0 (by omega) (k - 1 - r0) (by omega)).2
  have h1 : ∑ i ∈ Finset.range r0, a i ≤ W1 ^ 2 := by
    simpa [Nat.Ico_zero_eq_range, W1] using hdown
  have h2 : ∑ i ∈ Finset.Ico (r0 + 1) k, a i ≤ W2 ^ 2 := by
    have heq : r0 + (k - 1 - r0) + 1 = k := by omega
    simpa [heq, W2] using hup
  rw [hsum_split a, ha0]
  have hsq : (W1 + W2) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hWsum 2
  nlinarith

-- Grid helpers on Fin (k * m)
private def gridPt (k m : ℕ) (r c : ℕ) (hr : r < k) (hc : c < m) : Fin (k * m) :=
  ⟨r * m + c, by
    have : (r + 1) * m ≤ k * m := Nat.mul_le_mul_right m hr
    nlinarith⟩

private lemma gridPt_div {k m r c : ℕ} (hm : 0 < m) (hr : r < k) (hc : c < m) :
    (gridPt k m r c hr hc).val / m = r := by
  dsimp [gridPt]; rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hc]; omega

private lemma gridPt_mod {k m r c : ℕ} (hm : 0 < m) (hr : r < k) (hc : c < m) :
    (gridPt k m r c hr hc).val % m = c := by
  dsimp [gridPt]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

private lemma ring_card_sum (k m : ℕ) (hm : 0 < m) (X : Finset (Fin (k * m))) :
    X.card = ∑ r ∈ Finset.range k, (X.filter fun v : Fin (k * m) => v.val / m = r).card := by
  rw [← Finset.card_biUnion]
  · congr 1; ext v
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hv
      exact ⟨v.val / m, div_lt_of_fin v, hv, rfl⟩
    · rintro ⟨_, _, hv, _⟩; exact hv
  · intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

private lemma row_zero_of_no_east {m : ℕ} (hm : 0 < m) (P : ℕ → Prop) [DecidablePred P]
    (hstep : ∀ c < m, P c → P ((c + 1) % m))
    (hex_false : ∃ c < m, ¬ P c) : ∀ c < m, ¬ P c := by
  obtain ⟨c0, hc0, hnc0⟩ := hex_false
  have hback : ∀ d, ∀ c < m, P c → P ((c + d) % m) := by
    intro d
    induction d with
    | zero => intro c hc hP; rwa [add_zero, Nat.mod_eq_of_lt hc]
    | succ d ih =>
      intro c hc hP
      have h1 := ih c hc hP
      have h2 := hstep ((c + d) % m) (Nat.mod_lt _ hm) h1
      have heq : ((c + d) % m + 1) % m = (c + (d + 1)) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      rwa [heq] at h2
  intro c hc hP
  have htarget := hback (c0 + m - c) c hc hP
  have heq : (c + (c0 + m - c)) % m = c0 := by
    have : c + (c0 + m - c) = c0 + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc0]
  rw [heq] at htarget
  exact hnc0 htarget

set_option maxHeartbeats 800000 in
theorem hallBound_ring (k m t w : ℕ) (hm_even : m % 2 = 0)
    (hm_big : 2 * (w + 2) ≤ m) (hk_big : w + 2 ≤ k)
    (hkm : 3 * (w + 1) ^ 2 + (w + 1) < k * m) :
    HallBound k m t w ((w + 1) ^ 2) := by
  have hm : 0 < m := by omega
  let d := w + 1
  let s0 := d ^ 2
  intro S hSlo hShi
  by_contra hlt
  push_neg at hlt
  -- Define boundary B = (S.biUnion supp) \ S, embedded in Fin (k * m)
  let U := S.biUnion (supp k m)
  have hS_sub_U : S.image Fin.val ⊆ U := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_insert_self _ _⟩
  have hU_card_lt : U.card < S.card + w + 2 := by
    have h1 := Finset.le_card_sdiff ({0, t} : Finset ℕ) U
    have h2 : ({0, t} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    have hlt' : (U \ {0, t}).card < S.card + w := hlt
    omega
  let B : Finset (Fin (k * m)) := Finset.univ.filter fun v : Fin (k * m) => v.val ∈ U ∧ v ∉ S
  have hB_img : B.image Fin.val = U \ S.image Fin.val := by
    ext x
    simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨v, ⟨hvU, hvS⟩, rfl⟩
      refine ⟨hvU, ?_⟩
      rintro ⟨u, huS, huv⟩
      exact hvS (Fin.ext huv ▸ huS)
    · rintro ⟨hxU, hxS⟩
      obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp hxU
      have hxlt : x < k * m := by
        rcases Finset.mem_insert.mp hxu with rfl | hxt
        · exact u.isLt
        · exact mem_tail_lt k m hm u hxt
      refine ⟨⟨x, hxlt⟩, ⟨hxU, fun hmem => hxS ⟨⟨x, hxlt⟩, hmem, rfl⟩⟩, rfl⟩
  have hB_card : B.card ≤ d := by
    have h1 : B.card = (U \ S.image Fin.val).card := by
      rw [← hB_img, Finset.card_image_of_injective _ Fin.val_injective]
    rw [Finset.card_sdiff_of_subset hS_sub_U, Finset.card_image_of_injective _ Fin.val_injective] at h1
    omega
  have hB_mem : ∀ u ∈ S, ∀ v : Fin (k * m), v.val ∈ tail k m u → v ∉ S → v ∈ B := by
    intro u hu v hv hvS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_insert_of_mem hv⟩, hvS⟩
  -- Row counts for B
  let b (r : ℕ) := (B.filter fun v => v.val / m = r).card
  let bp (r : ℕ) := (B.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 0).card
  let bq (r : ℕ) := (B.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 1).card
  have hb_split : ∀ r < k, bp r + bq r = b r := fun r _ => by
    dsimp [bp, bq, b]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter]
      have : (v.val % m) % 2 = 0 ∨ (v.val % m) % 2 = 1 := by omega
      tauto
    · rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
  have hb_sum : ∑ r ∈ Finset.range k, b r ≤ d := by
    rw [← ring_card_sum k m hm B]; exact hB_card
  -- There exists a ring r0 < k with b r0 = 0 (since sum <= d < k)
  have hex_r0 : ∃ r0 < k, b r0 = 0 := by
    by_contra hall
    push_neg at hall
    have hge : k ≤ ∑ r ∈ Finset.range k, b r := by
      calc k = ∑ _ ∈ Finset.range k, 1 := by simp
        _ ≤ ∑ r ∈ Finset.range k, b r := Finset.sum_le_sum fun r hr =>
            Nat.one_le_iff_ne_zero.mpr (hall r (Finset.mem_range.mp hr))
    omega
  obtain ⟨r0, hr0, hbr0⟩ := hex_r0
  -- Row counts for S
  let a (r : ℕ) := (S.filter fun v => v.val / m = r).card
  let p (r : ℕ) := (S.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 0).card
  let q (r : ℕ) := (S.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 1).card
  -- Check if row r0 in S is empty or full!
  have hr0_step : ∀ c (hc : c < m), gridPt k m r0 c hr0 hc ∈ S →
      gridPt k m r0 ((c + 1) % m) hr0 (Nat.mod_lt _ hm) ∈ S := by
    intro c hc hmem
    by_contra hnot
    have hmemB : gridPt k m r0 ((c + 1) % m) hr0 (Nat.mod_lt _ hm) ∈ B := by
      apply hB_mem _ hmem _ _ hnot
      rw [mem_tail_iff]; left
      rw [gridPt_div hm hr0 hc, gridPt_mod hm hr0 hc]; rfl
    have hpos : 0 < b r0 := Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hmemB, gridPt_div hm hr0 _⟩⟩
    omega
  by_cases hempty : ∃ c, ∃ (hc : c < m), gridPt k m r0 c hr0 hc ∉ S
  · -- Case 1: row r0 is EMPTY in S -> apply numBound directly to S!
    have hnone : ∀ c (hc : c < m), gridPt k m r0 c hr0 hc ∉ S := by
      have h := row_zero_of_no_east hm (fun c => if hc : c < m then gridPt k m r0 c hr0 hc ∈ S else False)
        (fun c hc hP => by
          simp only [dif_pos hc] at hP
          simp only [dif_pos (Nat.mod_lt _ hm)]
          exact hr0_step c hc hP)
        (by obtain ⟨c, hc, hnc⟩ := hempty; exact ⟨c, hc, by simp [hc, hnc]⟩)
      intro c hc; have h1 := h c hc; simp only [dif_pos hc] at h1; exact h1
    have ha0 : a r0 = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv hdiv
      have hc : v.val % m < m := Nat.mod_lt _ hm
      have hdm : v.val / m * m + v.val % m = v.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod v.val m
      have heq : v = gridPt k m r0 (v.val % m) hr0 hc := Fin.ext (by dsimp [gridPt]; rw [← hdiv, hdm])
      exact hnone (v.val % m) hc (heq ▸ hv)
    have hp0 : p r0 = 0 := by
      have : p r0 ≤ a r0 := Finset.card_le_card (fun v hv => by simp_all [Finset.mem_filter])
      omega
    have hq0 : q r0 = 0 := by
      have : q r0 ≤ a r0 := Finset.card_le_card (fun v hv => by simp_all [Finset.mem_filter])
      omega
    -- Helper: east shift on row r maps odd -> even and even -> odd
    have ha_split : ∀ r, p r + q r = a r := fun r => by
      dsimp [p, q, a]
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter]
        have : (v.val % m) % 2 = 0 ∨ (v.val % m) % 2 = 1 := by omega
        tauto
      · rw [Finset.disjoint_left]; intro v h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    have hq_le_p : ∀ r < k, q r ≤ p r + bp r := by
      intro r hr
      let f : Fin (k * m) → Fin (k * m) := fun v =>
        ⟨(v.val / m) * m + (v.val % m + 1) % m, mem_tail_lt k m hm v ((mem_tail_iff k m v _).mpr (Or.inl rfl))⟩
      have hsub : (S.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 1).image f ⊆
          (S.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 0) ∪
          (B.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 0) := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hvS, hvr, hvc⟩ := Finset.mem_filter.mp hv
        have h1 : (v.val % m + 1) % m < m := Nat.mod_lt _ hm
        have hfr : (f v).val / m = r := by
          dsimp [f]; rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt h1]; omega
        have hfc : ((f v).val % m) % 2 = 0 := by
          dsimp [f]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
          rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hm_even)]; omega
        by_cases hfvS : f v ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfvS, hfr, hfc⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hB_mem v hvS (f v) ((mem_tail_iff k m v _).mpr (Or.inl rfl)) hfvS, hfr, hfc⟩)
      have hinj : Set.InjOn f ↑(S.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 1) := by
        intro v1 hv1 v2 hv2 heq
        have hr1 := (Finset.mem_filter.mp hv1).2.1
        have hr2 := (Finset.mem_filter.mp hv2).2.1
        have hval := congrArg Fin.val heq
        dsimp [f] at hval
        have h1 : (v1.val % m + 1) % m < m := Nat.mod_lt _ hm
        have h2 : (v2.val % m + 1) % m < m := Nat.mod_lt _ hm
        have hm1 : (v1.val % m + 1) % m = (v2.val % m + 1) % m := by
          have := congrArg (· % m) hval
          simpa [Nat.mul_comm _ m, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using this
        have hc1 : v1.val % m < m := Nat.mod_lt _ hm
        have hc2 : v2.val % m < m := Nat.mod_lt _ hm
        have hceq : v1.val % m = v2.val % m := by
          by_cases w1 : v1.val % m + 1 < m <;> by_cases w2 : v2.val % m + 1 < m
          · rw [Nat.mod_eq_of_lt w1, Nat.mod_eq_of_lt w2] at hm1; omega
          · rw [Nat.mod_eq_of_lt w1, show v2.val % m + 1 = m by omega, Nat.mod_self] at hm1; omega
          · rw [show v1.val % m + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt w2] at hm1; omega
          · omega
        have hd1 : v1.val / m * m + v1.val % m = v1.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod v1.val m
        have hd2 : v2.val / m * m + v2.val % m = v2.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod v2.val m
        exact Fin.ext (by rw [← hd1, ← hd2, hr1, hr2, hceq])
      calc q r = ((S.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 1).image f).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ p r + bp r := Finset.card_union_le _ _
    have hp_le_q : ∀ r < k, p r ≤ q r + bq r := by
      intro r hr
      let f : Fin (k * m) → Fin (k * m) := fun v =>
        ⟨(v.val / m) * m + (v.val % m + 1) % m, mem_tail_lt k m hm v ((mem_tail_iff k m v _).mpr (Or.inl rfl))⟩
      have hsub : (S.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 0).image f ⊆
          (S.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 1) ∪
          (B.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 1) := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hvS, hvr, hvc⟩ := Finset.mem_filter.mp hv
        have h1 : (v.val % m + 1) % m < m := Nat.mod_lt _ hm
        have hfr : (f v).val / m = r := by
          dsimp [f]; rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt h1]; omega
        have hfc : ((f v).val % m) % 2 = 1 := by
          dsimp [f]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
          rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hm_even)]; omega
        by_cases hfvS : f v ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfvS, hfr, hfc⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hB_mem v hvS (f v) ((mem_tail_iff k m v _).mpr (Or.inl rfl)) hfvS, hfr, hfc⟩)
      have hinj : Set.InjOn f ↑(S.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 0) := by
        intro v1 hv1 v2 hv2 heq
        have hr1 := (Finset.mem_filter.mp hv1).2.1
        have hr2 := (Finset.mem_filter.mp hv2).2.1
        have hval := congrArg Fin.val heq
        dsimp [f] at hval
        have h1 : (v1.val % m + 1) % m < m := Nat.mod_lt _ hm
        have h2 : (v2.val % m + 1) % m < m := Nat.mod_lt _ hm
        have hm1 : (v1.val % m + 1) % m = (v2.val % m + 1) % m := by
          have := congrArg (· % m) hval
          simpa [Nat.mul_comm _ m, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using this
        have hc1 : v1.val % m < m := Nat.mod_lt _ hm
        have hc2 : v2.val % m < m := Nat.mod_lt _ hm
        have hceq : v1.val % m = v2.val % m := by
          by_cases w1 : v1.val % m + 1 < m <;> by_cases w2 : v2.val % m + 1 < m
          · rw [Nat.mod_eq_of_lt w1, Nat.mod_eq_of_lt w2] at hm1; omega
          · rw [Nat.mod_eq_of_lt w1, show v2.val % m + 1 = m by omega, Nat.mod_self] at hm1; omega
          · rw [show v1.val % m + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt w2] at hm1; omega
          · omega
        have hd1 : v1.val / m * m + v1.val % m = v1.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod v1.val m
        have hd2 : v2.val / m * m + v2.val % m = v2.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod v2.val m
        exact Fin.ext (by rw [← hd1, ← hd2, hr1, hr2, hceq])
      calc p r = ((S.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 0).image f).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ q r + bq r := Finset.card_union_le _ _
    have hpvert : ∀ r, r + 1 < k → p r ≤ p (r + 1) + bp (r + 1) := by
      intro r hr
      let f : Fin (k * m) → Fin (k * m) := fun v =>
        if h : v.val + m < k * m then ⟨v.val + m, h⟩ else v
      have hsub : (S.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 0).image f ⊆
          (S.filter fun v => v.val / m = r + 1 ∧ (v.val % m) % 2 = 0) ∪
          (B.filter fun v => v.val / m = r + 1 ∧ (v.val % m) % 2 = 0) := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hvS, hvr, hvc⟩ := Finset.mem_filter.mp hv
        have hltm : v.val + m < k * m :=
          mem_tail_lt k m hm v ((mem_tail_iff k m v _).mpr (Or.inr (Or.inl ⟨hvc, by omega, rfl⟩)))
        have hfv_val : (f v).val = v.val + m := by simp [f, hltm]
        have hfr : (f v).val / m = r + 1 := by rw [hfv_val, Nat.add_div_right _ hm, hvr]
        have hfc : ((f v).val % m) % 2 = 0 := by rw [hfv_val, Nat.add_mod_right]; exact hvc
        by_cases hfvS : f v ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfvS, hfr, hfc⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hB_mem v hvS (f v) ((mem_tail_iff k m v _).mpr (Or.inr (Or.inl ⟨hvc, by omega, hfv_val⟩))) hfvS,
              hfr, hfc⟩)
      have hinj : Set.InjOn f ↑(S.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 0) := by
        intro v1 hv1 v2 hv2 heq
        obtain ⟨_, hr1, hc1⟩ := Finset.mem_filter.mp hv1
        obtain ⟨_, hr2, hc2⟩ := Finset.mem_filter.mp hv2
        have hlt1 : v1.val + m < k * m :=
          mem_tail_lt k m hm v1 ((mem_tail_iff k m v1 _).mpr (Or.inr (Or.inl ⟨hc1, by omega, rfl⟩)))
        have hlt2 : v2.val + m < k * m :=
          mem_tail_lt k m hm v2 ((mem_tail_iff k m v2 _).mpr (Or.inr (Or.inl ⟨hc2, by omega, rfl⟩)))
        have hval := congrArg Fin.val heq
        simp only [f, dif_pos hlt1, dif_pos hlt2] at hval
        exact Fin.ext (by omega)
      calc p r = ((S.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 0).image f).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ p (r + 1) + bp (r + 1) := Finset.card_union_le _ _
    have hqvert : ∀ r, r + 1 < k → q (r + 1) ≤ q r + bq r := by
      intro r hr
      let f : Fin (k * m) → Fin (k * m) := fun v => ⟨v.val - m, by omega⟩
      have hsub : (S.filter fun v => v.val / m = r + 1 ∧ (v.val % m) % 2 = 1).image f ⊆
          (S.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 1) ∪
          (B.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 1) := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hvS, hvr, hvc⟩ := Finset.mem_filter.mp hv
        have hle : m ≤ v.val := by
          have h1 := Nat.div_add_mod v.val m; rw [hvr] at h1
          have h2 : m * 1 ≤ m * (r + 1) := Nat.mul_le_mul_left m (by omega); omega
        have hfr : (f v).val / m = r := by
          dsimp [f]; have := sub_div_self v.val hm hle; omega
        have hfc : ((f v).val % m) % 2 = 1 := by
          dsimp [f]
          have h1 : v.val - m + m = v.val := Nat.sub_add_cancel hle
          have h2 : (v.val - m) % m = v.val % m := by
            conv_rhs => rw [← h1, Nat.add_mod_right]
          rw [h2]; exact hvc
        by_cases hfvS : f v ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfvS, hfr, hfc⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hB_mem v hvS (f v) ((mem_tail_iff k m v _).mpr (Or.inr (Or.inr ⟨hvc, by omega, rfl⟩))) hfvS,
              hfr, hfc⟩)
      have hinj : Set.InjOn f ↑(S.filter fun v => v.val / m = r + 1 ∧ (v.val % m) % 2 = 1) := by
        intro v1 hv1 v2 hv2 heq
        have hr1 := (Finset.mem_filter.mp hv1).2.1
        have hr2 := (Finset.mem_filter.mp hv2).2.1
        have hle1 : m ≤ v1.val := by
          have h1 := Nat.div_add_mod v1.val m; rw [hr1] at h1
          have h2 : m * 1 ≤ m * (r + 1) := Nat.mul_le_mul_left m (by omega); omega
        have hle2 : m ≤ v2.val := by
          have h1 := Nat.div_add_mod v2.val m; rw [hr2] at h1
          have h2 : m * 1 ≤ m * (r + 1) := Nat.mul_le_mul_left m (by omega); omega
        have hval := congrArg Fin.val heq
        dsimp [f] at hval
        exact Fin.ext (by omega)
      calc q (r + 1) = ((S.filter fun v => v.val / m = r + 1 ∧ (v.val % m) % 2 = 1).image f).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ q r + bq r := Finset.card_union_le _ _
    have hzero_gen : ∀ r < k, b r = 0 → a r < m → a r = 0 := by
      intro r hr hbr halt
      have hfull_step : ∀ c (hc : c < m), gridPt k m r c hr hc ∈ S →
          gridPt k m r ((c + 1) % m) hr (Nat.mod_lt _ hm) ∈ S := by
        intro c hc hmem
        by_contra hnot
        have hmemB : gridPt k m r ((c + 1) % m) hr (Nat.mod_lt _ hm) ∈ B := by
          apply hB_mem _ hmem _ _ hnot
          rw [mem_tail_iff]; left; rw [gridPt_div hm hr hc, gridPt_mod hm hr hc]; rfl
        have hpos : 0 < b r := Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hmemB, gridPt_div hm hr _⟩⟩
        omega
      have hex_not : ∃ c, ∃ (hc : c < m), gridPt k m r c hr hc ∉ S := by
        by_contra hall
        push_neg at hall
        have hge : m ≤ a r := by
          let g : Fin m → Fin (k * m) := fun c => gridPt k m r c.val hr c.isLt
          have hginj : Function.Injective g := by
            intro c1 c2 h; have := congrArg Fin.val h; dsimp [g, gridPt] at this; exact Fin.ext (by omega)
          have hgsub : Finset.univ.image g ⊆ S.filter fun v => v.val / m = r := by
            intro v hv; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv
            exact Finset.mem_filter.mpr ⟨hall c.val c.isLt, gridPt_div hm hr c.isLt⟩
          calc m = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
            _ ≤ a r := Finset.card_le_card hgsub
        omega
      have hnone' : ∀ c (hc : c < m), gridPt k m r c hr hc ∉ S := by
        have h := row_zero_of_no_east hm (fun c => if hc : c < m then gridPt k m r c hr hc ∈ S else False)
          (fun c hc hP => by simp only [dif_pos hc] at hP; simp only [dif_pos (Nat.mod_lt _ hm)]; exact hfull_step c hc hP)
          (by obtain ⟨c, hc, hnc⟩ := hex_not; exact ⟨c, hc, by simp [hc, hnc]⟩)
        intro c hc; have h1 := h c hc; simp only [dif_pos hc] at h1; exact h1
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv hdiv
      have hc : v.val % m < m := Nat.mod_lt _ hm
      have hdm : v.val / m * m + v.val % m = v.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod v.val m
      have heq : v = gridPt k m r (v.val % m) hr hc := Fin.ext (by dsimp [gridPt]; rw [← hdiv, hdm])
      exact hnone' (v.val % m) hc (heq ▸ hv)
    have hbound := numBound (k := k) (d := d) (m2 := m / 2) (by omega) a b p q bp bq hb_split
      (fun r hr => by have := ha_split r; have := hq_le_p r hr; have := hb_split r hr; omega)
      (fun r hr => by have := ha_split r; have := hp_le_q r hr; have := hb_split r hr; omega)
      (fun r hr hbr hp => by
        have := ha_split r; have := hq_le_p r hr; have := hb_split r hr
        exact hzero_gen r hr hbr (by omega))
      (fun r hr hbr hq => by
        have := ha_split r; have := hp_le_q r hr; have := hb_split r hr
        exact hzero_gen r hr hbr (by omega))
      hpvert hqvert r0 hr0 ha0 hp0 hq0 hb_sum
    rw [← ring_card_sum k m hm S] at hbound
    dsimp only [s0, d] at hSlo hbound; omega
  · -- Case 2: row r0 is FULL in S -> apply numBound to S'' = univ \ (S ∪ B)!
    push_neg at hempty
    let S2 : Finset (Fin (k * m)) := Finset.univ \ (S ∪ B)
    have hS2_disj : Disjoint S B := by
      rw [Finset.disjoint_left]; intro v hvS hvB; exact (Finset.mem_filter.mp hvB).2.2 hvS
    have hS2_card : S2.card = k * m - S.card - B.card := by
      dsimp [S2]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hS2_disj]
      omega
    -- Key property of S2: if v ∈ S2 and u has an edge to v, then u ∈ S2 ∪ B (i.e. u ∉ S)!
    have hS2_pred : ∀ u : Fin (k * m), ∀ v ∈ S2, v.val ∈ tail k m u → u ∈ S2 ∨ u ∈ B := by
      intro u v hvS2 huv
      have hv_notS : v ∉ S := fun h => (Finset.mem_sdiff.mp hvS2).2 (Finset.mem_union_left _ h)
      have hv_notB : v ∉ B := fun h => (Finset.mem_sdiff.mp hvS2).2 (Finset.mem_union_right _ h)
      have hu_notS : u ∉ S := fun huS => hv_notB (hB_mem u huS v huv hv_notS)
      by_cases huB : u ∈ B
      · exact Or.inr huB
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hu_notS, huB]⟩)
    let a2 (r : ℕ) := (S2.filter fun v => v.val / m = r).card
    let p2 (r : ℕ) := (S2.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 0).card
    let q2 (r : ℕ) := (S2.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 1).card
    have ha2_0 : a2 r0 = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv hdiv
      have hc : v.val % m < m := Nat.mod_lt _ hm
      have hdm : v.val / m * m + v.val % m = v.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod v.val m
      have heq : v = gridPt k m r0 (v.val % m) hr0 hc := Fin.ext (by dsimp [gridPt]; rw [← hdiv, hdm])
      have hvS : v ∈ S := heq ▸ hempty (v.val % m) hc
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ hvS)
    have hp2_0 : p2 r0 = 0 := by
      have : p2 r0 ≤ a2 r0 := Finset.card_le_card (fun v hv => by simp_all [Finset.mem_filter]); omega
    have hq2_0 : q2 r0 = 0 := by
      have : q2 r0 ≤ a2 r0 := Finset.card_le_card (fun v hv => by simp_all [Finset.mem_filter]); omega
    have ha2_split : ∀ r, p2 r + q2 r = a2 r := fun r => by
      dsimp [p2, q2, a2]
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter]
        have : (v.val % m) % 2 = 0 ∨ (v.val % m) % 2 = 1 := by omega
        tauto
      · rw [Finset.disjoint_left]; intro v h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    -- West shift on row r: predecessor of (r, c) is (r, (c + m - 1) % m)
    have hq2_le_p2 : ∀ r < k, q2 r ≤ p2 r + bp r := by
      intro r hr
      let f : Fin (k * m) → Fin (k * m) := fun v =>
        ⟨(v.val / m) * m + (v.val % m + m - 1) % m, by
          have h1 : (v.val % m + m - 1) % m < m := Nat.mod_lt _ hm
          have h2 : v.val / m < k := div_lt_of_fin v
          have h3 : (v.val / m + 1) * m ≤ k * m := Nat.mul_le_mul_right m h2
          nlinarith⟩
      have hsub : (S2.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 1).image f ⊆
          (S2.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 0) ∪
          (B.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 0) := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hvS2, hvr, hvc⟩ := Finset.mem_filter.mp hv
        have h1 : (v.val % m + m - 1) % m < m := Nat.mod_lt _ hm
        have hfr : (f v).val / m = r := by
          dsimp [f]; rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt h1]; omega
        have hfc_mod : (f v).val % m = v.val % m - 1 := by
          dsimp [f]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
          have : v.val % m + m - 1 = (v.val % m - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := Nat.mod_lt v.val hm; omega)]
        have hfc : ((f v).val % m) % 2 = 0 := by rw [hfc_mod]; omega
        have hedge : v.val ∈ tail k m (f v) := by
          rw [mem_tail_iff]; left
          rw [hfr, hfc_mod]
          have hlt : v.val % m < m := Nat.mod_lt _ hm
          have hdm : v.val / m * m + v.val % m = v.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod v.val m
          rw [show v.val % m - 1 + 1 = v.val % m by omega, Nat.mod_eq_of_lt hlt, ← hvr, hdm]
        rcases hS2_pred (f v) v hvS2 hedge with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hfr, hfc⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hfr, hfc⟩)
      have hinj : Set.InjOn f ↑(S2.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 1) := by
        intro v1 hv1 v2 hv2 heq
        obtain ⟨_, hr1, hc1⟩ := Finset.mem_filter.mp hv1
        obtain ⟨_, hr2, hc2⟩ := Finset.mem_filter.mp hv2
        have hval := congrArg Fin.val heq
        dsimp [f] at hval
        have h1 : (v1.val % m + m - 1) % m = v1.val % m - 1 := by
          have : v1.val % m + m - 1 = (v1.val % m - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := Nat.mod_lt v1.val hm; omega)]
        have h2 : (v2.val % m + m - 1) % m = v2.val % m - 1 := by
          have : v2.val % m + m - 1 = (v2.val % m - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := Nat.mod_lt v2.val hm; omega)]
        rw [hr1, hr2, h1, h2] at hval
        have hceq : v1.val % m = v2.val % m := by omega
        have hd1 : v1.val / m * m + v1.val % m = v1.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod v1.val m
        have hd2 : v2.val / m * m + v2.val % m = v2.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod v2.val m
        exact Fin.ext (by rw [← hd1, ← hd2, hr1, hr2, hceq])
      calc q2 r = ((S2.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 1).image f).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ p2 r + bp r := Finset.card_union_le _ _
    have hp2_le_q2 : ∀ r < k, p2 r ≤ q2 r + bq r := by
      intro r hr
      let f : Fin (k * m) → Fin (k * m) := fun v =>
        ⟨(v.val / m) * m + (v.val % m + m - 1) % m, by
          have h1 : (v.val % m + m - 1) % m < m := Nat.mod_lt _ hm
          have h2 : v.val / m < k := div_lt_of_fin v
          have h3 : (v.val / m + 1) * m ≤ k * m := Nat.mul_le_mul_right m h2
          nlinarith⟩
      have hsub : (S2.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 0).image f ⊆
          (S2.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 1) ∪
          (B.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 1) := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hvS2, hvr, hvc⟩ := Finset.mem_filter.mp hv
        have h1 : (v.val % m + m - 1) % m < m := Nat.mod_lt _ hm
        have hfr : (f v).val / m = r := by
          dsimp [f]; rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt h1]; omega
        have hfm : (f v).val % m = (v.val % m + m - 1) % m := by
          dsimp [f]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
        have hfc : ((f v).val % m) % 2 = 1 := by
          rw [hfm, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hm_even)]; omega
        have hedge : v.val ∈ tail k m (f v) := by
          rw [mem_tail_iff]; left
          rw [hfr, hfm]
          have hlt : v.val % m < m := Nat.mod_lt _ hm
          have hdm : v.val / m * m + v.val % m = v.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod v.val m
          have hwrap : ((v.val % m + m - 1) % m + 1) % m = v.val % m := by
            by_cases h0 : v.val % m = 0
            · rw [h0, zero_add]
              have hm1lt : m - 1 < m := by omega
              rw [Nat.mod_eq_of_lt hm1lt, show m - 1 + 1 = m by omega, Nat.mod_self]
            · have hsub1 : v.val % m + m - 1 = (v.val % m - 1) + m := by omega
              have hlt1 : v.val % m - 1 < m := by omega
              rw [hsub1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1,
                show v.val % m - 1 + 1 = v.val % m by omega, Nat.mod_eq_of_lt hlt]
          rw [hwrap, ← hvr, hdm]
        rcases hS2_pred (f v) v hvS2 hedge with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hfr, hfc⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hfr, hfc⟩)
      have hinj : Set.InjOn f ↑(S2.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 0) := by
        intro v1 hv1 v2 hv2 heq
        have hr1 := (Finset.mem_filter.mp hv1).2.1
        have hr2 := (Finset.mem_filter.mp hv2).2.1
        have hval := congrArg Fin.val heq
        dsimp [f] at hval
        rw [hr1, hr2] at hval
        have hm1 : (v1.val % m + m - 1) % m = (v2.val % m + m - 1) % m := by omega
        have hc1 : v1.val % m < m := Nat.mod_lt _ hm
        have hc2 : v2.val % m < m := Nat.mod_lt _ hm
        have hceq : v1.val % m = v2.val % m := by
          have hA : ((v1.val % m + m - 1) + 1) % m = ((v2.val % m + m - 1) + 1) % m := by
            rw [Nat.add_mod, hm1, ← Nat.add_mod]
          have hL : v1.val % m + m - 1 + 1 = v1.val % m + m := by omega
          have hR : v2.val % m + m - 1 + 1 = v2.val % m + m := by omega
          rw [hL, hR, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hc1,
            Nat.mod_eq_of_lt hc2] at hA
          exact hA
        have hd1 : v1.val / m * m + v1.val % m = v1.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod v1.val m
        have hd2 : v2.val / m * m + v2.val % m = v2.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod v2.val m
        exact Fin.ext (by rw [← hd1, ← hd2, hr1, hr2, hceq])
      calc p2 r = ((S2.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 0).image f).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ q2 r + bq r := Finset.card_union_le _ _
    -- Vertical recurrences for S2 (SWAPPED: q2 goes DOWN via bq, p2 goes UP via bp!)
    have hq2_vert : ∀ r, r + 1 < k → q2 r ≤ q2 (r + 1) + bq (r + 1) := by
      intro r hr
      let f : Fin (k * m) → Fin (k * m) := fun v =>
        if h : v.val + m < k * m then ⟨v.val + m, h⟩ else v
      have hsub : (S2.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 1).image f ⊆
          (S2.filter fun v => v.val / m = r + 1 ∧ (v.val % m) % 2 = 1) ∪
          (B.filter fun v => v.val / m = r + 1 ∧ (v.val % m) % 2 = 1) := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hvS2, hvr, hvc⟩ := Finset.mem_filter.mp hv
        have hltm : v.val + m < k * m := by
          have hdm : v.val / m * m + v.val % m = v.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod v.val m
          have hc : v.val % m < m := Nat.mod_lt _ hm
          have h1 : (r + 2) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
          nlinarith
        have hfv_val : (f v).val = v.val + m := by simp [f, hltm]
        have hfr : (f v).val / m = r + 1 := by rw [hfv_val, Nat.add_div_right _ hm, hvr]
        have hfc : ((f v).val % m) % 2 = 1 := by rw [hfv_val, Nat.add_mod_right]; exact hvc
        have hedge : v.val ∈ tail k m (f v) := by
          rw [mem_tail_iff]; right; right
          exact ⟨hfc, by omega, by omega⟩
        rcases hS2_pred (f v) v hvS2 hedge with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hfr, hfc⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hfr, hfc⟩)
      have hinj : Set.InjOn f ↑(S2.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 1) := by
        intro v1 hv1 v2 hv2 heq
        have hr1 := (Finset.mem_filter.mp hv1).2.1
        have hr2 := (Finset.mem_filter.mp hv2).2.1
        have hlt1 : v1.val + m < k * m := by
          have := Nat.div_add_mod v1.val m; have := Nat.mod_lt v1.val hm
          have : (r + 2) * m ≤ k * m := Nat.mul_le_mul_right m (by omega); nlinarith
        have hlt2 : v2.val + m < k * m := by
          have := Nat.div_add_mod v2.val m; have := Nat.mod_lt v2.val hm
          have : (r + 2) * m ≤ k * m := Nat.mul_le_mul_right m (by omega); nlinarith
        have hval := congrArg Fin.val heq
        simp only [f, dif_pos hlt1, dif_pos hlt2] at hval
        exact Fin.ext (by omega)
      calc q2 r = ((S2.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 1).image f).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ q2 (r + 1) + bq (r + 1) := Finset.card_union_le _ _
    have hp2_vert : ∀ r, r + 1 < k → p2 (r + 1) ≤ p2 r + bp r := by
      intro r hr
      let f : Fin (k * m) → Fin (k * m) := fun v => ⟨v.val - m, by omega⟩
      have hsub : (S2.filter fun v => v.val / m = r + 1 ∧ (v.val % m) % 2 = 0).image f ⊆
          (S2.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 0) ∪
          (B.filter fun v => v.val / m = r ∧ (v.val % m) % 2 = 0) := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hvS2, hvr, hvc⟩ := Finset.mem_filter.mp hv
        have hle : m ≤ v.val := by
          have h1 := Nat.div_add_mod v.val m; rw [hvr] at h1; have h2 : m * 1 ≤ m * (r + 1) := Nat.mul_le_mul_left m (by omega); omega
        have hfr : (f v).val / m = r := by
          dsimp [f]; have := sub_div_self v.val hm hle; omega
        have hfc : ((f v).val % m) % 2 = 0 := by
          dsimp [f]
          have h1 : v.val - m + m = v.val := Nat.sub_add_cancel hle
          have h2 : (v.val - m) % m = v.val % m := by conv_rhs => rw [← h1, Nat.add_mod_right]
          rw [h2]; exact hvc
        have hedge : v.val ∈ tail k m (f v) := by
          rw [mem_tail_iff]; right; left
          exact ⟨hfc, by omega, by dsimp [f]; omega⟩
        rcases hS2_pred (f v) v hvS2 hedge with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hfr, hfc⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hfr, hfc⟩)
      have hinj : Set.InjOn f ↑(S2.filter fun v => v.val / m = r + 1 ∧ (v.val % m) % 2 = 0) := by
        intro v1 hv1 v2 hv2 heq
        have hr1 := (Finset.mem_filter.mp hv1).2.1
        have hr2 := (Finset.mem_filter.mp hv2).2.1
        have hle1 : m ≤ v1.val := by have h1 := Nat.div_add_mod v1.val m; rw [hr1] at h1; have h2 : m * 1 ≤ m * (r + 1) := Nat.mul_le_mul_left m (by omega); omega
        have hle2 : m ≤ v2.val := by have h1 := Nat.div_add_mod v2.val m; rw [hr2] at h1; have h2 : m * 1 ≤ m * (r + 1) := Nat.mul_le_mul_left m (by omega); omega
        have hval := congrArg Fin.val heq; dsimp [f] at hval; exact Fin.ext (by omega)
      calc p2 (r + 1) = ((S2.filter fun v => v.val / m = r + 1 ∧ (v.val % m) % 2 = 0).image f).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ p2 r + bp r := Finset.card_union_le _ _
    have hzero2 : ∀ r < k, b r = 0 → a2 r < m → a2 r = 0 := by
      intro r hr hbr halt
      -- If b r = 0, then on ring r, no vertex is in B, and S is closed under east step -> either S covers ring r (so a2 r = 0) or S is empty on ring r (so S2 covers ring r, a2 r = m)!
      have hnoB : ∀ c (hc : c < m), gridPt k m r c hr hc ∉ B := by
        intro c hc hmemB
        have hpos : 0 < b r := Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hmemB, gridPt_div hm hr hc⟩⟩
        omega
      have hstepS : ∀ c (hc : c < m), gridPt k m r c hr hc ∈ S →
          gridPt k m r ((c + 1) % m) hr (Nat.mod_lt _ hm) ∈ S := by
        intro c hc hmem
        by_contra hnot
        exact hnoB ((c + 1) % m) (Nat.mod_lt _ hm)
          (hB_mem _ hmem _ (by rw [mem_tail_iff]; left; rw [gridPt_div hm hr hc, gridPt_mod hm hr hc]; rfl) hnot)
      by_cases hexS : ∃ c, ∃ (hc : c < m), gridPt k m r c hr hc ∉ S
      · -- S is completely empty on row r, and B is empty on row r -> S2 has all m vertices, contradicting a2 r < m!
        have hnoneS : ∀ c (hc : c < m), gridPt k m r c hr hc ∉ S := by
          have h := row_zero_of_no_east hm (fun c => if hc : c < m then gridPt k m r c hr hc ∈ S else False)
            (fun c hc hP => by simp only [dif_pos hc] at hP; simp only [dif_pos (Nat.mod_lt _ hm)]; exact hstepS c hc hP)
            (by obtain ⟨c, hc, hnc⟩ := hexS; exact ⟨c, hc, by simp [hc, hnc]⟩)
          intro c hc; have h1 := h c hc; simp only [dif_pos hc] at h1; exact h1
        have hge : m ≤ a2 r := by
          let g : Fin m → Fin (k * m) := fun c => gridPt k m r c.val hr c.isLt
          have hginj : Function.Injective g := by
            intro c1 c2 h; have := congrArg Fin.val h; dsimp [g, gridPt] at this; exact Fin.ext (by omega)
          have hgsub : Finset.univ.image g ⊆ S2.filter fun v => v.val / m = r := by
            intro v hv; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
              dsimp only [g]; simp [hnoneS c.val c.isLt, hnoB c.val c.isLt]⟩, gridPt_div hm hr c.isLt⟩
          calc m = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
            _ ≤ a2 r := Finset.card_le_card hgsub
        omega
      · push_neg at hexS
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v hv hdiv
        have hc : v.val % m < m := Nat.mod_lt _ hm
        have hdm : v.val / m * m + v.val % m = v.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod v.val m
        have heq : v = gridPt k m r (v.val % m) hr hc := Fin.ext (by dsimp [gridPt]; rw [← hdiv, hdm])
        exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ (heq ▸ hexS (v.val % m) hc))
    have hbound2 := numBound (k := k) (d := d) (m2 := m / 2) (by omega) a2 b q2 p2 bq bp
      (fun r hr => by have := hb_split r hr; omega)
      (fun r hr => by have := ha2_split r; have := hp2_le_q2 r hr; have := hb_split r hr; omega)
      (fun r hr => by have := ha2_split r; have := hq2_le_p2 r hr; have := hb_split r hr; omega)
      (fun r hr hbr hq => by
        have := ha2_split r; have := hp2_le_q2 r hr; have := hb_split r hr
        exact hzero2 r hr hbr (by omega))
      (fun r hr hbr hp => by
        have := ha2_split r; have := hq2_le_p2 r hr; have := hb_split r hr
        exact hzero2 r hr hbr (by omega))
      hq2_vert hp2_vert r0 hr0 ha2_0 hq2_0 hp2_0 hb_sum
    rw [← ring_card_sum k m hm S2] at hbound2
    dsimp only [s0, d] at hSlo hShi hB_card hbound2 hS2_card; omega

/-! ## Part 4: Main Universal Theorem -/

theorem ring_no_main (k m t w : ℕ)
    (hm_even : m % 2 = 0)
    (hm_big : 2 * (w + 2) ≤ m)
    (hk_big : w + 2 ≤ k)
    (ht_pos : 0 < t)
    (ht_lt : t + 1 < m)
    (hholes : (w + 1) ^ 2 < (k - 1) * (m / 2 - 1))
    (hkm : 3 * (w + 1) ^ 2 + (w + 1) < k * m) :
    ¬ (∀ R : Cl → Prop, (∀ D ∈ clsList (ringGraph k m) 0 t, R D) →
      (∀ (C1 C2 : Cl) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
        (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
          (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
        (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
        R (C1.erase (x, true) ∪ C2.erase (x, false))) → R ∅) := by
  intro der
  let s0 := (w + 1) ^ 2
  have hs0_pos : 1 ≤ s0 := by dsimp [s0]; nlinarith
  have hall : HallBound k m t w s0 := hallBound_ring k m t w hm_even hm_big hk_big hkm
  have h := der (small k m t s0) (small_inputs k m t s0 hs0_pos) (by
    rintro A B x ⟨S, hs, ha⟩ ⟨T, ht, hb⟩ _ _ _ hw
    apply compress k m t w s0 hall (S ∪ T) _ hw _ (consequence k m t S T A B x ha hb)
    exact (Finset.card_union_le S T).trans (by omega))
  obtain ⟨S, hs, he⟩ := h
  obtain ⟨a, ha⟩ := sourceModel k m t s0 hm_even (by omega) (by omega) ht_pos ht_lt hholes S hs
  obtain ⟨p, hp, _⟩ := he a ha
  exact Finset.notMem_empty p hp

end PEqualNP.Outside.L_lib_29675

theorem PEqualNP.Outside.L_lib_29675 :
    let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
      ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
        (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
          (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
            (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
          (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
          R (C1.erase (x, true) ∪ C2.erase (x, false))) →
        R C
    let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
      ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
      (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
      (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
    let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
      (List.range (k * m)).map (fun v =>
        ((v / m) * m + (v % m + 1) % m) ::
          ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
           (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
    ¬ Der (Cls (Ring 16 30) 0 15) 5 ∅
    :=
  PEqualNP.Outside.L_lib_29675.ring_no_main 16 30 15 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
