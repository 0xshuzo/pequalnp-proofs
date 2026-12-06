import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61212_aux

open scoped BigOperators

private abbrev F := ZMod 3
private abbrev Signs (d : ℕ) := Fin d → Bool
private abbrev Vert (d : ℕ) := F ⊕ Fin d

private def sign (b : Bool) : F := if b then 1 else -1

private lemma signViaClassical (b : Bool) :
    @ite F (b = true) (Classical.propDecidable _) 1 (-1) = sign b := by
  cases b <;> simp [sign]

private lemma aligned : ∀ a b : Bool, sign a ≠ -sign b ↔ a = b := by decide +kernel

private lemma threeValues : ∀ a : F, a = 0 ∨ a = 1 ∨ a = -1 := by decide +kernel

private lemma anchorOne : (1 : F) ≠ -1 := by decide +kernel

private lemma nonzeroOne : (1 : F) ≠ 0 := by decide +kernel

private lemma nonzeroNegOne : (-1 : F) ≠ 0 := by decide +kernel

private def Earlier {d : ℕ} (p : Fin d → Vert d) : Prop :=
  ∀ i j, p i = Sum.inr j → j.val < i.val

private def indexValue {d : ℕ} (p : Fin d → Vert d) (earlier : Earlier p)
    (s : Signs d) (i : Fin d) : F :=
  match _hi : p i with
  | .inl c => c + sign (s i)
  | .inr j => indexValue p earlier s j + sign (s i)
termination_by i.val
decreasing_by exact earlier i j _hi

private def value {d : ℕ} (p : Fin d → Vert d) (earlier : Earlier p)
    (s : Signs d) : Vert d → F := Sum.elim id (indexValue p earlier s)

private lemma valueRule {d : ℕ} (p : Fin d → Vert d) (earlier : Earlier p)
    (s : Signs d) (i : Fin d) :
    value p earlier s (.inr i) = value p earlier s (p i) + sign (s i) := by
  change indexValue p earlier s i = _
  rw [indexValue]
  cases h : p i <;> simp [value]

private lemma valueUnique {d : ℕ} (p : Fin d → Vert d) (earlier : Earlier p)
    (s : Signs d) (y : Vert d → F) (ha : ∀ z, y (.inl z) = z)
    (hy : ∀ j, y (.inr j) = y (p j) + sign (s j)) (v : Vert d) :
    y v = value p earlier s v := by
  cases v with
  | inl z => exact ha z
  | inr i =>
    apply (measure (fun j : Fin d => j.val)).wf.induction i
    intro j ih
    rw [hy j, valueRule]
    congr 1
    cases h : p j with
    | inl c => exact ha c
    | inr k => exact ih k (earlier j k h)

private def Affine {d : ℕ} (f : Signs d → F) : Prop :=
  ∃ b : F, ∃ a : Fin d → F, ∀ s, f s = b + ∑ j, a j * sign (s j)

private lemma affineConst (d : ℕ) (c : F) : Affine (fun _ : Signs d => c) :=
  ⟨c, fun _ => 0, by simp⟩

private lemma affineCoord {d : ℕ} (i : Fin d) : Affine (fun s => sign (s i)) := by
  refine ⟨0, fun j => if j = i then 1 else 0, ?_⟩
  intro s
  simp [ite_mul]

private lemma affineAdd {d : ℕ} {f g : Signs d → F} (hf : Affine f) (hg : Affine g) :
    Affine (fun s => f s + g s) := by
  obtain ⟨b, a, ha⟩ := hf
  obtain ⟨c, e, he⟩ := hg
  refine ⟨b + c, fun i => a i + e i, ?_⟩
  intro s
  simp only [ha, he, add_mul, Finset.sum_add_distrib]
  ac_rfl

private lemma affineSub {d : ℕ} {f g : Signs d → F} (hf : Affine f) (hg : Affine g) :
    Affine (fun s => f s - g s) := by
  obtain ⟨b, a, ha⟩ := hf
  obtain ⟨c, e, he⟩ := hg
  refine ⟨b - c, fun i => a i - e i, ?_⟩
  intro s
  change f s - g s = (b - c) + ∑ j, (a j - e j) * sign (s j)
  rw [ha, he]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  abel

private lemma valueAffine {d : ℕ} (p : Fin d → Vert d) (earlier : Earlier p) (v : Vert d) :
    Affine (fun s => value p earlier s v) := by
  cases v with
  | inl c => exact affineConst d c
  | inr i =>
    apply (measure (fun j : Fin d => j.val)).wf.induction i
    intro j ih
    have step : Affine (fun s => value p earlier s (p j)) := by
      cases h : p j with
      | inl c => exact affineConst d c
      | inr k => exact ih k (earlier j k h)
    simpa only [← valueRule p earlier _ j] using affineAdd step (affineCoord j)

private def anchor (b c : F) : F := if c = 1 then b else 0

private def before {d : ℕ} (a : Fin d → F) (c : F) (bound : ℕ) : Finset (Fin d) :=
  Finset.univ.filter (fun i => i.val < bound ∧ a i = c)

private lemma mem_prefix {d : ℕ} (a : Fin d → F) (c : F) (bound : ℕ) (j : Fin d) :
    j ∈ before a c bound ↔ j.val < bound ∧ a j = c := by simp [before]

private def last {d : ℕ} (b : F) (a : Fin d → F) (c : F) (bound : ℕ) : Vert d :=
  if nonempty : (before a c bound).Nonempty then
    .inr ((before a c bound).max' nonempty)
  else .inl (anchor b c)

private def realizeParent {d : ℕ} (b : F) (a : Fin d → F) (i : Fin d) : Vert d :=
  if a i = 0 then .inl 0 else last b a (a i) i.val

private lemma earlierParent {d : ℕ} (b : F) (a : Fin d → F) : Earlier (realizeParent b a) := by
  intro i j hij
  unfold realizeParent last at hij
  split at hij
  · contradiction
  · split at hij
    · rename_i hmax
      have he := Sum.inr.inj hij
      have hm := (before a (a i) i.val).max'_mem hmax
      rw [he] at hm
      exact ((mem_prefix a (a i) i.val j).mp hm).1
    · contradiction

private def realized {d : ℕ} (b : F) (a : Fin d → F) (s : Signs d) : Vert d → F
  | .inl c => c
  | .inr j => if a j = 0 then sign (s j)
      else anchor b (a j) + ∑ i ∈ before a (a j) (j.val + 1), sign (s i)

private lemma realizedLast {d : ℕ} (b : F) (a : Fin d → F) (s : Signs d)
    (c : F) (hc : c ≠ 0) (bound : ℕ) :
    realized b a s (last b a c bound) = anchor b c + ∑ i ∈ before a c bound, sign (s i) := by
  unfold last
  split
  · rename_i h
    let j := (before a c bound).max' h
    have hjm : j ∈ before a c bound := (before a c bound).max'_mem h
    obtain ⟨hjb, hjc⟩ := (mem_prefix a c bound j).mp hjm
    have he : before a c (j.val + 1) = before a c bound := by
      ext i
      simp only [mem_prefix]
      constructor
      · rintro ⟨hi, hc'⟩
        exact ⟨by omega, hc'⟩
      · intro hi
        have hiMax : i ≤ j := (before a c bound).le_max' _ ((mem_prefix a c bound i).mpr hi)
        exact ⟨by change i.val ≤ j.val at hiMax; omega, hi.2⟩
    change realized b a s (.inr j) = _
    simp only [realized, hjc, ite_eq_right hc, he]
  · rename_i h
    have he : before a c bound = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [realized, he]

private lemma realizedRule {d : ℕ} (b : F) (a : Fin d → F) (s : Signs d) (j : Fin d) :
    realized b a s (.inr j) = realized b a s (realizeParent b a j) + sign (s j) := by
  by_cases hj : a j = 0
  · simp [realized, realizeParent, hj]
  · simp only [realizeParent, ite_eq_right hj]
    change (if a j = 0 then sign (s j) else
      anchor b (a j) + ∑ i ∈ before a (a j) (j.val + 1), sign (s i)) =
        realized b a s (last b a (a j) j.val) + sign (s j)
    rw [ite_eq_right hj, realizedLast b a s _ hj]
    have he : before a (a j) (j.val + 1) = insert j (before a (a j) j.val) := by
      ext i
      simp only [mem_prefix, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hc⟩
        by_cases he : i = j
        · exact Or.inl he
        · right
          have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
          exact ⟨by omega, hc⟩
      · rintro (rfl | ⟨hlt, hc⟩)
        · simp
        · exact ⟨by omega, hc⟩
    rw [he, Finset.sum_insert (by simp [mem_prefix])]
    ac_rfl

private lemma realizedDifference {d : ℕ} (b : F) (a : Fin d → F) (s : Signs d) :
    realized b a s (last b a 1 d) - realized b a s (last b a (-1) d) =
      b + ∑ i, a i * sign (s i) := by
  rw [realizedLast b a s 1 nonzeroOne, realizedLast b a s (-1) nonzeroNegOne]
  simp only [anchor, ite_eq_right (Ne.symm anchorOne), zero_add]
  rw [add_sub_assoc]
  congr 1
  have split (c : F) : (∑ i ∈ before a c d, sign (s i)) =
      ∑ i, if a i = c then sign (s i) else 0 := by
    simp only [before, Fin.is_lt, true_and, Finset.sum_filter]
  rw [split 1, split (-1), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases threeValues (a i) with h | h | h
  · simp [h, nonzeroOne.symm, nonzeroNegOne.symm]
  · simp [h, anchorOne]
  · simp [h, anchorOne.symm]

private abbrev Sample (r d : ℕ) := Signs r × Signs d

private def Legal {r d : ℕ} (t : Signs r) (p : Fin d → Vert d) (u v : Vert d)
    (s : Sample r d) : Prop :=
  (∀ i, sign (s.1 i) ≠ -sign (t i)) ∧
    ∃ y : Vert d → F, (∀ z, y (.inl z) = z) ∧
      (∀ j, y (.inr j) = y (p j) + sign (s.2 j)) ∧ y u ≠ y v

private def Covers {r d : ℕ} (B : Finset (Sample r d)) : Prop :=
  ∀ (t : Signs r) (p : Fin d → Vert d),
    Earlier p → ∀ u v : Vert d, (∃ s, Legal t p u v s) → ∃ s ∈ B, Legal t p u v s

private def Determines {r d : ℕ} (B : Finset (Sample r d)) : Prop :=
  ∀ (t : Signs r) (a : Fin d → F) (b : F),
    (∀ s ∈ B, s.1 = t → b + ∑ j, a j * sign (s.2 j) = 0) → b = 0 ∧ ∀ j, a j = 0

private lemma matchTag {r : ℕ} (x t : Signs r) :
    (∀ i, sign (x i) ≠ -sign (t i)) ↔ x = t := by
  constructor
  · intro h
    exact funext fun i => (aligned (x i) (t i)).mp (h i)
  · rintro rfl i
    exact (aligned (x i) (x i)).mpr rfl

private lemma legalValue {r d : ℕ} (t : Signs r) (p : Fin d → Vert d) (hp : Earlier p)
    (u v : Vert d) (s : Sample r d) :
    Legal t p u v s ↔ s.1 = t ∧ value p hp s.2 u ≠ value p hp s.2 v := by
  constructor
  · rintro ⟨ht, y, hy0, hy, hne⟩
    have hyv := valueUnique p hp s.2 y hy0 hy
    exact ⟨(matchTag s.1 t).mp ht, fun he => hne ((hyv u).trans (he.trans (hyv v).symm))⟩
  · rintro ⟨rfl, hne⟩
    refine ⟨(matchTag s.1 s.1).mpr rfl, value p hp s.2, fun _ => rfl, ?_, hne⟩
    exact valueRule p hp s.2

private def flip {d : ℕ} (which : Option (Fin d)) (i : Fin d) : Bool :=
  match which with
  | none => true
  | some j => decide (i ≠ j)

private lemma evaluationsDetermine {d : ℕ} (a : Fin d → F) (b : F)
    (h : ∀ q : Option (Fin d), b + ∑ j, a j * sign (flip q j) = 0) :
    b = 0 ∧ ∀ j, a j = 0 := by
  have two : (1 - (-1) : F) ≠ 0 := by decide +kernel
  have hcoeff (j : Fin d) : a j = 0 := by
    have hsum : (∑ i, a i * (sign (flip none i) - sign (flip (some j) i))) = 0 := by
      calc
        _ = (b + ∑ i, a i * sign (flip none i)) - (b + ∑ i, a i * sign (flip (some j) i)) := by
          simp [mul_sub, Finset.sum_sub_distrib]
        _ = 0 := by rw [h none, h (some j), sub_self]
    rw [Finset.sum_eq_single j] at hsum
    · have hz : a j * (1 - (-1)) = 0 := by simpa [flip, sign] using hsum
      exact (mul_eq_zero.mp hz).resolve_right two
    · intro i _ hij
      simp [flip, sign, hij]
    · simp
  exact ⟨by simpa [hcoeff] using h none, hcoeff⟩

private lemma equivalence {r d : ℕ} (B : Finset (Sample r d)) : Covers B ↔ Determines B := by
  constructor
  · intro cover t a b hz
    apply evaluationsDetermine a b
    intro q
    by_contra hnonzero
    let p := realizeParent b a
    let u := last b a 1 d
    let v := last b a (-1) d
    let z : Sample r d := (t, flip q)
    have leg : Legal t p u v z := by
      refine ⟨(matchTag t t).mpr rfl, realized b a z.2, fun _ => rfl, realizedRule b a z.2, ?_⟩
      intro he
      apply hnonzero
      rw [← realizedDifference b a z.2]
      exact sub_eq_zero.mpr he
    obtain ⟨s, hs, ht, y, hy0, hy, hne⟩ := cover t p (earlierParent b a) u v ⟨z, leg⟩
    have equal (w : Vert d) : y w = realized b a s.2 w :=
      (valueUnique p (earlierParent b a) s.2 y hy0 hy w).trans
        (valueUnique p (earlierParent b a) s.2 (realized b a s.2) (fun _ => rfl) (realizedRule b a s.2) w).symm
    have hzero := hz s hs ((matchTag s.1 t).mp ht)
    have hsame : realized b a s.2 u = realized b a s.2 v :=
      sub_eq_zero.mp ((realizedDifference b a s.2).trans hzero)
    exact hne ((equal u).trans (hsame.trans (equal v).symm))
  · intro det t p hp u v hsome
    by_contra hnone
    obtain ⟨b, a, hAffine⟩ := affineSub (valueAffine p hp u) (valueAffine p hp v)
    have evalZero (s : Sample r d) (hs : s ∈ B) (ht : s.1 = t) :
        b + ∑ j, a j * sign (s.2 j) = 0 := by
      rw [← hAffine s.2]
      by_contra hn
      apply hnone
      exact ⟨s, hs, (legalValue t p hp u v s).mpr ⟨ht, fun he => hn (sub_eq_zero.mpr he)⟩⟩
    obtain ⟨hb, ha⟩ := det t a b evalZero
    obtain ⟨s, hs⟩ := hsome
    have hd := (legalValue t p hp u v s).mp hs
    exact hd.2 (sub_eq_zero.mp (by simpa [hb, ha] using hAffine s.2))

private def slice {r d : ℕ} (B : Finset (Sample r d)) (t : Signs r) : Finset (Sample r d) :=
  B.filter (fun s => s.1 = t)

private lemma sliceCount {r d : ℕ} (B : Finset (Sample r d)) (det : Determines B) (t : Signs r) :
    d + 1 ≤ (slice B t).card := by
  let eval (c : F × (Fin d → F)) (s : {s // s ∈ slice B t}) : F :=
    c.1 + ∑ i, c.2 i * sign (s.val.2 i)
  have hinj : Function.Injective eval := by
    intro x y hxy
    have hzero (s : Sample r d) (hs : s ∈ B) (ht : s.1 = t) :
        (x.1 - y.1) + ∑ i, (x.2 i - y.2 i) * sign (s.2 i) = 0 := by
      have hm : s ∈ slice B t := Finset.mem_filter.mpr ⟨hs, ht⟩
      have hEq := congrFun hxy ⟨s, hm⟩
      change x.1 + ∑ i, x.2 i * sign (s.2 i) = y.1 + ∑ i, y.2 i * sign (s.2 i) at hEq
      simpa [sub_mul, Finset.sum_sub_distrib, sub_add_sub_comm] using sub_eq_zero.mpr hEq
    obtain ⟨hc, hv⟩ := det t (fun i => x.2 i - y.2 i) (x.1 - y.1) hzero
    exact Prod.ext (sub_eq_zero.mp hc) (funext fun i => sub_eq_zero.mp (hv i))
  have powers := Fintype.card_le_of_injective eval hinj
  have hp : 3 ^ (d + 1) ≤ 3 ^ (slice B t).card := by
    simpa [Fintype.card_prod, Fintype.card_fun, ZMod.card, pow_succ, Nat.mul_comm] using powers
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (3 : ℕ))).mp hp

private lemma cardLower {r d : ℕ} (B : Finset (Sample r d)) (hB : Covers B) :
    2 ^ r * (d + 1) ≤ B.card := by
  have fibers : B.card = ∑ t : Signs r, (slice B t).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  calc
    2 ^ r * (d + 1) = ∑ _t : Signs r, (d + 1) := by simp
    _ ≤ ∑ t : Signs r, (slice B t).card :=
      Finset.sum_le_sum fun t _ => sliceCount B ((equivalence B).mp hB) t
    _ = B.card := fibers.symm

private lemma flipInjective (d : ℕ) : Function.Injective (flip (d := d)) := by
  intro a b he
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j => have h := congrFun he j; simp [flip] at h
  | some i =>
    cases b with
    | none => have h := congrFun he i; simp [flip] at h
    | some j =>
      have h := congrFun he i
      have hij : i = j := by simpa [flip] using h.symm
      simp [hij]

private lemma cardUpper (r d : ℕ) : ∃ B : Finset (Sample r d), Covers B ∧ B.card = 2^r*(d+1) := by
  let code (s : Signs r × Option (Fin d)) : Sample r d := (s.1, flip s.2)
  let B := (Finset.univ : Finset (Signs r × Option (Fin d))).image code
  refine ⟨B, (equivalence B).mpr ?_, ?_⟩
  · intro t a b zero
    refine evaluationsDetermine a b fun q => zero (code (t, q)) ?_ rfl
    exact Finset.mem_image.mpr ⟨(t, q), Finset.mem_univ _, rfl⟩
  · have inj : Function.Injective code := by
      intro x y h
      have ht : x.1 = y.1 := congrArg (fun s : Sample r d => s.1) h
      have hd : flip x.2 = flip y.2 := congrArg (fun s : Sample r d => s.2) h
      exact Prod.ext ht (flipInjective d hd)
    change ((Finset.univ : Finset (Signs r × Option (Fin d))).image code).card = _
    rw [Finset.card_image_of_injective _ inj]
    simp [Fintype.card_prod]

end PEqualNP.Outside.L_meta_61212_aux

open PEqualNP.Outside.L_meta_61212_aux in
theorem PEqualNP.Outside.L_meta_61212 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ r d : ℕ,
  let F := ZMod 3
  let T := Fin r → Bool
  let D := Fin d → Bool
  let S := T × D
  let V := F ⊕ Fin d
  let sign := fun b : Bool => if b then (1 : F) else -1
  let legal := fun (t : T) (p : Fin d → V) (u v : V) (s : S) =>
    (∀ i, sign (s.1 i) ≠ -sign (t i)) ∧
    ∃ y : V → F, (∀ z : F, y (Sum.inl z) = z) ∧
      (∀ j, y (Sum.inr j) = y (p j) + sign (s.2 j)) ∧ y u ≠ y v
  let covers := fun (B : Finset S) => ∀ (t : T) (p : Fin d → V),
    (∀ i j, p i = Sum.inr j → j.val < i.val) → ∀ u v : V,
      (∃ s : S, legal t p u v s) → ∃ s ∈ B, legal t p u v s
  let determines := fun (B : Finset S) => ∀ (t : T) (a : Fin d → F) (b : F),
    (∀ s ∈ B, s.1 = t → b + (∑ j : Fin d, a j * sign (s.2 j)) = 0) →
    b = 0 ∧ ∀ j, a j = 0
  (∀ B : Finset S, covers B ↔ determines B) ∧
    (∀ B : Finset S, covers B → 2^r*(d+1) ≤ B.card) ∧
    ∃ B : Finset S, covers B ∧ B.card = 2^r*(d+1) := by
  classical
  intro r d
  simp only [signViaClassical]
  exact ⟨equivalence, cardLower, cardUpper r d⟩
