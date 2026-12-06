import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2520_aux

variable {α : Type*} [DecidableEq α]

def FourP (k : ℕ) (g : Finset α → ℤ) : Prop :=
  ∀ (P : Finset α) (i j l m : α), P.card+2 = k →
    i ∉ P → j ∉ P → l ∉ P → m ∉ P → i ≠ j → i ≠ l → i ≠ m →
    j ≠ l → j ≠ m → l ≠ m →
    min (g (insert i (insert l P)) + g (insert j (insert m P)))
        (g (insert i (insert m P)) + g (insert j (insert l P))) ≤
      g (insert i (insert j P)) + g (insert l (insert m P))

lemma sum_pair (a : α → ℤ) (P : Finset α) (u w : α) (hu : u ∉ P) (hw : w ∉ P) (huw : u ≠ w) :
    ∑ v ∈ insert u (insert w P), a v = a u + a w + ∑ v ∈ P, a v := by
  rw [Finset.sum_insert (by simp [huw, hu]), Finset.sum_insert hw]; ring

lemma four_add {k : ℕ} {g : Finset α → ℤ} (hg : FourP k g) (a : α → ℤ) :
    FourP k (fun S => g S + ∑ i ∈ S, a i) := by
  intro P i j l m hk hi hj hl hm hij hil him hjl hjm hlm
  have := hg P i j l m hk hi hj hl hm hij hil him hjl hjm hlm
  simp only
  rw [sum_pair a P i l hi hl hil, sum_pair a P j m hj hm hjm, sum_pair a P i m hi hm him,
    sum_pair a P j l hj hl hjl, sum_pair a P i j hi hj hij, sum_pair a P l m hl hm hlm]
  rw [min_le_iff] at this ⊢
  rcases this with h | h
  · left; linarith
  · right; linarith

lemma card_sdiff_symm (X Y : Finset α) (h : X.card = Y.card) : (Y \ X).card = (X \ Y).card := by
  have h1 := Finset.card_sdiff_add_card_inter X Y
  have h2 := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm] at h2
  omega

lemma exc {k : ℕ} {g : Finset α → ℤ} (hg : FourP k g) :
    ∀ d : ℕ, ∀ X Y : Finset α, X.card = k → Y.card = k → (X \ Y).card = d →
    ∀ x ∈ X, x ∉ Y → ∃ y ∈ Y, y ∉ X ∧
      g (insert y (X.erase x)) + g (insert x (Y.erase y)) ≤ g X + g Y := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro X Y hX hY hd x hxX hxY
  have hcardYX : (Y \ X).card = (X \ Y).card := card_sdiff_symm X Y (by omega)
  by_cases hx' : ∃ x' ∈ X, x' ∉ Y ∧ x' ≠ x
  · obtain ⟨x0, hx0X, hx0Y, hx0x⟩ := hx'
    by_contra hcon
    push Not at hcon
    obtain ⟨y0, hy0⟩ : (Y \ X).Nonempty := by
      rw [← Finset.card_pos, hcardYX]; exact Finset.card_pos.mpr ⟨x, by simp [hxX, hxY]⟩
    have hS : ((Y \ X) ×ˢ ((X \ Y).erase x)).Nonempty :=
      ⟨(y0, x0), by simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_sdiff]; exact ⟨Finset.mem_sdiff.mp hy0, hx0x, hx0X, hx0Y⟩⟩
    obtain ⟨⟨y, x'⟩, hmem, hmin⟩ := Finset.exists_min_image _
      (fun p : α × α => g (insert p.2 (Y.erase p.1)) + g (insert p.1 (X.erase x))) hS
    simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_sdiff] at hmem
    obtain ⟨⟨hyY, hyX⟩, hx'x, hx'X, hx'Y⟩ := hmem
    set Z := insert x' (Y.erase y) with hZdef
    have hZcard : Z.card = k := by
      rw [Finset.card_insert_of_notMem (by simp [hx'Y]), Finset.card_erase_of_mem hyY]
      have : 0 < Y.card := Finset.card_pos.mpr ⟨y, hyY⟩
      omega
    have hXZ : X \ Z = (X \ Y).erase x' := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Z]
      constructor
      · rintro ⟨hvX, hv⟩; push Not at hv; exact ⟨hv.1, hvX, fun h => hv.2 (by rintro rfl; exact hyX hvX) h⟩
      · rintro ⟨hvx', hvX, hvY⟩
        refine ⟨hvX, ?_⟩; push Not; exact ⟨hvx', fun _ => hvY⟩
    have hlt : (X \ Z).card < d := by
      rw [hXZ, ← hd]; exact Finset.card_erase_lt_of_mem (by simp [hx'X, hx'Y])
    have hxZ : x ∉ Z := by
      simp only [Z, Finset.mem_insert, Finset.mem_erase]; push Not
      exact ⟨fun h => hx'x h.symm, fun _ => hxY⟩
    obtain ⟨y2, hy2Z, hy2X, hIH⟩ := ih _ hlt X Z hX hZcard rfl x hxX hxZ
    have hy2x' : y2 ≠ x' := fun h => hy2X (h ▸ hx'X)
    have hy2Y : y2 ∈ Y.erase y := by
      simp only [Z, Finset.mem_insert] at hy2Z
      rcases hy2Z with h | h
      · exact absurd h hy2x'
      · exact h
    rw [Finset.mem_erase] at hy2Y
    obtain ⟨hy2y, hy2Y⟩ := hy2Y
    set P := (Y.erase y).erase y2 with hP
    have hPcard : P.card + 2 = k := by
      rw [hP, Finset.card_erase_of_mem (by simp [hy2y, hy2Y]), Finset.card_erase_of_mem hyY]
      have : 2 ≤ Y.card := by
        have : ({y, y2} : Finset α) ⊆ Y := by
          intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
        have h2 := Finset.card_le_card this
        rw [Finset.card_pair (Ne.symm hy2y)] at h2; exact h2
      omega
    have hyP : y ∉ P := by simp [P]
    have hy2P : y2 ∉ P := by simp [P]
    have hxP : x ∉ P := by simp [P, hxY]
    have hx'P : x' ∉ P := by simp [P, hx'Y]
    have hyx : y ≠ x := fun h => hyX (h ▸ hxX)
    have hyx' : y ≠ x' := fun h => hyX (h ▸ hx'X)
    have hy2x : y2 ≠ x := fun h => hy2X (h ▸ hxX)
    have hxx' : x ≠ x' := fun h => hx'x h.symm
    have h4 := hg P y y2 x x' hPcard hyP hy2P hxP hx'P (Ne.symm hy2y) hyx hyx' hy2x hy2x' hxx'
    have E1 : insert y (insert y2 P) = Y := by
      ext v; simp only [P, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | rfl | ⟨_, _, h⟩) <;> assumption
      · intro hv; by_cases h1 : v = y; · exact Or.inl h1
        by_cases h2 : v = y2; · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ⟨h2, h1, hv⟩)
    have E2 : insert x (insert x' P) = insert x (Z.erase y2) := by
      ext v; simp only [P, Z, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (h | h | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · subst h; exact Or.inr ⟨hy2x'.symm, Or.inl rfl⟩
        · exact Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩
      · rintro (h | ⟨h1, h | ⟨h2, h3⟩⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    have E3 : insert y (insert x P) = insert x (Y.erase y2) := by
      ext v; simp only [P, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (h | h | ⟨h1, h2, h3⟩)
        · subst h; exact Or.inr ⟨Ne.symm hy2y, hyY⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h3⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inr (Or.inl h)
        · by_cases h3 : v = y; · exact Or.inl h3
          exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
    have E4 : insert y2 (insert x' P) = Z := by
      ext v; simp only [P, Z, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (h | h | ⟨h1, h2, h3⟩)
        · subst h; exact Or.inr ⟨hy2y, hy2Y⟩
        · exact Or.inl h
        · exact Or.inr ⟨h2, h3⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inr (Or.inl h)
        · by_cases h3 : v = y2; · exact Or.inl h3
          exact Or.inr (Or.inr ⟨h3, h1, h2⟩)
    have E5 : insert y (insert x' P) = insert x' (Y.erase y2) := by
      ext v; simp only [P, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (h | h | ⟨h1, h2, h3⟩)
        · subst h; exact Or.inr ⟨Ne.symm hy2y, hyY⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h3⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inr (Or.inl h)
        · by_cases h3 : v = y; · exact Or.inl h3
          exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
    have E6 : insert y2 (insert x P) = insert x (Y.erase y) := by
      ext v; simp only [P, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (h | h | ⟨h1, h2, h3⟩)
        · subst h; exact Or.inr ⟨hy2y, hy2Y⟩
        · exact Or.inl h
        · exact Or.inr ⟨h2, h3⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inr (Or.inl h)
        · by_cases h3 : v = y2; · exact Or.inl h3
          exact Or.inr (Or.inr ⟨h3, h1, h2⟩)
    rw [E1, E2, E3, E4, E5, E6] at h4
    have hm := hmin (y2, x') (by
      simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_sdiff]
      exact ⟨⟨hy2Y, hy2X⟩, hx'x, hx'X, hx'Y⟩)
    simp only at hm
    have V1 := hcon y hyY hyX
    have V2 := hcon y2 hy2Y hy2X
    rw [min_le_iff] at h4
    rcases h4 with h | h <;> linarith
  · push Not at hx'
    obtain ⟨y, hy⟩ : (Y \ X).Nonempty := by
      rw [← Finset.card_pos, hcardYX]; exact Finset.card_pos.mpr ⟨x, by simp [hxX, hxY]⟩
    have hXY1 : X \ Y = {x} := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact hx' v h1 h2
      · rintro rfl; exact ⟨hxX, hxY⟩
    have hYX1 : Y \ X = {y} := by
      have : (Y \ X).card = 1 := by rw [hcardYX, hXY1]; simp
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp this
      rw [hw] at hy ⊢; simp at hy; rw [hy]
    rw [Finset.mem_sdiff] at hy
    refine ⟨y, hy.1, hy.2, ?_⟩
    have F1 : insert y (X.erase x) = Y := by
      ext v; simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact hy.1
        · by_contra h3; exact h1 (hx' v h2 h3)
      · intro hv; by_cases h3 : v ∈ X
        · exact Or.inr ⟨fun h => hxY (h ▸ hv), h3⟩
        · left; have : v ∈ Y \ X := Finset.mem_sdiff.mpr ⟨hv, h3⟩
          rw [hYX1] at this; simpa using this
    have F2 : insert x (Y.erase y) = X := by
      ext v; simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact hxX
        · by_contra h3; apply h1; have : v ∈ Y \ X := Finset.mem_sdiff.mpr ⟨h2, h3⟩
          rw [hYX1] at this; simpa using this
      · intro hv; by_cases h3 : v ∈ Y
        · exact Or.inr ⟨fun h => hy.2 (h ▸ hv), h3⟩
        · left; exact hx' v hv h3
    rw [F1, F2]; linarith

lemma sep {k : ℕ} {g : Finset α → ℤ} (hg : FourP k g) (I U : Finset α) (hIU : I ⊆ U)
    (Y : Finset α) (hY : Y.card = k ∧ ∀ T : Finset α, T.card = k → g Y ≤ g T) (hYU : Y ⊆ U) :
    ∀ m : ℕ, ∀ X : Finset α, (X.card = k ∧ ∀ T : Finset α, T.card = k → g X ≤ g T) →
      I ⊆ X → (X \ U).card = m →
    ∃ Z : Finset α, (Z.card = k ∧ ∀ T : Finset α, T.card = k → g Z ≤ g T) ∧ I ⊆ Z ∧ Z ⊆ U := by
  intro m
  induction m with
  | zero =>
    intro X hX hIX hm
    refine ⟨X, hX, hIX, ?_⟩
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hm; exact hm
  | succ m ih =>
    intro X hX hIX hm
    obtain ⟨x, hx⟩ : (X \ U).Nonempty := by rw [← Finset.card_pos, hm]; omega
    rw [Finset.mem_sdiff] at hx
    have hxY : x ∉ Y := fun h => hx.2 (hYU h)
    obtain ⟨y, hyY, hyX, hle⟩ := exc hg _ X Y hX.1 hY.1 rfl x hx.1 hxY
    have hX'card : (insert y (X.erase x)).card = k := by
      rw [Finset.card_insert_of_notMem (by simp [hyX]), Finset.card_erase_of_mem hx.1]
      have : 0 < X.card := Finset.card_pos.mpr ⟨x, hx.1⟩
      have := hX.1; omega
    have hY'card : (insert x (Y.erase y)).card = k := by
      rw [Finset.card_insert_of_notMem (by simp [hxY]), Finset.card_erase_of_mem hyY]
      have : 0 < Y.card := Finset.card_pos.mpr ⟨y, hyY⟩
      have := hY.1; omega
    have h1 := hX.2 _ hX'card
    have h2 := hY.2 _ hY'card
    refine ih (insert y (X.erase x)) ⟨hX'card, fun T hT => ?_⟩ ?_ ?_
    · have := hX.2 T hT; linarith
    · intro v hv
      have hvx : v ≠ x := by rintro rfl; exact hx.2 (hIU hv)
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvx, hIX hv⟩)
    · have : insert y (X.erase x) \ U = (X \ U).erase x := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨h | ⟨h1, h2⟩, h3⟩
          · exact absurd (h ▸ hYU hyY) h3
          · exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
      rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hx), hm]; rfl

lemma box_cases (P T : Finset α) (i j l m : α) (hi : i ∉ P) (hj : j ∉ P) (hl : l ∉ P) (hm : m ∉ P)
    (hT : T.card = P.card + 2) (hPT : P ⊆ T) (hTQ : ∀ v ∈ T, v ∈ P ∨ v = i ∨ v = j ∨ v = l ∨ v = m) :
    T = insert i (insert j P) ∨ T = insert i (insert l P) ∨ T = insert i (insert m P) ∨
    T = insert j (insert l P) ∨ T = insert j (insert m P) ∨ T = insert l (insert m P) := by
  have hc : (T \ P).card = 2 := by rw [Finset.card_sdiff_of_subset hPT]; omega
  obtain ⟨u, w, huw, hTP⟩ := Finset.card_eq_two.mp hc
  have hTe : T = insert u (insert w P) := by
    ext v; simp only [Finset.mem_insert]
    constructor
    · intro hv; by_cases hvP : v ∈ P
      · exact Or.inr (Or.inr hvP)
      · have : v ∈ T \ P := Finset.mem_sdiff.mpr ⟨hv, hvP⟩
        rw [hTP] at this; simp at this; tauto
    · rintro (h | h | h)
      · have : u ∈ T \ P := by rw [hTP]; simp
        exact h ▸ (Finset.mem_sdiff.mp this).1
      · have : w ∈ T \ P := by rw [hTP]; simp
        exact h ▸ (Finset.mem_sdiff.mp this).1
      · exact hPT h
  have hu : u = i ∨ u = j ∨ u = l ∨ u = m := by
    have h1 : u ∈ T \ P := by rw [hTP]; simp
    rw [Finset.mem_sdiff] at h1
    rcases hTQ u h1.1 with h | h
    · exact absurd h h1.2
    · exact h
  have hw : w = i ∨ w = j ∨ w = l ∨ w = m := by
    have h1 : w ∈ T \ P := by rw [hTP]; simp
    rw [Finset.mem_sdiff] at h1
    rcases hTQ w h1.1 with h | h
    · exact absurd h h1.2
    · exact h
  subst hTe
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl huw
    | (simp only [Finset.insert_comm]; done)
    | tauto
    | (left; exact Finset.insert_comm _ _ _)
    | (right; left; exact Finset.insert_comm _ _ _)
    | (right; right; left; exact Finset.insert_comm _ _ _)
    | (right; right; right; left; exact Finset.insert_comm _ _ _)
    | (right; right; right; right; left; exact Finset.insert_comm _ _ _)
    | (right; right; right; right; right; exact Finset.insert_comm _ _ _)

set_option maxHeartbeats 1000000 in
lemma single_four [Fintype α] (k : ℕ) (f : Finset α → ℤ)
    (hs : ∀ (a : α → ℤ) (i j : α), i ≠ j →
      (∃ X : Finset α, (X.card = k ∧ ∀ T : Finset α, T.card = k →
          f X + ∑ v ∈ X, a v ≤ f T + ∑ v ∈ T, a v) ∧ i ∈ X) →
      (∃ Y : Finset α, (Y.card = k ∧ ∀ T : Finset α, T.card = k →
          f Y + ∑ v ∈ Y, a v ≤ f T + ∑ v ∈ T, a v) ∧ j ∉ Y) →
      ∃ Z : Finset α, (Z.card = k ∧ ∀ T : Finset α, T.card = k →
          f Z + ∑ v ∈ Z, a v ≤ f T + ∑ v ∈ T, a v) ∧ i ∈ Z ∧ j ∉ Z) :
    FourP k f := by
  intro P i j l m hk hi hj hl hm hij hil him hjl hjm hlm
  by_contra hcon
  rw [not_le, lt_min_iff] at hcon
  obtain ⟨hA, hB⟩ := hcon
  set bnd : ℤ := ∑ T : Finset α, |f T| with hbnd
  have hb : ∀ T, |f T| ≤ bnd := fun T =>
    Finset.single_le_sum (f := fun T => |f T|) (fun _ _ => abs_nonneg _) (Finset.mem_univ T)
  have hb0 : 0 ≤ bnd := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  set al : ℤ := 1 + f (insert i (insert j P)) - f (insert i (insert l P)) with hal
  set am : ℤ := 1 + f (insert i (insert j P)) - f (insert i (insert m P)) with ham
  set ai : ℤ := f (insert l (insert m P)) + al + am - f (insert i (insert j P)) with hai
  set s : α → ℤ := fun v => if v = i then ai else if v = j then 0 else if v = l then al
    else if v = m then am else 0 with hsdef
  set S : ℤ := ∑ v : α, |s v| with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  set M : ℤ := 2 * bnd + 2 * S + 1 with hM
  set c : α → ℤ := fun v => if v ∈ P then -1 else if (v = i ∨ v = j ∨ v = l ∨ v = m) then 0 else 1
    with hcdef
  set a : α → ℤ := fun v => M * c v + s v with hadef
  have hsum : ∀ T : Finset α, ∑ v ∈ T, a v = M * ∑ v ∈ T, c v + ∑ v ∈ T, s v := by
    intro T; simp only [a]; rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hsS : ∀ T : Finset α, |∑ v ∈ T, s v| ≤ S := fun T =>
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun _ _ _ => abs_nonneg _))
  have hcP : ∑ v ∈ P, c v = -(P.card : ℤ) := by
    rw [Finset.sum_congr rfl (fun v hv => show c v = -1 by simp [c, hv])]; simp
  have hsP : ∑ v ∈ P, s v = 0 := by
    apply Finset.sum_eq_zero; intro v hv
    have h1 : v ≠ i := fun h => hi (h ▸ hv)
    have h2 : v ≠ j := fun h => hj (h ▸ hv)
    have h3 : v ≠ l := fun h => hl (h ▸ hv)
    have h4 : v ≠ m := fun h => hm (h ▸ hv)
    simp [s, h1, h2, h3, h4]
  have hci : c i = 0 := by simp [c, hi]
  have hcj : c j = 0 := by simp [c, hj]
  have hcl : c l = 0 := by simp [c, hl]
  have hcm : c m = 0 := by simp [c, hm]
  have hsi : s i = ai := by simp [s]
  have hsj : s j = 0 := by simp [s, Ne.symm hij]
  have hsl : s l = al := by simp [s, Ne.symm hil, Ne.symm hjl]
  have hsm : s m = am := by simp [s, Ne.symm him, Ne.symm hjm, Ne.symm hlm]
  have hpair : ∀ u w, u ∉ P → w ∉ P → u ≠ w → c u = 0 → c w = 0 →
      ∑ v ∈ insert u (insert w P), a v = s u + s w - M * P.card := by
    intro u w hu hw huw hcu hcw
    rw [sum_pair a P u w hu hw huw, hsum P, hcP, hsP]; simp only [a]; rw [hcu, hcw]; ring
  have gij := hpair i j hi hj hij hci hcj
  have glm := hpair l m hl hm hlm hcl hcm
  have gil := hpair i l hi hl hil hci hcl
  have gim := hpair i m hi hm him hci hcm
  have gjl := hpair j l hj hl hjl hcj hcl
  have gjm := hpair j m hj hm hjm hcj hcm
  rw [hsi, hsj] at gij; rw [hsl, hsm] at glm; rw [hsi, hsl] at gil
  rw [hsi, hsm] at gim; rw [hsj, hsl] at gjl; rw [hsj, hsm] at gjm

  have hoff : ∀ T : Finset α, T.card = k →
      ¬ (P ⊆ T ∧ ∀ v ∈ T, v ∈ P ∨ v = i ∨ v = j ∨ v = l ∨ v = m) →
      f (insert i (insert j P)) + ∑ v ∈ insert i (insert j P), a v < f T + ∑ v ∈ T, a v := by
    intro T hT hnot
    have hc_split : ∑ v ∈ T, c v = ∑ v ∈ T, (if v ∈ P then (-1 : ℤ) else 0) +
        ∑ v ∈ T, (if (v ∉ P ∧ ¬ (v = i ∨ v = j ∨ v = l ∨ v = m)) then (1 : ℤ) else 0) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro v _
      simp only [c]
      by_cases h1 : v ∈ P <;> by_cases h2 : (v = i ∨ v = j ∨ v = l ∨ v = m) <;> simp [h1, h2]
    have hd1 : ∑ v ∈ T, (if v ∈ P then (-1 : ℤ) else 0) = -((T.filter (· ∈ P)).card : ℤ) := by
      rw [← Finset.sum_filter]; simp
    have hfilt : T.filter (· ∈ P) ⊆ P := fun v hv => (Finset.mem_filter.mp hv).2
    have hd2 : 0 ≤ ∑ v ∈ T, (if (v ∉ P ∧ ¬ (v = i ∨ v = j ∨ v = l ∨ v = m)) then (1 : ℤ) else 0) :=
      Finset.sum_nonneg (fun v _ => by split_ifs <;> norm_num)
    have hcT : 1 - (P.card : ℤ) ≤ ∑ v ∈ T, c v := by
      rw [hc_split, hd1]
      by_cases hPT : P ⊆ T
      · have h1 : (T.filter (· ∈ P)).card ≤ P.card := Finset.card_le_card hfilt
        have : ∃ v ∈ T, ¬ (v ∈ P ∨ v = i ∨ v = j ∨ v = l ∨ v = m) := by
          by_contra h; push Not at h; exact hnot ⟨hPT, fun v hv => by
            have := h v hv; tauto⟩
        obtain ⟨v0, hv0T, hv0⟩ := this
        have h2 : (1 : ℤ) ≤ ∑ v ∈ T, (if (v ∉ P ∧ ¬ (v = i ∨ v = j ∨ v = l ∨ v = m)) then (1 : ℤ) else 0) := by
          have := Finset.single_le_sum (f := fun v => (if (v ∉ P ∧ ¬ (v = i ∨ v = j ∨ v = l ∨ v = m)) then (1 : ℤ) else 0))
            (fun v _ => by split_ifs <;> norm_num) hv0T
          try simp only at this
          rw [if_pos (by tauto)] at this; exact this
        have : ((T.filter (· ∈ P)).card : ℤ) ≤ P.card := by exact_mod_cast h1
        linarith
      · have h1 : (T.filter (· ∈ P)).card < P.card := by
          apply Finset.card_lt_card
          refine ⟨hfilt, fun h => hPT (fun v hv => (Finset.mem_filter.mp (h hv)).1)⟩
        have : ((T.filter (· ∈ P)).card : ℤ) + 1 ≤ P.card := by exact_mod_cast h1
        linarith
    have hsT := abs_le.mp (hsS T)
    have hsIJ := abs_le.mp (hsS (insert i (insert j P)))
    have hfT := abs_le.mp (hb T)
    have hfij := abs_le.mp (hb (insert i (insert j P)))
    have hcij : ∑ v ∈ insert i (insert j P), c v = -(P.card : ℤ) := by
      rw [sum_pair c P i j hi hj hij, hcP, hci, hcj]; ring
    rw [hsum T, hsum (insert i (insert j P)), hcij]
    have hMc : M * (1 - (P.card : ℤ)) ≤ M * ∑ v ∈ T, c v :=
      mul_le_mul_of_nonneg_left hcT (by rw [hM]; linarith)
    have : M * (1 - (P.card : ℤ)) = M - M * P.card := by ring
    nlinarith
  have hcardij : (insert i (insert j P)).card = k := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hi]), Finset.card_insert_of_notMem hj]; omega
  have hcardlm : (insert l (insert m P)).card = k := by
    rw [Finset.card_insert_of_notMem (by simp [hlm, hl]), Finset.card_insert_of_notMem hm]; omega
  have hopt : ∀ T : Finset α, T.card = k →
      f (insert i (insert j P)) + ∑ v ∈ insert i (insert j P), a v ≤ f T + ∑ v ∈ T, a v := by
    intro T hT
    by_cases hbox : P ⊆ T ∧ ∀ v ∈ T, v ∈ P ∨ v = i ∨ v = j ∨ v = l ∨ v = m
    · rcases box_cases P T i j l m hi hj hl hm (by omega) hbox.1 hbox.2 with
        rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (rw [gij, gil]; linarith)
        | (rw [gij, gim]; linarith)
        | (rw [gij, gjl]; linarith)
        | (rw [gij, gjm]; linarith)
        | (rw [gij, glm]; linarith)
        | exact le_rfl
    · exact (hoff T hT hbox).le
  obtain ⟨Z, ⟨hZc, hZopt⟩, hiZ, hjZ⟩ := hs a i j hij
    ⟨insert i (insert j P), ⟨hcardij, hopt⟩, Finset.mem_insert_self _ _⟩
    ⟨insert l (insert m P), ⟨hcardlm, fun T hT => by
        have := hopt T hT; rw [gij] at this; rw [glm]; linarith⟩, by simp [hjl, hjm, hj]⟩
  have hZle := hZopt _ hcardij
  by_cases hbox : P ⊆ Z ∧ ∀ v ∈ Z, v ∈ P ∨ v = i ∨ v = j ∨ v = l ∨ v = m
  · rcases box_cases P Z i j l m hi hj hl hm (by omega) hbox.1 hbox.2 with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simp at hjZ
    · rw [gij, gil] at hZle; linarith
    · rw [gij, gim] at hZle; linarith
    · simp [hij, hil, hi] at hiZ
    · simp [hij, him, hi] at hiZ
    · simp [hil, him, hi] at hiZ
  · exact absurd hZle (not_le.mpr (hoff Z hZc hbox))

end PEqualNP.Outside.L_lib_2520_aux

open PEqualNP.Outside.L_lib_2520_aux in
theorem PEqualNP.Outside.L_lib_2520 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n k : Nat, ∀ f : Finset (Fin n) → Int,
  let val := fun (a : Fin n → Int) (S : Finset (Fin n)) => f S + ∑ i ∈ S, a i
  let opt := fun (a : Fin n → Int) (S : Finset (Fin n)) =>
    S.card = k ∧ ∀ T : Finset (Fin n), T.card = k → val a S ≤ val a T
  let four := ∀ (P : Finset (Fin n)) (i j l m : Fin n), P.card+2 = k →
    i ∉ P → j ∉ P → l ∉ P → m ∉ P → i ≠ j → i ≠ l → i ≠ m →
    j ≠ l → j ≠ m → l ≠ m →
    min (f (insert i (insert l P)) + f (insert j (insert m P)))
        (f (insert i (insert m P)) + f (insert j (insert l P))) ≤
      f (insert i (insert j P)) + f (insert l (insert m P))
  let separate := ∀ (a : Fin n → Int) (I U : Finset (Fin n)), I ⊆ U →
    (∃ X : Finset (Fin n), opt a X ∧ I ⊆ X) →
    (∃ Y : Finset (Fin n), opt a Y ∧ Y ⊆ U) →
    ∃ Z : Finset (Fin n), opt a Z ∧ I ⊆ Z ∧ Z ⊆ U
  let single := ∀ (a : Fin n → Int) (i j : Fin n), i ≠ j →
    (∃ X : Finset (Fin n), opt a X ∧ i ∈ X) →
    (∃ Y : Finset (Fin n), opt a Y ∧ j ∉ Y) →
    ∃ Z : Finset (Fin n), opt a Z ∧ i ∈ Z ∧ j ∉ Z
  (four ↔ separate) ∧ (four ↔ single) := by
  intro n k f val opt four separate single
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have h1 : four → separate := by
    intro hf a I U hIU hX hY
    obtain ⟨X, hX, hIX⟩ := hX
    obtain ⟨Y, hY, hYU⟩ := hY
    have hg : FourP k (fun S => f S + ∑ i ∈ S, a i) := four_add (k := k) hf a
    exact sep hg I U hIU Y hY hYU _ X hX hIX rfl
  have h2 : separate → single := by
    intro hs a i j hij hX hY
    obtain ⟨X, hX, hiX⟩ := hX
    obtain ⟨Y, hY, hjY⟩ := hY
    obtain ⟨Z, hZ, hIZ, hZU⟩ := hs a {i} (Finset.univ.erase j) (by simp [hij])
      ⟨X, hX, by simpa using hiX⟩ ⟨Y, hY, fun v hv => by simp; rintro rfl; exact hjY hv⟩
    exact ⟨Z, hZ, by simpa using hIZ, fun h => by simpa using hZU h⟩
  have h3 : single → four := fun hs => single_four k f hs
  exact ⟨⟨h1, fun h => h3 (h2 h)⟩, ⟨fun h => h2 (h1 h), h3⟩⟩
