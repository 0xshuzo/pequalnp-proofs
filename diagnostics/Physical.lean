import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_613_aux


def initD (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u v : Fin n) : ℕ :=
  if u = v then 0 else if G.Adj u v then
    (if ((f u).val + 1) % 3 = (f v).val then 0 else 1) else n + 1

def fwStep {n : ℕ} (D : Fin n → Fin n → ℕ) (j : Fin n) : Fin n → Fin n → ℕ :=
  fun u v => min (D u v) (D u j + D j v)

def distD (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) : Fin n → Fin n → ℕ :=
  (List.finRange n).foldl fwStep (initD n G f)

def colF {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) (a : ℤ) : Fin 3 :=
  Fin.ofNat 3 (((((f v).val : ℤ) + 2 * a) % 3).toNat)

def offsetL (r : ℕ) (w : List (Fin r × Bool)) (t : ℕ) (v : Fin r) : ℤ :=
  ((w.take t).map (fun e => if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum

lemma colF_zero {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) : colF f v 0 = f v := by
  ext
  simp only [colF, Fin.val_ofNat]
  have hv := (f v).isLt
  omega

lemma colF_eq_iff {n : ℕ} (f : Fin n → Fin 3) (u v : Fin n) (a b : ℤ) :
    colF f u a = colF f v b ↔
      (((f u).val : ℤ) + 2 * a) % 3 = (((f v).val : ℤ) + 2 * b) % 3 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [colF, Fin.val_ofNat] at hv
    omega
  · intro h
    ext
    simp only [colF, Fin.val_ofNat, h]

lemma colF_ne_of_diff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} (hf : ∀ v z, G.Adj v z → f v ≠ f z)
    {u v : Fin n} (hadj : G.Adj u v) {x y : ℤ}
    (h1 : y - x ≤ (initD n G f u v : ℤ)) (h2 : x - y ≤ (initD n G f v u : ℤ)) :
    colF f u x ≠ colF f v y := by
  have huv : u ≠ v := G.ne_of_adj hadj
  have hvu : v ≠ u := huv.symm
  have hadj' : G.Adj v u := hadj.symm
  have hfu := (f u).isLt
  have hfv := (f v).isLt
  have hfne : (f u).val ≠ (f v).val := fun h => hf u v hadj (Fin.ext h)
  simp only [initD, huv, hvu, hadj, hadj', ↓reduceIte] at h1 h2
  intro heq
  rw [colF_eq_iff] at heq
  have hu3 : (f u).val = 0 ∨ (f u).val = 1 ∨ (f u).val = 2 := by omega
  have hv3 : (f v).val = 0 ∨ (f v).val = 1 ∨ (f v).val = 2 := by omega
  rcases hu3 with hu | hu | hu <;> rcases hv3 with hv | hv | hv <;>
    simp only [hu, hv, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte,
      Nat.cast_zero, Nat.cast_one] at hfne h1 h2 heq <;> omega

lemma diff_step_of_colF_ne {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} (hf : ∀ v z, G.Adj v z → f v ≠ f z)
    {u v : Fin n} (hadj : G.Adj u v) {x y x' y' : ℤ}
    (h1 : y - x ≤ (initD n G f u v : ℤ)) (h2 : x - y ≤ (initD n G f v u : ℤ))
    (hs1 : y' - x' ≤ y - x + 1) (hs2 : y - x ≤ y' - x' + 1)
    (hne : colF f u x' ≠ colF f v y') :
    y' - x' ≤ (initD n G f u v : ℤ) ∧ x' - y' ≤ (initD n G f v u : ℤ) := by
  have huv : u ≠ v := G.ne_of_adj hadj
  have hvu : v ≠ u := huv.symm
  have hadj' : G.Adj v u := hadj.symm
  have hfu := (f u).isLt
  have hfv := (f v).isLt
  have hfne : (f u).val ≠ (f v).val := fun h => hf u v hadj (Fin.ext h)
  rw [ne_eq, colF_eq_iff] at hne
  simp only [initD, huv, hvu, hadj, hadj', ↓reduceIte] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ <;> omega

lemma fwFold_le {n : ℕ} (L : List (Fin n)) (D : Fin n → Fin n → ℕ) (u v : Fin n) :
    (L.foldl fwStep D) u v ≤ D u v := by
  induction L generalizing D with
  | nil => exact le_rfl
  | cons j rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (fwStep D j)) (Nat.min_le_left _ _)

lemma distD_le_init {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u v : Fin n) : distD n G f u v ≤ initD n G f u v :=
  fwFold_le _ _ _ _

lemma distD_self {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u : Fin n) : distD n G f u u = 0 := by
  have h := distD_le_init G f u u
  simp only [initD, ↓reduceIte] at h
  omega

lemma fwStep_preserves_tri {n : ℕ} {D : Fin n → Fin n → ℕ}
    (hdiag : ∀ u, D u u = 0) (j : Fin n) :
    (∀ u, fwStep D j u u = 0) ∧
    (∀ a b, fwStep D j a b ≤ fwStep D j a j + fwStep D j j b) ∧
    (∀ i, (∀ a b, D a b ≤ D a i + D i b) → ∀ a b, fwStep D j a b ≤ fwStep D j a i + fwStep D j i b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    have h := hdiag u
    dsimp only [fwStep]
    omega
  · intro a b
    have hjj := hdiag j
    dsimp only [fwStep]
    omega
  · intro i hi a b
    have h1 := hi a b
    have h2 := hi a j
    have h3 := hi j b
    dsimp only [fwStep]
    omega

lemma fwFold_tri {n : ℕ} (L : List (Fin n)) (D : Fin n → Fin n → ℕ)
    (S : List (Fin n)) (hdiag : ∀ u, D u u = 0)
    (hS : ∀ i ∈ S, ∀ a b, D a b ≤ D a i + D i b) :
    ∀ i ∈ S ++ L, ∀ a b, (L.foldl fwStep D) a b ≤ (L.foldl fwStep D) a i + (L.foldl fwStep D) i b := by
  induction L generalizing D S with
  | nil => simpa using hS
  | cons j rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨hdiag', hj, hpres⟩ := fwStep_preserves_tri hdiag j
    have hS' : ∀ i ∈ S ++ [j], ∀ a b, fwStep D j a b ≤ fwStep D j a i + fwStep D j i b := by
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact hpres i (hS i hi)
      · exact hj
    intro i hi a b
    have hi' : i ∈ (S ++ [j]) ++ rest := by
      simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hi ⊢
      tauto
    exact ih (fwStep D j) (S ++ [j]) hdiag' hS' i hi' a b

lemma distD_tri {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u z v : Fin n) :
    distD n G f u v ≤ distD n G f u z + distD n G f z v := by
  have hdiag : ∀ a, initD n G f a a = 0 := fun a => by simp [initD]
  exact fwFold_tri (List.finRange n) (initD n G f) [] hdiag (by simp) z
    (by simp [List.mem_finRange]) u v

lemma walk_diff_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {x : Fin n → ℤ}
    (hx : ∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ))
    {a b : Fin n} (p : G.Walk a b) : x b - x a ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w hadj rest ih =>
    have h1 := hx u v hadj
    have huv : u ≠ v := G.ne_of_adj hadj
    have hinit : initD n G f u v ≤ 1 := by
      simp only [initD, huv, hadj, ↓reduceIte]
      split_ifs <;> omega
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

lemma offsetL_zero (r : ℕ) (w : List (Fin r × Bool)) (v : Fin r) :
    offsetL r w 0 v = 0 := by
  simp [offsetL]

lemma offsetL_succ {r : ℕ} (w : List (Fin r × Bool)) {t : ℕ} (ht : t < w.length) (v : Fin r) :
    offsetL r w (t + 1) v =
      offsetL r w t v + if (w[t]).1 = v then (if (w[t]).2 then (1 : ℤ) else -1) else 0 := by
  unfold offsetL
  rw [List.take_succ_eq_append_getElem ht, List.map_append, List.sum_append]
  simp

lemma offsetL_append_left {r : ℕ} (u₁ u₂ : List (Fin r × Bool)) {t : ℕ}
    (ht : t ≤ u₁.length) (v : Fin r) :
    offsetL r (u₁ ++ u₂) t v = offsetL r u₁ t v := by
  unfold offsetL
  rw [List.take_append_of_le_length ht]

lemma offsetL_append_right {r : ℕ} (u₁ u₂ : List (Fin r × Bool)) (t : ℕ) (v : Fin r) :
    offsetL r (u₁ ++ u₂) (u₁.length + t) v = offsetL r u₁ u₁.length v + offsetL r u₂ t v := by
  unfold offsetL
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.map_append, List.sum_append]
  simp

lemma offsetL_ivt {r : ℕ} (u : List (Fin r × Bool)) (v : Fin r) :
    ∀ t ≤ u.length, ∀ j : ℤ, min 0 (offsetL r u t v) ≤ j → j ≤ max 0 (offsetL r u t v) →
      ∃ s ≤ t, offsetL r u s v = j := by
  intro t ht
  induction t with
  | zero =>
    intro j hj1 hj2
    rw [offsetL_zero] at hj1 hj2
    exact ⟨0, le_rfl, by rw [offsetL_zero]; omega⟩
  | succ t ih =>
    intro j hj1 hj2
    have hstep := offsetL_succ u (by omega : t < u.length) v
    by_cases hj : j = offsetL r u (t + 1) v
    · exact ⟨t + 1, le_rfl, hj.symm⟩
    · have h1 : min 0 (offsetL r u t v) ≤ j := by split_ifs at hstep <;> omega
      have h2 : j ≤ max 0 (offsetL r u t v) := by split_ifs at hstep <;> omega
      obtain ⟨s, hs, hval⟩ := ih (by omega) j h1 h2
      exact ⟨s, by omega, hval⟩

lemma exists_minimal_raise {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {x : Fin n → ℤ}
    (hx : ∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ))
    {R : Finset (Fin n)} (hRne : R.Nonempty)
    (hnf : ∀ v ∈ R, ¬ ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0) :
    ∃ b ∈ R, ∀ a ∈ R, G.Adj a b → x b - x a < (initD n G f a b : ℤ) := by
  by_contra hno
  push Not at hno
  have hpred : ∀ b : {v // v ∈ R}, ∃ a : {v // v ∈ R},
      G.Adj a.1 b.1 ∧ x b.1 - x a.1 = (initD n G f a.1 b.1 : ℤ) := by
    intro b
    obtain ⟨a, haR, hadj, hge⟩ := hno b.1 b.2
    have hle := hx a b.1 hadj
    exact ⟨⟨a, haR⟩, hadj, by dsimp only; omega⟩
  choose pred hpred_adj hpred_eq using hpred
  obtain ⟨v0, hv0⟩ := hRne
  let seq : ℕ → {v // v ∈ R} := fun m => pred^[m] ⟨v0, hv0⟩
  have hstep : ∀ m, G.Adj (seq (m + 1)).1 (seq m).1 ∧
      x (seq m).1 - x (seq (m + 1)).1 = (initD n G f (seq (m + 1)).1 (seq m).1 : ℤ) := by
    intro m
    have heq : seq (m + 1) = pred (seq m) := Function.iterate_succ_apply' pred m ⟨v0, hv0⟩
    rw [heq]
    exact ⟨hpred_adj (seq m), hpred_eq (seq m)⟩
  have hcard : Fintype.card {v // v ∈ R} < Fintype.card (Fin (R.card + 1)) := by
    simp [Fintype.card_coe]
  obtain ⟨i, j, hij_ne, hij_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (R.card + 1) => seq t.val) hcard
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm (by have := Fin.val_ne_of_ne hij_ne; omega)
  let m := j.val - i.val
  have hm_pos : 0 < m := by omega
  have hsum : ∀ len : ℕ,
      ((List.range len).map (fun r => (initD n G f (seq (i.val + r + 1)).1 (seq (i.val + r)).1 : ℤ))).sum =
      x (seq i.val).1 - x (seq (i.val + len)).1 := by
    intro len
    induction len with
    | zero => simp
    | succ len ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_singleton, List.sum_singleton]
      have h := (hstep (i.val + len)).2
      have ha : i.val + (len + 1) = i.val + len + 1 := by omega
      rw [ha]
      omega
  have hsum_zero : ((List.range m).map (fun r => (initD n G f (seq (i.val + r + 1)).1 (seq (i.val + r)).1 : ℤ))).sum = 0 := by
    rw [hsum m]
    have hjm : i.val + m = j.val := by omega
    rw [hjm, hij_eq]
    omega
  have hall_zero : ∀ r < m, distD n G f (seq (i.val + r + 1)).1 (seq (i.val + r)).1 = 0 := by
    have hnonneg : ∀ (L : List ℕ) (g : ℕ → ℕ),
        (L.map (fun r => (g r : ℤ))).sum = 0 → ∀ r ∈ L, g r = 0 := by
      intro L g
      induction L with
      | nil => simp
      | cons a rest ih =>
        intro hs r hr
        simp only [List.map_cons, List.sum_cons] at hs
        have hrest_nn : ∀ M : List ℕ, 0 ≤ (M.map (fun r => (g r : ℤ))).sum := by
          intro M; induction M with | nil => simp | cons c cs ihc => simp; omega
        have hnn := hrest_nn rest
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · omega
        · exact ih (by omega) r hr
    intro r hr
    have hi0 := hnonneg (List.range m) (fun r => initD n G f (seq (i.val + r + 1)).1 (seq (i.val + r)).1)
      hsum_zero r (List.mem_range.mpr hr)
    have hle := distD_le_init G f (seq (i.val + r + 1)).1 (seq (i.val + r)).1
    omega
  have hchain : ∀ len, 1 ≤ len → len ≤ m →
      distD n G f (seq (i.val + len)).1 (seq (i.val + 1)).1 = 0 := by
    intro len hge hle
    induction len with
    | zero => omega
    | succ len ih =>
      by_cases h0 : len = 0
      · subst h0; exact distD_self G f _
      · have h1 := ih (by omega) (by omega)
        have h2 := hall_zero len (by omega)
        have htri := distD_tri G f (seq (i.val + len + 1)).1 (seq (i.val + len)).1 (seq (i.val + 1)).1
        have ha : i.val + (len + 1) = i.val + len + 1 := by omega
        rw [ha]
        omega
  have hd1 : distD n G f (seq (i.val + 1)).1 (seq i.val).1 = 0 := hall_zero 0 hm_pos
  have hd2 : distD n G f (seq i.val).1 (seq (i.val + 1)).1 = 0 := by
    have h := hchain m hm_pos le_rfl
    have hjm : i.val + m = j.val := by omega
    rw [hjm, ← hij_eq] at h
    exact h
  have hne : (seq (i.val + 1)).1 ≠ (seq i.val).1 := G.ne_of_adj (hstep i.val).1
  exact hnf (seq i.val).1 (seq i.val).2 ⟨(seq (i.val + 1)).1, hne, hd2, hd1⟩

lemma exists_minimal_drop {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {x : Fin n → ℤ}
    (hx : ∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ))
    {R : Finset (Fin n)} (hRne : R.Nonempty)
    (hnf : ∀ v ∈ R, ¬ ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0) :
    ∃ a ∈ R, ∀ b ∈ R, G.Adj a b → x b - x a < (initD n G f a b : ℤ) := by
  by_contra hno
  push Not at hno
  have hsucc : ∀ a : {v // v ∈ R}, ∃ b : {v // v ∈ R},
      G.Adj a.1 b.1 ∧ x b.1 - x a.1 = (initD n G f a.1 b.1 : ℤ) := by
    intro a
    obtain ⟨b, hbR, hadj, hge⟩ := hno a.1 a.2
    have hle := hx a.1 b hadj
    exact ⟨⟨b, hbR⟩, hadj, by dsimp only; omega⟩
  choose succ hsucc_adj hsucc_eq using hsucc
  obtain ⟨v0, hv0⟩ := hRne
  let seq : ℕ → {v // v ∈ R} := fun m => succ^[m] ⟨v0, hv0⟩
  have hstep : ∀ m, G.Adj (seq m).1 (seq (m + 1)).1 ∧
      x (seq (m + 1)).1 - x (seq m).1 = (initD n G f (seq m).1 (seq (m + 1)).1 : ℤ) := by
    intro m
    have heq : seq (m + 1) = succ (seq m) := Function.iterate_succ_apply' succ m ⟨v0, hv0⟩
    rw [heq]
    exact ⟨hsucc_adj (seq m), hsucc_eq (seq m)⟩
  have hcard : Fintype.card {v // v ∈ R} < Fintype.card (Fin (R.card + 1)) := by
    simp [Fintype.card_coe]
  obtain ⟨i, j, hij_ne, hij_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (R.card + 1) => seq t.val) hcard
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm (by have := Fin.val_ne_of_ne hij_ne; omega)
  let m := j.val - i.val
  have hm_pos : 0 < m := by omega
  have hsum : ∀ len : ℕ,
      ((List.range len).map (fun r => (initD n G f (seq (i.val + r)).1 (seq (i.val + r + 1)).1 : ℤ))).sum =
      x (seq (i.val + len)).1 - x (seq i.val).1 := by
    intro len
    induction len with
    | zero => simp
    | succ len ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_singleton, List.sum_singleton]
      have h := (hstep (i.val + len)).2
      have ha : i.val + (len + 1) = i.val + len + 1 := by omega
      rw [ha]
      omega
  have hsum_zero : ((List.range m).map (fun r => (initD n G f (seq (i.val + r)).1 (seq (i.val + r + 1)).1 : ℤ))).sum = 0 := by
    rw [hsum m]
    have hjm : i.val + m = j.val := by omega
    rw [hjm, hij_eq]
    omega
  have hall_zero : ∀ r < m, distD n G f (seq (i.val + r)).1 (seq (i.val + r + 1)).1 = 0 := by
    have hnonneg : ∀ (L : List ℕ) (g : ℕ → ℕ),
        (L.map (fun r => (g r : ℤ))).sum = 0 → ∀ r ∈ L, g r = 0 := by
      intro L g
      induction L with
      | nil => simp
      | cons a rest ih =>
        intro hs r hr
        simp only [List.map_cons, List.sum_cons] at hs
        have hrest_nn : ∀ M : List ℕ, 0 ≤ (M.map (fun r => (g r : ℤ))).sum := by
          intro M; induction M with | nil => simp | cons c cs ihc => simp; omega
        have hnn := hrest_nn rest
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · omega
        · exact ih (by omega) r hr
    intro r hr
    have hi0 := hnonneg (List.range m) (fun r => initD n G f (seq (i.val + r)).1 (seq (i.val + r + 1)).1)
      hsum_zero r (List.mem_range.mpr hr)
    have hle := distD_le_init G f (seq (i.val + r)).1 (seq (i.val + r + 1)).1
    omega
  have hchain : ∀ len, 1 ≤ len → len ≤ m →
      distD n G f (seq (i.val + 1)).1 (seq (i.val + len)).1 = 0 := by
    intro len hge hle
    induction len with
    | zero => omega
    | succ len ih =>
      by_cases h0 : len = 0
      · subst h0; exact distD_self G f _
      · have h1 := ih (by omega) (by omega)
        have h2 := hall_zero len (by omega)
        have htri := distD_tri G f (seq (i.val + 1)).1 (seq (i.val + len)).1 (seq (i.val + len + 1)).1
        have ha : i.val + (len + 1) = i.val + len + 1 := by omega
        rw [ha]
        omega
  have hd1 : distD n G f (seq i.val).1 (seq (i.val + 1)).1 = 0 := hall_zero 0 hm_pos
  have hd2 : distD n G f (seq (i.val + 1)).1 (seq i.val).1 = 0 := by
    have h := hchain m hm_pos le_rfl
    have hjm : i.val + m = j.val := by omega
    rw [hjm, ← hij_eq] at h
    exact h
  have hne : (seq (i.val + 1)).1 ≠ (seq i.val).1 := (G.ne_of_adj (hstep i.val).1).symm
  exact hnf (seq i.val).1 (seq i.val).2 ⟨(seq (i.val + 1)).1, hne, hd1, hd2⟩

lemma build_raise {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {base : Fin n → Fin 3 → Bool}
    (hf : ∀ v z, G.Adj v z → f v ≠ f z) :
    ∀ (m : ℕ) (R : Finset (Fin n)), R.card = m →
    ∀ (x y' : Fin n → ℤ),
      (∀ v, y' v = if v ∈ R then x v + 1 else x v) →
      (∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ)) →
      (∀ a b, G.Adj a b → y' b - y' a ≤ (initD n G f a b : ℤ)) →
      (∀ v ∈ R, ¬ ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0) →
      (∀ v, base v (colF f v (x v)) = true ∧ base v (colF f v (y' v)) = true) →
      ∃ seg : List (Fin n × Bool),
        seg.length = R.card ∧
        (∀ e ∈ seg, e.2 = true) ∧
        (seg.map Prod.fst).Nodup ∧
        (∀ v, v ∈ seg.map Prod.fst ↔ v ∈ R) ∧
        (∀ v, offsetL n seg seg.length v = if v ∈ R then 1 else 0) ∧
        (∀ s ≤ seg.length,
          let xv := fun v => x v + offsetL n seg s v
          (∀ v, base v (colF f v (xv v)) = true) ∧
          ∀ a b, G.Adj a b → colF f a (xv a) ≠ colF f b (xv b)) := by
  intro m
  induction m with
  | zero =>
    intro R hcard x y' hy hx _ _ hbase
    have hR : R = ∅ := Finset.card_eq_zero.mp hcard
    subst hR
    refine ⟨[], by simp, by simp, by simp, by simp, fun v => by simp [offsetL], ?_⟩
    intro s hs
    have hs0 : s = 0 := by simpa using hs
    subst hs0
    refine ⟨fun v => by simpa [offsetL] using (hbase v).1, ?_⟩
    intro a b hadj
    simp only [offsetL_zero, add_zero]
    exact colF_ne_of_diff hf hadj (hx a b hadj) (hx b a hadj.symm)
  | succ m ih =>
    intro R hcard x y' hy hx hy_diff hnf hbase
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hbR, hbmin⟩ := exists_minimal_raise hx hRne hnf
    let x₁ : Fin n → ℤ := fun v => if v = b then x v + 1 else x v
    let R₁ : Finset (Fin n) := R.erase b
    have hcard₁ : R₁.card = m := by rw [Finset.card_erase_of_mem hbR, hcard]; omega
    have hy₁ : ∀ v, y' v = if v ∈ R₁ then x₁ v + 1 else x₁ v := by
      intro v
      rw [hy v]
      dsimp only [x₁, R₁]
      by_cases hvb : v = b
      · subst hvb; simp [hbR]
      · simp [hvb]
    have hx₁_diff : ∀ a c, G.Adj a c → x₁ c - x₁ a ≤ (initD n G f a c : ℤ) := by
      intro a c hadj
      dsimp only [x₁]
      by_cases hcb : c = b
      · subst hcb
        have hab : a ≠ c := G.ne_of_adj hadj
        simp only [↓reduceIte, hab]
        by_cases haR : a ∈ R
        · have hlt := hbmin a haR hadj; omega
        · have h1 := hy_diff a c hadj
          rw [hy c, hy a, if_pos hbR, if_neg haR] at h1
          exact h1
      · have h1 := hx a c hadj
        split_ifs <;> omega
    have hnf₁ : ∀ v ∈ R₁, ¬ ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0 :=
      fun v hv => hnf v (Finset.mem_of_mem_erase hv)
    have hbase₁ : ∀ v, base v (colF f v (x₁ v)) = true ∧ base v (colF f v (y' v)) = true := by
      intro v
      refine ⟨?_, (hbase v).2⟩
      dsimp only [x₁]
      by_cases hvb : v = b
      · subst hvb
        have hyeq : y' v = x v + 1 := by rw [hy v, if_pos hbR]
        simp only [↓reduceIte, ← hyeq]
        exact (hbase v).2
      · simp only [hvb, ↓reduceIte]
        exact (hbase v).1
    obtain ⟨seg₁, hlen₁, htrue₁, hnd₁, hmem₁, hoff₁, hval₁⟩ :=
      ih R₁ hcard₁ x₁ y' hy₁ hx₁_diff hy_diff hnf₁ hbase₁
    refine ⟨(b, true) :: seg₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hlen₁, hcard₁, hcard]
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · rfl
      · exact htrue₁ e he
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hbm => ?_, hnd₁⟩
      have := (hmem₁ b).mp hbm
      exact (Finset.notMem_erase b R) this
    · intro v
      simp only [List.map_cons, List.mem_cons, hmem₁]
      dsimp only [R₁]
      rw [Finset.mem_erase]
      by_cases hvb : v = b
      · subst hvb; simp [hbR]
      · simp [hvb]
    · intro v
      have h1 : offsetL n ((b, true) :: seg₁) ((b, true) :: seg₁).length v =
          (if b = v then (1 : ℤ) else 0) + offsetL n seg₁ seg₁.length v := by
        unfold offsetL
        simp [List.take_length]
      rw [h1, hoff₁ v]
      dsimp only [R₁]
      by_cases hvb : v = b
      · subst hvb; simp [hbR]
      · have hbv : b ≠ v := Ne.symm hvb
        simp [hvb, hbv]
    · intro s hs
      cases s with
      | zero =>
        simp only [offsetL_zero, add_zero]
        refine ⟨fun v => (hbase v).1, fun a c hadj => colF_ne_of_diff hf hadj (hx a c hadj) (hx c a hadj.symm)⟩
      | succ s =>
        simp only [List.length_cons] at hs
        have heq : ∀ v, x v + offsetL n ((b, true) :: seg₁) (s + 1) v = x₁ v + offsetL n seg₁ s v := by
          intro v
          have h1 : offsetL n ((b, true) :: seg₁) (s + 1) v =
              (if b = v then (1 : ℤ) else 0) + offsetL n seg₁ s v := by
            unfold offsetL
            simp [List.take_succ_cons]
          rw [h1]
          dsimp only [x₁]
          by_cases hvb : v = b
          · subst hvb; simp; omega
          · have hbv : b ≠ v := Ne.symm hvb
            simp [hvb, hbv]
        simp_rw [heq]
        exact hval₁ s (by omega)

lemma build_drop {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {base : Fin n → Fin 3 → Bool}
    (hf : ∀ v z, G.Adj v z → f v ≠ f z) :
    ∀ (m : ℕ) (R : Finset (Fin n)), R.card = m →
    ∀ (x y' : Fin n → ℤ),
      (∀ v, y' v = if v ∈ R then x v - 1 else x v) →
      (∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ)) →
      (∀ a b, G.Adj a b → y' b - y' a ≤ (initD n G f a b : ℤ)) →
      (∀ v ∈ R, ¬ ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0) →
      (∀ v, base v (colF f v (x v)) = true ∧ base v (colF f v (y' v)) = true) →
      ∃ seg : List (Fin n × Bool),
        seg.length = R.card ∧
        (∀ e ∈ seg, e.2 = false) ∧
        (seg.map Prod.fst).Nodup ∧
        (∀ v, v ∈ seg.map Prod.fst ↔ v ∈ R) ∧
        (∀ v, offsetL n seg seg.length v = if v ∈ R then -1 else 0) ∧
        (∀ s ≤ seg.length,
          let xv := fun v => x v + offsetL n seg s v
          (∀ v, base v (colF f v (xv v)) = true) ∧
          ∀ a b, G.Adj a b → colF f a (xv a) ≠ colF f b (xv b)) := by
  intro m
  induction m with
  | zero =>
    intro R hcard x y' hy hx _ _ hbase
    have hR : R = ∅ := Finset.card_eq_zero.mp hcard
    subst hR
    refine ⟨[], by simp, by simp, by simp, by simp, fun v => by simp [offsetL], ?_⟩
    intro s hs
    have hs0 : s = 0 := by simpa using hs
    subst hs0
    refine ⟨fun v => by simpa [offsetL] using (hbase v).1, ?_⟩
    intro a b hadj
    simp only [offsetL_zero, add_zero]
    exact colF_ne_of_diff hf hadj (hx a b hadj) (hx b a hadj.symm)
  | succ m ih =>
    intro R hcard x y' hy hx hy_diff hnf hbase
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a0, ha0R, ha0min⟩ := exists_minimal_drop hx hRne hnf
    let x₁ : Fin n → ℤ := fun v => if v = a0 then x v - 1 else x v
    let R₁ : Finset (Fin n) := R.erase a0
    have hcard₁ : R₁.card = m := by rw [Finset.card_erase_of_mem ha0R, hcard]; omega
    have hy₁ : ∀ v, y' v = if v ∈ R₁ then x₁ v - 1 else x₁ v := by
      intro v
      rw [hy v]
      dsimp only [x₁, R₁]
      by_cases hva : v = a0
      · subst hva; simp [ha0R]
      · simp [hva]
    have hx₁_diff : ∀ a c, G.Adj a c → x₁ c - x₁ a ≤ (initD n G f a c : ℤ) := by
      intro a c hadj
      dsimp only [x₁]
      by_cases haa : a = a0
      · subst haa
        have hca : c ≠ a := (G.ne_of_adj hadj).symm
        simp only [↓reduceIte, hca]
        by_cases hcR : c ∈ R
        · have hlt := ha0min c hcR hadj; omega
        · have h1 := hy_diff a c hadj
          rw [hy c, hy a, if_pos ha0R, if_neg hcR] at h1
          exact h1
      · have h1 := hx a c hadj
        split_ifs <;> omega
    have hnf₁ : ∀ v ∈ R₁, ¬ ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0 :=
      fun v hv => hnf v (Finset.mem_of_mem_erase hv)
    have hbase₁ : ∀ v, base v (colF f v (x₁ v)) = true ∧ base v (colF f v (y' v)) = true := by
      intro v
      refine ⟨?_, (hbase v).2⟩
      dsimp only [x₁]
      by_cases hva : v = a0
      · subst hva
        have hyeq : y' v = x v - 1 := by rw [hy v, if_pos ha0R]
        simp only [↓reduceIte, ← hyeq]
        exact (hbase v).2
      · simp only [hva, ↓reduceIte]
        exact (hbase v).1
    obtain ⟨seg₁, hlen₁, hfalse₁, hnd₁, hmem₁, hoff₁, hval₁⟩ :=
      ih R₁ hcard₁ x₁ y' hy₁ hx₁_diff hy_diff hnf₁ hbase₁
    refine ⟨(a0, false) :: seg₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hlen₁, hcard₁, hcard]
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · rfl
      · exact hfalse₁ e he
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun ham => ?_, hnd₁⟩
      have := (hmem₁ a0).mp ham
      exact (Finset.notMem_erase a0 R) this
    · intro v
      simp only [List.map_cons, List.mem_cons, hmem₁]
      dsimp only [R₁]
      rw [Finset.mem_erase]
      by_cases hva : v = a0
      · subst hva; simp [ha0R]
      · simp [hva]
    · intro v
      have h1 : offsetL n ((a0, false) :: seg₁) ((a0, false) :: seg₁).length v =
          (if a0 = v then (-1 : ℤ) else 0) + offsetL n seg₁ seg₁.length v := by
        unfold offsetL
        simp [List.take_length]
      rw [h1, hoff₁ v]
      dsimp only [R₁]
      by_cases hva : v = a0
      · subst hva; simp [ha0R]
      · have hav : a0 ≠ v := Ne.symm hva
        simp [hva, hav]
    · intro s hs
      cases s with
      | zero =>
        simp only [offsetL_zero, add_zero]
        refine ⟨fun v => (hbase v).1, fun a c hadj => colF_ne_of_diff hf hadj (hx a c hadj) (hx c a hadj.symm)⟩
      | succ s =>
        simp only [List.length_cons] at hs
        have heq : ∀ v, x v + offsetL n ((a0, false) :: seg₁) (s + 1) v = x₁ v + offsetL n seg₁ s v := by
          intro v
          have h1 : offsetL n ((a0, false) :: seg₁) (s + 1) v =
              (if a0 = v then (-1 : ℤ) else 0) + offsetL n seg₁ s v := by
            unfold offsetL
            simp [List.take_succ_cons]
          rw [h1]
          dsimp only [x₁]
          by_cases hva : v = a0
          · subst hva; simp; omega
          · have hav : a0 ≠ v := Ne.symm hva
            simp [hva, hav]
        simp_rw [heq]
        exact hval₁ s (by omega)

lemma colF_mod3 {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) (a b : ℤ)
    (h : a % 3 = b % 3) : colF f v a = colF f v b := by
  rw [colF_eq_iff]
  omega

theorem closedFold {n : ℕ} (x : Fin n → ℤ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (hx : ∀ a b, x b - x a ≤ (initD n G f a b : ℤ)) :
    ∀ a b, x b - x a ≤ (distD n G f a b : ℤ) := by
  have H (l : List (Fin n)) (D : Fin n → Fin n → ℕ)
      (h : ∀ a b, x b - x a ≤ (D a b : ℤ)) : ∀ a b, x b - x a ≤ ((l.foldl fwStep D a b : ℕ) : ℤ) := by
    induction l generalizing D with
    | nil => exact h
    | cons i l ih =>
      apply ih
      intro a b
      have := h a b
      have := h a i
      have := h i b
      simp only [fwStep, Nat.cast_min, Nat.cast_add]
      omega
  exact H _ _ hx

theorem unreachablePos {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {a b} (h : ¬G.Reachable a b) : distD n G f a b ≠ 0 := by
  classical
  let x (v : Fin n) : ℤ := if G.Reachable a v then 0 else 1
  have hx : ∀ i j, x j - x i ≤ (initD n G f i j : ℤ) := by
    intro i j
    by_cases he : i = j
    · subst j; simp
    by_cases adj : G.Adj i j
    · have eqr : G.Reachable a i ↔ G.Reachable a j :=
        ⟨fun r => r.trans adj.reachable, fun r => r.trans adj.symm.reachable⟩
      simp [x, eqr]
    · simp only [initD, he, adj, ↓reduceIte, x]
      split_ifs <;> omega
  have hh := closedFold x G f hx a b
  simp [x,h,SimpleGraph.Reachable.refl] at hh
  omega

theorem localDiff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {x : Fin n → ℤ}
    (hx : ∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ))
    {a b} (ab : G.Reachable a b) : x b - x a ≤ (distD n G f a b : ℤ) := by
  classical
  have bd {i j} (r : G.Reachable i j) : x j - x i ≤ (n : ℤ) := by
    obtain ⟨p⟩ := r
    let q := p.toPath
    have hn := q.2.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hn
    have := walk_diff_le hx q.1
    omega
  let y (v) := if G.Reachable a v then x v else x a
  have hy : ∀ i j, y j - y i ≤ (initD n G f i j : ℤ) := by
    intro i j
    by_cases eq : i = j
    · subst j; simp
    by_cases adj : G.Adj i j
    · have eqr : G.Reachable a i ↔ G.Reachable a j :=
        ⟨fun r => r.trans adj.reachable, fun r => r.trans adj.symm.reachable⟩
      by_cases r : G.Reachable a j
      · simpa [y,eqr,r] using hx i j adj
      · simp [y,eqr,r]
    · simp only [initD,eq,adj,↓reduceIte,y]
      split_ifs with hj hi hi
      · have := bd (hi.symm.trans hj); omega
      · have := bd hj; omega
      · have := bd hi.symm; omega
      · omega
  simpa [y, ab, SimpleGraph.Reachable.refl] using closedFold y G f hy a b

lemma legal_invariants {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {base : Fin n → Fin 3 → Bool}
    (hf : ∀ v z, G.Adj v z → f v ≠ f z) (u : List (Fin n × Bool))
    (huval : ∀ t ≤ u.length,
      (∀ v, base v (colF f v (offsetL n u t v)) = true) ∧
      ∀ a b, G.Adj a b → colF f a (offsetL n u t a) ≠ colF f b (offsetL n u t b)) :
    ∀ t ≤ u.length,
      (∀ a b, G.Adj a b → offsetL n u t b - offsetL n u t a ≤ (initD n G f a b : ℤ)) ∧
      (∀ v, (∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0) → offsetL n u t v = 0) ∧
      ∀ v j, min 0 (offsetL n u t v) ≤ j → j ≤ max 0 (offsetL n u t v) →
        base v (colF f v j) = true := by
  classical
  have hu_adj : ∀ t ≤ u.length, ∀ a b, G.Adj a b →
      offsetL n u t b - offsetL n u t a ≤ (initD n G f a b : ℤ) := by
    intro t ht
    induction t with
    | zero =>
      intro a b _
      simp only [offsetL_zero, sub_self, Nat.cast_nonneg]
    | succ t ih =>
      intro a b hadj
      have h1 := ih (by omega) a b hadj
      have h2 := ih (by omega) b a hadj.symm
      have hsa := offsetL_succ u (by omega : t < u.length) a
      have hsb := offsetL_succ u (by omega : t < u.length) b
      have hab : a ≠ b := G.ne_of_adj hadj
      have hs1 : offsetL n u (t + 1) b - offsetL n u (t + 1) a ≤
          offsetL n u t b - offsetL n u t a + 1 := by
        rw [hsa, hsb]
        by_cases hta : (u[t]).1 = a
        · have htb : (u[t]).1 ≠ b := by rw [hta]; exact hab
          simp only [hta, htb, ↓reduceIte]; split_ifs <;> omega
        · simp only [hta, ↓reduceIte]; split_ifs <;> omega
      have hs2 : offsetL n u t b - offsetL n u t a ≤
          offsetL n u (t + 1) b - offsetL n u (t + 1) a + 1 := by
        rw [hsa, hsb]
        by_cases hta : (u[t]).1 = a
        · have htb : (u[t]).1 ≠ b := by rw [hta]; exact hab
          simp only [hta, htb, ↓reduceIte]; split_ifs <;> omega
        · simp only [hta, ↓reduceIte]; split_ifs <;> omega
      have hne := (huval (t + 1) ht).2 a b hadj
      exact (diff_step_of_colF_ne hf hadj h1 h2 hs1 hs2 hne).1
  have hu_frozen : ∀ v, (∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0) →
      ∀ t ≤ u.length, offsetL n u t v = 0 := by
    intro v ⟨z, hzv, hvz, hzv'⟩ t ht
    have rvz : G.Reachable v z := by
      by_contra h
      exact unreachablePos h hvz
    have hdist : ∀ s ≤ u.length, offsetL n u s z = offsetL n u s v := by
      intro s hs
      have h1 := localDiff (hu_adj s hs) rvz
      have h2 := localDiff (hu_adj s hs) rvz.symm
      rw [hvz] at h1
      rw [hzv'] at h2
      omega
    induction t with
    | zero => exact offsetL_zero n u v
    | succ t ih =>
      have h0 := ih (by omega)
      have h1 := hdist t (by omega)
      have h2 := hdist (t+1) ht
      have hsv := offsetL_succ u (by omega : t < u.length) v
      have hsz := offsetL_succ u (by omega : t < u.length) z
      by_cases htv : (u[t]).1 = v
      · have htz : (u[t]).1 ≠ z := by rw [htv]; exact hzv.symm
        simp only [htv, htz, ↓reduceIte] at hsv hsz
        split_ifs at hsv <;> omega
      · simp only [htv, ↓reduceIte, add_zero] at hsv
        omega
  intro t ht
  refine ⟨hu_adj t ht, fun v h => hu_frozen v h t ht, ?_⟩
  intro v j hj1 hj2
  obtain ⟨s, hst, hsval⟩ := offsetL_ivt u v t ht j hj1 hj2
  rw [← hsval]
  exact (huval s (by omega)).1 v

private lemma endpoint_signed_count {n : ℕ} (u : List (Fin n × Bool))
    (v : Fin n) (s : Bool)
    (hs : ∀ e ∈ u, e.1 = v → e.2 = s) :
    offsetL n u u.length v =
      if s then ((u.filter (fun e => e.1 == v)).length : ℤ)
      else -((u.filter (fun e => e.1 == v)).length : ℤ) := by
  revert hs
  induction u with
  | nil => intro hs; simp [offsetL]
  | cons e u ih =>
    intro hs
    have hi := ih (fun a ha => hs a (List.mem_cons_of_mem e ha))
    have ho : offsetL n (e :: u) (e :: u).length v =
        (if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0) +
          offsetL n u u.length v := by
      simp [offsetL]
    rw [ho, hi]
    by_cases hv : e.1 = v
    · have he := hs e (by simp) hv
      cases s <;> simp [List.filter_cons, hv, he] <;> omega
    · simp [List.filter_cons, hv]

private lemma endpoint_filter_bound {n : ℕ} (u : List (Fin n × Bool))
    (v : Fin n) (s : Bool) (N : ℕ)
    (hs : ∀ e ∈ u, e.1 = v → e.2 = s)
    (hb : |offsetL n u u.length v| ≤ (N : ℤ)) :
    (u.filter (fun e => e.1 == v)).length ≤ N := by
  rw [endpoint_signed_count u v s hs] at hb
  cases s <;> simp [abs_of_nonneg (Int.natCast_nonneg _)] at hb <;> exact_mod_cast hb

private lemma endpoint_sum_filters {n : ℕ} (u : List (Fin n × Bool)) :
    ∑ v : Fin n, (u.filter (fun e => e.1 == v)).length = u.length := by
  classical
  induction u with
  | nil => simp
  | cons e u ih =>
    have h : ∀ v : Fin n,
        ((e :: u).filter (fun a => a.1 == v)).length =
          (if e.1 = v then 1 else 0) +
            (u.filter (fun a => a.1 == v)).length := by
      intro v
      by_cases hv : e.1 = v <;> simp [List.filter_cons, hv, Nat.add_comm]
    simp_rw [h]
    rw [Finset.sum_add_distrib, ih]
    simp [Nat.add_comm]

private lemma endpoint_clip_diff {a b c q : ℤ} (hc : 0 ≤ c) (hab : b - a ≤ c) :
    min q b - min q a ≤ c ∧ max q b - max q a ≤ c := by
  constructor <;> simp only [min_def, max_def] <;> split_ifs <;> omega

private lemma endpoint_append {n : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → Fin 3} {base : Fin n → Fin 3 → Bool}
    (u s : List (Fin n × Bool)) (x : Fin n → ℤ)
    (hu : ∀ t ≤ u.length,
      (∀ v, base v (colF f v (offsetL n u t v)) = true) ∧
      ∀ a b, G.Adj a b →
        colF f a (offsetL n u t a) ≠ colF f b (offsetL n u t b))
    (hx : ∀ v, offsetL n u u.length v = x v)
    (hs : ∀ t ≤ s.length,
      (∀ v, base v (colF f v (x v + offsetL n s t v)) = true) ∧
      ∀ a b, G.Adj a b →
        colF f a (x a + offsetL n s t a) ≠
          colF f b (x b + offsetL n s t b)) :
    ∀ t ≤ (u ++ s).length,
      (∀ v, base v (colF f v (offsetL n (u ++ s) t v)) = true) ∧
      ∀ a b, G.Adj a b →
        colF f a (offsetL n (u ++ s) t a) ≠
          colF f b (offsetL n (u ++ s) t b) := by
  intro t ht
  by_cases h : t ≤ u.length
  · simpa only [offsetL_append_left u s h] using hu t h
  · have heq : t = u.length + (t - u.length) := by omega
    rw [heq]
    simp_rw [offsetL_append_right, hx]
    exact hs (t - u.length) (by simp only [List.length_append] at ht; omega)

private lemma endpoint_realize_layers {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {f : Fin n → Fin 3} {base : Fin n → Fin 3 → Bool}
    (hf : ∀ a b, G.Adj a b → f a ≠ f b) :
    ∀ (N : ℕ) (y : Fin n → ℤ),
      (∀ a b, G.Adj a b → y b - y a ≤ (initD n G f a b : ℤ)) →
      (∀ v, (∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0) →
        y v = 0) →
      (∀ v j, min 0 (y v) ≤ j → j ≤ max 0 (y v) →
        base v (colF f v j) = true) →
      (∀ v, |y v| ≤ (N : ℤ)) →
      ∃ u : List (Fin n × Bool),
        (∀ v, offsetL n u u.length v = y v) ∧
        (∀ e ∈ u, e.2 = decide (0 < y e.1)) ∧
        (∀ t ≤ u.length,
          (∀ v, base v (colF f v (offsetL n u t v)) = true) ∧
          ∀ a b, G.Adj a b →
            colF f a (offsetL n u t a) ≠ colF f b (offsetL n u t b)) := by
  classical
  intro N
  induction N with
  | zero =>
    intro y hy hfreeze hbase hbound
    have hy0 : ∀ v, y v = 0 := by
      intro v
      have := hbound v
      have := neg_abs_le (y v)
      have := le_abs_self (y v)
      norm_num at *
      omega
    refine ⟨[], ?_, by simp, ?_⟩
    · intro v; simp [offsetL, hy0 v]
    · intro t ht
      have ht0 : t = 0 := by simpa using ht
      subst t
      simp only [offsetL_zero]
      refine ⟨fun v => hbase v 0 (by simp [hy0 v]) (by simp [hy0 v]), ?_⟩
      simpa only [colF_zero] using hf
  | succ N ih =>
    intro y hy hfreeze hbase hbound
    let x : Fin n → ℤ := fun v => max (-(N : ℤ)) (min (N : ℤ) (y v))
    let z : Fin n → ℤ := fun v => max (-(N : ℤ)) (y v)
    let R : Finset (Fin n) := Finset.univ.filter (fun v => (N : ℤ) < y v)
    let D : Finset (Fin n) := Finset.univ.filter (fun v => y v < -(N : ℤ))
    have hR : ∀ v, v ∈ R ↔ (N : ℤ) < y v := by simp [R]
    have hD : ∀ v, v ∈ D ↔ y v < -(N : ℤ) := by simp [D]
    have hxb : ∀ v, min 0 (y v) ≤ x v ∧ x v ≤ max 0 (y v) := by
      intro v
      dsimp [x]
      simp only [min_def, max_def]
      split_ifs <;> omega
    have hzb : ∀ v, min 0 (y v) ≤ z v ∧ z v ≤ max 0 (y v) := by
      intro v
      dsimp [z]
      simp only [min_def, max_def]
      split_ifs <;> omega
    have hx : ∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ) := by
      intro a b hab
      exact (endpoint_clip_diff (Int.natCast_nonneg _) ((endpoint_clip_diff
        (Int.natCast_nonneg _) (hy a b hab)).1)).2
    have hz : ∀ a b, G.Adj a b → z b - z a ≤ (initD n G f a b : ℤ) := by
      intro a b hab
      exact (endpoint_clip_diff (Int.natCast_nonneg _) (hy a b hab)).2
    have hxf : ∀ v, (∃ w, w ≠ v ∧ distD n G f v w = 0 ∧
        distD n G f w v = 0) → x v = 0 := by
      intro v hv
      simp [x, hfreeze v hv]
    have hxn : ∀ v, |x v| ≤ (N : ℤ) := by
      intro v
      dsimp [x]
      rw [abs_le]
      constructor <;> simp only [min_def, max_def] <;> split_ifs <;> omega
    have hxl : ∀ v j, min 0 (x v) ≤ j → j ≤ max 0 (x v) →
        base v (colF f v j) = true := by
      intro v j hj hj'
      apply hbase v j
      · exact (le_min (min_le_left _ _) (hxb v).1).trans hj
      · exact hj'.trans (max_le (le_max_left _ _) (hxb v).2)
    obtain ⟨u, huoff, husign, hulegal⟩ := ih x hx hxf hxl hxn
    have hraise : ∀ v, z v = if v ∈ R then x v + 1 else x v := by
      intro v
      have hv := hbound v
      have hvlo := neg_abs_le (y v)
      have hvhi := le_abs_self (y v)
      simp only [hR]
      dsimp [x, z]
      simp only [min_def, max_def]
      push_cast at hv
      split_ifs <;> omega
    have hdrop : ∀ v, y v = if v ∈ D then z v - 1 else z v := by
      intro v
      have hv := hbound v
      have hvlo := neg_abs_le (y v)
      have hvhi := le_abs_self (y v)
      simp only [hD]
      dsimp [z]
      simp only [max_def]
      push_cast at hv
      split_ifs <;> omega
    have hRnf : ∀ v ∈ R, ¬ ∃ w, w ≠ v ∧ distD n G f v w = 0 ∧
        distD n G f w v = 0 := by
      intro v hv hfrozen
      have := (hR v).mp hv
      have := hfreeze v hfrozen
      omega
    have hDnf : ∀ v ∈ D, ¬ ∃ w, w ≠ v ∧ distD n G f v w = 0 ∧
        distD n G f w v = 0 := by
      intro v hv hfrozen
      have := (hD v).mp hv
      have := hfreeze v hfrozen
      omega
    obtain ⟨r, hrlen, hrsgn, hrnd, hrmem, hroff, hrlegal⟩ :=
      build_raise hf R.card R rfl x z hraise hx hz hRnf
        (fun v => ⟨hbase v (x v) (hxb v).1 (hxb v).2,
          hbase v (z v) (hzb v).1 (hzb v).2⟩)
    obtain ⟨d, hdlen, hdsgn, hdnd, hdmem, hdoff, hdlegal⟩ :=
      build_drop hf D.card D rfl z y hdrop hz hy hDnf
        (fun v => ⟨hbase v (z v) (hzb v).1 (hzb v).2,
          hbase v (y v) (min_le_right _ _) (le_max_right _ _)⟩)
    have hur : ∀ v, offsetL n (u ++ r) (u ++ r).length v = z v := by
      intro v
      rw [List.length_append, offsetL_append_right, huoff, hroff, hraise]
      split_ifs <;> omega
    refine ⟨(u ++ r) ++ d, ?_, ?_,
      endpoint_append (u ++ r) d z
        (endpoint_append u r x hulegal huoff hrlegal) hur hdlegal⟩
    · intro v
      rw [List.length_append, offsetL_append_right, hur, hdoff, hdrop]
      split_ifs <;> omega
    · intro e he
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · by_cases hN : N = 0
        · subst N
          exfalso
          have hzero : ∀ v, x v = 0 := by simp [x]
          have hno : (u.filter (fun a => a.1 == e.1)).length = 0 := by
            have hb := endpoint_filter_bound u e.1 (decide (0 < x e.1)) 0
              (fun a ha hav => by simpa only [hav] using husign a ha)
              (by rw [huoff, hzero]; simp)
            omega
          have hmem : e ∈ u.filter (fun a => a.1 == e.1) :=
            List.mem_filter.mpr ⟨he, by simp⟩
          cases hfilter : u.filter (fun a => a.1 == e.1) with
          | nil => simpa only [hfilter, List.not_mem_nil] using hmem
          | cons a l =>
            simp only [hfilter, List.length_cons] at hno
            omega
        · have hpos : (0 < x e.1) ↔ 0 < y e.1 := by
            dsimp [x]
            simp only [min_def, max_def]
            split_ifs <;> omega
          simpa only [hpos] using husign e he
      · have hv : (N : ℤ) < y e.1 := (hR e.1).mp
          ((hrmem e.1).mp (List.mem_map.mpr ⟨e, he, rfl⟩))
        rw [hrsgn e he]
        simp [show 0 < y e.1 by omega]
      · have hv : y e.1 < -(N : ℤ) := (hD e.1).mp
          ((hdmem e.1).mp (List.mem_map.mpr ⟨e, he, rfl⟩))
        rw [hdsgn e he]
        simp [show ¬ 0 < y e.1 by omega]

theorem endpoint_realize {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {f : Fin n → Fin 3} {base : Fin n → Fin 3 → Bool}
    (hf : ∀ a b, G.Adj a b → f a ≠ f b)
    (N : ℕ) (y : Fin n → ℤ)
    (hy : ∀ a b, G.Adj a b → y b - y a ≤ (initD n G f a b : ℤ))
    (hfreeze : ∀ v, (∃ z, z ≠ v ∧ distD n G f v z = 0 ∧
      distD n G f z v = 0) → y v = 0)
    (hbase : ∀ v j, min 0 (y v) ≤ j → j ≤ max 0 (y v) →
      base v (colF f v j) = true)
    (hbound : ∀ v, |y v| ≤ (N : ℤ)) :
    ∃ u : List (Fin n × Bool),
      (∀ t ≤ u.length,
        (∀ v, base v (colF f v (offsetL n u t v)) = true) ∧
        ∀ a b, G.Adj a b →
          colF f a (offsetL n u t a) ≠ colF f b (offsetL n u t b)) ∧
      (∀ v, offsetL n u u.length v = y v) ∧
      u.length ≤ n * N ∧
      ∀ v : Fin n, (u.filter (fun e => e.1 == v)).length ≤ N ∧
        ∃ sign : Bool, ∀ e ∈ u, e.1 = v → e.2 = sign := by
  classical
  obtain ⟨u, huoff, husign, hulegal⟩ :=
    endpoint_realize_layers hf N y hy hfreeze hbase hbound
  have hvbound : ∀ v, (u.filter (fun e => e.1 == v)).length ≤ N := by
    intro v
    apply endpoint_filter_bound u v (decide (0 < y v)) N
    · intro e he hev
      simpa only [hev] using husign e he
    · rw [huoff]
      exact hbound v
  refine ⟨u, hulegal, huoff, ?_, ?_⟩
  · rw [← endpoint_sum_filters u]
    calc
      (∑ v : Fin n, (u.filter (fun e => e.1 == v)).length) ≤
          ∑ _v : Fin n, N := Finset.sum_le_sum (fun v _ => hvbound v)
      _ = n * N := by simp
  · intro v
    refine ⟨hvbound v, decide (0 < y v), ?_⟩
    intro e he hev
    simpa only [hev] using husign e he

end PEqualNP.Outside.L_pcx_613_aux
