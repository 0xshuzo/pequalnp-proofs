import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171453

open PEqualNP.Search

theorem bits_injective : Function.Injective Nat.bits := by
  intro n m h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, h]

theorem digits_append_inj : ∀ (ds ds' : List Bool) (b b' : Bool) (r r' : List Bool),
    (ds.flatMap fun d => [true, d]) ++ (false :: b :: r) =
      (ds'.flatMap fun d => [true, d]) ++ (false :: b' :: r') →
    ds = ds' ∧ b = b' ∧ r = r' := by
  intro ds
  induction ds with
  | nil =>
    intro ds' b b' r r' h
    cases ds' with
    | nil => simp_all
    | cons d ds' => simp at h
  | cons d ds ih =>
    intro ds' b b' r r' h
    cases ds' with
    | nil => simp at h
    | cons d' ds' =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hd, h⟩ := h
      obtain ⟨h1, h2, h3⟩ := ih ds' b b' r r' h
      exact ⟨by rw [hd, h1], h2, h3⟩

theorem literal_append_inj (l l' : Literal) (r r' : List Bool)
    (h : encodeLiteral l ++ r = encodeLiteral l' ++ r') : l = l' ∧ r = r' := by
  obtain ⟨i, b⟩ := l
  obtain ⟨i', b'⟩ := l'
  simp only [encodeLiteral, List.cons_append, List.nil_append, List.append_assoc,
    List.cons.injEq, true_and] at h
  obtain ⟨hb, h⟩ := h
  obtain ⟨h1, -, h3⟩ := digits_append_inj _ _ true true r r' h
  exact ⟨by rw [bits_injective h1, hb], h3⟩

theorem encodeLiteral_head (l : Literal) (r : List Bool) :
    ∃ t, encodeLiteral l ++ r = true :: t := ⟨_, rfl⟩

theorem clause_append_inj : ∀ (c c' : Clause) (r r' : List Bool),
    encodeClause c ++ r = encodeClause c' ++ r' → c = c' ∧ r = r' := by
  intro c
  induction c with
  | nil =>
    intro c' r r' h
    cases c' with
    | nil => simpa [encodeClause] using h
    | cons l' c' =>
      exfalso
      obtain ⟨t, ht⟩ := encodeLiteral_head l' (c'.flatMap encodeLiteral ++ [false, false] ++ r')
      simp only [encodeClause, List.flatMap_cons, List.append_assoc] at h ht
      rw [ht] at h
      simp at h
  | cons l c ih =>
    intro c' r r' h
    cases c' with
    | nil =>
      exfalso
      obtain ⟨t, ht⟩ := encodeLiteral_head l (c.flatMap encodeLiteral ++ [false, false] ++ r)
      simp only [encodeClause, List.flatMap_cons, List.append_assoc] at h ht
      rw [ht] at h
      simp at h
    | cons l' c' =>
      simp only [encodeClause, List.flatMap_cons, List.append_assoc] at h
      obtain ⟨h1, h2⟩ := literal_append_inj l l' _ _ h
      have := ih c' r r' (by simpa [encodeClause, List.append_assoc] using h2)
      exact ⟨by rw [h1, this.1], this.2⟩

theorem encodeCNF_injective : Function.Injective encodeCNF := by
  intro φ
  induction φ with
  | nil =>
    intro φ' h
    cases φ' with
    | nil => rfl
    | cons c φ' => simp [encodeCNF, encodeClause] at h
  | cons c φ ih =>
    intro φ' h
    cases φ' with
    | nil => simp [encodeCNF, encodeClause] at h
    | cons c' φ' =>
      simp only [encodeCNF, List.flatMap_cons] at h
      obtain ⟨h1, h2⟩ := clause_append_inj c c' _ _ h
      rw [h1, ih h2]

abbrev TLit (E : ℕ) : Type := ℕ × (Bool ⊕ Fin E)

def tenc {E : ℕ} (l : TLit E) : List (Bool ⊕ Fin E) :=
  [Sum.inl true, l.2] ++ (l.1.bits.flatMap fun d => [Sum.inl true, Sum.inl d]) ++
    [Sum.inl false, Sum.inl true]

def tencC {E : ℕ} (c : List (TLit E)) : List (Bool ⊕ Fin E) :=
  c.flatMap tenc ++ [Sum.inl false, Sum.inl false]

def tencF {E : ℕ} (φ : List (List (TLit E))) : List (Bool ⊕ Fin E) :=
  φ.flatMap tencC

def inst {E : ℕ} (x : Fin E → Bool) (φ : List (List (TLit E))) : CNF :=
  φ.map fun c => c.map fun l => (l.1, Sum.elim (fun b : Bool => b) x l.2)

theorem map_tencF {E : ℕ} (x : Fin E → Bool) (φ : List (List (TLit E))) :
    (tencF φ).map (Sum.elim (fun b : Bool => b) x) = encodeCNF (inst x φ) := by
  simp [tencF, tencC, tenc, inst, encodeCNF, encodeClause, encodeLiteral, List.map_flatMap,
    List.flatMap_map]

theorem len_digits {α : Type} (l : List Bool) (a : Bool → α) (b : Bool → α) :
    (l.flatMap fun d => [a d, b d]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons d l ih => simp [List.flatMap_cons, ih]; ring

theorem len_tenc {E L : ℕ} (l : TLit E) (h : l.1 < 2 ^ L) : (tenc l).length ≤ 4 + 2 * L := by
  have h1 : l.1.bits.length ≤ L := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.2 h
  simp only [tenc, List.length_append, len_digits]
  simp; omega

theorem len_tencC {E L m : ℕ} (c : List (TLit E)) (hc : c.length ≤ m)
    (h : ∀ l ∈ c, l.1 < 2 ^ L) : (tencC c).length ≤ m * (4 + 2 * L) + 2 := by
  have : (c.flatMap tenc).length ≤ c.length * (4 + 2 * L) := by
    induction c with
    | nil => simp
    | cons l c ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have := len_tenc l (h l (by simp))
      have := ih (by simp at hc; omega) (fun l hl => h l (by simp [hl]))
      nlinarith
  simp only [tencC, List.length_append, List.length_cons, List.length_nil]
  have : c.length * (4 + 2 * L) ≤ m * (4 + 2 * L) := Nat.mul_le_mul_right _ hc
  omega

theorem len_tencF {E L m : ℕ} (φ : List (List (TLit E))) (hc : ∀ c ∈ φ, c.length ≤ m)
    (h : ∀ c ∈ φ, ∀ l ∈ c, l.1 < 2 ^ L) :
    (tencF φ).length ≤ φ.length * (m * (4 + 2 * L) + 2) := by
  induction φ with
  | nil => simp [tencF]
  | cons c φ ih =>
    simp only [tencF, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have := len_tencC (L := L) c (hc c (by simp)) (h c (by simp))
    have := ih (fun c hc' => hc c (by simp [hc'])) (fun c hc' => h c (by simp [hc']))
    nlinarith

theorem len_flatMap_le {α β : Type} (l : List α) (g : α → List β) (n : ℕ)
    (h : ∀ a ∈ l, (g a).length ≤ n) : (l.flatMap g).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := h a (by simp)
    have := ih (fun a ha => h a (by simp [ha]))
    nlinarith

def em (u w : ℕ) : ℕ := if u < w then w * (w - 1) / 2 + u else u * (u - 1) / 2 + w

def pc (v k p q u w : ℕ) : List (List (TLit (v * (v - 1) / 2))) :=
  if p < q then
    (if u = w then [[(u * k + p, Sum.inl false), (u * k + q, Sum.inl false)]]
     else [[(u * k + p, Sum.inl false), (w * k + q, Sum.inl false),
       (v * v + em u w, Sum.inl true)]])
  else []

def units (v : ℕ) : List (List (TLit (v * (v - 1) / 2))) :=
  (List.finRange (v * (v - 1) / 2)).map fun e => [(v * v + e.val, Sum.inr e)]

def places (v k : ℕ) : List (List (TLit (v * (v - 1) / 2))) :=
  (List.range k).map fun p => (List.range v).map fun u => (u * k + p, Sum.inl true)

def pairs (v k : ℕ) : List (List (TLit (v * (v - 1) / 2))) :=
  (List.range k).flatMap fun p => (List.range k).flatMap fun q =>
    (List.range v).flatMap fun u => (List.range v).flatMap fun w => pc v k p q u w

def T (v k : ℕ) : List (List (TLit (v * (v - 1) / 2))) := units v ++ places v k ++ pairs v k

theorem eval_iff (σ : Assignment) (φ : CNF) :
    CNF.eval σ φ = true ↔ ∀ c ∈ φ, ∃ l ∈ c, σ l.1 = l.2 := by
  simp [CNF.eval, Clause.eval, Literal.eval]

theorem tri (u w v : ℕ) (huw : u < w) (hw : w < v) : w * (w - 1) / 2 + u < v * (v - 1) / 2 := by
  have h1 : (w + 1) * w = w * (w - 1) + w * 2 := by
    cases w with
    | zero => simp
    | succ n => simp; ring
  have h2 : (w + 1) * w / 2 = w * (w - 1) / 2 + w := by
    rw [h1, Nat.add_mul_div_right _ _ (by norm_num)]
  have h3 : (w + 1) * w ≤ v * (v - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h4 := Nat.div_le_div_right (c := 2) h3
  omega

theorem em_lt (u w v : ℕ) (hu : u < v) (hw : w < v) (h : u ≠ w) : em u w < v * (v - 1) / 2 := by
  unfold em
  split_ifs with h'
  · exact tri u w v h' hw
  · exact tri w u v (by omega) hu

theorem em_le (u w v : ℕ) (hu : u < v) (hw : w < v) : em u w ≤ v * v + v := by
  have a : ∀ a b : ℕ, a < v → b < v → a * (a - 1) / 2 + b ≤ v * v + v := by
    intro a b ha hb
    have : a * (a - 1) / 2 ≤ a * (a - 1) := Nat.div_le_self _ _
    have : a * (a - 1) ≤ v * v := Nat.mul_le_mul (by omega) (by omega)
    omega
  unfold em
  split_ifs
  · exact a w u hw hu
  · exact a u w hu hw

theorem getD_ofFn {E : ℕ} (x : Fin E → Bool) (m : ℕ) (h : m < E) :
    (List.ofFn x).getD m false = x ⟨m, h⟩ := by
  simp [h]

theorem ofFn_get_map {α β : Type} (L : List α) (f : α → β) :
    List.ofFn (fun t : Fin L.length => f (L.get t)) = L.map f := by
  apply List.ext_getElem <;> simp

theorem yb (u p v k : ℕ) (hu : u < v) (hp : p < k) (hk : k ≤ v) : u * k + p < v * v := by
  have : (u + 1) * k ≤ v * k := Nat.mul_le_mul_right _ (by omega)
  have : v * k ≤ v * v := Nat.mul_le_mul_left _ hk
  nlinarith

theorem ylt (u p v k : ℕ) (hu : u < v) (hp : p < k) : u * k + p < v * k := by
  have : (u + 1) * k ≤ v * k := Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem ymod (u p k : ℕ) (hp : p < k) : (u * k + p) % k = p ∧ (u * k + p) / k = u := by
  constructor
  · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp]
  · rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp, add_zero]

theorem E_le (v : ℕ) : v * (v - 1) / 2 ≤ v * v := by
  have : v * (v - 1) ≤ v * v := Nat.mul_le_mul_left _ (by omega)
  have : v * (v - 1) / 2 ≤ v * (v - 1) := Nat.div_le_self _ _
  omega

theorem pow_big (v n : ℕ) (h : n ≤ 3 * (v * v) + v) : n < 2 ^ (2 * v + 6) := by
  have h1 : v < 2 ^ v := Nat.lt_two_pow_self
  have h2 : 2 ^ (2 * v + 6) = 64 * (2 ^ v * 2 ^ v) := by
    rw [pow_add, two_mul, pow_add]; ring
  have h3 : v * v < 2 ^ v * 2 ^ v := Nat.mul_lt_mul'' h1 h1
  have h4 : v < 2 ^ v * 2 ^ v := lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (by positivity))
  omega

theorem idx_T (v k : ℕ) (hk : k ≤ v) : ∀ c ∈ T v k, ∀ l ∈ c, l.1 < 2 ^ (2 * v + 6) := by
  intro c hc l hl
  apply pow_big
  simp only [T, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · simp only [units, List.mem_map] at hc
    obtain ⟨e, -, rfl⟩ := hc
    simp at hl
    subst hl
    have := e.2
    have := E_le v
    simp; omega
  · simp only [places, List.mem_map, List.mem_range] at hc
    obtain ⟨p, hp, rfl⟩ := hc
    simp only [List.mem_map, List.mem_range] at hl
    obtain ⟨u, hu, rfl⟩ := hl
    have := yb u p v k hu hp hk
    simp; omega
  · simp only [pairs, List.mem_flatMap, List.mem_range] at hc
    obtain ⟨p, hp, q, hq, u, hu, w, hw, hc⟩ := hc
    have h1 := yb u p v k hu hp hk
    have h2 := yb u q v k hu hq hk
    have h3 := yb w q v k hw hq hk
    have h4 := em_le u w v hu hw
    unfold pc at hc
    split_ifs at hc
    · simp at hc; subst hc; simp at hl
      rcases hl with rfl | rfl <;> simp <;> omega
    · simp at hc; subst hc; simp at hl
      rcases hl with rfl | rfl | rfl <;> simp <;> omega
    · simp at hc

theorem len_T (v k : ℕ) (hk : k ≤ v) : (tencF (T v k)).length ≤ (v + 2) ^ 6 := by
  have e1 : tencF (T v k) = tencF (units v) ++ tencF (places v k) ++ tencF (pairs v k) := by
    simp [tencF, T, List.flatMap_append]
  have hi := idx_T v k hk
  have l1 := len_tencF (L := 2 * v + 6) (m := 1) (units v)
    (by intro c hc; simp only [units, List.mem_map] at hc; obtain ⟨e, -, rfl⟩ := hc; simp)
    (fun c hc => hi c (by simp [T, hc]))
  have l2 := len_tencF (L := 2 * v + 6) (m := v) (places v k)
    (by intro c hc; simp only [places, List.mem_map] at hc; obtain ⟨e, -, rfl⟩ := hc; simp)
    (fun c hc => hi c (by simp [T, hc]))
  have l3 := len_tencF (L := 2 * v + 6) (m := 3) (pairs v k)
    (by
      intro c hc
      simp only [pairs, List.mem_flatMap, List.mem_range] at hc
      obtain ⟨p, hp, q, hq, u, hu, w, hw, hc⟩ := hc
      unfold pc at hc
      split_ifs at hc
      · simp at hc; subst hc; simp
      · simp at hc; subst hc; simp
      · simp at hc)
    (fun c hc => hi c (by simp [T, hc]))
  have u1 : (units v).length ≤ v * v := by simp [units]; exact E_le v
  have u2 : (places v k).length ≤ v := by simp [places]; exact hk
  have u3 : (pairs v k).length ≤ v * (v * (v * (v * 1))) := by
    have : (pairs v k).length ≤ k * (k * (v * (v * 1))) := by
      unfold pairs
      refine le_trans (len_flatMap_le _ _ (k * (v * (v * 1))) ?_) (by simp)
      intro p _
      refine le_trans (len_flatMap_le _ _ (v * (v * 1)) ?_) (by simp)
      intro q _
      refine le_trans (len_flatMap_le _ _ (v * 1) ?_) (by simp)
      intro u _
      refine le_trans (len_flatMap_le _ _ 1 ?_) (by simp)
      intro w _
      unfold pc; split_ifs <;> simp
    have : k * (k * (v * (v * 1))) ≤ v * (v * (v * (v * 1))) :=
      Nat.mul_le_mul hk (Nat.mul_le_mul_right _ hk)
    omega
  have m1 := Nat.mul_le_mul_right (1 * (4 + 2 * (2 * v + 6)) + 2) u1
  have m2 := Nat.mul_le_mul_right (v * (4 + 2 * (2 * v + 6)) + 2) u2
  have m3 := Nat.mul_le_mul_right (3 * (4 + 2 * (2 * v + 6)) + 2) u3
  have key : v * v * (1 * (4 + 2 * (2 * v + 6)) + 2) + v * (v * (4 + 2 * (2 * v + 6)) + 2) +
      v * (v * (v * (v * 1))) * (3 * (4 + 2 * (2 * v + 6)) + 2) + (v ^ 6 + 10 * v ^ 4 +
      152 * v ^ 3 + 206 * v ^ 2 + 190 * v + 64) = (v + 2) ^ 6 := by ring
  rw [e1]
  simp only [List.length_append]
  omega

theorem memT_unit (v k : ℕ) (e : Fin (v * (v - 1) / 2)) :
    [(v * v + e.val, (Sum.inr e : Bool ⊕ Fin (v * (v - 1) / 2)))] ∈ T v k := by
  simp [T, units]

theorem memT_place (v k p : ℕ) (hp : p < k) :
    ((List.range v).map fun u => (u * k + p, (Sum.inl true : Bool ⊕ Fin (v * (v - 1) / 2))))
      ∈ T v k := by
  simp only [T, places, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨p, hp, rfl⟩)

theorem memT_pair (v k p q u w : ℕ) (hp : p < k) (hq : q < k) (hu : u < v) (hw : w < v)
    (c : List (TLit (v * (v - 1) / 2))) (hc : c ∈ pc v k p q u w) : c ∈ T v k := by
  simp only [T, pairs, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨p, hp, q, hq, u, hu, w, hw, hc⟩

theorem sound (v k : ℕ) (_hk : k ≤ v) (x : Fin (v * (v - 1) / 2) → Bool) (σ : Assignment)
    (hσ : ∀ c ∈ T v k, ∃ l ∈ c, σ l.1 = Sum.elim (fun b : Bool => b) x l.2) :
    ∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true := by
  have hU : ∀ e : Fin (v * (v - 1) / 2), σ (v * v + e.val) = x e := by
    intro e
    obtain ⟨l, hl, h⟩ := hσ _ (memT_unit v k e)
    simp at hl; subst hl; simpa using h
  have hP : ∀ p, p < k → ∃ u, u < v ∧ σ (u * k + p) = true := by
    intro p hp
    obtain ⟨l, hl, h⟩ := hσ _ (memT_place v k p hp)
    simp only [List.mem_map, List.mem_range] at hl
    obtain ⟨u, hu, rfl⟩ := hl
    exact ⟨u, hu, by simpa using h⟩
  have hSame : ∀ p q u, p < q → q < k → u < v → σ (u * k + p) = true → σ (u * k + q) = true →
      False := by
    intro p q u hpq hq hu h1 h2
    obtain ⟨l, hl, h⟩ := hσ _ (memT_pair v k p q u u (by omega) hq hu hu
      [(u * k + p, Sum.inl false), (u * k + q, Sum.inl false)] (by unfold pc; simp [hpq]))
    simp at hl
    rcases hl with rfl | rfl
    · simp [h1] at h
    · simp [h2] at h
  have hDiff : ∀ p q u w, p < q → q < k → u < v → w < v → u ≠ w → σ (u * k + p) = true →
      σ (w * k + q) = true → σ (v * v + em u w) = true := by
    intro p q u w hpq hq hu hw huw h1 h2
    obtain ⟨l, hl, h⟩ := hσ _ (memT_pair v k p q u w (by omega) hq hu hw
      [(u * k + p, Sum.inl false), (w * k + q, Sum.inl false), (v * v + em u w, Sum.inl true)]
      (by unfold pc; simp [hpq, huw]))
    simp at hl
    rcases hl with rfl | rfl | rfl
    · simp [h1] at h
    · simp [h2] at h
    · simpa using h
  choose! f hf using hP
  refine ⟨Finset.univ.image (fun p : Fin k => (⟨f p, (hf p p.2).1⟩ : Fin v)), ?_, ?_⟩
  · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro p q hpq
    simp only [Fin.mk.injEq] at hpq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hSame p q (f p) h q.2 (hf p p.2).1 (hf p p.2).2 (hpq ▸ (hf q q.2).2)
    · exact hSame q p (f q) h p.2 (hf q q.2).1 (hf q q.2).2 (hpq ▸ (hf p p.2).2)
  · intro i hi j hj hij
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi hj
    obtain ⟨p, rfl⟩ := hi
    obtain ⟨q, rfl⟩ := hj
    simp only at hij ⊢
    have hne : f p ≠ f q := by omega
    have hpq : (p : ℕ) ≠ q := by
      intro h; apply hne; rw [show p = q from Fin.ext h]
    have hlt := em_lt (f p) (f q) v (hf p p.2).1 (hf q q.2).1 hne
    rw [getD_ofFn x _ (by unfold em at hlt; simpa [hij] using hlt)]
    rcases lt_or_gt_of_ne hpq with h | h
    · have := hDiff p q (f p) (f q) h q.2 (hf p p.2).1 (hf q q.2).1 hne (hf p p.2).2 (hf q q.2).2
      rw [hU ⟨_, hlt⟩] at this
      unfold em at this; simpa [hij] using this
    · have := hDiff q p (f q) (f p) h p.2 (hf q q.2).1 (hf p p.2).1 (Ne.symm hne) (hf q q.2).2
        (hf p p.2).2
      have hlt' := em_lt (f q) (f p) v (hf q q.2).1 (hf p p.2).1 (Ne.symm hne)
      rw [hU ⟨_, hlt'⟩] at this
      have hn : ¬ f q < f p := by omega
      unfold em at this; simpa [hn] using this

theorem complete (v k : ℕ) (hk : k ≤ v) (x : Fin (v * (v - 1) / 2) → Bool) (S : Finset (Fin v))
    (hS : S.card = k) (hadj : ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) :
    ∃ σ : Assignment, ∀ c ∈ T v k, ∃ l ∈ c, σ l.1 = Sum.elim (fun b : Bool => b) x l.2 := by
  let g := S.orderIsoOfFin hS
  let f : ℕ → ℕ := fun p => if h : p < k then (((g ⟨p, h⟩ : S) : Fin v) : ℕ) else 0
  have hf : ∀ p (h : p < k), f p = (((g ⟨p, h⟩ : S) : Fin v) : ℕ) := by
    intro p h; simp only [f, dif_pos h]
  have hfv : ∀ p, p < k → f p < v := by
    intro p h; rw [hf p h]; exact Fin.isLt _
  have hfm : ∀ p q, p < q → q < k → f p < f q := by
    intro p q hpq hq
    rw [hf p (by omega), hf q hq]
    have : g ⟨p, by omega⟩ < g ⟨q, hq⟩ := g.strictMono (by simp [Fin.lt_def, hpq])
    exact this
  let σ : Assignment := fun n => if n < v * k then decide (f (n % k) = n / k)
    else if h : n - v * v < v * (v - 1) / 2 then x ⟨n - v * v, h⟩ else false
  have hy : ∀ u p, u < v → p < k → σ (u * k + p) = decide (f p = u) := by
    intro u p hu hp
    simp only [σ, if_pos (ylt u p v k hu hp), (ymod u p k hp).1, (ymod u p k hp).2]
  have hz : ∀ e : Fin (v * (v - 1) / 2), σ (v * v + e.val) = x e := by
    intro e
    have : v * k ≤ v * v := Nat.mul_le_mul_left _ hk
    have h1 : ¬ (v * v + e.val < v * k) := by omega
    have h2 : v * v + e.val - v * v = e.val := by omega
    simp only [σ, if_neg h1]
    rw [dif_pos (by rw [h2]; exact e.2)]
    congr 1
    exact Fin.ext h2
  refine ⟨σ, ?_⟩
  intro c hc
  simp only [T, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · simp only [units, List.mem_map] at hc
    obtain ⟨e, -, rfl⟩ := hc
    exact ⟨_, List.mem_singleton_self _, by simpa using hz e⟩
  · simp only [places, List.mem_map, List.mem_range] at hc
    obtain ⟨p, hp, rfl⟩ := hc
    refine ⟨(f p * k + p, Sum.inl true), ?_, ?_⟩
    · simp only [List.mem_map, List.mem_range]; exact ⟨f p, hfv p hp, rfl⟩
    · simp [hy (f p) p (hfv p hp) hp]
  · simp only [pairs, List.mem_flatMap, List.mem_range] at hc
    obtain ⟨p, hp, q, hq, u, hu, w, hw, hc⟩ := hc
    unfold pc at hc
    split_ifs at hc with hpq huw
    · simp at hc; subst hc
      by_cases h1 : f p = u
      · refine ⟨(u * k + q, Sum.inl false), by simp, ?_⟩
        have := hfm p q hpq hq
        simp [hy u q hu hq]; omega
      · exact ⟨(u * k + p, Sum.inl false), by simp, by simp [hy u p hu hp, h1]⟩
    · simp at hc; subst hc
      by_cases h1 : f p = u
      · by_cases h2 : f q = w
        · refine ⟨(v * v + em u w, Sum.inl true), by simp, ?_⟩
          have hlt := em_lt u w v hu hw huw
          have huw' : u < w := by have := hfm p q hpq hq; omega
          have := hz ⟨_, hlt⟩
          simp only at this
          simp only [this, Sum.elim_inl]
          have hp' := hf p hp
          have hq' := hf q hq
          have hadj' := hadj _ (g ⟨p, hp⟩).2 _ (g ⟨q, hq⟩).2 (by omega)
          rw [← hp', ← hq', h1, h2, getD_ofFn x _ (by unfold em at hlt; simpa [huw'] using hlt)]
            at hadj'
          unfold em; simpa [huw'] using hadj'
        · exact ⟨(w * k + q, Sum.inl false), by simp, by simp [hy w q hw hq, h2]⟩
      · exact ⟨(u * k + p, Sum.inl false), by simp, by simp [hy u p hu hp, h1]⟩
    · simp at hc

end PEqualNP.Outside.L_meta_171453

theorem PEqualNP.Outside.L_meta_171453 : (
  ∀ v k : ℕ, k ≤ v →
    ∃ (n' : ℕ) (pr : Fin n' → Bool ⊕ Fin (v * (v - 1) / 2)), n' ≤ (v + 2) ^ 6 ∧
      ∀ x : Fin (v * (v - 1) / 2) → Bool,
        ((List.ofFn (fun t : Fin n' => Sum.elim (fun b : Bool => b) x (pr t)) ∈ PEqualNP.Search.SAT) ↔
          (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))
  ) := by
  intro v k hk
  refine ⟨(PEqualNP.Outside.L_meta_171453.tencF (PEqualNP.Outside.L_meta_171453.T v k)).length, fun t => (PEqualNP.Outside.L_meta_171453.tencF (PEqualNP.Outside.L_meta_171453.T v k)).get t,
    PEqualNP.Outside.L_meta_171453.len_T v k hk, ?_⟩
  intro x
  rw [PEqualNP.Outside.L_meta_171453.ofFn_get_map, PEqualNP.Outside.L_meta_171453.map_tencF]
  constructor
  · rintro ⟨φ, hφ, σ, hσ⟩
    have := PEqualNP.Outside.L_meta_171453.encodeCNF_injective hφ
    subst this
    rw [PEqualNP.Outside.L_meta_171453.eval_iff] at hσ
    apply PEqualNP.Outside.L_meta_171453.sound v k hk x σ
    intro c hc
    obtain ⟨l, hl, h⟩ := hσ _ (List.mem_map_of_mem hc)
    simp only [List.mem_map] at hl
    obtain ⟨l', hl', rfl⟩ := hl
    exact ⟨l', hl', h⟩
  · rintro ⟨S, hS, hadj⟩
    obtain ⟨σ, hσ⟩ := PEqualNP.Outside.L_meta_171453.complete v k hk x S hS hadj
    refine ⟨_, rfl, σ, ?_⟩
    rw [PEqualNP.Outside.L_meta_171453.eval_iff]
    intro c hc
    simp only [PEqualNP.Outside.L_meta_171453.inst, List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    obtain ⟨l, hl, h⟩ := hσ c' hc'
    exact ⟨_, List.mem_map_of_mem hl, h⟩
