import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_clb_770_aux

open Finset Classical

theorem testBit_uniq {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : ∀ i < k, a.testBit i = b.testBit i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact h i hi
  · have hk : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha hk),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb hk)]

noncomputable def decN (len : ℕ) (f : ℕ → Bool) : ℕ :=
  if h : ∃ a, a < 2 ^ len ∧ ∀ i < len, a.testBit i = f i then Classical.choose h else 0

theorem decN_eq {a len : ℕ} (ha : a < 2 ^ len) (f : ℕ → Bool)
    (hf : ∀ i < len, a.testBit i = f i) : decN len f = a := by
  have h : ∃ a, a < 2 ^ len ∧ ∀ i < len, a.testBit i = f i := ⟨a, ha, hf⟩
  unfold decN
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  exact testBit_uniq h1 ha (fun i hi => (h2 i hi).trans (hf i hi).symm)

noncomputable def wf {d : ℕ} (w : Fin d → Bool) (i : ℕ) : Bool :=
  if h : i < d then w ⟨i, h⟩ else false

theorem wf_eq (F : ℕ → Bool) {d : ℕ} (i : ℕ) (hi : i < d) :
    wf (fun t : Fin d => F t.val) i = F i := by
  simp [wf, hi]

theorem pre_to_nat {d : ℕ} (F : ℕ → Bool) (t : Fin d) (w : Fin d → Bool)
    (h : ∀ u < t, F u.val = w u) : ∀ p : ℕ, p < t.val → F p = wf w p := by
  intro p hp
  have hpd : p < d := lt_trans hp t.isLt
  have e : wf w p = w ⟨p, hpd⟩ := by simp [wf, hpd]
  rw [e]
  exact h ⟨p, hpd⟩ (Fin.lt_def.2 hp)

/-! ### Formula facts -/

section formula
variable {n D : ℕ} {op sgn : ℕ → Prop} {lit : ℕ → Fin n} {val : Finset (Fin n) → ℕ → Prop}

theorem val_mono
    (hval : ∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D →
      (val S j ↔ ((op j ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
        (¬ op j ∧ (val S (2 * j) ∨ val S (2 * j + 1))))))
    (hleaf : ∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) →
      (val S j ↔ (lit j ∈ S ↔ sgn j)))
    (S S' : Finset (Fin n))
    (hl : ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → (lit j ∈ S ↔ sgn j) → (lit j ∈ S' ↔ sgn j)) :
    ∀ j : ℕ, 1 ≤ j → j < 2 ^ (D + 1) → val S j → val S' j := by
  have hp : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ]; ring
  have key : ∀ m : ℕ, ∀ j : ℕ, 2 ^ (D + 1) ≤ j + m → 1 ≤ j → j < 2 ^ (D + 1) →
      val S j → val S' j := by
    intro m
    induction m with
    | zero => intro j hm h1 h2; omega
    | succ m ih =>
      intro j hm h1 h2 hv
      by_cases hj : j < 2 ^ D
      · have ih1 := ih (2 * j) (by omega) (by omega) (by omega)
        have ih2 := ih (2 * j + 1) (by omega) (by omega) (by omega)
        rw [hval S j h1 hj] at hv
        rw [hval S' j h1 hj]
        tauto
      · exact (hleaf S' j (by omega) h2).2 (hl j (by omega) h2 ((hleaf S j (by omega) h2).1 hv))
  intro j h1 h2 hv
  exact key (2 ^ (D + 1)) j (by omega) h1 h2 hv

theorem val_rem
    (hval : ∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D →
      (val S j ↔ ((op j ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
        (¬ op j ∧ (val S (2 * j) ∨ val S (2 * j + 1))))))
    (hleaf : ∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) →
      (val S j ↔ (lit j ∈ S ↔ sgn j)))
    (I : Finset (Fin n))
    (hIneg : ∀ u ∈ I, ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → lit j = u → ¬ sgn j)
    (S S' : Finset (Fin n)) (hsub : S' ⊆ S) (hdiff : ∀ u ∈ S, u ∉ S' → u ∈ I) :
    val S 1 → val S' 1 := by
  refine val_mono hval hleaf S S' ?_ 1 le_rfl (Nat.one_lt_two_pow' D)
  intro j hj1 hj2 hS
  by_cases hm : lit j ∈ S'
  · exact ⟨fun _ => hS.1 (hsub hm), fun _ => hm⟩
  · constructor
    · intro h; exact absurd h hm
    · intro hs
      exact absurd hs (hIneg (lit j) (hdiff _ (hS.2 hs) hm) j hj1 hj2 rfl)

end formula

theorem band_move {n l g : ℕ} (f : Finset (Fin n) → Prop) (val : Finset (Fin n) → ℕ → Prop)
    (I : Finset (Fin n)) (hg : 1 ≤ g)
    (hmono : ∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l + g → f s → f s')
    (hf : ∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l + g → (val S 1 ↔ f S))
    (hrem : ∀ S S' : Finset (Fin n), S' ⊆ S → (∀ u ∈ S, u ∉ S' → u ∈ I) →
      val S 1 → val S' 1) :
    ∀ m : ℕ, ∀ S1 S2 : Finset (Fin n), (S1 \ S2).card + (S2 \ S1).card ≤ m →
      (∀ u ∈ S1, u ∉ S2 → u ∈ I) → l ≤ S1.card → S1.card ≤ l + g → l ≤ S2.card →
      S2.card ≤ l + g → f S1 → f S2 := by
  intro m
  induction m with
  | zero =>
    intro S1 S2 hm _ h1 _ _ h4 hfS
    have h0 : S1 \ S2 = ∅ := card_eq_zero.1 (by omega)
    exact hmono S1 S2 (sdiff_eq_empty_iff_subset.1 h0) h1 h4 hfS
  | succ m ih =>
    intro S1 S2 hm hI h1 h2 h3 h4 hfS
    by_cases hsub : S1 ⊆ S2
    · exact hmono S1 S2 hsub h1 h4 hfS
    obtain ⟨u, hu1, hu2⟩ := not_subset.1 hsub
    have hu : u ∈ S1 \ S2 := mem_sdiff.2 ⟨hu1, hu2⟩
    have hpos : 0 < (S1 \ S2).card := card_pos.2 ⟨u, hu⟩
    by_cases hc : l < S1.card
    · have hcard : (S1.erase u).card = S1.card - 1 := card_erase_of_mem hu1
      have hf' : f (S1.erase u) := by
        have hv := (hf S1 h1 h2).2 hfS
        have hv' := hrem S1 (S1.erase u) (erase_subset u S1) (fun v hv hv' => by
          have hvu : v = u := by
            by_contra hne
            exact hv' (mem_erase.2 ⟨hne, hv⟩)
          rw [hvu]; exact hI u hu1 hu2) hv
        exact (hf _ (by omega) (by omega)).1 hv'
      have e1 : (S1.erase u) \ S2 = (S1 \ S2).erase u := by
        ext v; simp only [mem_sdiff, mem_erase]; tauto
      have e2 : S2 \ (S1.erase u) = S2 \ S1 := by
        ext v
        simp only [mem_sdiff, mem_erase]
        constructor
        · rintro ⟨h, h'⟩
          refine ⟨h, fun hv1 => h' ⟨?_, hv1⟩⟩
          rintro rfl; exact hu2 h
        · rintro ⟨h, h'⟩
          exact ⟨h, fun h'' => h' h''.2⟩
      refine ih (S1.erase u) S2 ?_ (fun v hv hv2 => hI v (mem_of_mem_erase hv) hv2)
        (by omega) (by omega) h3 h4 hf'
      rw [e1, e2, card_erase_of_mem hu]
      omega
    · have hS1 : S1.card = l := by omega
      obtain ⟨v, hv2, hv1⟩ : ∃ v ∈ S2, v ∉ S1 := by
        by_contra hne
        push_neg at hne
        have hs : S2 ⊆ S1 := fun v hv => hne v hv
        have h22 := eq_of_subset_of_card_le hs (by omega)
        rw [h22] at hsub
        exact hsub (Subset.refl _)
      have hcard : (insert v S1).card = S1.card + 1 := card_insert_of_notMem hv1
      have hf' : f (insert v S1) := hmono S1 _ (subset_insert v S1) h1 (by omega) hfS
      have e1 : (insert v S1) \ S2 = S1 \ S2 := by
        ext w
        simp only [mem_sdiff, mem_insert]
        constructor
        · rintro ⟨h | h, h'⟩
          · exact absurd (by rw [h]; exact hv2) h'
          · exact ⟨h, h'⟩
        · rintro ⟨h, h'⟩; exact ⟨Or.inr h, h'⟩
      have e2 : S2 \ (insert v S1) = (S2 \ S1).erase v := by
        ext w; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
      have hv : v ∈ S2 \ S1 := mem_sdiff.2 ⟨hv2, hv1⟩
      refine ih (insert v S1) S2 ?_ (fun w hw hw2 => ?_) (by omega) (by omega) h3 h4 hf'
      · rw [e1, e2, card_erase_of_mem hv]
        have : 0 < (S2 \ S1).card := card_pos.2 ⟨v, hv⟩
        omega
      · rcases mem_insert.1 hw with h | h
        · exact absurd (by rw [h]; exact hv2) hw2
        · exact hI w h hw2

/-! ### The protocol -/

structure Ctx (n : ℕ) where
  l : ℕ
  g : ℕ
  D : ℕ
  T : ℕ
  k : ℕ
  B : Finset (Fin n)
  I : Finset (Fin n)
  op : ℕ → Prop
  val : Finset (Fin n) → ℕ → Prop
  lit : ℕ → Fin n

section proto
variable {n : ℕ} (C : Ctx n)

noncomputable def bitA (x : Finset (Fin n)) (i : ℕ) : Bool :=
  if h : i < C.B.card then decide ((C.B.equivFin.symm ⟨i, h⟩).val ∈ x) else false

noncomputable def c1 (XB y : Finset (Fin n)) : Bool := decide ((XB \ y).Nonempty)

noncomputable def c2 (XB y : Finset (Fin n)) : Bool :=
  decide (C.g + 1 ≤ ((y ∩ C.B) \ XB).card)

noncomputable def e1 (XB y : Finset (Fin n)) : ℕ :=
  if h : (XB \ y).Nonempty then ((XB \ y).min' h).val else 0

noncomputable def sB (XB y : Finset (Fin n)) : ℕ :=
  (∑ v ∈ y \ ((y ∩ C.B) \ XB), v.val) % n

noncomputable def e2 (x : Finset (Fin n)) (s : ℕ) : ℕ := ((∑ v ∈ x, v.val) - s) % n

noncomputable def bA (x : Finset (Fin n)) : ℕ := (x \ C.I).card

noncomputable def aB (XB y : Finset (Fin n)) : ℕ := (((y \ C.I) \ C.B) ∪ XB).card

noncomputable def Jset (m : ℕ) : Finset (Fin n) :=
  if h : m ≤ C.I.card then Classical.choose (Finset.exists_subset_card_eq h) else C.I

def jjv (c : Bool) (b : ℕ) : ℕ := bif c then C.l + 1 - b else C.l - b

noncomputable def c3 (x y : Finset (Fin n)) : Bool := decide (aB C (x ∩ C.B) y < bA C x)

noncomputable def XX (x y : Finset (Fin n)) : Finset (Fin n) :=
  (x \ C.I) ∪ Jset C (jjv C (c3 C x y) (bA C x))

noncomputable def YY (x y : Finset (Fin n)) : Finset (Fin n) :=
  (((y \ C.I) \ C.B) ∪ (x ∩ C.B)) ∪ Jset C (jjv C (c3 C x y) (bA C x))

noncomputable def choice (X Y : Finset (Fin n)) (j : ℕ) : Bool :=
  if C.op j then decide (C.val Y (2 * j)) else decide (¬ C.val X (2 * j))

noncomputable def node (X Y : Finset (Fin n)) : ℕ → ℕ
  | 0 => 1
  | i + 1 => 2 * node X Y i + (bif choice C X Y (node X Y i) then 1 else 0)

def nodeOf (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 1
  | i + 1 => 2 * nodeOf b i + (bif b i then 1 else 0)

noncomputable def wbit (x y : Finset (Fin n)) (i : ℕ) : Bool :=
  choice C (XX C x y) (YY C x y) (node C (XX C x y) (YY C x y) i)

noncomputable def tau (x y : Finset (Fin n)) (t : ℕ) : Bool :=
  if t < C.T then bitA C x t
  else if t = C.T then c1 (x ∩ C.B) y
  else if t = C.T + 1 then c2 C (x ∩ C.B) y
  else if t < C.T + 2 + C.k then
    (bif c1 (x ∩ C.B) y then (e1 (x ∩ C.B) y).testBit (t - (C.T + 2))
     else bif c2 C (x ∩ C.B) y then (sB C (x ∩ C.B) y).testBit (t - (C.T + 2))
     else (bA C x).testBit (t - (C.T + 2)))
  else if t < C.T + 2 + 2 * C.k then
    (bif c1 (x ∩ C.B) y then false
     else bif c2 C (x ∩ C.B) y then (e2 x (sB C (x ∩ C.B) y)).testBit (t - (C.T + 2 + C.k))
     else false)
  else if t = C.T + 2 + 2 * C.k then
    (bif c1 (x ∩ C.B) y then false else bif c2 C (x ∩ C.B) y then false else c3 C x y)
  else
    (bif c1 (x ∩ C.B) y then false else bif c2 C (x ∩ C.B) y then false
     else wbit C x y (t - (C.T + 3 + 2 * C.k)))

noncomputable def outp (hn : 1 ≤ n) (b : ℕ → Bool) : Fin n :=
  bif b C.T then ⟨decN C.k (fun i => b (C.T + 2 + i)) % n, Nat.mod_lt _ hn⟩
  else bif b (C.T + 1) then ⟨decN C.k (fun i => b (C.T + 2 + C.k + i)) % n, Nat.mod_lt _ hn⟩
  else C.lit (nodeOf (fun i => b (C.T + 3 + 2 * C.k + i)) C.D)

theorem tau_A (x y : Finset (Fin n)) (t : ℕ) (h : t < C.T) : tau C x y t = bitA C x t := by
  unfold tau; rw [if_pos h]

theorem tau_c1 (x y : Finset (Fin n)) : tau C x y C.T = c1 (x ∩ C.B) y := by
  unfold tau; rw [if_neg (lt_irrefl _), if_pos rfl]

theorem tau_c2 (x y : Finset (Fin n)) : tau C x y (C.T + 1) = c2 C (x ∩ C.B) y := by
  have a1 : ¬ C.T + 1 < C.T := by omega
  have a2 : ¬ C.T + 1 = C.T := by omega
  unfold tau; rw [if_neg a1, if_neg a2, if_pos rfl]

theorem tau_P (x y : Finset (Fin n)) (i : ℕ) (hi : i < C.k) :
    tau C x y (C.T + 2 + i) =
    (bif c1 (x ∩ C.B) y then (e1 (x ∩ C.B) y).testBit i
     else bif c2 C (x ∩ C.B) y then (sB C (x ∩ C.B) y).testBit i
     else (bA C x).testBit i) := by
  have a1 : ¬ C.T + 2 + i < C.T := by omega
  have a2 : ¬ C.T + 2 + i = C.T := by omega
  have a3 : ¬ C.T + 2 + i = C.T + 1 := by omega
  have a4 : C.T + 2 + i < C.T + 2 + C.k := by omega
  have a5 : C.T + 2 + i - (C.T + 2) = i := by omega
  unfold tau; rw [if_neg a1, if_neg a2, if_neg a3, if_pos a4, a5]

theorem tau_Q (x y : Finset (Fin n)) (i : ℕ) (hi : i < C.k) :
    tau C x y (C.T + 2 + C.k + i) =
    (bif c1 (x ∩ C.B) y then false
     else bif c2 C (x ∩ C.B) y then (e2 x (sB C (x ∩ C.B) y)).testBit i
     else false) := by
  have a1 : ¬ C.T + 2 + C.k + i < C.T := by omega
  have a2 : ¬ C.T + 2 + C.k + i = C.T := by omega
  have a3 : ¬ C.T + 2 + C.k + i = C.T + 1 := by omega
  have a4 : ¬ C.T + 2 + C.k + i < C.T + 2 + C.k := by omega
  have a5 : C.T + 2 + C.k + i < C.T + 2 + 2 * C.k := by omega
  have a6 : C.T + 2 + C.k + i - (C.T + 2 + C.k) = i := by omega
  unfold tau; rw [if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_pos a5, a6]

theorem tau_c3 (x y : Finset (Fin n)) :
    tau C x y (C.T + 2 + 2 * C.k) =
    (bif c1 (x ∩ C.B) y then false else bif c2 C (x ∩ C.B) y then false else c3 C x y) := by
  have a1 : ¬ C.T + 2 + 2 * C.k < C.T := by omega
  have a2 : ¬ C.T + 2 + 2 * C.k = C.T := by omega
  have a3 : ¬ C.T + 2 + 2 * C.k = C.T + 1 := by omega
  have a4 : ¬ C.T + 2 + 2 * C.k < C.T + 2 + C.k := by omega
  have a5 : ¬ C.T + 2 + 2 * C.k < C.T + 2 + 2 * C.k := by omega
  unfold tau; rw [if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg a5, if_pos rfl]

theorem tau_W (x y : Finset (Fin n)) (i : ℕ) :
    tau C x y (C.T + 3 + 2 * C.k + i) =
    (bif c1 (x ∩ C.B) y then false else bif c2 C (x ∩ C.B) y then false
     else wbit C x y i) := by
  have a1 : ¬ C.T + 3 + 2 * C.k + i < C.T := by omega
  have a2 : ¬ C.T + 3 + 2 * C.k + i = C.T := by omega
  have a3 : ¬ C.T + 3 + 2 * C.k + i = C.T + 1 := by omega
  have a4 : ¬ C.T + 3 + 2 * C.k + i < C.T + 2 + C.k := by omega
  have a5 : ¬ C.T + 3 + 2 * C.k + i < C.T + 2 + 2 * C.k := by omega
  have a6 : ¬ C.T + 3 + 2 * C.k + i = C.T + 2 + 2 * C.k := by omega
  have a7 : C.T + 3 + 2 * C.k + i - (C.T + 3 + 2 * C.k) = i := by omega
  unfold tau; rw [if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg a5, if_neg a6, a7]

theorem bitA_B (x : Finset (Fin n)) (v : Fin n) (hv : v ∈ C.B) :
    bitA C x (C.B.equivFin ⟨v, hv⟩).val = decide (v ∈ x) := by
  unfold bitA
  rw [dif_pos (C.B.equivFin ⟨v, hv⟩).isLt]
  simp

theorem agB (hBT : C.B.card ≤ C.T) (x y x' y' : Finset (Fin n)) (t : ℕ) (ht : C.T ≤ t)
    (H : ∀ p : ℕ, p < t → tau C x y p = tau C x' y' p) : x ∩ C.B = x' ∩ C.B := by
  have key : ∀ v ∈ C.B, (v ∈ x ↔ v ∈ x') := by
    intro v hv
    have hiT : (C.B.equivFin ⟨v, hv⟩).val < C.T :=
      lt_of_lt_of_le (C.B.equivFin ⟨v, hv⟩).isLt hBT
    have h := H (C.B.equivFin ⟨v, hv⟩).val (by omega)
    rw [tau_A C x y _ hiT, tau_A C x' y' _ hiT, bitA_B, bitA_B] at h
    exact decide_eq_decide.1 h
  ext v
  simp only [mem_inter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(key v h2).1 h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(key v h2).2 h1, h2⟩

theorem bA_lt (hk : n + 1 ≤ 2 ^ C.k) (x : Finset (Fin n)) : bA C x < 2 ^ C.k := by
  have : (x \ C.I).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  unfold bA; omega

theorem sB_lt (hn : 1 ≤ n) (hk : n + 1 ≤ 2 ^ C.k) (XB y : Finset (Fin n)) :
    sB C XB y < 2 ^ C.k := by
  have : sB C XB y < n := Nat.mod_lt _ hn
  omega

theorem node_w (x y : Finset (Fin n)) (W : ℕ → Bool) (s i : ℕ)
    (hs : C.T + 3 + 2 * C.k + i ≤ s)
    (h : ∀ p < s, tau C x y p = W p) (a1 : c1 (x ∩ C.B) y = false)
    (a2 : c2 C (x ∩ C.B) y = false) :
    node C (XX C x y) (YY C x y) i = nodeOf (fun m => W (C.T + 3 + 2 * C.k + m)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e := h (C.T + 3 + 2 * C.k + i) (by omega)
    rw [tau_W, a1, a2, cond_false, cond_false] at e
    unfold wbit at e
    show 2 * node C (XX C x y) (YY C x y) i +
        (bif choice C (XX C x y) (YY C x y) (node C (XX C x y) (YY C x y) i) then 1 else 0) =
      2 * nodeOf (fun m => W (C.T + 3 + 2 * C.k + m)) i +
        (bif W (C.T + 3 + 2 * C.k + i) then 1 else 0)
    rw [e, ih (by omega)]

theorem speakerN (hn : 1 ≤ n) (hBT : C.B.card ≤ C.T) (hk : n + 1 ≤ 2 ^ C.k) (s : ℕ)
    (W : ℕ → Bool) :
    (∀ x y y' : Finset (Fin n), (∀ p < s, tau C x y p = W p) →
        (∀ p < s, tau C x y' p = W p) → tau C x y s = tau C x y' s) ∨
      (∀ x x' y : Finset (Fin n), (∀ p < s, tau C x y p = W p) →
        (∀ p < s, tau C x' y p = W p) → tau C x y s = tau C x' y s) := by
  have hm1 : ∀ x y : Finset (Fin n), C.T < s → (∀ p < s, tau C x y p = W p) →
      c1 (x ∩ C.B) y = W C.T := fun x y hs h => by rw [← tau_c1]; exact h _ hs
  have hm2 : ∀ x y : Finset (Fin n), C.T + 1 < s → (∀ p < s, tau C x y p = W p) →
      c2 C (x ∩ C.B) y = W (C.T + 1) := fun x y hs h => by rw [← tau_c2]; exact h _ hs
  have hXB : ∀ x y x' y' : Finset (Fin n), C.T ≤ s → (∀ p < s, tau C x y p = W p) →
      (∀ p < s, tau C x' y' p = W p) → x ∩ C.B = x' ∩ C.B := fun x y x' y' hs h1 h2 =>
    agB C hBT x y x' y' s hs (fun p hp => (h1 p hp).trans (h2 p hp).symm)
  have hbA : ∀ x y x' y' : Finset (Fin n), C.T + 2 + C.k ≤ s →
      c1 (x ∩ C.B) y = false → c2 C (x ∩ C.B) y = false →
      c1 (x' ∩ C.B) y' = false → c2 C (x' ∩ C.B) y' = false →
      (∀ p < s, tau C x y p = W p) → (∀ p < s, tau C x' y' p = W p) → bA C x = bA C x' := by
    intro x y x' y' hs a1 a2 a3 a4 h1 h2
    apply testBit_uniq (bA_lt C hk x) (bA_lt C hk x')
    intro i hi
    have e := (h1 (C.T + 2 + i) (by omega)).trans (h2 (C.T + 2 + i) (by omega)).symm
    simp only [tau_P C x y i hi, tau_P C x' y' i hi, a1, a2, a3, a4, cond_false] at e
    exact e
  rcases lt_or_ge s C.T with h0 | h0
  · left; intro x y y' _ _; rw [tau_A C x y s h0, tau_A C x y' s h0]
  rcases lt_or_ge s (C.T + 1) with h0' | h0'
  · obtain rfl : s = C.T := by omega
    right; intro x x' y h1 h2
    rw [tau_c1, tau_c1, hXB x y x' y le_rfl h1 h2]
  rcases lt_or_ge s (C.T + 2) with h0'' | h0''
  · obtain rfl : s = C.T + 1 := by omega
    right; intro x x' y h1 h2
    rw [tau_c2, tau_c2, hXB x y x' y (by omega) h1 h2]
  rcases lt_or_ge s (C.T + 2 + C.k) with h3 | h3
  · -- block P
    obtain ⟨i, rfl⟩ : ∃ i, s = C.T + 2 + i := ⟨s - (C.T + 2), by omega⟩
    have hi : i < C.k := by omega
    cases hw1 : W C.T
    · cases hw2 : W (C.T + 1)
      · left; intro x y y' h1 h2
        have a1 := hm1 x y (by omega) h1
        have a2 := hm1 x y' (by omega) h2
        have a3 := hm2 x y (by omega) h1
        have a4 := hm2 x y' (by omega) h2
        rw [hw1] at a1 a2; rw [hw2] at a3 a4
        rw [tau_P C x y i hi, tau_P C x y' i hi, a1, a2, a3, a4]
        simp only [cond_false]
      · right; intro x x' y h1 h2
        have hx := hXB x y x' y (by omega) h1 h2
        have a1 := hm1 x y (by omega) h1
        have a3 := hm2 x y (by omega) h1
        rw [hw1] at a1; rw [hw2] at a3
        rw [tau_P C x y i hi, tau_P C x' y i hi, ← hx, a1, a3]
        simp only [cond_false, cond_true]
    · right; intro x x' y h1 h2
      have hx := hXB x y x' y (by omega) h1 h2
      have a1 := hm1 x y (by omega) h1
      rw [hw1] at a1
      rw [tau_P C x y i hi, tau_P C x' y i hi, ← hx, a1]
      simp only [cond_true]
  rcases lt_or_ge s (C.T + 2 + 2 * C.k) with h4 | h4
  · -- block Q
    obtain ⟨i, rfl⟩ : ∃ i, s = C.T + 2 + C.k + i := ⟨s - (C.T + 2 + C.k), by omega⟩
    have hi : i < C.k := by omega
    left; intro x y y' h1 h2
    have a1 := hm1 x y (by omega) h1
    have a2 := hm1 x y' (by omega) h2
    have a3 := hm2 x y (by omega) h1
    have a4 := hm2 x y' (by omega) h2
    rw [tau_Q C x y i hi, tau_Q C x y' i hi]
    cases hw1 : W C.T
    · rw [hw1] at a1 a2
      rw [a1, a2, cond_false, cond_false]
      cases hw2 : W (C.T + 1)
      · rw [hw2] at a3 a4
        rw [a3, a4]
        simp only [cond_false]
      · rw [hw2] at a3 a4
        rw [a3, a4, cond_true, cond_true]
        have hsB : sB C (x ∩ C.B) y = sB C (x ∩ C.B) y' := by
          apply testBit_uniq (sB_lt C hn hk _ _) (sB_lt C hn hk _ _)
          intro j hj
          have e := (h1 (C.T + 2 + j) (by omega)).trans (h2 (C.T + 2 + j) (by omega)).symm
          simp only [tau_P C x y j hj, tau_P C x y' j hj, a1, a2, a3, a4, cond_false,
            cond_true] at e
          exact e
        rw [hsB]
    · rw [hw1] at a1 a2
      rw [a1, a2, cond_true, cond_true]
  rcases lt_or_ge s (C.T + 3 + 2 * C.k) with h5 | h5
  · -- the bit c3
    obtain rfl : s = C.T + 2 + 2 * C.k := by omega
    cases hw1 : W C.T
    · cases hw2 : W (C.T + 1)
      · right; intro x x' y h1 h2
        have hx := hXB x y x' y (by omega) h1 h2
        have a1 := hm1 x y (by omega) h1
        have a2 := hm1 x' y (by omega) h2
        have a3 := hm2 x y (by omega) h1
        have a4 := hm2 x' y (by omega) h2
        rw [hw1] at a1 a2; rw [hw2] at a3 a4
        have hb := hbA x y x' y (by omega) a1 a3 a2 a4 h1 h2
        rw [tau_c3, tau_c3, a1, a2, a3, a4, cond_false, cond_false, cond_false, cond_false]
        unfold c3
        rw [hx, hb]
      · left; intro x y y' h1 h2
        have a1 := hm1 x y (by omega) h1
        have a2 := hm1 x y' (by omega) h2
        have a3 := hm2 x y (by omega) h1
        have a4 := hm2 x y' (by omega) h2
        rw [hw1] at a1 a2; rw [hw2] at a3 a4
        rw [tau_c3, tau_c3, a1, a2, a3, a4]
        simp only [cond_false, cond_true]
    · left; intro x y y' h1 h2
      have a1 := hm1 x y (by omega) h1
      have a2 := hm1 x y' (by omega) h2
      rw [hw1] at a1 a2
      rw [tau_c3, tau_c3, a1, a2]
      simp only [cond_true]
  · -- the walk
    obtain ⟨i, rfl⟩ : ∃ i, s = C.T + 3 + 2 * C.k + i := ⟨s - (C.T + 3 + 2 * C.k), by omega⟩
    cases hw1 : W C.T
    · cases hw2 : W (C.T + 1)
      · obtain ⟨j, hj⟩ : ∃ j, nodeOf (fun m => W (C.T + 3 + 2 * C.k + m)) i = j := ⟨_, rfl⟩
        have hc3 : ∀ x y x' y' : Finset (Fin n), (∀ p < C.T + 3 + 2 * C.k + i, tau C x y p = W p) →
            (∀ p < C.T + 3 + 2 * C.k + i, tau C x' y' p = W p) →
            c1 (x ∩ C.B) y = false → c2 C (x ∩ C.B) y = false →
            c1 (x' ∩ C.B) y' = false → c2 C (x' ∩ C.B) y' = false →
            c3 C x y = c3 C x' y' := by
          intro x y x' y' h1 h2 a1 a2 a3 a4
          have e := (h1 (C.T + 2 + 2 * C.k) (by omega)).trans
            (h2 (C.T + 2 + 2 * C.k) (by omega)).symm
          rw [tau_c3, tau_c3, a1, a2, a3, a4] at e
          simpa only [cond_false] using e
        by_cases hop : C.op j
        · right; intro x x' y h1 h2
          have hx := hXB x y x' y (by omega) h1 h2
          have a1 := hm1 x y (by omega) h1
          have a2 := hm1 x' y (by omega) h2
          have a3 := hm2 x y (by omega) h1
          have a4 := hm2 x' y (by omega) h2
          rw [hw1] at a1 a2; rw [hw2] at a3 a4
          have hb := hbA x y x' y (by omega) a1 a3 a2 a4 h1 h2
          have hc := hc3 x y x' y h1 h2 a1 a3 a2 a4
          rw [tau_W, tau_W, a1, a2, a3, a4, cond_false, cond_false, cond_false, cond_false]
          unfold wbit
          rw [node_w C x y W _ i le_rfl h1 a1 a3, node_w C x' y W _ i le_rfl h2 a2 a4, hj]
          have hY : YY C x y = YY C x' y := by unfold YY; rw [hc, hb, hx]
          simp only [choice, hop, if_true]
          rw [hY]
        · left; intro x y y' h1 h2
          have a1 := hm1 x y (by omega) h1
          have a2 := hm1 x y' (by omega) h2
          have a3 := hm2 x y (by omega) h1
          have a4 := hm2 x y' (by omega) h2
          rw [hw1] at a1 a2; rw [hw2] at a3 a4
          have hc := hc3 x y x y' h1 h2 a1 a3 a2 a4
          rw [tau_W, tau_W, a1, a2, a3, a4, cond_false, cond_false, cond_false, cond_false]
          unfold wbit
          rw [node_w C x y W _ i le_rfl h1 a1 a3, node_w C x y' W _ i le_rfl h2 a2 a4, hj]
          have hX : XX C x y = XX C x y' := by unfold XX; rw [hc]
          simp only [choice, hop, if_false]
          rw [hX]
      · left; intro x y y' h1 h2
        have a1 := hm1 x y (by omega) h1
        have a2 := hm1 x y' (by omega) h2
        have a3 := hm2 x y (by omega) h1
        have a4 := hm2 x y' (by omega) h2
        rw [hw1] at a1 a2; rw [hw2] at a3 a4
        rw [tau_W, tau_W, a1, a2, a3, a4]
        simp only [cond_false, cond_true]
    · left; intro x y y' h1 h2
      have a1 := hm1 x y (by omega) h1
      have a2 := hm1 x y' (by omega) h2
      rw [hw1] at a1 a2
      rw [tau_W, tau_W, a1, a2]
      simp only [cond_true]

theorem speaker (hn : 1 ≤ n) (hBT : C.B.card ≤ C.T) (hk : n + 1 ≤ 2 ^ C.k) (d : ℕ) :
    ∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, tau C x y u.val = w u) →
        (∀ u < t, tau C x y' u.val = w u) → tau C x y t.val = tau C x y' t.val) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, tau C x y u.val = w u) →
        (∀ u < t, tau C x' y u.val = w u) → tau C x y t.val = tau C x' y t.val) := by
  intro t w
  rcases speakerN C hn hBT hk t.val (wf w) with hs | hs
  · left; intro x y y' h1 h2
    exact hs x y y' (pre_to_nat (tau C x y) t w h1) (pre_to_nat (tau C x y') t w h2)
  · right; intro x x' y h1 h2
    exact hs x x' y (pre_to_nat (tau C x y) t w h1) (pre_to_nat (tau C x' y) t w h2)

theorem Jset_sub (m : ℕ) : Jset C m ⊆ C.I := by
  unfold Jset
  split_ifs with h
  · exact (Classical.choose_spec (exists_subset_card_eq h)).1
  · exact Subset.refl _

theorem Jset_card (m : ℕ) (h : m ≤ C.I.card) : (Jset C m).card = m := by
  unfold Jset
  rw [dif_pos h]
  exact (Classical.choose_spec (exists_subset_card_eq h)).2

theorem walk_inv
    (hval : ∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ C.D →
      (C.val S j ↔ ((C.op j ∧ C.val S (2 * j) ∧ C.val S (2 * j + 1)) ∨
        (¬ C.op j ∧ (C.val S (2 * j) ∨ C.val S (2 * j + 1))))))
    (X Y : Finset (Fin n)) (hX : C.val X 1) (hY : ¬ C.val Y 1) :
    ∀ i, i ≤ C.D → 2 ^ i ≤ node C X Y i ∧ node C X Y i < 2 ^ (i + 1) ∧
      C.val X (node C X Y i) ∧ ¬ C.val Y (node C X Y i) := by
  intro i
  induction i with
  | zero => intro _; exact ⟨le_rfl, by show 1 < 2 ^ 1; norm_num, hX, hY⟩
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    have hpD : 2 ^ (i + 1) ≤ 2 ^ C.D := Nat.pow_le_pow_right (by norm_num) hi
    have hp1 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
    have hp2 : 2 ^ (i + 1 + 1) = 2 * 2 ^ (i + 1) := by rw [pow_succ]; ring
    have hnext : node C X Y (i + 1) = 2 * node C X Y i +
        (bif choice C X Y (node C X Y i) then 1 else 0) := rfl
    rw [hnext]
    generalize node C X Y i = j at h1 h2 h3 h4
    have hj1 : 1 ≤ j := le_trans Nat.one_le_two_pow h1
    have hjD : j < 2 ^ C.D := lt_of_lt_of_le h2 hpD
    have eX := hval X j hj1 hjD
    have eY := hval Y j hj1 hjD
    by_cases hop : C.op j
    · by_cases hv : C.val Y (2 * j)
      · have hc : choice C X Y j = true := by simp [choice, hop, hv]
        rw [hc, cond_true]
        refine ⟨by omega, by omega, ?_, ?_⟩
        · have := eX.1 h3; tauto
        · intro h; apply h4; rw [eY]; left; exact ⟨hop, hv, h⟩
      · have hc : choice C X Y j = false := by simp [choice, hop, hv]
        rw [hc, cond_false]
        refine ⟨by omega, by omega, ?_, ?_⟩
        · have := eX.1 h3; simp only [add_zero]; tauto
        · simpa only [add_zero] using hv
    · by_cases hv : C.val X (2 * j)
      · have hc : choice C X Y j = false := by simp [choice, hop, hv]
        rw [hc, cond_false]
        refine ⟨by omega, by omega, ?_, ?_⟩
        · simpa only [add_zero] using hv
        · simp only [add_zero]; intro h; apply h4; rw [eY]; right; exact ⟨hop, Or.inl h⟩
      · have hc : choice C X Y j = true := by simp [choice, hop, hv]
        rw [hc, cond_true]
        refine ⟨by omega, by omega, ?_, ?_⟩
        · have := eX.1 h3; tauto
        · intro h; apply h4; rw [eY]; right; exact ⟨hop, Or.inr h⟩

end proto

/-! ### Correctness -/

section corr
variable {n : ℕ} (C : Ctx n)

theorem walk_ok (f : Finset (Fin n) → Prop) (sgn : ℕ → Prop) (hg : 1 ≤ C.g)
    (hmono : ∀ s s' : Finset (Fin n), s ⊆ s' → C.l ≤ s.card → s'.card ≤ C.l + C.g →
      f s → f s')
    (hval : ∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ C.D →
      (C.val S j ↔ ((C.op j ∧ C.val S (2 * j) ∧ C.val S (2 * j + 1)) ∨
        (¬ C.op j ∧ (C.val S (2 * j) ∨ C.val S (2 * j + 1))))))
    (hleaf : ∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ C.D ≤ j → j < 2 ^ (C.D + 1) →
      (C.val S j ↔ (C.lit j ∈ S ↔ sgn j)))
    (hIB : ∀ u ∈ C.I, u ∉ C.B)
    (hIneg : ∀ u ∈ C.I, ∀ j : ℕ, 2 ^ C.D ≤ j → j < 2 ^ (C.D + 1) → C.lit j = u → ¬ sgn j)
    (hPos : ∀ j : ℕ, 2 ^ C.D ≤ j → j < 2 ^ (C.D + 1) → C.lit j ∉ C.B → C.lit j ∉ C.I →
      sgn j)
    (hf : ∀ S : Finset (Fin n), C.l ≤ S.card → S.card ≤ C.l + C.g → (C.val S 1 ↔ f S))
    (x y : Finset (Fin n)) (hx : x.card = C.l) (hy : y.card = C.l + C.g) (hfx : f x)
    (hfy : ¬ f y) (hxy : (x \ y).card = 1) (a1 : c1 (x ∩ C.B) y = false)
    (a2 : c2 C (x ∩ C.B) y = false) :
    C.lit (node C (XX C x y) (YY C x y) C.D) ∈ x ∧
      C.lit (node C (XX C x y) (YY C x y) C.D) ∉ y := by
  have hrem : ∀ S S' : Finset (Fin n), S' ⊆ S → (∀ u ∈ S, u ∉ S' → u ∈ C.I) →
      C.val S 1 → C.val S' 1 :=
    fun S S' h1 h2 => val_rem hval hleaf C.I hIneg S S' h1 h2
  have L2 := band_move f C.val C.I hg hmono hf hrem
  have hne1 : ¬ ((x ∩ C.B) \ y).Nonempty := by
    unfold c1 at a1; exact of_decide_eq_false a1
  have hne2 : ¬ (C.g + 1 ≤ ((y ∩ C.B) \ (x ∩ C.B)).card) := by
    unfold c2 at a2; exact of_decide_eq_false a2
  obtain ⟨e, he⟩ := card_eq_one.1 hxy
  have hemem : e ∈ x \ y := by rw [he]; exact mem_singleton_self e
  have hex : e ∈ x := (mem_sdiff.1 hemem).1
  have hey : e ∉ y := (mem_sdiff.1 hemem).2
  have hxy' : ∀ v ∈ x, v ∉ y → v = e := by
    intro v hv hvy
    have : v ∈ x \ y := mem_sdiff.2 ⟨hv, hvy⟩
    rw [he] at this
    exact mem_singleton.1 this
  have hxBy : ∀ v ∈ x, v ∈ C.B → v ∈ y := by
    intro v hv hvB
    by_contra hvy
    exact hne1 ⟨v, mem_sdiff.2 ⟨mem_inter.2 ⟨hv, hvB⟩, hvy⟩⟩
  have heB : e ∉ C.B := fun h => hey (hxBy e hex h)
  have hcx := card_sdiff_add_card_inter x y
  have hcy := card_sdiff_add_card_inter y x
  rw [inter_comm y x] at hcy
  have hcyx : (y \ x).card = C.g + 1 := by omega
  -- e is not a never-positive point
  have heI : e ∉ C.I := by
    intro heI
    obtain ⟨w, hw⟩ : (y \ x).Nonempty := card_pos.1 (by omega)
    have hwy : w ∈ y := (mem_sdiff.1 hw).1
    have hwx : w ∉ x := (mem_sdiff.1 hw).2
    have hwe : w ∉ x.erase e := fun h => hwx (mem_of_mem_erase h)
    have hc2 : (insert w (x.erase e)).card = C.l := by
      rw [card_insert_of_notMem hwe, card_erase_of_mem hex]
      have : 0 < x.card := card_pos.2 ⟨e, hex⟩
      omega
    have hfS2 : f (insert w (x.erase e)) := by
      refine L2 _ x (insert w (x.erase e)) le_rfl (fun v hv hv2 => ?_) (by omega) (by omega)
        (by omega) (by omega) hfx
      have hve : v = e := by
        by_contra hve
        exact hv2 (mem_insert_of_mem (mem_erase.2 ⟨hve, hv⟩))
      rw [hve]; exact heI
    have hS2y : insert w (x.erase e) ⊆ y := by
      intro v hv
      rcases mem_insert.1 hv with h | h
      · rw [h]; exact hwy
      · obtain ⟨hve, hvx⟩ := mem_erase.1 h
        by_contra hvy
        exact hve (hxy' v hvx hvy)
    exact hfy (hmono _ y hS2y (by omega) (by omega) hfS2)
  -- sizes
  set A := ((y \ C.I) \ C.B) ∪ (x ∩ C.B) with hA
  have hAI : ∀ v ∈ A, v ∉ C.I := by
    intro v hv
    rcases mem_union.1 hv with h | h
    · exact (mem_sdiff.1 (mem_sdiff.1 h).1).2
    · exact fun hI => hIB v hI (mem_inter.1 h).2
  have hsubA : ∀ v ∈ x \ C.I, v ≠ e → v ∈ A := by
    intro v hv hve
    obtain ⟨hvx, hvI⟩ := mem_sdiff.1 hv
    have hvy : v ∈ y := by
      by_contra h
      exact hve (hxy' v hvx h)
    by_cases hvB : v ∈ C.B
    · exact mem_union_right _ (mem_inter.2 ⟨hvx, hvB⟩)
    · exact mem_union_left _ (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hvy, hvI⟩, hvB⟩)
  have hbx : (x \ C.I).card + (x ∩ C.I).card = C.l := by
    rw [card_sdiff_add_card_inter, hx]
  have hxI : (x ∩ C.I).card ≤ C.I.card := card_le_card (fun v hv => (mem_inter.1 hv).2)
  have hba : (x \ C.I).card ≤ A.card + 1 := by
    have : x \ C.I ⊆ insert e A := by
      intro v hv
      by_cases hve : v = e
      · rw [hve]; exact mem_insert_self e A
      · exact mem_insert_of_mem (hsubA v hv hve)
    exact (card_le_card this).trans (card_insert_le _ _)
  have heXI : e ∈ x \ C.I := mem_sdiff.2 ⟨hex, heI⟩
  have hab : A.card ≤ (x \ C.I).card + C.g := by
    have hsub : A ⊆ ((x \ C.I).erase e) ∪ (y \ x) := by
      intro v hv
      rcases mem_union.1 hv with h | h
      · obtain ⟨h', hvB⟩ := mem_sdiff.1 h
        obtain ⟨hvy, hvI⟩ := mem_sdiff.1 h'
        by_cases hvx : v ∈ x
        · refine mem_union_left _ (mem_erase.2 ⟨?_, mem_sdiff.2 ⟨hvx, hvI⟩⟩)
          rintro rfl; exact hey hvy
        · exact mem_union_right _ (mem_sdiff.2 ⟨hvy, hvx⟩)
      · obtain ⟨hvx, hvB⟩ := mem_inter.1 h
        refine mem_union_left _ (mem_erase.2 ⟨?_, mem_sdiff.2 ⟨hvx, fun hI => hIB v hI hvB⟩⟩)
        rintro rfl; exact heB hvB
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem heXI, hcyx] at h1
    have : 0 < (x \ C.I).card := card_pos.2 ⟨e, heXI⟩
    omega
  have hlt : A.card < (x \ C.I).card → (x ∩ C.I).card + 1 ≤ C.I.card := by
    intro hlt
    obtain ⟨w, hw, hwB⟩ : ∃ w ∈ y \ x, w ∉ C.B := by
      by_contra hcon
      push_neg at hcon
      apply hne2
      rw [← hcyx]
      apply card_le_card
      intro v hv
      obtain ⟨hvy, hvx⟩ := mem_sdiff.1 hv
      exact mem_sdiff.2 ⟨mem_inter.2 ⟨hvy, hcon v hv⟩, fun h => hvx (mem_inter.1 h).1⟩
    obtain ⟨hwy, hwx⟩ := mem_sdiff.1 hw
    have hwI : w ∈ C.I := by
      by_contra hwI
      have hwA : w ∈ A := mem_union_left _ (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hwy, hwI⟩, hwB⟩)
      have : x \ C.I ⊆ insert e (A.erase w) := by
        intro v hv
        by_cases hve : v = e
        · rw [hve]; exact mem_insert_self e _
        · refine mem_insert_of_mem (mem_erase.2 ⟨?_, hsubA v hv hve⟩)
          rintro rfl; exact hwx (mem_sdiff.1 hv).1
      have h1 := (card_le_card this).trans (card_insert_le _ _)
      rw [card_erase_of_mem hwA] at h1
      have : 0 < A.card := card_pos.2 ⟨w, hwA⟩
      omega
    have hsub : insert w (x ∩ C.I) ⊆ C.I := by
      intro v hv
      rcases mem_insert.1 hv with h | h
      · rw [h]; exact hwI
      · exact (mem_inter.1 h).2
    have := card_le_card hsub
    rw [card_insert_of_notMem (fun h => hwx (mem_inter.1 h).1)] at this
    exact this
  -- the two band points
  have hbA : bA C x = (x \ C.I).card := rfl
  have haB : aB C (x ∩ C.B) y = A.card := rfl
  set jj := jjv C (c3 C x y) (bA C x) with hjj
  have hjjI : jj ≤ C.I.card ∧ (x \ C.I).card + jj ≤ C.l + C.g ∧ C.l ≤ (x \ C.I).card + jj ∧
      A.card + jj ≤ C.l + C.g ∧ C.l ≤ A.card + jj := by
    rw [hjj]
    unfold jjv c3
    rw [haB, hbA]
    by_cases hc : A.card < (x \ C.I).card
    · have h1 := hlt hc
      rw [decide_eq_true hc, cond_true]
      omega
    · rw [decide_eq_false hc, cond_false]
      omega
  obtain ⟨hj1, hj2, hj3, hj4, hj5⟩ := hjjI
  have hJsub := Jset_sub C jj
  have hJc := Jset_card C jj hj1
  have hXc : (XX C x y).card = (x \ C.I).card + jj := by
    unfold XX
    rw [← hjj, card_union_of_disjoint, hJc]
    exact disjoint_left.2 fun v hv hvJ => (mem_sdiff.1 hv).2 (hJsub hvJ)
  have hYc : (YY C x y).card = A.card + jj := by
    unfold YY
    rw [← hjj, ← hA, card_union_of_disjoint, hJc]
    exact disjoint_left.2 fun v hv hvJ => hAI v hv (hJsub hvJ)
  have hfX : f (XX C x y) := by
    refine L2 _ x (XX C x y) le_rfl (fun v hv hv2 => ?_) (by omega) (by omega) (by omega)
      (by omega) hfx
    by_contra hvI
    apply hv2
    unfold XX
    exact mem_union_left _ (mem_sdiff.2 ⟨hv, hvI⟩)
  have hfY : ¬ f (YY C x y) := by
    intro hfY
    set Z := (y ∩ C.B) \ (x ∩ C.B) with hZ
    have hZc : Z.card ≤ C.g := by omega
    have hcS := card_sdiff_add_card_inter y Z
    have hyZ : (y ∩ Z).card ≤ Z.card := card_le_card (fun v hv => (mem_inter.1 hv).2)
    have hSl : C.l ≤ (y \ Z).card := by omega
    have hSu : (y \ Z).card ≤ C.l + C.g := by
      have := card_le_card (sdiff_subset (s := y) (t := Z))
      omega
    have hfS : f (y \ Z) := by
      refine L2 _ (YY C x y) (y \ Z) le_rfl (fun v hv hv2 => ?_) (by omega) (by omega)
        hSl hSu hfY
      unfold YY at hv
      rw [← hjj, ← hA] at hv
      rcases mem_union.1 hv with h | h
      · exfalso
        apply hv2
        rcases mem_union.1 h with h' | h'
        · obtain ⟨h'', hvB⟩ := mem_sdiff.1 h'
          refine mem_sdiff.2 ⟨(mem_sdiff.1 h'').1, fun hz => hvB ?_⟩
          exact (mem_inter.1 (mem_sdiff.1 hz).1).2
        · refine mem_sdiff.2 ⟨hxBy v (mem_inter.1 h').1 (mem_inter.1 h').2, fun hz => ?_⟩
          exact (mem_sdiff.1 hz).2 h'
      · exact hJsub h
    exact hfy (hmono _ y sdiff_subset hSl (by omega) hfS)
  have hvX : C.val (XX C x y) 1 := (hf _ (by omega) (by omega)).2 hfX
  have hvY : ¬ C.val (YY C x y) 1 := fun h => hfY ((hf _ (by omega) (by omega)).1 h)
  -- the walk and its leaf
  obtain ⟨h1, h2, h3, h4⟩ := walk_inv C hval (XX C x y) (YY C x y) hvX hvY C.D le_rfl
  generalize node C (XX C x y) (YY C x y) C.D = j at h1 h2 h3 h4 ⊢
  have lX := (hleaf _ j h1 h2).1 h3
  have lY : ¬ (C.lit j ∈ YY C x y ↔ sgn j) := fun h => h4 ((hleaf _ j h1 h2).2 h)
  generalize hu : C.lit j = u at lX lY ⊢
  have hsame : (u ∈ C.I ∨ u ∈ C.B) → (u ∈ XX C x y ↔ u ∈ YY C x y) := by
    intro hu'
    have hJ : u ∈ Jset C jj → u ∈ C.I := fun h => hJsub h
    unfold XX YY
    rw [← hjj]
    simp only [mem_union, mem_sdiff, mem_inter]
    rcases hu' with hI | hB
    · have hB : u ∉ C.B := hIB u hI
      constructor
      · rintro (⟨_, h⟩ | h)
        · exact absurd hI h
        · exact Or.inr h
      · rintro ((⟨⟨_, h⟩, _⟩ | ⟨_, h⟩) | h)
        · exact absurd hI h
        · exact absurd h hB
        · exact Or.inr h
    · have hI : u ∉ C.I := fun h => hIB u h hB
      constructor
      · rintro (⟨h, _⟩ | h)
        · exact Or.inl (Or.inr ⟨h, hB⟩)
        · exact absurd (hJ h) hI
      · rintro ((⟨⟨_, _⟩, h⟩ | ⟨h, _⟩) | h)
        · exact absurd hB h
        · exact Or.inl ⟨h, hI⟩
        · exact Or.inr h
  have huI : u ∉ C.I := fun h => lY ((hsame (Or.inl h)).symm.trans lX)
  have huB : u ∉ C.B := fun h => lY ((hsame (Or.inr h)).symm.trans lX)
  have hs := hPos j h1 h2 (by rw [hu]; exact huB) (by rw [hu]; exact huI)
  have huX : u ∈ XX C x y := lX.2 hs
  have huY : u ∉ YY C x y := fun h => lY ⟨fun _ => hs, fun _ => h⟩
  constructor
  · unfold XX at huX
    rcases mem_union.1 huX with h | h
    · exact (mem_sdiff.1 h).1
    · exact absurd (hJsub h) huI
  · intro huy
    apply huY
    unfold YY
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.2 ⟨mem_sdiff.2 ⟨huy, huI⟩, huB⟩))

theorem correct (hn : 1 ≤ n) (f : Finset (Fin n) → Prop) (sgn : ℕ → Prop) (hg : 1 ≤ C.g)
    (hmono : ∀ s s' : Finset (Fin n), s ⊆ s' → C.l ≤ s.card → s'.card ≤ C.l + C.g →
      f s → f s')
    (hval : ∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ C.D →
      (C.val S j ↔ ((C.op j ∧ C.val S (2 * j) ∧ C.val S (2 * j + 1)) ∨
        (¬ C.op j ∧ (C.val S (2 * j) ∨ C.val S (2 * j + 1))))))
    (hleaf : ∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ C.D ≤ j → j < 2 ^ (C.D + 1) →
      (C.val S j ↔ (C.lit j ∈ S ↔ sgn j)))
    (hIB : ∀ u ∈ C.I, u ∉ C.B)
    (hIneg : ∀ u ∈ C.I, ∀ j : ℕ, 2 ^ C.D ≤ j → j < 2 ^ (C.D + 1) → C.lit j = u → ¬ sgn j)
    (hPos : ∀ j : ℕ, 2 ^ C.D ≤ j → j < 2 ^ (C.D + 1) → C.lit j ∉ C.B → C.lit j ∉ C.I →
      sgn j)
    (hf : ∀ S : Finset (Fin n), C.l ≤ S.card → S.card ≤ C.l + C.g → (C.val S 1 ↔ f S))
    (hk : n + 1 ≤ 2 ^ C.k)
    (x y : Finset (Fin n)) (hx : x.card = C.l) (hy : y.card = C.l + C.g) (hfx : f x)
    (hfy : ¬ f y) (hxy : (x \ y).card = 1)
    (b : ℕ → Bool) (hb : ∀ p < C.T + 3 + 2 * C.k + C.D, b p = tau C x y p) :
    outp C hn b ∈ x ∧ outp C hn b ∉ y := by
  have hbT : b C.T = c1 (x ∩ C.B) y := by rw [hb C.T (by omega), tau_c1]
  have hbT1 : b (C.T + 1) = c2 C (x ∩ C.B) y := by rw [hb (C.T + 1) (by omega), tau_c2]
  have hnk : n ≤ 2 ^ C.k := by omega
  cases a1 : c1 (x ∩ C.B) y
  · cases a2 : c2 C (x ∩ C.B) y
    · have ho : outp C hn b = C.lit (node C (XX C x y) (YY C x y) C.D) := by
        unfold outp
        rw [hbT, a1, cond_false, hbT1, a2, cond_false,
          node_w C x y b _ C.D le_rfl (fun p hp => (hb p hp).symm) a1 a2]
      rw [ho]
      exact walk_ok C f sgn hg hmono hval hleaf hIB hIneg hPos hf x y hx hy hfx hfy hxy a1 a2
    · obtain ⟨e, he⟩ := card_eq_one.1 hxy
      have hemem : e ∈ x \ y := by rw [he]; exact mem_singleton_self e
      have hex : e ∈ x := (mem_sdiff.1 hemem).1
      have hey : e ∉ y := (mem_sdiff.1 hemem).2
      have hxy' : ∀ v ∈ x, v ∉ y → v = e := by
        intro v hv hvy
        have : v ∈ x \ y := mem_sdiff.2 ⟨hv, hvy⟩
        rw [he] at this
        exact mem_singleton.1 this
      have hcx := card_sdiff_add_card_inter x y
      have hcy := card_sdiff_add_card_inter y x
      rw [inter_comm y x] at hcy
      have hcyx : (y \ x).card = C.g + 1 := by omega
      have hge : C.g + 1 ≤ ((y ∩ C.B) \ (x ∩ C.B)).card := by
        unfold c2 at a2; exact of_decide_eq_true a2
      have hZ : (y ∩ C.B) \ (x ∩ C.B) = y \ x := by
        apply eq_of_subset_of_card_le
        · intro v hv
          obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
          obtain ⟨hvy, hvB⟩ := mem_inter.1 hv1
          exact mem_sdiff.2 ⟨hvy, fun hvx => hv2 (mem_inter.2 ⟨hvx, hvB⟩)⟩
        · omega
      have hS : y \ ((y ∩ C.B) \ (x ∩ C.B)) = x.erase e := by
        rw [hZ]
        ext v
        simp only [mem_sdiff, mem_erase]
        constructor
        · rintro ⟨hvy, hvx⟩
          have hvx' : v ∈ x := by
            by_contra h
            exact hvx ⟨hvy, h⟩
          refine ⟨?_, hvx'⟩
          rintro rfl
          exact hey hvy
        · rintro ⟨hve, hvx⟩
          have hvy : v ∈ y := by
            by_contra h
            exact hve (hxy' v hvx h)
          exact ⟨hvy, fun h => h.2 hvx⟩
      have hsum : ∑ v ∈ x, v.val = e.val + ∑ v ∈ x.erase e, v.val :=
        (add_sum_erase x (fun v : Fin n => v.val) hex).symm
      have he2 : e2 x (sB C (x ∩ C.B) y) = e.val := by
        unfold e2 sB
        rw [hS, hsum]
        generalize (∑ v ∈ x.erase e, v.val) = S
        have h1 := Nat.div_add_mod S n
        have h2 : e.val + S - S % n = e.val + n * (S / n) := by
          generalize S / n = q at h1 ⊢
          generalize S % n = r at h1 ⊢
          generalize n * q = P at h1 ⊢
          omega
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e.isLt]
      have hd : decN C.k (fun i => b (C.T + 2 + C.k + i)) = e.val := by
        refine decN_eq (lt_of_lt_of_le e.isLt hnk) _ (fun i hi => ?_)
        rw [hb (C.T + 2 + C.k + i) (by omega), tau_Q C x y i hi, a1, a2, cond_false,
          cond_true, he2]
      have ho : outp C hn b = e := by
        unfold outp
        rw [hbT, a1, cond_false, hbT1, a2, cond_true]
        apply Fin.ext
        show decN C.k (fun i => b (C.T + 2 + C.k + i)) % n = e.val
        rw [hd, Nat.mod_eq_of_lt e.isLt]
      rw [ho]
      exact ⟨hex, hey⟩
  · have hne : ((x ∩ C.B) \ y).Nonempty := by
      unfold c1 at a1; exact of_decide_eq_true a1
    obtain ⟨v, hv⟩ : ∃ v, ((x ∩ C.B) \ y).min' hne = v := ⟨_, rfl⟩
    have hvmem : v ∈ (x ∩ C.B) \ y := by rw [← hv]; exact min'_mem _ hne
    have he1 : e1 (x ∩ C.B) y = v.val := by unfold e1; rw [dif_pos hne, hv]
    have hd : decN C.k (fun i => b (C.T + 2 + i)) = v.val := by
      refine decN_eq (lt_of_lt_of_le v.isLt hnk) _ (fun i hi => ?_)
      rw [hb (C.T + 2 + i) (by omega), tau_P C x y i hi, a1, cond_true, he1]
    have ho : outp C hn b = v := by
      unfold outp
      rw [hbT, a1, cond_true]
      apply Fin.ext
      show decN C.k (fun i => b (C.T + 2 + i)) % n = v.val
      rw [hd, Nat.mod_eq_of_lt v.isLt]
    rw [ho]
    exact ⟨(mem_inter.1 (mem_sdiff.1 hvmem).1).1, (mem_sdiff.1 hvmem).2⟩

end corr

noncomputable def Iset {n : ℕ} (D : ℕ) (sgn : ℕ → Prop) (lit : ℕ → Fin n)
    (B : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter
    (fun u => u ∉ B ∧ ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → lit j = u → ¬ sgn j)

theorem main : ∀ (n l g D T : ℕ) (f : Finset (Fin n) → Prop) (op sgn : ℕ → Prop) (lit : ℕ → Fin n)
    (val : Finset (Fin n) → ℕ → Prop) (B : Finset (Fin n)), 1 ≤ n → 1 ≤ g →
  (∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l + g → f s → f s') →
  (∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D →
    (val S j ↔ ((op j ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
      (¬ op j ∧ (val S (2 * j) ∨ val S (2 * j + 1)))))) →
  (∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → (val S j ↔ (lit j ∈ S ↔ sgn j))) →
  (∀ j j' : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → 2 ^ D ≤ j' → j' < 2 ^ (D + 1) → lit j = lit j' →
    sgn j → ¬ sgn j' → lit j ∈ B) →
  B.card ≤ T →
  (∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l + g → (val S 1 ↔ f S)) →
  ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ D + T + Nat.clog 2 (g + 2) + 2 * Nat.clog 2 (n + 1) + 3 ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x y : Finset (Fin n), x.card = l → y.card = l + g → f x → ¬ f y → (x \ y).card = 1 →
      o (τ x y) ∈ x ∧ o (τ x y) ∉ y := by
  intro n l g D T f op sgn lit val B hn hg hmono hval hleaf htwo hBT hf
  have hk : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) _
  have hIB : ∀ u ∈ Iset D sgn lit B, u ∉ B := fun u hu => (mem_filter.1 hu).2.1
  have hIneg : ∀ u ∈ Iset D sgn lit B, ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → lit j = u →
      ¬ sgn j := fun u hu => (mem_filter.1 hu).2.2
  have hPos : ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → lit j ∉ B → lit j ∉ Iset D sgn lit B →
      sgn j := by
    intro j h1 h2 hB hI
    by_contra hs
    apply hI
    rw [Iset, mem_filter]
    refine ⟨mem_univ _, hB, fun j' h1' h2' heq hs' => ?_⟩
    have := htwo j' j h1' h2' h1 h2 heq hs' hs
    rw [heq] at this
    exact hB this
  let C : Ctx n := ⟨l, g, D, T, Nat.clog 2 (n + 1), B, Iset D sgn lit B, op, val, lit⟩
  refine ⟨T + 3 + 2 * Nat.clog 2 (n + 1) + D, fun x y t => tau C x y t.val,
    fun w => outp C hn (wf w), by omega, speaker C hn hBT hk _, ?_⟩
  intro x y hx hy hfx hfy hxy
  exact correct C hn f sgn hg hmono hval hleaf hIB hIneg hPos hf hk x y hx hy hfx hfy hxy
    (wf (fun t : Fin (T + 3 + 2 * Nat.clog 2 (n + 1) + D) => tau C x y t.val))
    (fun p hp => wf_eq _ p hp)

end PEqualNP.Outside.L_clb_770_aux

theorem PEqualNP.Outside.L_clb_770 : ∀ (n l g D T : ℕ) (f : Finset (Fin n) → Prop) (op sgn : ℕ → Prop) (lit : ℕ → Fin n)
    (val : Finset (Fin n) → ℕ → Prop) (B : Finset (Fin n)), 1 ≤ n → 1 ≤ g →
  (∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l + g → f s → f s') →
  (∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D →
    (val S j ↔ ((op j ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
      (¬ op j ∧ (val S (2 * j) ∨ val S (2 * j + 1)))))) →
  (∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → (val S j ↔ (lit j ∈ S ↔ sgn j))) →
  (∀ j j' : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → 2 ^ D ≤ j' → j' < 2 ^ (D + 1) → lit j = lit j' →
    sgn j → ¬ sgn j' → lit j ∈ B) →
  B.card ≤ T →
  (∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l + g → (val S 1 ↔ f S)) →
  ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ D + T + Nat.clog 2 (g + 2) + 2 * Nat.clog 2 (n + 1) + 3 ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x y : Finset (Fin n), x.card = l → y.card = l + g → f x → ¬ f y → (x \ y).card = 1 →
      o (τ x y) ∈ x ∧ o (τ x y) ∉ y :=
  PEqualNP.Outside.L_clb_770_aux.main
