import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24465

open PEqualNP.UniformTemplate

private theorem tri_succ (k : ℕ) : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
  rcases k with _ | k
  · simp
  · have h : (k + 1 + 1) * (k + 1 + 1 - 1) = (k + 1) * (k + 1 - 1) + k * 0 + (k + 1) * 2 := by
      simp only [Nat.add_sub_cancel]; ring
    rw [h, Nat.add_mul_div_right _ _ (by norm_num)]
    simp

private theorem tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

private theorem pairIdx_lt {n u v : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    pairIdx u v < n * (n - 1) / 2 := by
  unfold pairIdx
  simp only
  have h1 := tri_succ (max u v)
  have h2 := tri_mono (show max u v + 1 ≤ n by omega)
  have : min u v < max u v := by omega
  omega

private theorem pairIdx_inj {a b u v : ℕ} (hab : a ≠ b) (huv : u ≠ v)
    (h : pairIdx a b = pairIdx u v) : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  unfold pairIdx at h
  simp only at h
  have k1 : max a b = max u v := by
    rcases lt_trichotomy (max a b) (max u v) with hl | hl | hl
    · have h1 := tri_succ (max a b)
      have h2 := tri_mono (show max a b + 1 ≤ max u v by omega)
      have : min a b < max a b := by omega
      omega
    · exact hl
    · have h1 := tri_succ (max u v)
      have h2 := tri_mono (show max u v + 1 ≤ max a b by omega)
      have : min u v < max u v := by omega
      omega
  rw [k1] at h
  have k2 : min a b = min u v := by omega
  omega

private theorem threeCol_mono {n a b : ℕ} (hab : ∀ i, Nat.testBit a i = true → Nat.testBit b i = true)
    (h : threeCol n b = true) : threeCol n a = true := by
  unfold threeCol at *
  rw [List.any_eq_true] at *
  obtain ⟨c, hc, hall⟩ := h
  refine ⟨c, hc, ?_⟩
  simp only [List.all_eq_true, List.mem_range] at *
  intro u hu v hv
  have := hall u hu v hv
  cases h1 : adj a u v
  · simp
  · have h2 : adj b u v = true := by
      unfold adj at *
      simp only [Bool.and_eq_true, bne_iff_ne] at *
      exact ⟨h1.1, hab _ h1.2⟩
    rw [h2] at this
    simpa using this

private theorem testBit_or_bit (a p i : ℕ) :
    Nat.testBit (a ||| (1 <<< p)) i = (Nat.testBit a i || decide (p = i)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

private def F (n : ℕ) (acc p : ℕ) : ℕ :=
  if threeCol n (acc ||| (1 <<< p)) then acc ||| (1 <<< p) else acc

private theorem sat_props (n : ℕ) (l : List ℕ) (a : ℕ) (ha : threeCol n a = true) :
    threeCol n (l.foldl (F n) a) = true ∧
    (∀ i, Nat.testBit a i = true → Nat.testBit (l.foldl (F n) a) i = true) ∧
    ∀ p ∈ l, Nat.testBit (l.foldl (F n) a) p = true ∨
      threeCol n (l.foldl (F n) a ||| (1 <<< p)) = false := by
  induction l generalizing a with
  | nil => simp [ha]
  | cons p rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    by_cases hp : threeCol n (a ||| (1 <<< p)) = true
    · have hF : F n a p = a ||| (1 <<< p) := by simp [F, hp]
      rw [hF]
      obtain ⟨i1, i2, i3⟩ := ih _ hp
      refine ⟨i1, ?_, ?_⟩
      · intro i hi; apply i2; rw [testBit_or_bit, hi]; rfl
      · rintro q (rfl | hq)
        · left; apply i2; rw [testBit_or_bit]; simp
        · exact i3 q hq
    · have hF : F n a p = a := by simp [F, hp]
      rw [hF]
      obtain ⟨i1, i2, i3⟩ := ih _ ha
      refine ⟨i1, i2, ?_⟩
      rintro q (rfl | hq)
      · right
        cases hc : threeCol n (rest.foldl (F n) a ||| (1 <<< q))
        · rfl
        · exfalso; apply hp
          apply threeCol_mono _ hc
          intro i hi
          rw [testBit_or_bit] at *
          rcases Bool.or_eq_true_iff.mp hi with h | h
          · rw [i2 i h]; rfl
          · rw [h]; simp
      · exact i3 q hq


private def rp (A : ℕ → ℕ → Bool) (v : ℕ) : ℕ :=
  ((List.range (v + 1)).find? fun u => !A u v).getD v

private def co (A : ℕ → ℕ → Bool) (v : ℕ) : ℕ :=
  ((List.range (rp A v)).filter fun u => rp A u == u).length

private theorem filter_len (p : ℕ → Prop) [DecidablePred p] (k : ℕ) :
    ((List.range k).filter fun u => decide (p u)).length = ((Finset.range k).filter p).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases hk : p k <;> simp [hk, Finset.card_insert_of_notMem]

private theorem co_eq (A : ℕ → ℕ → Bool) (v : ℕ) :
    co A v = ((Finset.range (rp A v)).filter fun u => rp A u = u).card := by
  rw [co, ← filter_len]
  rfl

section
variable {n : ℕ} {A : ℕ → ℕ → Bool} {col : ℕ → ℕ}
  (hcol : ∀ x, col x < 3)
  (hA : ∀ u v, u < n → v < n → (A u v = true ↔ u ≠ v ∧ col u ≠ col v))
include hA

private theorem rp_spec {v : ℕ} (hv : v < n) :
    rp A v ≤ v ∧ col (rp A v) = col v ∧ ∀ u < rp A v, col u ≠ col v := by
  have hvv : A v v = false := by
    cases h : A v v
    · rfl
    · exact absurd rfl ((hA v v hv hv).mp h).1
  obtain ⟨i, hi⟩ : ∃ i, (List.range (v + 1)).find? (fun u => !A u v) = some i := by
    cases h : (List.range (v + 1)).find? (fun u => !A u v) with
    | some i => exact ⟨i, rfl⟩
    | none =>
      rw [List.find?_eq_none] at h
      exact absurd (by simp [hvv]) (h v (List.mem_range.mpr (by omega)))
  have hr : rp A v = i := by simp [rp, hi]
  rw [List.find?_range_eq_some] at hi
  obtain ⟨h1, h2, h3⟩ := hi
  rw [List.mem_range] at h2
  rw [hr]
  refine ⟨by omega, ?_, ?_⟩
  · by_contra hc
    have : A i v = true := (hA i v (by omega) hv).mpr ⟨fun e => hc (e ▸ rfl), hc⟩
    simp [this] at h1
  · intro u hu
    have := h3 u hu
    simp only [Bool.not_not] at this
    exact ((hA u v (by omega) hv).mp this).2

private theorem rp_eq {u v : ℕ} (hu : u < n) (hv : v < n) (h : col u = col v) :
    rp A u = rp A v := by
  obtain ⟨a1, a2, a3⟩ := rp_spec hA hu
  obtain ⟨b1, b2, b3⟩ := rp_spec hA hv
  rcases lt_trichotomy (rp A u) (rp A v) with hl | hl | hl
  · exact absurd (a2.trans h) (b3 _ hl)
  · exact hl
  · exact absurd (b2.trans h.symm) (a3 _ hl)

private theorem rp_root {v : ℕ} (hv : v < n) : rp A (rp A v) = rp A v := by
  obtain ⟨a1, a2, a3⟩ := rp_spec hA hv
  exact rp_eq hA (show rp A v < n by omega) hv a2

include hcol in
private theorem co_lt3 {v : ℕ} (hv : v < n) : co A v < 3 := by
  rw [co_eq A]
  obtain ⟨a1, a2, a3⟩ := rp_spec hA hv
  have : ((Finset.range (rp A v)).filter fun u => rp A u = u).card ≤
      ((Finset.range 3).erase (col v)).card := by
    apply Finset.card_le_card_of_injOn col
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hw
      simp only [Finset.coe_erase, Finset.coe_range, Set.mem_diff, Set.mem_Iio,
        Set.mem_singleton_iff]
      exact ⟨hcol w, a3 w hw.1⟩
    · intro w hw w' hw' he
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hw hw'
      rw [← hw.2, ← hw'.2]
      exact rp_eq hA (by omega) (by omega) he
  have h3 : ((Finset.range 3).erase (col v)).card = 2 := by
    rw [Finset.card_erase_of_mem (by simpa using hcol v)]; simp
  omega

private theorem co_lt {u v : ℕ} (hu : u < n) (_hv : v < n) (h : rp A u < rp A v) :
    co A u < co A v := by
  rw [co_eq A, co_eq A]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨rp A u, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨h, rp_root hA hu⟩
    · simp
  · intro w
    simp only [Finset.mem_filter, Finset.mem_range]
    exact fun ⟨a, b⟩ => ⟨by omega, b⟩

include hcol in
private theorem co_ne {u v : ℕ} (hu : u < n) (hv : v < n) (h : A u v = true) :
    co A u % 3 ≠ co A v % 3 := by
  have hc := ((hA u v hu hv).mp h).2
  obtain ⟨a1, a2, a3⟩ := rp_spec hA hu
  obtain ⟨b1, b2, b3⟩ := rp_spec hA hv
  have hne : rp A u ≠ rp A v := fun e => hc (by rw [← a2, ← b2, e])
  have x1 := co_lt3 hcol hA hu
  have x2 := co_lt3 hcol hA hv
  rcases lt_or_gt_of_ne hne with hl | hl
  · have := co_lt hA hu hv hl
    rw [Nat.mod_eq_of_lt x1, Nat.mod_eq_of_lt x2]; omega
  · have := co_lt hA hv hu hl
    rw [Nat.mod_eq_of_lt x1, Nat.mod_eq_of_lt x2]; omega

end


private def E (d : ℕ → ℕ) (k : ℕ) : ℕ := (List.range k).foldl (fun c v => c + d v * 3 ^ v) 0

private theorem E_succ (d : ℕ → ℕ) (k : ℕ) : E d (k + 1) = E d k + d k * 3 ^ k := by
  simp [E, List.range_succ, List.foldl_append]

private theorem E_lt {d : ℕ → ℕ} (hd : ∀ v, d v < 3) (k : ℕ) : E d k < 3 ^ k := by
  induction k with
  | zero => simp [E]
  | succ k ih =>
    rw [E_succ, pow_succ]
    have : d k * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right _ (by have := hd k; omega)
    omega

private theorem E_dig {d : ℕ → ℕ} (hd : ∀ v, d v < 3) {u k : ℕ} (hu : u < k) :
    dig 3 (E d k) (u + 1) = d u := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [dig, Nat.add_sub_cancel] at ih ⊢
    rw [E_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h | h
    · have e : d k * 3 ^ k = (3 * (d k * 3 ^ (k - u - 1))) * 3 ^ u := by
        rw [show k = (k - u - 1) + 1 + u by omega]
        simp only [pow_add, pow_one]
        rw [show k - u - 1 + 1 + u - u - 1 = k - u - 1 by omega]
        ring
      rw [e, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact ih h
    · subst h
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (E_lt hd _), zero_add,
        Nat.mod_eq_of_lt (hd _)]

end PEqualNP.Outside.L_lib_24465

theorem PEqualNP.Outside.L_lib_24465 : (∀ (n m : ℕ) (ask : ℕ → Bool),
  (∀ m', ask m' = PEqualNP.UniformTemplate.threeCol n m') →
  PEqualNP.UniformTemplate.threeCol n m = true →
  let proper := fun (n m c : ℕ) => (List.range n).all fun u => (List.range n).all fun v =>
    !(PEqualNP.UniformTemplate.adj m u v &&
      PEqualNP.UniformTemplate.dig 3 c (u + 1) == PEqualNP.UniformTemplate.dig 3 c (v + 1))
  let saturate := fun (n m : ℕ) => (List.range (n * (n - 1) / 2)).foldl
    (fun acc p => if ask (acc ||| (1 <<< p)) then acc ||| (1 <<< p) else acc) m
  let rep := fun (M v : ℕ) =>
    ((List.range (v + 1)).find? fun u => !PEqualNP.UniformTemplate.adj M u v).getD v
  let colOf := fun (M v : ℕ) => ((List.range (rep M v)).filter fun u => rep M u == u).length
  let extract := fun (n m : ℕ) =>
    (List.range n).foldl (fun c v => c + (colOf (saturate n m) v % 3) * 3 ^ v) 0
  proper n m (extract n m) = true) := by
  intro n m ask hask hm proper saturate rep colOf extract
  have hsat : saturate n m =
      (List.range (n * (n - 1) / 2)).foldl (PEqualNP.Outside.L_lib_24465.F n) m := by
    simp only [saturate, hask]; rfl
  obtain ⟨hM1, hM2, hM3⟩ :=
    PEqualNP.Outside.L_lib_24465.sat_props n (List.range (n * (n - 1) / 2)) m hm
  rw [← hsat] at hM1 hM2 hM3
  generalize hMdef : saturate n m = M at hM1 hM2 hM3
  have hc := hM1
  unfold UniformTemplate.threeCol at hc
  rw [List.any_eq_true] at hc
  obtain ⟨c, hc3, hcp⟩ := hc
  simp only [List.all_eq_true, List.mem_range] at hcp
  have hcol : ∀ x, UniformTemplate.dig 3 c (x + 1) < 3 := fun x => Nat.mod_lt _ (by norm_num)
  have hA : ∀ u v, u < n → v < n → (UniformTemplate.adj M u v = true ↔
      u ≠ v ∧ UniformTemplate.dig 3 c (u + 1) ≠ UniformTemplate.dig 3 c (v + 1)) := by
    intro u v hu hv
    constructor
    · intro h
      have := hcp u hu v hv
      rw [h] at this
      refine ⟨?_, by simpa using this⟩
      intro e; subst e; simp [UniformTemplate.adj] at h
    · rintro ⟨hne, hcne⟩
      by_contra hna
      have hb : Nat.testBit M (UniformTemplate.pairIdx u v) = false := by
        simpa [UniformTemplate.adj, hne] using hna
      rcases hM3 _ (List.mem_range.mpr (PEqualNP.Outside.L_lib_24465.pairIdx_lt hu hv hne)) with h | h
      · rw [hb] at h; exact absurd h (by simp)
      · revert h
        rw [imp_false, Bool.not_eq_false]
        unfold UniformTemplate.threeCol
        rw [List.any_eq_true]
        refine ⟨c, hc3, ?_⟩
        simp only [List.all_eq_true, List.mem_range]
        intro a ha b hb'
        cases hab : UniformTemplate.adj (M ||| 1 <<< UniformTemplate.pairIdx u v) a b
        · simp
        · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne]
          unfold UniformTemplate.adj at hab
          simp only [Bool.and_eq_true, bne_iff_ne, PEqualNP.Outside.L_lib_24465.testBit_or_bit,
            Bool.or_eq_true, decide_eq_true_eq] at hab
          obtain ⟨hab1, hab2 | hab2⟩ := hab
          · have hadj : UniformTemplate.adj M a b = true := by
              unfold UniformTemplate.adj
              simp only [Bool.and_eq_true, bne_iff_ne]
              exact ⟨hab1, hab2⟩
            have := hcp a ha b hb'
            rw [hadj] at this
            simpa using this
          · rcases PEqualNP.Outside.L_lib_24465.pairIdx_inj hab1 hne hab2.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hcne
            · exact fun e => hcne e.symm
  have hext : extract n m = PEqualNP.Outside.L_lib_24465.E
      (fun v => PEqualNP.Outside.L_lib_24465.co (UniformTemplate.adj M) v % 3) n := by
    simp only [extract, hMdef]; rfl
  simp only [proper, List.all_eq_true, List.mem_range]
  intro u hu v hv
  rw [hext]
  have hd : ∀ v, PEqualNP.Outside.L_lib_24465.co (UniformTemplate.adj M) v % 3 < 3 :=
    fun v => Nat.mod_lt _ (by norm_num)
  rw [PEqualNP.Outside.L_lib_24465.E_dig hd hu, PEqualNP.Outside.L_lib_24465.E_dig hd hv]
  cases hmuv : UniformTemplate.adj m u v
  · simp
  · have hMuv : UniformTemplate.adj M u v = true := by
      unfold UniformTemplate.adj at *
      simp only [Bool.and_eq_true] at *
      exact ⟨hmuv.1, hM2 _ hmuv.2⟩
    have := PEqualNP.Outside.L_lib_24465.co_ne hcol hA hu hv hMuv
    simpa using this
