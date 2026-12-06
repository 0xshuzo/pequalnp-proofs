import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_475

def upd {L q c : ℕ} (ω : Fin L → Fin q → Fin c) (m : ℕ) (χ : Fin q → Fin c) : Fin L → Fin q → Fin c :=
  fun i => if (i : ℕ) = m then χ else ω i

theorem upd_upd {L q c : ℕ} (ω : Fin L → Fin q → Fin c) (m : ℕ) (h : m < L) (χ : Fin q → Fin c) :
    upd (upd ω m χ) m (ω ⟨m, h⟩) = ω := by
  funext i
  unfold upd
  by_cases hi : (i : ℕ) = m
  · simp only [hi, if_true]
    have : i = ⟨m, h⟩ := Fin.ext hi
    rw [this]
  · simp only [hi, if_false]

theorem upd_self {L q c : ℕ} (ω : Fin L → Fin q → Fin c) (m : ℕ) (h : m < L) (χ : Fin q → Fin c) :
    upd ω m χ ⟨m, h⟩ = χ := by
  simp [upd]

theorem swap_sum {L q c : ℕ} (m : ℕ) (h : m < L) (g : (Fin L → Fin q → Fin c) → ℕ) :
    ∑ ω : Fin L → Fin q → Fin c, ∑ χ : Fin q → Fin c, g (upd ω m χ) =
      (c ^ q) * ∑ ω : Fin L → Fin q → Fin c, g ω := by
  let e : (Fin L → Fin q → Fin c) × (Fin q → Fin c) → (Fin L → Fin q → Fin c) × (Fin q → Fin c) :=
    fun p => (upd p.1 m p.2, p.1 ⟨m, h⟩)
  have hinv : Function.Involutive e := by
    intro p
    simp only [e, upd_upd _ m h, upd_self _ m h]
  have h1 : ∑ ω : Fin L → Fin q → Fin c, ∑ χ : Fin q → Fin c, g (upd ω m χ) =
      ∑ p : (Fin L → Fin q → Fin c) × (Fin q → Fin c), g (e p).1 := by
    rw [Fintype.sum_prod_type]
  have h2 : ∑ p : (Fin L → Fin q → Fin c) × (Fin q → Fin c), g (e p).1 =
      ∑ p : (Fin L → Fin q → Fin c) × (Fin q → Fin c), g p.1 :=
    Equiv.sum_comp hinv.toPerm (fun p => g p.1)
  rw [h1, h2, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
  rw [Finset.mul_sum]

theorem rises {L q c : ℕ} (r : ℕ → (Fin L → Fin q → Fin c) → ℕ)
    (hr : ∀ m : ℕ, m < L → ∀ ω, r m ω ≤ r (m + 1) ω) (ω : Fin L → Fin q → Fin c) :
    ∀ n, n ≤ L → (∑ m ∈ Finset.range n, if r m ω < r (m + 1) ω then 1 else 0) + r 0 ω ≤ r n ω := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have := ih (by omega)
    have hm := hr n (by omega) ω
    rw [Finset.sum_range_succ]
    split_ifs with h <;> omega

end PEqualNP.Outside.L_clb_475

open PEqualNP.Outside.L_clb_475 in
theorem PEqualNP.Outside.L_clb_475 : (
  ∀ (L q c R K : ℕ) (r : ℕ → (Fin L → Fin q → Fin c) → ℕ) (E : (Fin L → Fin q → Fin c) → Bool),
    1 ≤ L → 1 ≤ c →
    (∀ m : ℕ, m < L → ∀ ω : Fin L → Fin q → Fin c, r m ω ≤ r (m + 1) ω) →
    (∀ ω : Fin L → Fin q → Fin c, r L ω ≤ R) →
    (Finset.univ.filter (fun ω : Fin L → Fin q → Fin c => E ω = true)).card ≤ K →
    ∃ m : ℕ, m < L ∧ ∃ ω : Fin L → Fin q → Fin c,
      (Finset.univ.filter (fun χ : Fin q → Fin c =>
        r m (fun i : Fin L => if (i : ℕ) = m then χ else ω i) <
            r (m + 1) (fun i : Fin L => if (i : ℕ) = m then χ else ω i) ∨
          E (fun i : Fin L => if (i : ℕ) = m then χ else ω i) = true)).card * L * (c ^ q) ^ L ≤
        (R * (c ^ q) ^ L + L * K) * c ^ q
  ) := by
  classical
  intro L q c R K r E hL hc hr hR hE
  set N := c ^ q with hN
  have hcardΩ : Fintype.card (Fin L → Fin q → Fin c) = N ^ L := by
    simp [Fintype.card_fun, Fintype.card_fin, hN]
  let P : ℕ → (Fin L → Fin q → Fin c) → Prop := fun m ω' => r m ω' < r (m + 1) ω' ∨ E ω' = true
  let f : ℕ → (Fin L → Fin q → Fin c) → ℕ := fun m ω =>
    (Finset.univ.filter (fun χ : Fin q → Fin c => P m (upd ω m χ))).card
  have hA : ∀ m, m < L → ∑ ω, f m ω = N * (Finset.univ.filter (P m)).card := by
    intro m hm
    have := swap_sum m hm (fun ω' => if P m ω' then 1 else 0)
    simp only [f, Finset.card_filter]
    rw [this]
  have hB : ∑ m ∈ Finset.range L, (Finset.univ.filter (P m)).card ≤ R * N ^ L + L * K := by
    have h1 : ∀ m, (Finset.univ.filter (P m)).card ≤
        (∑ ω : Fin L → Fin q → Fin c, if r m ω < r (m + 1) ω then 1 else 0) +
          (Finset.univ.filter (fun ω : Fin L → Fin q → Fin c => E ω = true)).card := by
      intro m
      rw [← Finset.card_filter]
      simp only [P]
      rw [Finset.filter_or]
      exact Finset.card_union_le _ _
    calc ∑ m ∈ Finset.range L, (Finset.univ.filter (P m)).card
        ≤ ∑ m ∈ Finset.range L, ((∑ ω : Fin L → Fin q → Fin c, if r m ω < r (m + 1) ω then 1 else 0) + K) :=
          Finset.sum_le_sum (fun m _ => (h1 m).trans (Nat.add_le_add_left hE _))
      _ = (∑ ω : Fin L → Fin q → Fin c, ∑ m ∈ Finset.range L, if r m ω < r (m + 1) ω then 1 else 0) + L * K := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]; simp
      _ ≤ (∑ _ω : Fin L → Fin q → Fin c, R) + L * K := by
          apply Nat.add_le_add_right
          apply Finset.sum_le_sum
          intro ω _
          have := rises r hr ω L le_rfl
          have := hR ω
          omega
      _ = R * N ^ L + L * K := by
          simp [Finset.sum_const, Finset.card_univ, hcardΩ, mul_comm]
  by_contra hcon
  push Not at hcon
  have hlt : ∀ m ∈ Finset.range L, ∀ ω ∈ (Finset.univ : Finset (Fin L → Fin q → Fin c)),
      (R * N ^ L + L * K) * N < f m ω * L * N ^ L := by
    intro m hm ω _
    exact hcon m (Finset.mem_range.1 hm) ω
  have hne : (Finset.range L).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
  have hne2 : (Finset.univ : Finset (Fin L → Fin q → Fin c)).Nonempty :=
    ⟨fun _ _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum := Finset.sum_lt_sum_of_nonempty hne (fun m hm =>
    Finset.sum_lt_sum_of_nonempty hne2 (hlt m hm))
  simp only [Finset.sum_const, Finset.card_univ, hcardΩ, Finset.card_range, smul_eq_mul] at hsum
  have hrw : ∑ m ∈ Finset.range L, ∑ ω : Fin L → Fin q → Fin c, f m ω * L * N ^ L =
      L * N ^ L * ∑ m ∈ Finset.range L, ∑ ω : Fin L → Fin q → Fin c, f m ω := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring
  rw [hrw] at hsum
  have hsum2 : ∑ m ∈ Finset.range L, ∑ ω : Fin L → Fin q → Fin c, f m ω ≤ N * (R * N ^ L + L * K) := by
    calc ∑ m ∈ Finset.range L, ∑ ω : Fin L → Fin q → Fin c, f m ω
        = ∑ m ∈ Finset.range L, N * (Finset.univ.filter (P m)).card :=
          Finset.sum_congr rfl (fun m hm => hA m (Finset.mem_range.1 hm))
      _ = N * ∑ m ∈ Finset.range L, (Finset.univ.filter (P m)).card := by rw [Finset.mul_sum]
      _ ≤ N * (R * N ^ L + L * K) := Nat.mul_le_mul_left _ hB
  have := Nat.mul_le_mul_left (L * N ^ L) hsum2
  have e : L * (N ^ L * ((R * N ^ L + L * K) * N)) = L * N ^ L * (N * (R * N ^ L + L * K)) := by ring
  omega
