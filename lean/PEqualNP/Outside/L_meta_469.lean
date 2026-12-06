import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_469

lemma decode {m K u v p z : ℕ} (hK : 0 < K) (hv : v < m) (hp1 : 1 ≤ p) (hp2 : p ≤ K)
    (hz : z + 1 = m + K * (u * m + v) + p) :
    m ≤ z ∧ (z - m) / K = u * m + v ∧ (z - m) % K = p - 1 ∧
      (u * m + v) / m = u ∧ (u * m + v) % m = v := by
  have hm : 0 < m := by omega
  have hmz : m ≤ z := by
    generalize K * (u * m + v) = T at hz
    omega
  have h1 : (z - m) / K = u * m + v ∧ (z - m) % K = p - 1 := by
    rw [Nat.div_mod_unique hK]
    constructor
    · generalize K * (u * m + v) = T at hz ⊢
      omega
    · omega
  have h2 : (u * m + v) / m = u ∧ (u * m + v) % m = v := by
    rw [Nat.div_mod_unique hm]
    exact ⟨by ring, hv⟩
  exact ⟨hmz, h1.1, h1.2, h2.1, h2.2⟩

lemma internal_lt {m k : ℕ} (u v : Fin m) {i : ℕ} (hi : i < 2 * k) :
    m + 2 * k * (u.val * m + v.val) + i < m + 2 * k * (m * m) := by
  have hu : u.val + 1 ≤ m := u.isLt
  have hv : v.val < m := v.isLt
  have huv : u.val * m + v.val + 1 ≤ m * m := by
    calc
      u.val * m + v.val + 1 ≤ u.val * m + m := by omega
      _ = (u.val + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m hu
  calc
    m + 2 * k * (u.val * m + v.val) + i <
        m + 2 * k * (u.val * m + v.val) + 2 * k := by omega
    _ = m + 2 * k * (u.val * m + v.val + 1) := by ring
    _ ≤ m + 2 * k * (m * m) := Nat.add_le_add_left (Nat.mul_le_mul_left _ huv) _

lemma mul_add_inj {d a b i j : ℕ} (hi : i < d) (hj : j < d)
    (h : d * a + i = d * b + j) : a = b ∧ i = j := by
  have hab : a = b := by
    rcases lt_trichotomy a b with hab | hab | hba
    · have hmul := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hab)
      simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hmul
      omega
    · exact hab
    · have hmul := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hba)
      simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hmul
      omega
  subst b
  exact ⟨rfl, Nat.add_left_cancel h⟩

theorem lift_card :
    ∀ (m k : ℕ) (H : SimpleGraph (Fin m)) (T : Finset (Fin m)) (T' : Finset (Fin (m + 2 * k * (m * m)))), (∀ x : Fin (m + 2 * k * (m * m)), x ∈ T' ↔ (∃ u ∈ T, x.val = u.val) ∨ ∃ u v : Fin m, ∃ i : ℕ, i < 2 * k ∧ u < v ∧ H.Adj u v ∧ x.val = m + 2 * k * (u.val * m + v.val) + i ∧ (i % 2 = 1 ↔ u ∈ T)) → T'.card = T.card + k * H.edgeSet.ncard := by
  classical
  intro m k H T T' hT'
  let hubs := T'.filter (fun x : Fin (m + 2 * k * (m * m)) => x.val < m)
  let inner := T'.filter (fun x : Fin (m + 2 * k * (m * m)) => m ≤ x.val)
  have hsplit : T'.card = hubs.card + inner.card := by
    have hu : hubs ∪ inner = T' := by
      ext x
      simp only [hubs, inner, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hm : x.val < m
        · exact Or.inl ⟨hx, hm⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hd : hubs ∩ inner = ∅ := by
      ext x
      simp only [hubs, inner, Finset.mem_inter, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx _
      omega
    have hsum := Finset.card_union_add_card_inter hubs inner
    rw [hu, hd, Finset.card_empty, Nat.add_zero] at hsum
    exact hsum
  let emb : Fin m → Fin (m + 2 * k * (m * m)) := Fin.castLE (Nat.le_add_right m _)
  have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have hhub_eq : hubs = T.image emb := by
    ext x
    simp only [hubs, Finset.mem_filter, Finset.mem_image, hT']
    constructor
    · rintro ⟨⟨u, hu, hxu⟩ | ⟨u, v, i, hi, huv, hadj, hxval, _⟩, hlt⟩
      · exact ⟨u, hu, Fin.ext hxu.symm⟩
      · omega
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Or.inl ⟨u, hu, rfl⟩, u.isLt⟩
  have hhub_card : hubs.card = T.card := by
    rw [hhub_eq, Finset.card_image_of_injective _ hemb_inj]
  let ordEdges := {p : Fin m × Fin m // p.1 < p.2 ∧ H.Adj p.1 p.2}
  have eH : ordEdges ≃ H.edgeSet :=
    Equiv.ofBijective
      (fun p => ⟨s(p.1.1, p.1.2), by simpa [SimpleGraph.mem_edgeSet] using p.2.2⟩)
      ⟨by
        rintro ⟨⟨u₁, v₁⟩, hlt₁, _⟩ ⟨⟨u₂, v₂⟩, hlt₂, _⟩ h
        have hs : s(u₁, v₁) = s(u₂, v₂) := congrArg Subtype.val h
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _),
       by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at he
          rcases lt_or_gt_of_ne (H.ne_of_adj he) with hab | hba
          · exact ⟨⟨(a, b), hab, he⟩, rfl⟩
          · exact ⟨⟨(b, a), hba, he.symm⟩, Subtype.ext Sym2.eq_swap⟩⟩
  let toInner (p : Fin k × ordEdges) : inner :=
    let i := 2 * p.1.val + (if p.2.1.1 ∈ T then 1 else 0)
    have hi : i < 2 * k := by
      have hr := p.1.isLt
      dsimp [i]
      split_ifs <;> omega
    ⟨⟨m + 2 * k * (p.2.1.1.val * m + p.2.1.2.val) + i, internal_lt p.2.1.1 p.2.1.2 hi⟩, by
      simp only [inner, Finset.mem_filter, hT']
      refine ⟨Or.inr ⟨p.2.1.1, p.2.1.2, i, hi, p.2.2.1, p.2.2.2, rfl, ?_⟩, by omega⟩
      dsimp [i]
      split_ifs with h <;> simp [h] <;> omega⟩
  have eI : Fin k × ordEdges ≃ inner :=
    Equiv.ofBijective toInner
      ⟨by
        rintro ⟨r₁, ⟨⟨u₁, v₁⟩, hu₁v₁, ha₁⟩⟩ ⟨r₂, ⟨⟨u₂, v₂⟩, hu₂v₂, ha₂⟩⟩ h
        have hx : (toInner (r₁, ⟨(u₁, v₁), hu₁v₁, ha₁⟩)).1.val =
            (toInner (r₂, ⟨(u₂, v₂), hu₂v₂, ha₂⟩)).1.val :=
          congrArg (fun z : inner => z.1.val) h
        dsimp [toInner] at hx
        have hi₁ : 2 * r₁.val + (if u₁ ∈ T then 1 else 0) < 2 * k := by
          have := r₁.isLt; split_ifs <;> omega
        have hi₂ : 2 * r₂.val + (if u₂ ∈ T then 1 else 0) < 2 * k := by
          have := r₂.isLt; split_ifs <;> omega
        have hblk_eq : 2 * k * (u₁.val * m + v₁.val) + (2 * r₁.val + (if u₁ ∈ T then 1 else 0)) =
            2 * k * (u₂.val * m + v₂.val) + (2 * r₂.val + (if u₂ ∈ T then 1 else 0)) := by omega
        obtain ⟨hblk, hi⟩ := mul_add_inj hi₁ hi₂ hblk_eq
        have hpair : m * u₁.val + v₁.val = m * u₂.val + v₂.val := by
          have hcm₁ : u₁.val * m = m * u₁.val := Nat.mul_comm _ _
          have hcm₂ : u₂.val * m = m * u₂.val := Nat.mul_comm _ _
          omega
        obtain ⟨hu, hv⟩ := mul_add_inj v₁.isLt v₂.isLt hpair
        have hu' : u₁ = u₂ := Fin.ext hu
        have hv' : v₁ = v₂ := Fin.ext hv
        subst hu' hv'
        have hr' : r₁ = r₂ := Fin.ext (by split_ifs at hi <;> omega)
        subst hr'
        rfl,
       by
        rintro ⟨x, hx⟩
        simp only [inner, Finset.mem_filter, hT'] at hx
        rcases hx with ⟨⟨u, hu, hxu⟩ | ⟨u, v, i, hi, huv, hadj, hxval, hpar⟩, hmx⟩
        · have := u.isLt; omega
        · have hr : i / 2 < k := by omega
          refine ⟨(⟨i / 2, hr⟩, ⟨(u, v), huv, hadj⟩), ?_⟩
          apply Subtype.ext; apply Fin.ext
          dsimp [toInner]
          have hmod : 2 * (i / 2) + (if u ∈ T then 1 else 0) = i := by
            by_cases huT : u ∈ T
            · have hp1 := hpar.2 huT; simp [huT]; omega
            · have hp0 : i % 2 ≠ 1 := fun hc => huT (hpar.1 hc); simp [huT]; omega
          omega⟩
  have hinner_card : inner.card = k * H.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    have hc1 := Fintype.card_congr eI
    have hc2 := Fintype.card_congr eH
    rw [Fintype.card_prod, Fintype.card_fin] at hc1
    rw [Fintype.card_coe] at hc1
    rw [← hc1, hc2]
  omega

end PEqualNP.Outside.L_meta_469

theorem PEqualNP.Outside.L_meta_469 :
    ∀ (m k : ℕ) (H : SimpleGraph (Fin m)) (T : Finset (Fin m)) (T' : Finset (Fin (m + 2 * k * (m * m)))), (∀ x : Fin (m + 2 * k * (m * m)), x ∈ T' ↔ (∃ u ∈ T, x.val = u.val) ∨ ∃ u v : Fin m, ∃ i : ℕ, i < 2 * k ∧ u < v ∧ H.Adj u v ∧ x.val = m + 2 * k * (u.val * m + v.val) + i ∧ (i % 2 = 1 ↔ u ∈ T)) → T'.card = T.card + k * H.edgeSet.ncard :=
  PEqualNP.Outside.L_meta_469.lift_card
