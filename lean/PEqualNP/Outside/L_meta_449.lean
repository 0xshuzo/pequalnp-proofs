import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_449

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

theorem subdiv_edges :
    ∀ (m k : ℕ) (H : SimpleGraph (Fin m)) (Q : Fin m → Fin m → ℕ → Fin (m + 2 * k * (m * m)) → Prop) (S : SimpleGraph (Fin (m + 2 * k * (m * m)))), 1 ≤ k → (∀ (u v : Fin m) (p : ℕ) (x : Fin (m + 2 * k * (m * m))), Q u v p x ↔ (p = 0 ∧ x.val = u.val) ∨ (p = 2 * k + 1 ∧ x.val = v.val) ∨ (1 ≤ p ∧ p ≤ 2 * k ∧ x.val + 1 = m + 2 * k * (u.val * m + v.val) + p)) → (∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y ↔ ∃ u v : Fin m, u < v ∧ H.Adj u v ∧ ∃ p : ℕ, p ≤ 2 * k ∧ ((Q u v p x ∧ Q u v (p + 1) y) ∨ (Q u v p y ∧ Q u v (p + 1) x))) → S.edgeSet.ncard = (2 * k + 1) * H.edgeSet.ncard := by
  classical
  intro m k H Q S hk hQ hS
  have hlt_tot : ∀ (u v : Fin m) (q : ℕ), 1 ≤ q → q ≤ 2 * k →
      m + 2 * k * (u.val * m + v.val) + q - 1 < m + 2 * k * (m * m) := by
    intro u v q hq1 hq2
    have := internal_lt (k := k) u v (i := q - 1) (by omega)
    omega
  let vert (u v : Fin m) (q : ℕ) : Fin (m + 2 * k * (m * m)) :=
    if h0 : q = 0 then ⟨u.val, by have := u.isLt; omega⟩
    else if htop : q ≤ 2 * k then
      ⟨m + 2 * k * (u.val * m + v.val) + q - 1, hlt_tot u v q (by omega) htop⟩
    else ⟨v.val, by have := v.isLt; omega⟩
  have hvert_Q : ∀ (u v : Fin m) (q : ℕ), q ≤ 2 * k + 1 → Q u v q (vert u v q) := by
    intro u v q hq
    apply (hQ u v q (vert u v q)).2
    unfold vert
    split_ifs with h0 htop
    · exact Or.inl ⟨h0, rfl⟩
    · refine Or.inr (Or.inr ⟨by omega, htop, ?_⟩)
      dsimp; omega
    · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
  have q_same_step : ∀ {u₁ v₁ u₂ v₂ : Fin m} {p₁ p₂ : ℕ} {x y : Fin (m + 2 * k * (m * m))},
      u₁ < v₁ → u₂ < v₂ → p₁ ≤ 2 * k → p₂ ≤ 2 * k →
      Q u₁ v₁ p₁ x → Q u₁ v₁ (p₁ + 1) y →
      ((Q u₂ v₂ p₂ x ∧ Q u₂ v₂ (p₂ + 1) y) ∨ (Q u₂ v₂ p₂ y ∧ Q u₂ v₂ (p₂ + 1) x)) →
      u₁ = u₂ ∧ v₁ = v₂ ∧ p₁ = p₂ := by
    intro u₁ v₁ u₂ v₂ p₁ p₂ x y huv₁ huv₂ hp₁ hp₂ hx₁ hy₁ hxy₂
    have huv₁' : u₁.val < v₁.val := huv₁
    have huv₂' : u₂.val < v₂.val := huv₂
    have hv₁ := v₁.isLt; have hv₂ := v₂.isLt
    have hu₁ := u₁.isLt; have hu₂ := u₂.isLt
    have step_decode : ∀ (a₁ b₁ a₂ b₂ : Fin m) (q₁ q₂ : ℕ) (z w : Fin (m + 2 * k * (m * m))),
        a₁.val < b₁.val → a₂.val < b₂.val → q₁ ≤ 2 * k → q₂ ≤ 2 * k →
        Q a₁ b₁ q₁ z → Q a₁ b₁ (q₁ + 1) w →
        Q a₂ b₂ q₂ z → Q a₂ b₂ (q₂ + 1) w →
        a₁ = a₂ ∧ b₁ = b₂ ∧ q₁ = q₂ := by
      intro a₁ b₁ a₂ b₂ q₁ q₂ z w hab₁ hab₂ hq₁ hq₂ hz₁ hw₁ hz₂ hw₂
      by_cases hz_hub : z.val < m
      · rcases (hQ a₁ b₁ q₁ z).1 hz₁ with ⟨rfl, hz1⟩ | ⟨hbad, _⟩ | ⟨h1, _, hz1⟩
        · rcases (hQ a₂ b₂ q₂ z).1 hz₂ with ⟨rfl, hz2⟩ | ⟨hbad, _⟩ | ⟨h2, _, hz2⟩
          · -- q₁ = 0, q₂ = 0 -> both w at 1 -> decode gives a₁ = a₂, b₁ = b₂
            rcases (hQ a₁ b₁ 1 w).1 hw₁ with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, _, hw1⟩
            · omega
            · omega
            · rcases (hQ a₂ b₂ 1 w).1 hw₂ with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, _, hw2⟩
              · omega
              · omega
              · obtain ⟨_, hblk₁, _, hbu₁, hbv₁⟩ := decode (by omega) b₁.isLt (by omega) (by omega) hw1
                obtain ⟨_, hblk₂, _, hbu₂, hbv₂⟩ := decode (by omega) b₂.isLt (by omega) (by omega) hw2
                have hb : a₁.val * m + b₁.val = a₂.val * m + b₂.val := hblk₁.symm.trans hblk₂
                have hae : a₁ = a₂ := Fin.ext (by rw [← hbu₁, ← hbu₂, hb])
                have hbe : b₁ = b₂ := Fin.ext (by rw [← hbv₁, ← hbv₂, hb])
                exact ⟨hae, hbe, rfl⟩
          · omega
          · have := Nat.le_add_right m (2 * k * (a₂.val * m + b₂.val)); omega
        · omega
        · have := Nat.le_add_right m (2 * k * (a₁.val * m + b₁.val)); omega
      · -- m ≤ z.val -> 1 ≤ q₁ and 1 ≤ q₂!
        rcases (hQ a₁ b₁ q₁ z).1 hz₁ with ⟨_, hbad⟩ | ⟨hbad, _⟩ | ⟨hq1a, hq1b, hz1⟩
        · have := a₁.isLt; omega
        · omega
        · rcases (hQ a₂ b₂ q₂ z).1 hz₂ with ⟨_, hbad⟩ | ⟨hbad, _⟩ | ⟨hq2a, hq2b, hz2⟩
          · have := a₂.isLt; omega
          · omega
          · obtain ⟨_, hblk₁, hr₁, hbu₁, hbv₁⟩ := decode (by omega) b₁.isLt hq1a hq1b hz1
            obtain ⟨_, hblk₂, hr₂, hbu₂, hbv₂⟩ := decode (by omega) b₂.isLt hq2a hq2b hz2
            have hsame : 2 * k * (a₁.val * m + b₁.val) + q₁ = 2 * k * (a₂.val * m + b₂.val) + q₂ := by omega
            have hbi : q₁ - 1 < 2 * k := by omega
            have hbj : q₂ - 1 < 2 * k := by omega
            have hsame' : 2 * k * (a₁.val * m + b₁.val) + (q₁ - 1) =
                2 * k * (a₂.val * m + b₂.val) + (q₂ - 1) := by omega
            obtain ⟨hblk, hqdiff⟩ := mul_add_inj hbi hbj hsame'
            have hae : a₁ = a₂ := Fin.ext (by rw [← hbu₁, ← hbu₂, hblk])
            have hbe : b₁ = b₂ := Fin.ext (by rw [← hbv₁, ← hbv₂, hblk])
            exact ⟨hae, hbe, by omega⟩
    have step_opp : ∀ (a₁ b₁ a₂ b₂ : Fin m) (q₁ q₂ : ℕ) (z w : Fin (m + 2 * k * (m * m))),
        a₁.val < b₁.val → a₂.val < b₂.val → q₁ ≤ 2 * k → q₂ ≤ 2 * k →
        Q a₁ b₁ q₁ z → Q a₁ b₁ (q₁ + 1) w →
        Q a₂ b₂ q₂ w → Q a₂ b₂ (q₂ + 1) z → False := by
      intro a₁ b₁ a₂ b₂ q₁ q₂ z w hab₁ hab₂ hq₁ hq₂ hz₁ hw₁ hw₂ hz₂
      -- Case on z, w positions: either (z hub at 0, w at 1 = 2k+1 impossible since k>=1!), or both internal -> z.val+1 = w.val vs w.val+1 = z.val!
      rcases (hQ a₁ b₁ q₁ z).1 hz₁ with ⟨rfl, hz1⟩ | ⟨hbad, _⟩ | ⟨hq1a, hq1b, hz1⟩ <;>
        rcases (hQ a₁ b₁ _ w).1 hw₁ with ⟨hbad, _⟩ | ⟨hw1_top, hw1v⟩ | ⟨hw1a, hw1b, hw1⟩ <;>
        rcases (hQ a₂ b₂ q₂ w).1 hw₂ with ⟨rfl, hw2⟩ | ⟨hbad, _⟩ | ⟨hw2a, hw2b, hw2⟩ <;>
        rcases (hQ a₂ b₂ _ z).1 hz₂ with ⟨hbad, _⟩ | ⟨hz2a, hz2⟩ | ⟨hz2a, hz2b, hz2⟩
      all_goals try omega
      · -- z = a₁, w = inner(1) and w = inner(2k), z = b₂ -> a₁ = b₂, q₁ = 0, q₂ = 2k -> decode w gives a₁=a₂, b₁=b₂ contradicting a₁ < b₁!
        obtain ⟨_, hblk₁, _, _, hbv₁⟩ := decode (by omega) b₁.isLt hw1a hw1b hw1
        obtain ⟨_, hblk₂, _, _, hbv₂⟩ := decode (by omega) b₂.isLt hw2a hw2b hw2
        have hb : a₁.val * m + b₁.val = a₂.val * m + b₂.val := hblk₁.symm.trans hblk₂
        have : b₁.val = b₂.val := by rw [← hbv₁, ← hbv₂, hb]
        omega
      · -- z = inner(2k), w = b₁ and w = a₂, z = inner(1) -> symmetric contradiction
        obtain ⟨_, hblk₁, _, hbu₁, _⟩ := decode (by omega) b₁.isLt hq1a hq1b hz1
        obtain ⟨_, hblk₂, _, hbu₂, _⟩ := decode (by omega) b₂.isLt hz2a hz2b hz2
        have hb : a₁.val * m + b₁.val = a₂.val * m + b₂.val := hblk₁.symm.trans hblk₂
        have : a₁.val = a₂.val := by rw [← hbu₁, ← hbu₂, hb]
        omega
    rcases hxy₂ with ⟨hx₂, hy₂⟩ | ⟨hy₂, hx₂⟩
    · exact step_decode u₁ v₁ u₂ v₂ p₁ p₂ x y huv₁' huv₂' hp₁ hp₂ hx₁ hy₁ hx₂ hy₂
    · exact absurd (step_opp u₁ v₁ u₂ v₂ p₁ p₂ x y huv₁' huv₂' hp₁ hp₂ hx₁ hy₁ hy₂ hx₂) id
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
  let toEdge (p : Fin (2 * k + 1) × ordEdges) : S.edgeSet :=
    ⟨s(vert p.2.1.1 p.2.1.2 p.1.val, vert p.2.1.1 p.2.1.2 (p.1.val + 1)), by
      rw [SimpleGraph.mem_edgeSet]
      exact (hS _ _).2 ⟨p.2.1.1, p.2.1.2, p.2.2.1, p.2.2.2, p.1.val, by omega,
        Or.inl ⟨hvert_Q _ _ _ (by omega), hvert_Q _ _ _ (by omega)⟩⟩⟩
  have eS : Fin (2 * k + 1) × ordEdges ≃ S.edgeSet :=
    Equiv.ofBijective toEdge
      ⟨by
        rintro ⟨r₁, ⟨⟨u₁, v₁⟩, hu₁v₁, ha₁⟩⟩ ⟨r₂, ⟨⟨u₂, v₂⟩, hu₂v₂, ha₂⟩⟩ h
        have hs : s(vert u₁ v₁ r₁.val, vert u₁ v₁ (r₁.val + 1)) =
            s(vert u₂ v₂ r₂.val, vert u₂ v₂ (r₂.val + 1)) := congrArg Subtype.val h
        rw [Sym2.eq_iff] at hs
        have hq₁ := hvert_Q u₁ v₁ r₁.val (by omega)
        have hq₁' := hvert_Q u₁ v₁ (r₁.val + 1) (by omega)
        have hq₂ := hvert_Q u₂ v₂ r₂.val (by omega)
        have hq₂' := hvert_Q u₂ v₂ (r₂.val + 1) (by omega)
        have hmatch : (Q u₂ v₂ r₂.val (vert u₁ v₁ r₁.val) ∧ Q u₂ v₂ (r₂.val + 1) (vert u₁ v₁ (r₁.val + 1))) ∨
            (Q u₂ v₂ r₂.val (vert u₁ v₁ (r₁.val + 1)) ∧ Q u₂ v₂ (r₂.val + 1) (vert u₁ v₁ r₁.val)) := by
          rcases hs with ⟨hL, hR⟩ | ⟨hL, hR⟩
          · exact Or.inl ⟨hL ▸ hq₂, hR ▸ hq₂'⟩
          · exact Or.inr ⟨hR ▸ hq₂, hL ▸ hq₂'⟩
        obtain ⟨rfl, rfl, hp⟩ := q_same_step hu₁v₁ hu₂v₂ (by omega) (by omega) hq₁ hq₁' hmatch
        have hr : r₁ = r₂ := Fin.ext hp
        subst hr
        rfl,
       by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeSet] at he
          obtain ⟨u, v, huv, hadj, p, hp, hxy⟩ := (hS x y).1 he
          have hp_lt : p < 2 * k + 1 := by omega
          refine ⟨(⟨p, hp_lt⟩, ⟨(u, v), huv, hadj⟩), ?_⟩
          apply Subtype.ext
          dsimp [toEdge]
          have hq_inj : ∀ (q : ℕ) (z w : Fin (m + 2 * k * (m * m))),
              Q u v q z → Q u v q w → z = w := by
            intro q z w hz hw
            apply Fin.ext
            rcases (hQ u v q z).1 hz with ⟨_, hz'⟩ | ⟨_, hz'⟩ | ⟨_, _, hz'⟩ <;>
              rcases (hQ u v q w).1 hw with ⟨_, hw'⟩ | ⟨_, hw'⟩ | ⟨_, _, hw'⟩ <;>
              omega
          rcases hxy with ⟨hx, hy⟩ | ⟨hy, hx⟩
          · rw [hq_inj p _ x (hvert_Q u v p (by omega)) hx,
                hq_inj (p + 1) _ y (hvert_Q u v (p + 1) (by omega)) hy]
          · rw [hq_inj p _ y (hvert_Q u v p (by omega)) hy,
                hq_inj (p + 1) _ x (hvert_Q u v (p + 1) (by omega)) hx, Sym2.eq_swap]⟩
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  simp only [Set.toFinset_card]
  rw [← Fintype.card_congr eS, ← Fintype.card_congr eH, Fintype.card_prod, Fintype.card_fin]

end PEqualNP.Outside.L_meta_449

theorem PEqualNP.Outside.L_meta_449 :
    ∀ (m k : ℕ) (H : SimpleGraph (Fin m)) (Q : Fin m → Fin m → ℕ → Fin (m + 2 * k * (m * m)) → Prop) (S : SimpleGraph (Fin (m + 2 * k * (m * m)))), 1 ≤ k → (∀ (u v : Fin m) (p : ℕ) (x : Fin (m + 2 * k * (m * m))), Q u v p x ↔ (p = 0 ∧ x.val = u.val) ∨ (p = 2 * k + 1 ∧ x.val = v.val) ∨ (1 ≤ p ∧ p ≤ 2 * k ∧ x.val + 1 = m + 2 * k * (u.val * m + v.val) + p)) → (∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y ↔ ∃ u v : Fin m, u < v ∧ H.Adj u v ∧ ∃ p : ℕ, p ≤ 2 * k ∧ ((Q u v p x ∧ Q u v (p + 1) y) ∨ (Q u v p y ∧ Q u v (p + 1) x))) → S.edgeSet.ncard = (2 * k + 1) * H.edgeSet.ncard :=
  PEqualNP.Outside.L_meta_449.subdiv_edges
