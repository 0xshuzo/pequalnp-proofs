import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_472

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

lemma path_count (k : ℕ) (c : ℕ → Bool)
    (h : ∀ j : ℕ, j ≤ 2 * k → c j = true ∨ c (j + 1) = true) :
    k + (if c 0 = false ∧ c (2 * k + 1) = false then 1 else 0) ≤
      ((Finset.Icc 1 (2 * k)).filter (fun j => c j = true)).card := by
  have aux : ∀ (m s : ℕ),
      (∀ i, i < m → c (s + 2 * i) = true ∨ c (s + 2 * i + 1) = true) →
      m ≤ ∑ j ∈ Finset.Ico s (s + 2 * m), (if c j = true then 1 else 0) := by
    intro m
    induction m with
    | zero => intro s _; exact Nat.zero_le _
    | succ m ih =>
      intro s h'
      have e : s + 2 * (m + 1) = (s + 2 * m + 1) + 1 := by ring
      rw [e, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
      have h1 := ih s (fun i hi => h' i (by omega))
      rcases h' m (by omega) with h2 | h2
      · rw [if_pos h2]; omega
      · rw [if_pos h2]; omega
  have hI : Finset.Icc 1 (2 * k) = Finset.Ico 1 (1 + 2 * k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [Finset.card_filter, hI]
  by_cases hends : c 0 = false ∧ c (2 * k + 1) = false
  · rw [if_pos hends]
    obtain ⟨h0, h1⟩ := hends
    cases k with
    | zero =>
      rcases h 0 (by omega) with h2 | h2
      · rw [h0] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
    | succ k =>
      have c1 : c 1 = true := by
        rcases h 0 (by omega) with h2 | h2
        · rw [h0] at h2; exact absurd h2 (by decide)
        · exact h2
      have e3 : 2 * (k + 1) + 1 = 1 + 1 + 2 * k + 1 := by ring
      rw [e3] at h1
      have c2 : c (1 + 1 + 2 * k) = true := by
        rcases h (1 + 1 + 2 * k) (by omega) with h2 | h2
        · exact h2
        · rw [h1] at h2; exact absurd h2 (by decide)
      have e : 1 + 2 * (k + 1) = (1 + 1 + 2 * k) + 1 := by ring
      rw [e, Finset.sum_Ico_succ_top (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      have hs := aux k (1 + 1) (fun i hi => h (1 + 1 + 2 * i) (by omega))
      rw [if_pos c1, if_pos c2]
      omega
  · rw [if_neg hends, Nat.add_zero]
    exact aux k 1 (fun i hi => h (1 + 2 * i) (by omega))

lemma subdiv_cover_lb {m k : ℕ} {H : SimpleGraph (Fin m)}
    {Q : Fin m → Fin m → ℕ → Fin (m + 2 * k * (m * m)) → Prop}
    {S : SimpleGraph (Fin (m + 2 * k * (m * m)))} (hk : 1 ≤ k)
    (hQ : ∀ (u v : Fin m) (p : ℕ) (x : Fin (m + 2 * k * (m * m))),
      Q u v p x ↔ (p = 0 ∧ x.val = u.val) ∨ (p = 2 * k + 1 ∧ x.val = v.val) ∨
        (1 ≤ p ∧ p ≤ 2 * k ∧ x.val + 1 = m + 2 * k * (u.val * m + v.val) + p))
    (hS : ∀ x y : Fin (m + 2 * k * (m * m)),
      S.Adj x y ↔ ∃ u v : Fin m, u < v ∧ H.Adj u v ∧ ∃ p : ℕ, p ≤ 2 * k ∧
        ((Q u v p x ∧ Q u v (p + 1) y) ∨ (Q u v p y ∧ Q u v (p + 1) x)))
    (c : ℕ) (hc : ∀ R : Finset (Fin m), (∀ u v : Fin m, H.Adj u v → u ∈ R ∨ v ∈ R) → c ≤ R.card)
    (U : Finset (Fin (m + 2 * k * (m * m))))
    (hU : ∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y → x ∈ U ∨ y ∈ U) :
    c + k * H.edgeSet.ncard ≤ U.card := by
  classical
  have hmN : m ≤ m + 2 * k * (m * m) := Nat.le_add_right _ _
  let emb : Fin m → Fin (m + 2 * k * (m * m)) := Fin.castLE hmN
  have hemb : ∀ u, (emb u).val = u.val := fun _ => rfl
  have emb_inj : Function.Injective emb := fun a b hab => Fin.ext (by simpa [emb] using congrArg Fin.val hab)
  have exQ : ∀ (u v : Fin m) (p : ℕ), p ≤ 2 * k + 1 → ∃ x : Fin (m + 2 * k * (m * m)), Q u v p x := by
    intro u v p hp
    by_cases h0 : p = 0
    · exact ⟨emb u, (hQ u v p _).mpr (Or.inl ⟨h0, hemb u⟩)⟩
    · by_cases h1 : p = 2 * k + 1
      · exact ⟨emb v, (hQ u v p _).mpr (Or.inr (Or.inl ⟨h1, hemb v⟩))⟩
      · have hilt : m + 2 * k * (u.val * m + v.val) + (p - 1) < m + 2 * k * (m * m) :=
          internal_lt u v (by omega)
        refine ⟨⟨m + 2 * k * (u.val * m + v.val) + (p - 1), hilt⟩,
          (hQ u v p _).mpr (Or.inr (Or.inr ⟨by omega, by omega, by dsimp; omega⟩))⟩
  let P := Finset.univ.filter (fun e : Fin m × Fin m => e.1 < e.2 ∧ H.Adj e.1 e.2)
  have hP : ∀ e, e ∈ P ↔ (e.1 < e.2 ∧ H.Adj e.1 e.2) := fun e => by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
  let B := P.filter (fun e => emb e.1 ∉ U ∧ emb e.2 ∉ U)
  have hB : ∀ e, e ∈ B ↔ (e ∈ P ∧ emb e.1 ∉ U ∧ emb e.2 ∉ U) := fun e => by
    simp only [B, Finset.mem_filter]
  let R0 := Finset.univ.filter (fun u : Fin m => emb u ∈ U)
  have hR0 : ∀ u, u ∈ R0 ↔ emb u ∈ U := fun u => by
    simp only [R0, Finset.mem_filter, Finset.mem_univ, true_and]
  let blk (e : Fin m × Fin m) := U.filter (fun x => ∃ p, 1 ≤ p ∧ p ≤ 2 * k ∧
    x.val + 1 = m + 2 * k * (e.1.val * m + e.2.val) + p)
  have hedge : ∀ e ∈ P, k + (if e ∈ B then 1 else 0) ≤ (blk e).card := by
    intro e he
    obtain ⟨u, v⟩ := e
    obtain ⟨huv, hadj⟩ := (hP (u, v)).mp he
    let cf : ℕ → Bool := fun p => decide (∃ x ∈ U, Q u v p x)
    have hcf : ∀ p, cf p = true ↔ ∃ x ∈ U, Q u v p x := fun p => decide_eq_true_iff
    have hpath := path_count k cf (by
      intro j hj
      obtain ⟨x, hx⟩ := exQ u v j (by omega)
      obtain ⟨y, hy⟩ := exQ u v (j + 1) (by omega)
      have hxy : S.Adj x y := (hS x y).mpr ⟨u, v, huv, hadj, j, hj, Or.inl ⟨hx, hy⟩⟩
      rcases hU x y hxy with h | h
      · exact Or.inl ((hcf j).mpr ⟨x, h, hx⟩)
      · exact Or.inr ((hcf (j + 1)).mpr ⟨y, h, hy⟩))
    have hcount : ((Finset.Icc 1 (2 * k)).filter (fun j => cf j = true)).card ≤ (blk (u, v)).card := by
      apply Finset.card_le_card_of_surjOn
        (fun x : Fin (m + 2 * k * (m * m)) => x.val + 1 - (m + 2 * k * (u.val * m + v.val)))
      intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨⟨hp1, hp2⟩, hcp⟩ := hp
      obtain ⟨x, hxU, hxQ⟩ := (hcf p).mp hcp
      rcases (hQ u v p x).mp hxQ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩
      · omega
      · omega
      · refine ⟨x, Finset.mem_coe.mpr ((Finset.mem_filter.mpr ⟨hxU, p, hp1, hp2, h⟩)), ?_⟩
        show x.val + 1 - (m + 2 * k * (u.val * m + v.val)) = p
        omega
    refine le_trans ?_ (le_trans hpath hcount)
    by_cases hbad : (u, v) ∈ B
    · obtain ⟨_, hbu, hbv⟩ := (hB (u, v)).mp hbad
      have hc0 : cf 0 = false := by
        apply Bool.eq_false_iff.mpr; intro h
        obtain ⟨x, hxU, hxQ⟩ := (hcf 0).mp h
        rcases (hQ u v 0 x).mp hxQ with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _, _⟩
        · have hx : x = emb u := Fin.ext (h.trans (hemb u).symm); rw [hx] at hxU; exact hbu hxU
        · omega
        · omega
      have hc1 : cf (2 * k + 1) = false := by
        apply Bool.eq_false_iff.mpr; intro h
        obtain ⟨x, hxU, hxQ⟩ := (hcf (2 * k + 1)).mp h
        rcases (hQ u v (2 * k + 1) x).mp hxQ with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h, _⟩
        · omega
        · have hx : x = emb v := Fin.ext (h.trans (hemb v).symm); rw [hx] at hxU; exact hbv hxU
        · omega
      rw [if_pos hbad, if_pos ⟨hc0, hc1⟩]
    · rw [if_neg hbad]; exact Nat.add_le_add_left (Nat.zero_le _) k
  have hdisj : (P : Set (Fin m × Fin m)).PairwiseDisjoint blk := by
    intro e _ e' _ hne
    refine Finset.disjoint_left.mpr (fun x hx hx' => hne ?_)
    obtain ⟨_, p, hp1, hp2, hp⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, p', hp1', hp2', hp'⟩ := Finset.mem_filter.mp hx'
    have hblk_eq : 2 * k * (e.1.val * m + e.2.val) + (p - 1) =
        2 * k * (e'.1.val * m + e'.2.val) + (p' - 1) := by omega
    obtain ⟨ha, _⟩ := mul_add_inj (by omega : p - 1 < 2 * k) (by omega : p' - 1 < 2 * k) hblk_eq
    have hcm1 : e.1.val * m = m * e.1.val := Nat.mul_comm _ _
    have hcm2 : e'.1.val * m = m * e'.1.val := Nat.mul_comm _ _
    have hpair_eq : m * e.1.val + e.2.val = m * e'.1.val + e'.2.val := by omega
    obtain ⟨h1, h2⟩ := mul_add_inj e.2.isLt e'.2.isLt hpair_eq
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hsum1 : ∑ e ∈ P, (k + (if e ∈ B then 1 else 0)) ≤ ∑ e ∈ P, (blk e).card :=
    Finset.sum_le_sum hedge
  have hsum2 : ∑ e ∈ P, (k + (if e ∈ B then 1 else 0)) = P.card * k + B.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole]
    have hf : P.filter (fun e => e ∈ B) = B := by
      ext e; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨((hB e).mp h).1, h⟩⟩
    rw [hf]; rfl
  have hsum3 : (P.biUnion blk).card = ∑ e ∈ P, (blk e).card := Finset.card_biUnion hdisj
  have hU1 : (P.biUnion blk ∪ R0.image emb).card ≤ U.card := by
    apply Finset.card_le_card; intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨e, _, hxe⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_filter.mp hxe).1
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h; exact (hR0 u).mp hu
  have hU2 : (P.biUnion blk ∪ R0.image emb).card = (P.biUnion blk).card + R0.card := by
    have hinter : P.biUnion blk ∩ R0.image emb = ∅ := by
      apply Finset.eq_empty_of_forall_notMem; intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
      obtain ⟨e, _, hxe⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨_, p, hp1, _, hp⟩ := Finset.mem_filter.mp hxe
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
      have h3 := hemb u; have h4 := u.isLt; omega
    have h5 := Finset.card_union_add_card_inter (P.biUnion blk) (R0.image emb)
    rw [hinter, Finset.card_empty, Nat.add_zero, Finset.card_image_of_injective _ emb_inj] at h5
    exact h5
  have hcov : c ≤ (R0 ∪ B.image Prod.fst).card := by
    apply hc; intro a b hab
    have side : ∀ a b : Fin m, a < b → H.Adj a b →
        a ∈ R0 ∪ B.image Prod.fst ∨ b ∈ R0 ∪ B.image Prod.fst := by
      intro a b hlt hadj
      by_cases ha : emb a ∈ U
      · exact Or.inl (Finset.mem_union_left _ ((hR0 a).mpr ha))
      · by_cases hb : emb b ∈ U
        · exact Or.inr (Finset.mem_union_left _ ((hR0 b).mpr hb))
        · have hmem : (a, b) ∈ B := (hB (a, b)).mpr ⟨(hP (a, b)).mpr ⟨hlt, hadj⟩, ha, hb⟩
          exact Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), hmem, rfl⟩))
    rcases lt_trichotomy a b with h | h | h
    · exact side a b h hab
    · exact absurd h hab.ne
    · exact (side b a h hab.symm).symm
  have hRcard : (R0 ∪ B.image Prod.fst).card ≤ R0.card + B.card :=
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_image_le _)
  have hE : H.edgeSet.ncard ≤ P.card := by
    have hsub : H.edgeSet ⊆ ((P.image (fun e : Fin m × Fin m => s(e.1, e.2)) :
        Finset (Sym2 (Fin m))) : Set (Sym2 (Fin m))) := by
      intro e; induction e using Sym2.ind with
      | _ a b =>
        intro hab; rw [SimpleGraph.mem_edgeSet] at hab; rw [Finset.mem_coe, Finset.mem_image]
        rcases lt_trichotomy a b with h | h | h
        · exact ⟨(a, b), (hP _).mpr ⟨h, hab⟩, rfl⟩
        · exact absurd h hab.ne
        · exact ⟨(b, a), (hP _).mpr ⟨h, hab.symm⟩, Sym2.eq_swap⟩
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    exact le_trans h1 Finset.card_image_le
  have hmul : k * H.edgeSet.ncard ≤ P.card * k := by
    rw [Nat.mul_comm P.card k]; exact Nat.mul_le_mul_left k hE
  omega

-- Also reuse self-contained lift_card and lift_cover helpers!
lemma lift_card {m k : ℕ} {H : SimpleGraph (Fin m)}
    {T : Finset (Fin m)} {T' : Finset (Fin (m + 2 * k * (m * m)))}
    (hT' : ∀ x : Fin (m + 2 * k * (m * m)), x ∈ T' ↔ (∃ u ∈ T, x.val = u.val) ∨
      ∃ u v : Fin m, ∃ i : ℕ, i < 2 * k ∧ u < v ∧ H.Adj u v ∧
        x.val = m + 2 * k * (u.val * m + v.val) + i ∧ (i % 2 = 1 ↔ u ∈ T)) :
    T'.card = T.card + k * H.edgeSet.ncard := by
  classical
  let hubs := T'.filter (fun x : Fin (m + 2 * k * (m * m)) => x.val < m)
  let inner := T'.filter (fun x : Fin (m + 2 * k * (m * m)) => m ≤ x.val)
  have hsplit : T'.card = hubs.card + inner.card := by
    have hu : hubs ∪ inner = T' := by
      ext x; simp only [hubs, inner, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; by_cases hm : x.val < m <;> [exact Or.inl ⟨hx, hm⟩; exact Or.inr ⟨hx, by omega⟩]
    have hd : hubs ∩ inner = ∅ := by
      ext x; simp only [hubs, inner, Finset.mem_inter, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ _; omega
    have hsum := Finset.card_union_add_card_inter hubs inner
    rw [hu, hd, Finset.card_empty, Nat.add_zero] at hsum; exact hsum
  let emb : Fin m → Fin (m + 2 * k * (m * m)) := Fin.castLE (Nat.le_add_right m _)
  have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have hhub_eq : hubs = T.image emb := by
    ext x; simp only [hubs, Finset.mem_filter, Finset.mem_image, hT']
    constructor
    · rintro ⟨⟨u, hu, hxu⟩ | ⟨u, v, i, hi, huv, hadj, hxval, _⟩, hlt⟩
      · exact ⟨u, hu, Fin.ext hxu.symm⟩
      · omega
    · rintro ⟨u, hu, rfl⟩; exact ⟨Or.inl ⟨u, hu, rfl⟩, u.isLt⟩
  have hhub_card : hubs.card = T.card := by rw [hhub_eq, Finset.card_image_of_injective _ hemb_inj]
  let ordEdges := {p : Fin m × Fin m // p.1 < p.2 ∧ H.Adj p.1 p.2}
  have eH : ordEdges ≃ H.edgeSet :=
    Equiv.ofBijective
      (fun p => ⟨s(p.1.1, p.1.2), by simpa [SimpleGraph.mem_edgeSet] using p.2.2⟩)
      ⟨by
        rintro ⟨⟨u₁, v₁⟩, hlt₁, _⟩ ⟨⟨u₂, v₂⟩, hlt₂, _⟩ h
        have hs : s(u₁, v₁) = s(u₂, v₂) := congrArg Subtype.val h; rw [Sym2.eq_iff] at hs
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)],
       by
        rintro ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at he
          rcases lt_or_gt_of_ne (H.ne_of_adj he) with hab | hba
          · exact ⟨⟨(a, b), hab, he⟩, rfl⟩
          · exact ⟨⟨(b, a), hba, he.symm⟩, Subtype.ext Sym2.eq_swap⟩⟩
  let toInner (p : Fin k × ordEdges) : inner :=
    let i := 2 * p.1.val + (if p.2.1.1 ∈ T then 1 else 0)
    have hi : i < 2 * k := by have hr := p.1.isLt; dsimp [i]; split_ifs <;> omega
    ⟨⟨m + 2 * k * (p.2.1.1.val * m + p.2.1.2.val) + i, internal_lt p.2.1.1 p.2.1.2 hi⟩, by
      simp only [inner, Finset.mem_filter, hT']
      refine ⟨Or.inr ⟨p.2.1.1, p.2.1.2, i, hi, p.2.2.1, p.2.2.2, rfl, ?_⟩, by omega⟩
      dsimp [i]; split_ifs with h <;> simp [h] <;> omega⟩
  have eI : Fin k × ordEdges ≃ inner :=
    Equiv.ofBijective toInner
      ⟨by
        rintro ⟨r₁, ⟨⟨u₁, v₁⟩, hu₁v₁, ha₁⟩⟩ ⟨r₂, ⟨⟨u₂, v₂⟩, hu₂v₂, ha₂⟩⟩ h
        have hx : (toInner (r₁, ⟨(u₁, v₁), hu₁v₁, ha₁⟩)).1.val = (toInner (r₂, ⟨(u₂, v₂), hu₂v₂, ha₂⟩)).1.val :=
          congrArg (fun z : inner => z.1.val) h
        dsimp [toInner] at hx
        have hi₁ : 2 * r₁.val + (if u₁ ∈ T then 1 else 0) < 2 * k := by have := r₁.isLt; split_ifs <;> omega
        have hi₂ : 2 * r₂.val + (if u₂ ∈ T then 1 else 0) < 2 * k := by have := r₂.isLt; split_ifs <;> omega
        have hblk_eq : 2 * k * (u₁.val * m + v₁.val) + (2 * r₁.val + (if u₁ ∈ T then 1 else 0)) =
            2 * k * (u₂.val * m + v₂.val) + (2 * r₂.val + (if u₂ ∈ T then 1 else 0)) := by omega
        obtain ⟨hblk, hi⟩ := mul_add_inj hi₁ hi₂ hblk_eq
        have hpair : m * u₁.val + v₁.val = m * u₂.val + v₂.val := by
          have hcm₁ := Nat.mul_comm u₁.val m; have hcm₂ := Nat.mul_comm u₂.val m; omega
        obtain ⟨hu, hv⟩ := mul_add_inj v₁.isLt v₂.isLt hpair
        have hu' : u₁ = u₂ := Fin.ext hu; have hv' : v₁ = v₂ := Fin.ext hv; subst hu' hv'
        have hr' : r₁ = r₂ := Fin.ext (by split_ifs at hi <;> omega); subst hr'; rfl,
       by
        rintro ⟨x, hx⟩; simp only [inner, Finset.mem_filter, hT'] at hx
        rcases hx with ⟨⟨u, hu, hxu⟩ | ⟨u, v, i, hi, huv, hadj, hxval, hpar⟩, hmx⟩
        · have := u.isLt; omega
        · refine ⟨(⟨i / 2, by omega⟩, ⟨(u, v), huv, hadj⟩), ?_⟩
          apply Subtype.ext; apply Fin.ext; dsimp [toInner]
          have hmod : 2 * (i / 2) + (if u ∈ T then 1 else 0) = i := by
            by_cases huT : u ∈ T
            · have hp1 := hpar.2 huT; simp [huT]; omega
            · have hp0 : i % 2 ≠ 1 := fun hc => huT (hpar.1 hc); simp [huT]; omega
          omega⟩
  have hinner_card : inner.card = k * H.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    have hc1 := Fintype.card_congr eI; have hc2 := Fintype.card_congr eH
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hc1
    rw [← hc1, hc2]
  omega

lemma lift_cover {m k : ℕ} {H : SimpleGraph (Fin m)}
    {Q : Fin m → Fin m → ℕ → Fin (m + 2 * k * (m * m)) → Prop}
    {S : SimpleGraph (Fin (m + 2 * k * (m * m)))} (hk : 1 ≤ k)
    (hQ : ∀ (u v : Fin m) (p : ℕ) (x : Fin (m + 2 * k * (m * m))),
      Q u v p x ↔ (p = 0 ∧ x.val = u.val) ∨ (p = 2 * k + 1 ∧ x.val = v.val) ∨
        (1 ≤ p ∧ p ≤ 2 * k ∧ x.val + 1 = m + 2 * k * (u.val * m + v.val) + p))
    (hS : ∀ x y : Fin (m + 2 * k * (m * m)),
      S.Adj x y ↔ ∃ u v : Fin m, u < v ∧ H.Adj u v ∧ ∃ p : ℕ, p ≤ 2 * k ∧
        ((Q u v p x ∧ Q u v (p + 1) y) ∨ (Q u v p y ∧ Q u v (p + 1) x)))
    {R : Finset (Fin m)} {R' : Finset (Fin (m + 2 * k * (m * m)))}
    (hcover : ∀ u v : Fin m, H.Adj u v → u ∈ R ∨ v ∈ R)
    (hR' : ∀ x : Fin (m + 2 * k * (m * m)), x ∈ R' ↔ (∃ u ∈ R, x.val = u.val) ∨
      ∃ u v : Fin m, ∃ i : ℕ, i < 2 * k ∧ u < v ∧ H.Adj u v ∧
        x.val = m + 2 * k * (u.val * m + v.val) + i ∧ (i % 2 = 1 ↔ u ∈ R)) :
    ∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y → x ∈ R' ∨ y ∈ R' := by
  have half : ∀ {u v : Fin m} {p : ℕ} {a b : Fin (m + 2 * k * (m * m))},
      u < v → H.Adj u v → p ≤ 2 * k → Q u v p a → Q u v (p + 1) b → a ∈ R' ∨ b ∈ R' := by
    intro u v p a b huv hadj hp ha hb
    by_cases hp0 : p = 0
    · subst hp0
      rcases (hQ u v 0 a).1 ha with ⟨_, ha_val⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
      · by_cases hu : u ∈ R
        · exact Or.inl ((hR' a).2 (Or.inl ⟨u, hu, ha_val⟩))
        · rcases (hQ u v 1 b).1 hb with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, _, hb_val⟩ <;> try omega
          refine Or.inr ((hR' b).2 (Or.inr ⟨u, v, 0, by omega, huv, hadj, by omega, by simp [hu]⟩))
      · omega
      · omega
    · by_cases hptop : p = 2 * k
      · subst hptop
        rcases (hQ u v (2 * k) a).1 ha with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, _, ha_val⟩ <;> try omega
        rcases (hQ u v (2 * k + 1) b).1 hb with ⟨hbad, _⟩ | ⟨_, hb_val⟩ | ⟨_, hbad, _⟩ <;> try omega
        rcases hcover u v hadj with hu | hv
        · refine Or.inl ((hR' a).2 (Or.inr ⟨u, v, 2 * k - 1, by omega, huv, hadj, by omega, ?_⟩))
          have hodd : (2 * k - 1) % 2 = 1 := by omega
          simp [hodd, hu]
        · exact Or.inr ((hR' b).2 (Or.inl ⟨v, hv, hb_val⟩))
      · rcases (hQ u v p a).1 ha with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, _, ha_val⟩ <;> try omega
        rcases (hQ u v (p + 1) b).1 hb with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, _, hb_val⟩ <;> try omega
        by_cases hu : u ∈ R
        · by_cases hpodd : p % 2 = 1
          · refine Or.inr ((hR' b).2 (Or.inr ⟨u, v, p, by omega, huv, hadj, by omega, ?_⟩))
            simp [hpodd, hu]
          · refine Or.inl ((hR' a).2 (Or.inr ⟨u, v, p - 1, by omega, huv, hadj, by omega, ?_⟩))
            have hprev : (p - 1) % 2 = 1 := by omega
            simp [hprev, hu]
        · by_cases hpodd : p % 2 = 1
          · refine Or.inl ((hR' a).2 (Or.inr ⟨u, v, p - 1, by omega, huv, hadj, by omega, ?_⟩))
            have hprev : (p - 1) % 2 ≠ 1 := by omega
            simp [hprev, hu]
          · refine Or.inr ((hR' b).2 (Or.inr ⟨u, v, p, by omega, huv, hadj, by omega, ?_⟩))
            simp [hpodd, hu]
  intro x y hxy
  obtain ⟨u, v, huv, hadj, p, hp, h⟩ := (hS x y).1 hxy
  rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> [exact half huv hadj hp hx hy; exact (half huv hadj hp hy hx).symm]

theorem main_thm :
    ∀ (m k : ℕ) (H : SimpleGraph (Fin m)) (Q : Fin m → Fin m → ℕ → Fin (m + 2 * k * (m * m)) → Prop) (S : SimpleGraph (Fin (m + 2 * k * (m * m)))), 1 ≤ k → (∀ (u v : Fin m) (p : ℕ) (x : Fin (m + 2 * k * (m * m))), Q u v p x ↔ (p = 0 ∧ x.val = u.val) ∨ (p = 2 * k + 1 ∧ x.val = v.val) ∨ (1 ≤ p ∧ p ≤ 2 * k ∧ x.val + 1 = m + 2 * k * (u.val * m + v.val) + p)) → (∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y ↔ ∃ u v : Fin m, u < v ∧ H.Adj u v ∧ ∃ p : ℕ, p ≤ 2 * k ∧ ((Q u v p x ∧ Q u v (p + 1) y) ∨ (Q u v p y ∧ Q u v (p + 1) x))) → ∀ (T : Finset (Fin m)) (T' : Finset (Fin (m + 2 * k * (m * m)))), (∀ u v : Fin m, H.Adj u v → u ∈ T ∨ v ∈ T) → (∀ x : Fin (m + 2 * k * (m * m)), x ∈ T' ↔ (∃ u ∈ T, x.val = u.val) ∨ ∃ u v : Fin m, ∃ i : ℕ, i < 2 * k ∧ u < v ∧ H.Adj u v ∧ x.val = m + 2 * k * (u.val * m + v.val) + i ∧ (i % 2 = 1 ↔ u ∈ T)) → (∀ R : Finset (Fin m), (∀ u v : Fin m, H.Adj u v → u ∈ R ∨ v ∈ R) → T.card ≤ R.card + 1) → (∀ U : Finset (Fin (m + 2 * k * (m * m))), (∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y → x ∈ U ∨ y ∈ U) → T'.card ≤ U.card + 1) ∧ ((∀ U : Finset (Fin (m + 2 * k * (m * m))), (∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y → x ∈ U ∨ y ∈ U) → T'.card ≤ U.card) ↔ (∀ R : Finset (Fin m), (∀ u v : Fin m, H.Adj u v → u ∈ R ∨ v ∈ R) → T.card ≤ R.card)) := by
  classical
  intro m k H Q S hk hQ hS T T' _ hT' hnear
  have hTcard : T'.card = T.card + k * H.edgeSet.ncard := lift_card hT'
  constructor
  · intro U hU
    have hnear' : ∀ R : Finset (Fin m), (∀ u v : Fin m, H.Adj u v → u ∈ R ∨ v ∈ R) → T.card - 1 ≤ R.card := by
      intro R hR
      have := hnear R hR
      omega
    have hlb := subdiv_cover_lb hk hQ hS (T.card - 1) hnear' U hU
    omega
  · constructor
    · intro hmin R hR
      let R' : Finset (Fin (m + 2 * k * (m * m))) := Finset.univ.filter (fun x =>
        (∃ u ∈ R, x.val = u.val) ∨
          ∃ u v : Fin m, ∃ i : ℕ, i < 2 * k ∧ u < v ∧ H.Adj u v ∧
            x.val = m + 2 * k * (u.val * m + v.val) + i ∧ (i % 2 = 1 ↔ u ∈ R))
      have hR'_spec : ∀ x : Fin (m + 2 * k * (m * m)), x ∈ R' ↔ (∃ u ∈ R, x.val = u.val) ∨
          ∃ u v : Fin m, ∃ i : ℕ, i < 2 * k ∧ u < v ∧ H.Adj u v ∧
            x.val = m + 2 * k * (u.val * m + v.val) + i ∧ (i % 2 = 1 ↔ u ∈ R) := fun x => by
        simp only [R', Finset.mem_filter, Finset.mem_univ, true_and]
      have hR'cov := lift_cover hk hQ hS hR hR'_spec
      have hle := hmin R' hR'cov
      have hR'card : R'.card = R.card + k * H.edgeSet.ncard := lift_card hR'_spec
      omega
    · intro hmin U hU
      have hlb := subdiv_cover_lb hk hQ hS T.card hmin U hU
      omega

end PEqualNP.Outside.L_meta_472

theorem PEqualNP.Outside.L_meta_472 :
    ∀ (m k : ℕ) (H : SimpleGraph (Fin m)) (Q : Fin m → Fin m → ℕ → Fin (m + 2 * k * (m * m)) → Prop) (S : SimpleGraph (Fin (m + 2 * k * (m * m)))), 1 ≤ k → (∀ (u v : Fin m) (p : ℕ) (x : Fin (m + 2 * k * (m * m))), Q u v p x ↔ (p = 0 ∧ x.val = u.val) ∨ (p = 2 * k + 1 ∧ x.val = v.val) ∨ (1 ≤ p ∧ p ≤ 2 * k ∧ x.val + 1 = m + 2 * k * (u.val * m + v.val) + p)) → (∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y ↔ ∃ u v : Fin m, u < v ∧ H.Adj u v ∧ ∃ p : ℕ, p ≤ 2 * k ∧ ((Q u v p x ∧ Q u v (p + 1) y) ∨ (Q u v p y ∧ Q u v (p + 1) x))) → ∀ (T : Finset (Fin m)) (T' : Finset (Fin (m + 2 * k * (m * m)))), (∀ u v : Fin m, H.Adj u v → u ∈ T ∨ v ∈ T) → (∀ x : Fin (m + 2 * k * (m * m)), x ∈ T' ↔ (∃ u ∈ T, x.val = u.val) ∨ ∃ u v : Fin m, ∃ i : ℕ, i < 2 * k ∧ u < v ∧ H.Adj u v ∧ x.val = m + 2 * k * (u.val * m + v.val) + i ∧ (i % 2 = 1 ↔ u ∈ T)) → (∀ R : Finset (Fin m), (∀ u v : Fin m, H.Adj u v → u ∈ R ∨ v ∈ R) → T.card ≤ R.card + 1) → (∀ U : Finset (Fin (m + 2 * k * (m * m))), (∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y → x ∈ U ∨ y ∈ U) → T'.card ≤ U.card + 1) ∧ ((∀ U : Finset (Fin (m + 2 * k * (m * m))), (∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y → x ∈ U ∨ y ∈ U) → T'.card ≤ U.card) ↔ (∀ R : Finset (Fin m), (∀ u v : Fin m, H.Adj u v → u ∈ R ∨ v ∈ R) → T.card ≤ R.card)) :=
  PEqualNP.Outside.L_meta_472.main_thm
