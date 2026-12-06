import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_835

variable {n k : ℕ}

def graph (b : ℕ) (L : Fin n → Fin k) (s : Fin n → Bool) (x : Fin k → Bool) :
    Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 2).filter fun e =>
    ∀ u ∈ e, ∀ v ∈ e, u ≠ v → L u ≠ L v ∧
      ((L u).val + 1 = (L v).val → (L v).val ≤ b →
        xor (s u) (x (L u)) = xor (s v) (x (L v)))

theorem characterize (b : ℕ) (bk : b < k) (L : Fin n → Fin k) (s : Fin n → Bool)
    (ends : ∀ v, (L v).val = 0 ∨ (L v).val = b → s v = false)
    (base : ∀ i, ∃ v, L v = i ∧ s v = false)
    (extra : ∀ i : Fin k, 0 < i.val → i.val < b → ∃ v, L v = i ∧ s v = true)
    (x : Fin k → Bool) :
    (∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      S.powersetCard 2 ⊆ graph b L s x) ↔ x ⟨0, by omega⟩ = x ⟨b, bk⟩ := by
  classical
  constructor
  · rintro ⟨S, hS, hG⟩
    have pair {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :=
      (Finset.mem_filter.mp (hG (show {u,v} ∈ S.powersetCard 2 from
        Finset.mem_powersetCard.mpr ⟨by simp [Finset.insert_subset_iff, hu, hv], by simp [hne]⟩))).2
        u (by simp) v (by simp) hne
    have inj : Set.InjOn L ↑S := by
      intro u hu v hv eq
      by_contra h
      exact (pair hu hv h).1 eq
    have allL : S.image L = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_image_of_injOn inj, (Finset.mem_powersetCard.mp hS).2, Fintype.card_fin])
    have sur (i : Fin k) : ∃ v ∈ S, L v = i := Finset.mem_image.mp (allL ▸ Finset.mem_univ i)
    choose f hf hl using sur
    have path (j : ℕ) (hj : j ≤ b) :
        xor (s (f ⟨j, by omega⟩)) (x ⟨j, by omega⟩) = x ⟨0, by omega⟩ := by
      induction j with
      | zero => simp [ends (f ⟨0, by omega⟩) (Or.inl (by rw [hl]))]
      | succ j ih =>
        let i : Fin k := ⟨j, by omega⟩
        let z : Fin k := ⟨j+1, by omega⟩
        have hne : f i ≠ f z := by
          intro h
          have hh := congrArg L h
          rw [hl, hl] at hh
          have := congrArg Fin.val hh
          dsimp [i,z] at this
          omega
        have h := (pair (hf i) (hf z) hne).2
        rw [hl, hl] at h
        exact (h rfl hj).symm.trans (ih (by omega))
    have h := path b le_rfl
    simpa [ends (f ⟨b,bk⟩) (Or.inr (by rw [hl]))] using h.symm
  · intro hx
    let z : Fin k := ⟨0, by omega⟩
    have choices (i : Fin k) : ∃ v, L v = i ∧
        (i.val ≤ b → xor (s v) (x i) = x z) := by
      by_cases hi : i.val ≤ b
      · by_cases he : x i = x z
        · obtain ⟨v, hv, hs⟩ := base i
          exact ⟨v, hv, by simp [hs, he]⟩
        · have h0 : 0 < i.val := by
            by_contra! h
            exact he (congrArg x (Fin.ext (by dsimp [z]; omega)))
          have hb : i.val < b := by
            by_contra! h
            exact he ((congrArg x (show i = ⟨b,bk⟩ from Fin.ext (show i.val = b by omega))).trans hx.symm)
          obtain ⟨v, hv, hs⟩ := extra i h0 hb
          exact ⟨v, hv, by cases h1 : x i <;> cases h2 : x z <;> simp_all⟩
      · obtain ⟨v, hv, _⟩ := base i
        exact ⟨v, hv, by simp [hi]⟩
    choose f hl hs using choices
    have inj : Function.Injective f := Function.LeftInverse.injective hl
    refine ⟨Finset.univ.image f, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by simp [Finset.card_image_of_injective _ inj]⟩, ?_⟩
    intro e he
    obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp he
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card⟩, ?_⟩
    intro u hu v hv ne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (sub hu)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (sub hv)
    rw [hl, hl]
    exact ⟨fun eq => ne (congrArg f eq), fun adj hj => (hs i (by omega)).trans (hs j hj).symm⟩

def flip (q : ℕ) (x : Fin k → Bool) (i : Fin k) : Bool :=
  if q < i.val then !(x i) else x i

theorem flip_twice (q : ℕ) (x : Fin k → Bool) : flip q (flip q x) = x := by
  funext i
  by_cases h : q < i.val <;> simp [flip,h]

theorem stable (b q : ℕ) (L : Fin n → Fin k) (s : Fin n → Bool) (x : Fin k → Bool)
    (e : Finset (Fin n)) (miss : e.sup (fun v => (L v).val) ≠ q+1) :
    e ∈ graph b L s x ↔ e ∈ graph b L s (flip q x) := by
  have forward (y : Fin k → Bool) (h : e ∈ graph b L s y) : e ∈ graph b L s (flip q y) := by
    obtain ⟨hc, hp⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨hc, ?_⟩
    intro u hu v hv ne
    obtain ⟨diff, step⟩ := hp u hu v hv ne
    refine ⟨diff, ?_⟩
    intro adj hb
    have ep : {u,v} = e := Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,hu,hv])
      (by rw [(Finset.mem_powersetCard.mp hc).2]; simp [ne])
    have nq : (L v).val ≠ q+1 := by
      rw [← ep, Finset.sup_insert, Finset.sup_singleton, sup_eq_right.mpr (by omega)] at miss
      exact miss
    have hstep := step adj hb
    by_cases hq : q < (L u).val
    · have hvq : q < (L v).val := by omega
      simp [flip, hq, hvq, hstep]
    · have hvq : ¬ q < (L v).val := by omega
      simpa [flip, hq, hvq] using hstep
  exact ⟨forward x, fun h => flip_twice q x ▸ forward (flip q x) h⟩

end PEqualNP.Outside.L_clb_835

open PEqualNP.Outside.L_clb_835

theorem PEqualNP.Outside.L_clb_835 : (∀ (b k n : ℕ), 1 ≤ b → b + 2 ≤ k → 3 * b + k ≤ n →
  ∀ (t : ℕ) (wires : Fin t → Finset (Finset (Fin n))) (score : Fin t → Finset (Finset (Fin n)) → ℝ),
    (∀ (a : Fin t) (G H : Finset (Finset (Fin n))), (∀ e ∈ wires a, e ∈ G ↔ e ∈ H) → score a G = score a H) →
    (∀ G : Finset (Finset (Fin n)), G ⊆ (Finset.univ : Finset (Fin n)).powersetCard 2 →
      (0 < Finset.univ.sum (fun a : Fin t => score a G) ↔
        ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, S.powersetCard 2 ⊆ G)) →
    ∃ a : Fin t, b ≤ (wires a).card) := by
  classical
  intro b k n hb hk hn t wires score loc spec
  let z : Fin k := ⟨0, by omega⟩
  let d : Fin k := ⟨b, by omega⟩
  let L (v : Fin n) : Fin k :=
    if h : v.val < k then ⟨v.val,h⟩ else if h : v.val-k < k then ⟨v.val-k,h⟩ else z
  let s (v : Fin n) := decide (k ≤ v.val ∧ 0 < (L v).val ∧ (L v).val < b)
  let G := graph b L s
  have ends (v) (h : (L v).val = 0 ∨ (L v).val = b) : s v = false := by
    rcases h with h | h <;> simp [s, h]
  have base (i : Fin k) : ∃ v, L v = i ∧ s v = false := by
    refine ⟨⟨i.val, by omega⟩, ?_, ?_⟩
    · simp [L,i.isLt]
    · simp [s, Nat.not_le_of_lt i.isLt]
  have extra (i : Fin k) (h0 : 0 < i.val) (hi : i.val < b) : ∃ v, L v = i ∧ s v = true := by
    let v : Fin n := ⟨k+i.val, by omega⟩
    have hv : L v = i := by simp [L,v,Nat.not_lt_of_ge (Nat.le_add_right k i.val),i.isLt]
    exact ⟨v, hv, by simp [s,hv,v,h0,hi]⟩
  let total (x : Fin k → Bool) := ∑ a, score a (G x)
  have sign (x) : 0 < total x ↔ x z = x d := (spec (G x) (Finset.filter_subset _ _)).trans
    (characterize b (by omega) L s ends base extra x)
  let w (x : Fin k → Bool) : ℝ := if x z = x d then 1 else -1
  have pos : 0 < ∑ x, w x * total x := by
    apply Finset.sum_pos'
    · intro x _
      by_cases h : x z = x d
      · simpa [w,h] using ((sign x).2 h).le
      · simpa [w,h] using le_of_not_gt (fun ht => h ((sign x).1 ht))
    · refine ⟨fun _ => false, Finset.mem_univ _, ?_⟩
      simpa [w] using (sign (fun _ => false)).2 rfl
  by_contra! small
  have cancel (a : Fin t) : ∑ x, w x * score a (G x) = 0 := by
    let tag (e : Finset (Fin n)) := e.sup (fun v => (L v).val) - 1
    have missing : ∃ q < b, q ∉ (wires a).image tag := by
      by_contra! full
      have h := Finset.card_le_card (Finset.range_subset.mpr full)
      rw [Finset.card_range] at h
      exact (small a).not_ge (h.trans Finset.card_image_le)
    obtain ⟨q,hq,miss⟩ := missing
    have same (x) : score a (G x) = score a (G (flip q x)) := by
      apply loc
      intro e he
      apply stable
      intro eq
      apply miss
      exact Finset.mem_image.mpr ⟨e,he,by simp [tag,eq]⟩
    have wd (x : Fin k → Bool) : flip q x d = !(x d) := by simp [L_clb_835.flip,d,hq]
    have wz (x : Fin k → Bool) : flip q x z = x z := by simp [L_clb_835.flip,z]
    have neg (x : Fin k → Bool) : w (flip q x) = -w x := by
      unfold w
      rw [wd,wz]
      cases x z <;> cases x d <;> norm_num
    apply Finset.sum_involution (fun x _ => flip q x)
    · intro x _
      rw [neg, ← same]
      ring
    · intro x _ _ eq
      have h := congrFun eq d
      rw [wd] at h
      cases hd : x d <;> simp [hd] at h
    · exact fun _ _ => Finset.mem_univ _
    · exact fun x _ => flip_twice q x
  simp only [total, Finset.mul_sum] at pos
  rw [Finset.sum_comm] at pos
  simp [cancel] at pos
