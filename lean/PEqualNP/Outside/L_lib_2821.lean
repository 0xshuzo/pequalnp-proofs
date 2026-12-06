import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2821_aux

open symmDiff

private def ways (a : ℕ) (z : ℤ) : ℕ :=
  if z < 0 then 0 else Nat.choose a z.toNat

private theorem ways_sym (a : ℕ) (z : ℤ) : ways a ((a : ℤ) - z) = ways a z := by
  by_cases hl : z < 0
  · have hh : ¬ ((a : ℤ) - z < 0) := by omega
    have ht : a < ((a : ℤ) - z).toNat := by omega
    simp [ways, hl, hh, Nat.choose_eq_zero_of_lt ht]
  by_cases hh : (a : ℤ) < z
  · have ht : a < z.toNat := by omega
    simp [ways, hl, show (a : ℤ) - z < 0 by omega, Nat.choose_eq_zero_of_lt ht]
  · have ht : z.toNat ≤ a := by omega
    have hr : ((a : ℤ) - z).toNat = a - z.toNat := by omega
    simp [ways, hl, show ¬ ((a : ℤ) - z < 0) by omega, hr, Nat.choose_symm ht]

private theorem choose_mono_left {a l r : ℕ} (h : l ≤ r) (hr : r ≤ a / 2) :
    Nat.choose a l ≤ Nat.choose a r := by
  induction r, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem ways_mono_left (a : ℕ) (x y : ℤ) (h : x ≤ y) (hy : 2 * y ≤ a) :
    ways a x ≤ ways a y := by
  by_cases hx : x < 0
  · simp [ways, hx]
  · simp only [ways, ite_eq_right hx, ite_eq_right (show ¬ y < 0 by omega)]
    exact choose_mono_left (by omega) (by omega)

private theorem ways_by_min (a : ℕ) (x : ℤ) :
    ways a (min x ((a : ℤ) - x)) = ways a x := by
  rcases le_total x ((a : ℤ) - x) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, ways_sym]

private theorem ways_compare (a : ℕ) (x y : ℤ)
    (h : min x ((a : ℤ) - x) ≤ min y ((a : ℤ) - y)) : ways a x ≤ ways a y := by
  rw [← ways_by_min a x, ← ways_by_min a y]
  apply ways_mono_left a _ _ h
  have h₁ := min_le_left y ((a : ℤ) - y)
  have h₂ := min_le_right y ((a : ℤ) - y)
  omega

private theorem ways_bound (a : ℕ) (z : ℤ) : ways a z ≤ Nat.choose a (a / 2) := by
  unfold ways
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.choose_le_middle _ _

private theorem level_window (a q : ℕ) (z₀ : ℤ) (h₀ : q < ways a z₀) :
    ∃ l : ℕ, l ≤ a / 2 ∧ ∀ z : ℤ,
      q < ways a z ↔ (l : ℤ) ≤ z ∧ z ≤ (a : ℤ) - l := by
  let F := (Finset.range (a / 2 + 1)).filter fun l => q < Nat.choose a l
  have hF : F.Nonempty := ⟨a / 2, by
    simp [F, h₀.trans_le (ways_bound a z₀)]⟩
  let l := F.min' hF
  have hl := Finset.mem_filter.mp (F.min'_mem hF)
  have hl' : l ≤ a / 2 := by have := Finset.mem_range.mp hl.1; omega
  refine ⟨l, hl', fun z => ?_⟩
  let t := min z ((a : ℤ) - z)
  have h₁ : t ≤ z := min_le_left _ _
  have h₂ : t ≤ (a : ℤ) - z := min_le_right _ _
  have h₃ : 2 * t ≤ a := by omega
  have e : ways a t = ways a z := ways_by_min _ _
  have prop : q < ways a t ↔ (l : ℤ) ≤ t := by
    constructor
    · intro h
      have ht : ¬ t < 0 := by
        intro hn
        simp [ways, hn] at h
      have hm : t.toNat ∈ F := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        simpa [ways, ht] using h
      have h := F.min'_le _ hm
      omega
    · intro h
      have hw : ways a (l : ℤ) = Nat.choose a l := by simp [ways]
      exact hl.2.trans_le (hw ▸ ways_mono_left a l t h h₃)
  rw [← e, prop]
  simp only [t, le_min_iff]
  constructor <;> intro h <;> omega

private def mass (c : ℕ) (l r : ℤ) : ℕ :=
  (Finset.univ.filter fun Z : Finset (Fin c) => l ≤ (Z.card : ℤ) ∧ (Z.card : ℤ) ≤ r).card

private theorem mass_as_sum (c : ℕ) (l r : ℤ) :
    mass c l r = ∑ i ∈ Finset.Icc l r, ways c i := by
  unfold mass
  rw [Finset.card_eq_sum_card_fiberwise (f := fun Z : Finset (Fin c) => (Z.card : ℤ))
    (t := Finset.Icc l r) (by
      intro Z hZ
      exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hZ).2)]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases h : i < 0
  · simp [ways, h, show ∀ n : ℕ, (n : ℤ) ≠ i by intro n; omega]
  · rw [ways, ite_eq_right h]
    have he : ((Finset.univ.filter fun Z : Finset (Fin c) =>
        l ≤ (Z.card : ℤ) ∧ (Z.card : ℤ) ≤ r).filter
        (fun Z => (Z.card : ℤ) = i)) =
        (Finset.univ : Finset (Fin c)).powersetCard i.toNat := by
      ext Z
      have hmem := Finset.mem_Icc.mp hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      omega
    rw [he, Finset.card_powersetCard]
    simp

private theorem mass_center (c : ℕ) (z : ℤ) (d e : ℕ) (he : e ≤ 1) :
    mass c z (z + 2 * d + e) ≤
      mass c ((c / 2 : ℕ) - (d : ℤ)) ((c / 2 : ℕ) + (d : ℤ) + e) := by
  rw [mass_as_sum, mass_as_sum]
  let A := Finset.Icc z (z + 2 * d + e)
  let B := Finset.Icc ((c / 2 : ℕ) - (d : ℤ)) ((c / 2 : ℕ) + (d : ℤ) + e)
  change (∑ i ∈ A, ways c i) ≤ ∑ i ∈ B, ways c i
  have hcard : A.card = B.card := by simp only [A, B, Int.card_Icc]; congr 1; omega
  have hdiff : (A \ B).card = (B \ A).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, hcard, Finset.inter_comm]
  let f := Fintype.equivOfCardEq
    (show Fintype.card ↥(A \ B) = Fintype.card ↥(B \ A) by simpa using hdiff)
  have hfa (i : ↥(A \ B)) : ways c i.val ≤ ways c (f i).val := by
    have hi := (Finset.mem_sdiff.mp i.property).2
    have hj := (Finset.mem_sdiff.mp (f i).property).1
    simp only [B, Finset.mem_Icc] at hi hj
    apply ways_compare
    have h₁ := min_le_left (i.val : ℤ) ((c : ℤ) - i.val)
    have h₂ := min_le_right (i.val : ℤ) ((c : ℤ) - i.val)
    have hc : (c : ℤ) = 2 * ((c / 2 : ℕ) : ℤ) + ((c % 2 : ℕ) : ℤ) := by omega
    rw [le_min_iff]
    constructor <;> omega
  have hs : (∑ i ∈ A \ B, ways c i) ≤ ∑ i ∈ B \ A, ways c i := by
    rw [← Finset.sum_attach (A \ B) (ways c), ← Finset.sum_attach (B \ A) (ways c)]
    change (∑ i : ↥(A \ B), ways c i.val) ≤ ∑ i : ↥(B \ A), ways c i.val
    rw [← f.sum_comp (fun i : ↥(B \ A) => ways c i.val)]
    exact Finset.sum_le_sum fun i _ => hfa i
  have hAB := Finset.sum_sdiff (f := ways c) (Finset.inter_subset_left (s₁ := A) (s₂ := B))
  have hBA := Finset.sum_sdiff (f := ways c) (Finset.inter_subset_right (s₁ := A) (s₂ := B))
  rw [show A \ (A ∩ B) = A \ B by ext i; simp] at hAB
  rw [show B \ (A ∩ B) = B \ A by ext i; simp] at hBA
  rw [← hAB, ← hBA]
  exact Nat.add_le_add_right hs _

private noncomputable def levelSet {α ι : Type*} [Fintype α]
    (f : ι → α → ℕ) (q : ι → ℕ) : Finset α :=
  @Finset.filter _ (fun x => ∀ i, q i < f i x) (fun _ => Classical.propDecidable _) Finset.univ

private theorem mem_levelSet {α ι : Type*} [Fintype α] (f : ι → α → ℕ) (q : ι → ℕ) (x : α) :
    x ∈ levelSet f q ↔ ∀ i, q i < f i x := by
  simp [levelSet]

private theorem layers {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (f : ι → α → ℕ) (M : ι → ℕ) (h : ∀ i x, f i x ≤ M i) :
    (∑ x, ∏ i, f i x) =
      ∑ q ∈ Fintype.piFinset (fun i => Finset.range (M i)),
        (levelSet f q).card := by
  classical
  have step (i : ι) (x : α) : f i x =
      ∑ q ∈ Finset.range (M i), if q < f i x then 1 else 0 := by
    rw [← Finset.sum_filter]
    have he : (Finset.range (M i)).filter (fun q => q < f i x) = Finset.range (f i x) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun hq => ⟨hq.trans_le (h i x), hq⟩⟩
    rw [he]
    simp
  calc
    (∑ x, ∏ i, f i x) =
        ∑ x, ∏ i, ∑ q ∈ Finset.range (M i), if q < f i x then 1 else 0 := by
      exact Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => step i x
    _ = ∑ x, ∑ q ∈ Fintype.piFinset (fun i => Finset.range (M i)),
        ∏ i, if q i < f i x then 1 else 0 := by
      exact Finset.sum_congr rfl fun x _ => Finset.prod_univ_sum _ _
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hcard : (levelSet f q).card =
          ∑ x ∈ levelSet f q, (1 : ℕ) := by simp
      rw [hcard]
      unfold levelSet
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : ∀ i, q i < f i x
      · simp [hx]
      · obtain ⟨i, hi⟩ := not_forall.mp hx
        rw [ite_eq_right hx]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private noncomputable def old (a : ℕ) {c : ℕ} (K Z : Finset (Fin c)) (r : ℕ) : ℕ :=
  ways a ((r : ℤ) - ((Z ∆ K).card : ℤ))

private def new (a : ℕ) {c : ℕ} (Z : Finset (Fin c)) : ℕ :=
  ways a (((a / 2 : ℕ) : ℤ) + Z.card - ((c / 2 : ℕ) : ℤ))

private theorem old_count (c a r q l : ℕ) (K : Finset (Fin c))
    (hl : ∀ z : ℤ, q < ways a z ↔ (l : ℤ) ≤ z ∧ z ≤ (a : ℤ) - l) :
    (Finset.univ.filter fun Z => q < old a K Z r).card =
      mass c ((r : ℤ) - a + l) ((r : ℤ) - l) := by
  classical
  unfold mass
  have hs (Z : Finset (Fin c)) :
      q < old a K Z r ↔ (r : ℤ) - a + l ≤ ((Z ∆ K).card : ℤ) ∧
        ((Z ∆ K).card : ℤ) ≤ (r : ℤ) - l := by
    rw [old, hl]
    constructor <;> intro h <;> omega
  refine Finset.card_bij (fun Z _ => Z ∆ K) ?_ ?_ ?_
  · intro Z hZ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hs Z).mp (Finset.mem_filter.mp hZ).2⟩
  · intro X _ Y _ h
    have hh := congrArg (fun Z => Z ∆ K) h
    simpa using hh
  · intro Z hZ
    have hz := (Finset.mem_filter.mp hZ).2
    refine ⟨Z ∆ K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hs _).mpr ?_⟩, by simp⟩
    simpa using hz

private theorem aligned_level (a c q l : ℕ) (h : l ≤ a / 2)
    (hl : ∀ z : ℤ, q < ways a z ↔ (l : ℤ) ≤ z ∧ z ≤ (a : ℤ) - l)
    (Z : Finset (Fin c)) :
    q < new a Z ↔
      ((c / 2 : ℕ) : ℤ) - (a / 2 - l : ℕ) ≤ (Z.card : ℤ) ∧
        (Z.card : ℤ) ≤ ((c / 2 : ℕ) : ℤ) + (a / 2 - l : ℕ) + (a % 2 : ℕ) := by
  rw [new, hl]
  constructor <;> intro h' <;> omega

set_option maxHeartbeats 800000 in
private theorem align (m c : ℕ) (a : Fin m → ℕ) (K : Fin m → Finset (Fin c)) (r : Fin m → ℕ) :
    (∑ Z : Finset (Fin c), ∏ j : Fin m, old (a j) (K j) Z (r j)) ≤
      ∑ Z : Finset (Fin c), ∏ j : Fin m, new (a j) Z := by
  classical
  cases m with
  | zero => simp
  | succ m =>
    let M j := Nat.choose (a j) (a j / 2)
    rw [layers (fun j (Z : Finset (Fin c)) => old (a j) (K j) Z (r j)) M (fun _ _ => ways_bound _ _),
      layers (fun j (Z : Finset (Fin c)) => new (a j) Z) M (fun _ _ => ways_bound _ _)]
    refine Finset.sum_le_sum fun q _ => ?_
    let L := levelSet (fun j (Z : Finset (Fin c)) => old (a j) (K j) Z (r j)) q
    let R := levelSet (fun j (Z : Finset (Fin c)) => new (a j) Z) q
    change L.card ≤ R.card
    by_cases hL : L.Nonempty
    · obtain ⟨Z, hZ⟩ := hL
      have hZ := (mem_levelSet _ _ _).mp hZ
      choose l hl hWin using fun j => level_window (a j) (q j) _ (hZ j)
      let D j := a j / 2 - l j
      let E j := a j % 2
      obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun j => 2 * D j + E j)
        (by simp : (Finset.univ : Finset (Fin (m + 1))).Nonempty)
      have hJ (i : Fin (m + 1)) : D j ≤ D i ∧ D j + E j ≤ D i + E i := by
        have h := hj i (Finset.mem_univ _)
        have h₁ : E j ≤ 1 := by simp [E]; omega
        have h₂ : E i ≤ 1 := by simp [E]; omega
        omega
      have hR : R = Finset.univ.filter (fun Z : Finset (Fin c) =>
          q j < new (a j) Z) := by
        ext Z
        simp only [R, mem_levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h => h j, fun h i => ?_⟩
        have h' := (aligned_level _ _ _ _ (hl j) (hWin j) Z).mp h
        have hij := hJ i
        apply (aligned_level _ _ _ _ (hl i) (hWin i) Z).mpr
        change ((c / 2 : ℕ) : ℤ) - (D i : ℤ) ≤ (Z.card : ℤ) ∧
          (Z.card : ℤ) ≤ ((c / 2 : ℕ) : ℤ) + D i + E i
        change ((c / 2 : ℕ) : ℤ) - (D j : ℤ) ≤ (Z.card : ℤ) ∧
          (Z.card : ℤ) ≤ ((c / 2 : ℕ) : ℤ) + D j + E j at h'
        omega
      have hs : L ⊆ Finset.univ.filter fun Z => q j < old (a j) (K j) Z (r j) := by
        intro Z h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_levelSet _ _ _).mp h j⟩
      apply (Finset.card_le_card hs).trans
      rw [old_count c _ _ _ _ _ (hWin j), hR]
      simp only [aligned_level _ _ _ _ (hl j) (hWin j)]
      change mass c ((r j : ℤ) - a j + l j) ((r j : ℤ) - l j) ≤
        mass c ((c / 2 : ℕ) - (D j : ℤ)) ((c / 2 : ℕ) + (D j : ℤ) + E j)
      have heq : ((r j : ℤ) - l j) = (r j : ℤ) - a j + l j + 2 * D j + E j := by
        have hh := hl j
        dsimp [D, E]
        omega
      rw [heq]
      exact mass_center c _ _ _ (by dsimp [E]; omega)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hL]

private theorem count_new (m c : ℕ) (a : Fin m → ℕ) :
    (∑ Z : Finset (Fin c), ∏ j : Fin m, new (a j) Z) =
      ∑ u ∈ Finset.range (c + 1), Nat.choose c u *
        ∏ j : Fin m, ways (a j) (((a j / 2 : ℕ) : ℤ) + (u : ℤ) - ((c / 2 : ℕ) : ℤ)) := by
  classical
  simpa only [new, Finset.powerset_univ, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
    (Finset.sum_powerset_apply_card (α := ℕ) (β := Fin c) (x := Finset.univ)
      (fun u => ∏ j : Fin m, ways (a j) (((a j / 2 : ℕ) : ℤ) + (u : ℤ) - ((c / 2 : ℕ) : ℤ))))

theorem main (m c : ℕ) (a : Fin m → ℕ) :
    (∀ (K : Fin m → Finset (Fin c)) (r : Fin m → ℕ),
      (∑ Z : Finset (Fin c), ∏ j : Fin m, old (a j) (K j) Z (r j)) ≤
      ∑ Z : Finset (Fin c), ∏ j : Fin m, new (a j) Z) ∧
    ∃ (K : Fin m → Finset (Fin c)) (r : Fin m → ℕ),
      (∑ Z : Finset (Fin c), ∏ j : Fin m, old (a j) (K j) Z (r j)) =
      ∑ Z : Finset (Fin c), ∏ j : Fin m, new (a j) Z := by
  refine ⟨align _ _ _, ⟨fun _ => Finset.univ, fun j => a j / 2 + (c - c / 2), ?_⟩⟩
  refine Finset.sum_congr rfl fun Z _ => Finset.prod_congr rfl fun j _ => ?_
  have hs : Z ∆ Finset.univ = Finset.univ \ Z := by
    exact symmDiff_of_le Z.subset_univ
  have hZ : Z.card ≤ c := by simpa using Finset.card_le_card Z.subset_univ
  rw [old, new, hs, Finset.card_sdiff_of_subset Z.subset_univ]
  congr 1
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

end PEqualNP.Outside.L_lib_2821_aux

theorem PEqualNP.Outside.L_lib_2821 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m c : Nat) (a : Fin m → Nat),
  let ways := fun (t : Nat) (z : Int) => if z < 0 then 0 else Nat.choose t z.toNat
  let peak := ∑ u ∈ Finset.range (c + 1), Nat.choose c u *
    ∏ j : Fin m, ways (a j) (((a j / 2 : Nat) : Int) + (u : Int) - ((c / 2 : Nat) : Int))
  let score := fun (K : Fin m → Finset (Fin c)) (r : Fin m → Nat) =>
    ∑ Z : Finset (Fin c), ∏ j : Fin m,
      ways (a j) ((r j : Int) - (((Z \ K j) ∪ (K j \ Z)).card : Int))
  (∀ K r, score K r ≤ peak) ∧ ∃ K r, score K r = peak := by
  intro m c a ways peak score
  have hw : ways = PEqualNP.Outside.L_lib_2821_aux.ways := by
    funext t z
    by_cases h : z < 0 <;> simp [ways, PEqualNP.Outside.L_lib_2821_aux.ways, h]
  have hpeak : peak = ∑ Z : Finset (Fin c), ∏ j : Fin m,
      PEqualNP.Outside.L_lib_2821_aux.new (a j) Z := by
    dsimp only [peak]
    rw [hw]
    exact (PEqualNP.Outside.L_lib_2821_aux.count_new m c a).symm
  have hscore (K : Fin m → Finset (Fin c)) (r : Fin m → ℕ) : score K r =
      ∑ Z : Finset (Fin c), ∏ j : Fin m,
        PEqualNP.Outside.L_lib_2821_aux.old (a j) (K j) Z (r j) := by
    dsimp only [score]
    rw [hw]
    refine Finset.sum_congr rfl fun Z _ => Finset.prod_congr rfl fun j _ => ?_
    unfold PEqualNP.Outside.L_lib_2821_aux.old
    apply congrArg (fun D : Finset (Fin c) =>
      PEqualNP.Outside.L_lib_2821_aux.ways (a j) ((r j : ℤ) - D.card))
    ext x
    simp [symmDiff]
  simp only [hpeak, hscore]
  exact PEqualNP.Outside.L_lib_2821_aux.main m c a

