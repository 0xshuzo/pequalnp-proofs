import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_59477_aux

namespace LMeta59477Bridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

abbrev PairIndex := Fin 1 × Fin 2

private def principalMinor (H : Matrix PairIndex PairIndex (ZMod 2)) (J : Finset PairIndex) : (ZMod 2) :=
  (H.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det

noncomputable def score (H : Matrix PairIndex PairIndex (ZMod 2)) : (ZMod 2) :=
  ∑ J ∈ ((Finset.univ : Finset PairIndex).powerset.filter
    (fun J => J.image Prod.fst = Finset.univ)), principalMinor H J

private theorem det_singleton (H : Matrix PairIndex PairIndex (ZMod 2)) (a : PairIndex) :
    principalMinor H {a} = H a a := by
  let e : Fin 1 ≃ ↥({a} : Finset PairIndex) :=
    { toFun := fun _ => ⟨a, Finset.mem_singleton_self a⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun x => Subtype.ext (Finset.mem_singleton.mp x.property).symm }
  rw [principalMinor, ← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_one]
  rfl

theorem det_pair (H : Matrix PairIndex PairIndex (ZMod 2)) :
    H.det = H (0, 0) (0, 0) * H (0, 1) (0, 1) - H (0, 0) (0, 1) * H (0, 1) (0, 0) := by
  let e : Fin 2 ≃ PairIndex := (Equiv.uniqueProd (Fin 2) (Fin 1)).symm
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  rfl

private theorem det_univ (H : Matrix PairIndex PairIndex (ZMod 2)) :
    principalMinor H Finset.univ = H.det := by
  let e : PairIndex ≃ ↥(Finset.univ : Finset PairIndex) :=
    { toFun := fun x => ⟨x, Finset.mem_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun x => Subtype.ext (by rfl) }
  rw [principalMinor, ← Matrix.det_submatrix_equiv_self e]
  rfl

theorem score_eq_diagonal_add_det (H : Matrix PairIndex PairIndex (ZMod 2)) :
    score H = H (0, 0) (0, 0) + H (0, 1) (0, 1) + H.det := by
  have hminors : ((Finset.univ : Finset PairIndex).powerset.filter
      (fun J => J.image Prod.fst = Finset.univ)) =
      {({(0, 0)} : Finset PairIndex), {(0, 1)}, Finset.univ} := by decide
  have h₀ : ({(0, 0)} : Finset PairIndex) ∉
      ({({(0, 1)} : Finset PairIndex), Finset.univ} : Finset (Finset PairIndex)) := by decide
  have h₁ : ({(0, 1)} : Finset PairIndex) ∉
      ({Finset.univ} : Finset (Finset PairIndex)) := by decide
  rw [score, hminors, Finset.sum_insert h₀, Finset.sum_insert h₁, Finset.sum_singleton,
    det_singleton, det_singleton, det_univ, add_assoc]

theorem score_ne_zero_iff (H : Matrix PairIndex PairIndex (ZMod 2)) :
    score H ≠ 0 ↔ (1 + H).det = 0 := by
  have hdet : (1 + H).det = 1 + score H := by
    rw [score_eq_diagonal_add_det, det_pair (1 + H), det_pair H]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide :
      ((0, 0) : PairIndex) ≠ (0, 1)), Matrix.one_apply_ne (by decide :
      ((0, 1) : PairIndex) ≠ (0, 0)), zero_add]
    ring
  rw [hdet]
  exact (show ∀ a : (ZMod 2), a ≠ 0 ↔ 1 + a = 0 by decide) (score H)

variable {K : Type} [Field K] [Algebra (ZMod 2) K]

noncomputable def evaluation (u : PairIndex → K) (f : PairIndex → K →ₗ[(ZMod 2)] (ZMod 2)) (z : K) :
    Matrix PairIndex PairIndex (ZMod 2) := fun i j => f i (z⁻¹ * u j)

variable [DecidableEq K] [FiniteDimensional (ZMod 2) K]

noncomputable def support (u : PairIndex → K) (f : PairIndex → K →ₗ[(ZMod 2)] (ZMod 2)) : Finset K := by
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI := Fintype.ofFinite K
  exact Finset.univ.filter (fun z => z ≠ 0 ∧ score (evaluation u f z) ≠ 0)

theorem mem_support {u : PairIndex → K} {f : PairIndex → K →ₗ[(ZMod 2)] (ZMod 2)} {z : K} :
    z ∈ support u f ↔ z ≠ 0 ∧ score (evaluation u f z) ≠ 0 := by
  simp [support]

theorem mem_support_iff_det {u : PairIndex → K} {f : PairIndex → K →ₗ[(ZMod 2)] (ZMod 2)} {z : K} :
    z ∈ support u f ↔ z ≠ 0 ∧ (1 + evaluation u f z).det = 0 := by
  rw [mem_support, score_ne_zero_iff]

theorem mem_support_iff_fixed {u : PairIndex → K} {f : PairIndex → K →ₗ[(ZMod 2)] (ZMod 2)} {z : K} :
    z ∈ support u f ↔ z ≠ 0 ∧ ∃ v : PairIndex → (ZMod 2), v ≠ 0 ∧
      ∀ i, f i (z⁻¹ * ∑ j, v j • u j) = v i := by
  rw [mem_support_iff_det, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec]
  refine and_congr_right fun _ => exists_congr fun v => and_congr_right fun _ => ?_
  have hentry (i : PairIndex) : (evaluation u f z).mulVec v i = f i (z⁻¹ * ∑ j, v j • u j) := by
    rw [Finset.mul_sum, map_sum]
    simp only [mul_smul_comm, map_smul, Matrix.mulVec, dotProduct, evaluation, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hcancel : ∀ a b : (ZMod 2), a + b = 0 ↔ b = a := by decide
  rw [funext_iff]
  simp only [Pi.add_apply, Pi.zero_apply, hentry, hcancel]

def Serves {k : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[(ZMod 2)] (ZMod 2)) (Y : Finset K) : Prop :=
  let nonlinear := fun (g : Gate) =>
    (g.inputs.length == 2) &&
    xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
        (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
  let depths := fun (width : ℕ) (C : Circuit) =>
    C.gates.foldl (fun (ds : List ℕ) g =>
      ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
      (List.replicate width 0)
  let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
    ∃ (C : Circuit) (tap : Fin q → ℕ),
      ReadsBack (n+m) C ∧
      (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
      ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
        Represents (G j) ⟨C.gates, tap j⟩
  let n := k+1
  let point : Fin n → K := Fin.cases 0 basis
  let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
  let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
      (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
  ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
    fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
      fits n n 1 (fun _ => residual T S z) (k/2)

def Maximal {k : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[(ZMod 2)] (ZMod 2)) (Z : Finset K) : Prop :=
  (0 : K) ∉ Z ∧ Serves basis bit Z ∧
    ∀ z : K, z ≠ 0 → z ∉ Z → ¬ Serves basis bit (insert z Z)

theorem serves_iff_subset_support {k : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[(ZMod 2)] (ZMod 2))
    (hbit : bit ≠ 0) (odd : k % 2 = 1) (Y : Finset K) (hY : (0 : K) ∉ Y) :
    Serves basis bit Y ↔ ∃ u f, Y ⊆ support u f := by
  have h := PEqualNP.Outside.L_meta_29768 K k basis bit hbit odd 1 Y hY
  change Serves basis bit Y ↔
    ∃ (u : PairIndex → K) (f : PairIndex → K →ₗ[(ZMod 2)] (ZMod 2)), ∀ z ∈ Y,
      ∃ U : Finset (Fin 1), U.Nonempty ∧
        (∑ J ∈ ((Finset.univ : Finset PairIndex).powerset.filter (fun J => J.image Prod.fst = U)),
          principalMinor (evaluation u f z) J) ≠ 0 at h
  rw [h]
  constructor
  · rintro ⟨u, f, h⟩
    refine ⟨u, f, fun z hz => mem_support.mpr ⟨fun e => hY (e ▸ hz), ?_⟩⟩
    obtain ⟨U, ⟨i, hi⟩, hscore⟩ := h z hz
    have hU : U = Finset.univ := by
      ext j
      exact ⟨fun _ => Finset.mem_univ j, fun _ => (Subsingleton.elim i j) ▸ hi⟩
    subst U
    exact hscore
  · rintro ⟨u, f, h⟩
    exact ⟨u, f, fun z hz => ⟨Finset.univ, ⟨0, Finset.mem_univ 0⟩, (mem_support.mp (h hz)).2⟩⟩

theorem maximal_iff_maximal_support {k : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[(ZMod 2)] (ZMod 2))
    (hbit : bit ≠ 0) (odd : k % 2 = 1) (Z : Finset K) :
    Maximal basis bit Z ↔
      (∃ u f, Z = support u f) ∧ ∀ u f, Z ⊆ support u f → Z = support u f := by
  have classify := serves_iff_subset_support basis bit hbit odd
  constructor
  · rintro ⟨h0, hs, hmax⟩
    have heq : ∀ u f, Z ⊆ support u f → Z = support u f := by
      intro u f hsub
      refine Finset.Subset.antisymm hsub fun z hz => ?_
      by_contra hn
      have hz0 := (mem_support.mp hz).1
      have hi0 : (0 : K) ∉ insert z Z := by simp [Ne.symm hz0, h0]
      exact hmax z hz0 hn ((classify _ hi0).mpr ⟨u, f, Finset.insert_subset hz hsub⟩)
    obtain ⟨u, f, hsub⟩ := (classify _ h0).mp hs
    exact ⟨⟨u, f, heq u f hsub⟩, heq⟩
  · rintro ⟨⟨u, f, hEq⟩, hmax⟩
    have h0 : (0 : K) ∉ Z := by simp [hEq, mem_support]
    refine ⟨h0, (classify _ h0).mpr ⟨u, f, hEq.le⟩, ?_⟩
    intro z hz0 hn hs
    have hi0 : (0 : K) ∉ insert z Z := by simp [Ne.symm hz0, h0]
    obtain ⟨u', f', hsub⟩ := (classify _ hi0).mp hs
    obtain ⟨hz', hZ'⟩ := Finset.insert_subset_iff.mp hsub
    rw [hmax u' f' hZ'] at hn
    exact hn hz'

end LMeta59477Bridge

namespace LMeta59477Geometry

abbrev F := ZMod 2
abbrev Matrix2 := (F × F) × (F × F)

def Detected (H : Matrix2) : Prop :=
  (1 + H.1.1) * (1 + H.2.2) = H.1.2 * H.2.1

instance (H : Matrix2) : Decidable (Detected H) :=
  inferInstanceAs (Decidable ((1 + H.1.1) * (1 + H.2.2) = H.1.2 * H.2.1))

theorem detected_iff_det (H : Matrix (Fin 2) (Fin 2) F) :
    Detected ((H 0 0, H 0 1), (H 1 0, H 1 1)) ↔ Matrix.det (1 + H) = 0 := by
  simp [Detected, Matrix.det_fin_two, sub_eq_zero]

def detectedPoints : Finset Matrix2 := Finset.univ.filter Detected

def blindPoint : Fin 5 → Matrix2 :=
  ![((0, 1), (0, 0)), ((0, 0), (1, 0)), ((1, 1), (1, 0)),
    ((0, 1), (1, 1)), ((1, 1), (1, 1))]

abbrev BlindPair := {p : Fin 5 × Fin 5 // p.1 < p.2}

def pairSum (p : BlindPair) : Matrix2 :=
  blindPoint p.val.1 + blindPoint p.val.2

theorem not_detected_zero : ¬ Detected 0 := by decide

theorem card_detectedPoints : detectedPoints.card = 10 := by decide

theorem card_blindPair : Fintype.card BlindPair = 10 := by decide

theorem blindPoint_injective : Function.Injective blindPoint := by
  change ∀ i j : Fin 5, blindPoint i = blindPoint j → i = j
  decide

theorem blindPoint_ne_zero : ∀ i, blindPoint i ≠ 0 := by decide

theorem not_detected_blindPoint : ∀ i, ¬ Detected (blindPoint i) := by decide

theorem nonzero_not_detected_iff : ∀ H : Matrix2,
    H ≠ 0 ∧ ¬ Detected H ↔ ∃ i, blindPoint i = H := by decide

theorem detected_pairSum : ∀ p, Detected (pairSum p) := by decide

theorem pairSum_injective : Function.Injective pairSum := by
  change ∀ p q : BlindPair, pairSum p = pairSum q → p = q
  decide

theorem detected_iff_exists_pairSum : ∀ H : Matrix2,
    Detected H ↔ ∃ p, pairSum p = H := by decide

def planePoints (p : BlindPair) : Finset Matrix2 :=
  {0, blindPoint p.val.1, blindPoint p.val.2, pairSum p}

private theorem plane_add_closed : ∀ (p : BlindPair) (x y : Matrix2),
    x ∈ planePoints p → y ∈ planePoints p → x + y ∈ planePoints p := by decide

private theorem plane_smul_closed : ∀ (p : BlindPair) (c : F) (x : Matrix2),
    x ∈ planePoints p → c • x ∈ planePoints p := by decide

def blindPlane (p : BlindPair) : Submodule F Matrix2 :=
  { carrier := planePoints p, add_mem' := plane_add_closed p _ _,
    zero_mem' := by simp [planePoints]
    smul_mem' := fun c => plane_smul_closed p c _ }

theorem mem_blindPlane {p : BlindPair} {x : Matrix2} :
    x ∈ blindPlane p ↔ x ∈ planePoints p := Iff.rfl

private theorem card_planePoints : ∀ p, (planePoints p).card = 4 := by decide

theorem detected_in_blindPlane : ∀ (p : BlindPair) (x : Matrix2),
    Detected x → (x ∈ planePoints p ↔ x = pairSum p) := by decide

theorem finrank_matrix2 : Module.finrank F Matrix2 = 4 := by
  simp [Matrix2, F, Module.finrank_prod]

private theorem card_two_pow_finrank (V : Type*) [AddCommGroup V] [Module F V] [Fintype V] :
    Fintype.card V = 2 ^ Module.finrank F V := by
  rw [Module.card_eq_pow_finrank (K := F), ZMod.card]

theorem finrank_blindPlane (p : BlindPair) : Module.finrank F (blindPlane p) = 2 := by
  classical
  let : Fintype (blindPlane p) := Fintype.ofFinite _
  have hcard := Fintype.card_of_subtype (planePoints p) (fun _ => mem_blindPlane.symm)
  rw [card_two_pow_finrank, card_planePoints] at hcard
  exact Nat.pow_right_injective (by decide : 1 < 2) (hcard.trans rfl)

theorem blindPlane_injective : Function.Injective blindPlane := by
  intro p q h
  apply pairSum_injective
  apply (detected_in_blindPlane q _ (detected_pairSum p)).mp
  rw [← mem_blindPlane, ← h, mem_blindPlane]
  simp [planePoints]

noncomputable def imageDetections (W : Submodule F Matrix2) : Finset Matrix2 := by
  classical exact detectedPoints.filter (· ∈ W)

@[simp] theorem mem_imageDetections {W : Submodule F Matrix2} {x : Matrix2} :
    x ∈ imageDetections W ↔ Detected x ∧ x ∈ W := by
  classical simp [imageDetections, detectedPoints]

private def selectedBlinds (keep : Fin 5 → Bool) : Finset (Fin 5) :=
  Finset.univ.filter (fun i => keep i)

private def selectedPairs (keep : Fin 5 → Bool) : Finset BlindPair :=
  Finset.univ.filter (fun p => keep p.val.1 && keep p.val.2)

private theorem six_pairs_of_four_points : ∀ keep : Fin 5 → Bool,
    4 ≤ (selectedBlinds keep).card → 6 ≤ (selectedPairs keep).card := by decide

private noncomputable def keepBlind (W : Submodule F Matrix2) (i : Fin 5) : Bool := by
  classical exact decide (blindPoint i ∈ W)

@[simp] private theorem mem_selectedBlinds {W : Submodule F Matrix2} {i : Fin 5} :
    i ∈ selectedBlinds (keepBlind W) ↔ blindPoint i ∈ W := by
  classical simp [selectedBlinds, keepBlind]

@[simp] private theorem mem_selectedPairs {W : Submodule F Matrix2} {p : BlindPair} :
    p ∈ selectedPairs (keepBlind W) ↔ blindPoint p.val.1 ∈ W ∧ blindPoint p.val.2 ∈ W := by
  classical simp [selectedPairs, keepBlind]

private theorem card_partition (W : Submodule F Matrix2) :
    (imageDetections W).card + (selectedBlinds (keepBlind W)).card + 1 =
      2 ^ Module.finrank F W := by
  classical
  let : Fintype W := Fintype.ofFinite _
  let B := (selectedBlinds (keepBlind W)).image blindPoint
  have hz : 0 ∉ B := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact blindPoint_ne_zero i hi
  have hdis : Disjoint (imageDetections W) (insert 0 B) := by
    rw [Finset.disjoint_left]
    intro x hx hB
    have hd := (mem_imageDetections.mp hx).1
    rcases Finset.mem_insert.mp hB with rfl | hxB
    · exact not_detected_zero hd
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxB
      exact not_detected_blindPoint i hd
  have hall : (Finset.univ.filter (fun x : Matrix2 => x ∈ W)) =
      imageDetections W ∪ insert 0 B := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_imageDetections, Finset.mem_insert]
    constructor
    · intro hx
      by_cases hd : Detected x
      · exact Or.inl ⟨hd, hx⟩
      by_cases hzero : x = 0
      · exact Or.inr (Or.inl hzero)
      obtain ⟨i, rfl⟩ := (nonzero_not_detected_iff x).mp ⟨hzero, hd⟩
      exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨i, mem_selectedBlinds.mpr hx, rfl⟩))
    · rintro (⟨_, hx⟩ | rfl | hx)
      · exact hx
      · exact W.zero_mem
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact mem_selectedBlinds.mp hi
  have hcard : Fintype.card W = (Finset.univ.filter (fun x : Matrix2 => x ∈ W)).card :=
    Fintype.card_of_subtype _ (fun x => by simp)
  rw [hall, Finset.card_union_of_disjoint hdis, Finset.card_insert_of_notMem hz,
    card_two_pow_finrank] at hcard
  rw [Finset.card_image_of_injective _ blindPoint_injective] at hcard
  omega

private theorem exists_blindPlane_le {W : Submodule F Matrix2}
    (h : 1 < (selectedBlinds (keepBlind W)).card) : ∃ p, blindPlane p ≤ W := by
  obtain ⟨i, j, hi, hj, hne⟩ := Finset.one_lt_card_iff.mp h
  have build (p : BlindPair) (h₁ : blindPoint p.val.1 ∈ W) (h₂ : blindPoint p.val.2 ∈ W) :
      blindPlane p ≤ W := by
    intro x hx
    rw [mem_blindPlane] at hx
    simp only [planePoints, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact W.zero_mem
    · exact h₁
    · exact h₂
    · exact W.add_mem h₁ h₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨⟨(i, j), hlt⟩, build _ (mem_selectedBlinds.mp hi) (mem_selectedBlinds.mp hj)⟩
  · exact ⟨⟨(j, i), hgt⟩, build _ (mem_selectedBlinds.mp hj) (mem_selectedBlinds.mp hi)⟩

theorem plane_detection_count (W : Submodule F Matrix2) (hW : Module.finrank F W = 2) :
    1 ≤ (imageDetections W).card ∧
      ((imageDetections W).card = 1 ↔ ∃ p, W = blindPlane p) := by
  have h := card_partition W
  rw [hW] at h
  constructor
  · by_contra! hn
    obtain ⟨p, hp⟩ := exists_blindPlane_le (W := W) (by omega)
    have hm : pairSum p ∈ imageDetections W := mem_imageDetections.mpr
      ⟨detected_pairSum p, hp (mem_blindPlane.mpr (by simp [planePoints]))⟩
    exact (not_le_of_gt hn) (Finset.card_pos.mpr ⟨_, hm⟩)
  constructor
  · intro he
    obtain ⟨p, hp⟩ := exists_blindPlane_le (W := W) (by omega)
    exact ⟨p, (Submodule.eq_of_le_of_finrank_le hp (by rw [hW, finrank_blindPlane])).symm⟩
  · rintro ⟨p, rfl⟩
    have he : imageDetections (blindPlane p) = {pairSum p} := by
      ext x
      simp only [mem_imageDetections, mem_blindPlane, Finset.mem_singleton]
      refine ⟨fun ⟨hd, hx⟩ => (detected_in_blindPlane p x hd).mp hx, ?_⟩
      rintro rfl
      exact ⟨detected_pairSum p, by simp [planePoints]⟩
    simp [he]

theorem hyperplane_detection_count (W : Submodule F Matrix2) (hW : Module.finrank F W = 3) :
    4 ≤ (imageDetections W).card := by
  classical
  have h := card_partition W
  rw [hW] at h
  by_contra! hn
  have hpair := six_pairs_of_four_points (keepBlind W) (by omega)
  have hsubset : (selectedPairs (keepBlind W)).image pairSum ⊆ imageDetections W := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h₁, h₂⟩ := mem_selectedPairs.mp hp
    exact mem_imageDetections.mpr ⟨detected_pairSum p, W.add_mem h₁ h₂⟩
  have hle := Finset.card_le_card hsubset
  rw [Finset.card_image_of_injective _ pairSum_injective] at hle
  omega

theorem full_detection_count (W : Submodule F Matrix2) (hW : Module.finrank F W = 4) :
    (imageDetections W).card = 10 := by
  have he : W = ⊤ := Submodule.eq_of_le_of_finrank_le le_top (by simp [hW])
  rw [he]
  have h : imageDetections (⊤ : Submodule F Matrix2) = detectedPoints := by
    ext x
    simp [detectedPoints]
  rw [h, card_detectedPoints]

private theorem scalar_cases : ∀ c : F, c = 0 ∨ c = 1 := by decide

private theorem blindPoint_zero_add_self : blindPoint 0 + blindPoint 0 = 0 := by decide

theorem hyperplane_contains_nonzero_blind (W : Submodule F Matrix2)
    (hW : Module.finrank F W = 3) : ∃ i, blindPoint i ∈ W := by
  by_contra! hn
  have hq : Module.finrank F (Matrix2 ⧸ W) = 1 := by
    have h := W.finrank_quotient_add_finrank
    rw [hW, finrank_matrix2] at h
    omega
  have hnz (i : Fin 5) : W.mkQ (blindPoint i) ≠ 0 := by
    intro h
    apply hn i
    have hm : blindPoint i ∈ W.mkQ.ker := LinearMap.mem_ker.mpr h
    simpa only [Submodule.ker_mkQ] using hm
  have hconst (i : Fin 5) : W.mkQ (blindPoint i) = W.mkQ (blindPoint 0) := by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hq (hnz 0) (W.mkQ (blindPoint i))
    rcases scalar_cases c with rfl | rfl
    · exact False.elim (hnz i (by simpa only [zero_smul] using hc.symm))
    · simpa only [one_smul] using hc.symm
  have hsub : detectedPoints ⊆ imageDetections W := by
    intro x hx
    have hd : Detected x := (Finset.mem_filter.mp hx).2
    obtain ⟨p, rfl⟩ := (detected_iff_exists_pairSum x).mp hd
    refine mem_imageDetections.mpr ⟨hd, ?_⟩
    rw [← W.ker_mkQ, LinearMap.mem_ker, pairSum, map_add,
      hconst p.val.1, hconst p.val.2, ← map_add, blindPoint_zero_add_self, map_zero]
  have hcard := Finset.card_le_card hsub
  rw [card_detectedPoints] at hcard
  have h := card_partition W
  rw [hW] at h
  omega

section Pullback

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]

noncomputable def support (f : V →ₗ[F] Matrix2) : Finset V := by
  classical exact Finset.univ.filter (fun x => Detected (f x))

@[simp] theorem mem_support {f : V →ₗ[F] Matrix2} {x : V} :
    x ∈ support f ↔ Detected (f x) := by
  classical simp [support]

noncomputable def complement (L : Submodule F V) : Finset V := by
  classical exact Finset.univ.filter (fun x => x ∉ L)

@[simp] theorem mem_complement {L : Submodule F V} {x : V} : x ∈ complement L ↔ x ∉ L := by
  classical simp [complement]

private theorem card_fiber (f : V →ₗ[F] Matrix2) (x : V) [DecidableEq Matrix2] :
    (Finset.univ.filter (fun y => f y = f x)).card = 2 ^ Module.finrank F f.ker := by
  classical
  let : Fintype f.ker := Fintype.ofFinite _
  let K := Finset.univ.filter (fun y => f y = 0)
  have ht : K.image (fun z => z + x) = Finset.univ.filter (fun y => f y = f x) := by
    ext y
    simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp [hz]
    · intro hy
      exact ⟨y - x, by simp [hy], sub_add_cancel ..⟩
  have hk : Fintype.card f.ker = K.card :=
    Fintype.card_of_subtype K (fun _ => by simp [K])
  rw [← ht, Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h), ← hk,
    card_two_pow_finrank]

theorem card_support (f : V →ₗ[F] Matrix2) :
    (support f).card = (imageDetections f.range).card * 2 ^ Module.finrank F f.ker := by
  classical
  have hm : Set.MapsTo f (support f : Set V) (imageDetections f.range : Set Matrix2) :=
    fun x hx => mem_imageDetections.mpr ⟨mem_support.mp hx, ⟨x, rfl⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise hm]
  calc
    _ = ∑ _ ∈ imageDetections f.range, 2 ^ Module.finrank F f.ker := by
      apply Finset.sum_congr rfl
      intro H hH
      obtain ⟨hd, x, rfl⟩ := mem_imageDetections.mp hH
      have he : (support f).filter (fun y => f y = f x) =
          Finset.univ.filter (fun y => f y = f x) := by
        ext y
        simp only [Finset.mem_filter, mem_support, Finset.mem_univ, true_and]
        exact ⟨And.right, fun hy => ⟨by simpa only [hy] using hd, hy⟩⟩
      rw [he, card_fiber]
    _ = _ := by simp

variable [DecidableEq V]

theorem card_directed_loss (f : V →ₗ[F] Matrix2) (L : Submodule F V) :
    ((support f) \ (complement L)).card =
      (imageDetections (f.comp L.subtype).range).card * 2 ^ Module.finrank F (f.comp L.subtype).ker := by
  classical
  let : Fintype L := Fintype.ofFinite _
  let e : L ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (support (f.comp L.subtype)).map e = (support f) \ (complement L) := by
    ext x
    simp only [Finset.mem_map, mem_support, Finset.mem_sdiff, mem_complement, not_not]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · rintro ⟨hx, hL⟩
      exact ⟨⟨x, hL⟩, hx, rfl⟩
  rw [← he, Finset.card_map, card_support]

variable [FiniteDimensional F V]

omit [Fintype V] [DecidableEq V] in
private theorem finrank_ker_add_four (f : V →ₗ[F] Matrix2) (hf : Function.Surjective f) :
    Module.finrank F f.ker + 4 = Module.finrank F V := by
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, finrank_matrix2] at h
  omega

omit [Fintype V] [DecidableEq V] [FiniteDimensional F V] in
private theorem finrank_restriction_ker (f : V →ₗ[F] Matrix2) (L : Submodule F V) :
    Module.finrank F (f.comp L.subtype).ker = Module.finrank F (f.ker ⊓ L : Submodule F V) := by
  have h : (f.comp L.subtype).ker = (f.ker ⊓ L).comap L.subtype := by
    ext x
    simp
  rw [h, (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq]

omit [Fintype V] [DecidableEq V] [FiniteDimensional F V] in
private theorem range_on_comap_of_le (f : V →ₗ[F] Matrix2)
    (W : Submodule F Matrix2) (hW : W ≤ f.range) : (f.comp (W.comap f).subtype).range = W := by
  ext H
  constructor
  · rintro ⟨x, rfl⟩
    exact x.property
  · intro hH
    obtain ⟨x, rfl⟩ := hW hH
    exact ⟨⟨x, hH⟩, rfl⟩

omit [Fintype V] [DecidableEq V] [FiniteDimensional F V] in
private theorem range_on_comap (f : V →ₗ[F] Matrix2) (hf : Function.Surjective f)
    (W : Submodule F Matrix2) : (f.comp (W.comap f).subtype).range = W :=
  range_on_comap_of_le f W (by rw [LinearMap.range_eq_top.mpr hf]; exact le_top)

omit [Fintype V] [DecidableEq V] in
private theorem finrank_comap_eq_of_le (f : V →ₗ[F] Matrix2)
    (W : Submodule F Matrix2) (hW : W ≤ f.range) :
    Module.finrank F (W.comap f) = Module.finrank F W + Module.finrank F f.ker := by
  have hle : f.ker ≤ W.comap f := by
    intro x hx
    change f x ∈ W
    rw [LinearMap.mem_ker.mp hx]
    exact W.zero_mem
  have h := (f.comp (W.comap f).subtype).finrank_range_add_finrank_ker
  rw [range_on_comap_of_le f W hW, finrank_restriction_ker, inf_eq_left.mpr hle] at h
  exact h.symm

omit [Fintype V] [DecidableEq V] in
theorem finrank_comap_add_four (f : V →ₗ[F] Matrix2) (hf : Function.Surjective f)
    (W : Submodule F Matrix2) :
    Module.finrank F (W.comap f) + 4 = Module.finrank F V + Module.finrank F W := by
  rw [finrank_comap_eq_of_le f W (by rw [LinearMap.range_eq_top.mpr hf]; exact le_top)]
  have hker := finrank_ker_add_four f hf
  omega

omit [DecidableEq V] in
theorem non_surjective_support_covered (f : V →ₗ[F] Matrix2) (hf : ¬ Function.Surjective f)
    (hk : 2 ≤ Module.finrank F V) :
    ∃ L : Submodule F V, Module.finrank F L + 2 = Module.finrank F V ∧
      support f ⊆ complement L := by
  have hrank := f.finrank_range_add_finrank_ker
  by_cases h₂ : Module.finrank F f.range ≤ 2
  · obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := F) (M := f.ker)
      (n := Module.finrank F V - 2) (by omega)
    let L := (Submodule.span F (Set.range v)).map f.ker.subtype
    have hdim : Module.finrank F L = Module.finrank F V - 2 := by
      simp only [L, Submodule.finrank_map_subtype_eq, finrank_span_eq_card hv, Fintype.card_fin]
    refine ⟨L, by omega, fun x hx => mem_complement.mpr (fun hxL => ?_)⟩
    obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hxL
    have hd := mem_support.mp hx
    change Detected (f (y : V)) at hd
    rw [LinearMap.mem_ker.mp y.property] at hd
    exact not_detected_zero hd
  · have hlt : Module.finrank F f.range < 4 := by
      by_contra! hn
      have he : f.range = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
        (by simpa only [finrank_top, finrank_matrix2] using hn)
      exact hf (LinearMap.range_eq_top.mp he)
    obtain ⟨i, hi⟩ := hyperplane_contains_nonzero_blind f.range (by omega)
    let W := Submodule.span F {blindPoint i}
    have hW : W ≤ f.range := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hi)
    have hdim : Module.finrank F W = 1 := finrank_span_singleton (blindPoint_ne_zero i)
    refine ⟨W.comap f, ?_, fun x hx => mem_complement.mpr (fun hxL => ?_)⟩
    · rw [finrank_comap_eq_of_le f W hW, hdim]
      omega
    · have hd := mem_support.mp hx
      have hxW : f x ∈ W := hxL
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxW
      rw [← hc] at hd
      rcases scalar_cases c with rfl | rfl
      · exact not_detected_zero (by simpa only [zero_smul] using hd)
      · exact not_detected_blindPoint i (by simpa only [one_smul] using hd)

theorem directed_loss (f : V →ₗ[F] Matrix2) (hf : Function.Surjective f)
    (L : Submodule F V) (hL : Module.finrank F L + 2 = Module.finrank F V) :
    let δ := 2 ^ (Module.finrank F V - 4)
    δ ≤ ((support f) \ (complement L)).card ∧
      (((support f) \ (complement L)).card = δ ↔ ∃ p, L = (blindPlane p).comap f) := by
  classical
  dsimp only
  let g := f.comp L.subtype
  have hcard := card_directed_loss f L
  change ((support f) \ (complement L)).card =
    (imageDetections g.range).card * 2 ^ Module.finrank F g.ker at hcard
  have hrank := g.finrank_range_add_finrank_ker
  have hker := finrank_ker_add_four f hf
  have hker_le : Module.finrank F g.ker ≤ Module.finrank F f.ker := by
    rw [finrank_restriction_ker]
    exact Submodule.finrank_mono inf_le_left
  have hrange_le : Module.finrank F g.range ≤ 4 := by
    simpa only [finrank_matrix2] using Submodule.finrank_le g.range
  have hδ : Module.finrank F V - 4 =
      Module.finrank F g.ker + (Module.finrank F g.range - 2) := by omega
  rw [hcard, hδ, pow_add, Nat.mul_comm (2 ^ Module.finrank F g.ker)]
  have hp : 0 < (2 : ℕ) ^ Module.finrank F g.ker := by positivity
  have hcase : Module.finrank F g.range = 2 ∨ Module.finrank F g.range = 3 ∨
      Module.finrank F g.range = 4 := by omega
  have hpre (p : BlindPair) (hLp : L = (blindPlane p).comap f) : g.range = blindPlane p := by
    change (f.comp L.subtype).range = blindPlane p
    subst L
    exact range_on_comap f hf (blindPlane p)
  rcases hcase with h₂ | h₃ | h₄
  · obtain ⟨hle, hplane⟩ := plane_detection_count g.range h₂
    simp only [h₂, Nat.sub_self, pow_zero, one_mul]
    refine ⟨by simpa using Nat.mul_le_mul_right (2 ^ Module.finrank F g.ker) hle, ?_⟩
    constructor
    · intro he
      have hEq : (imageDetections g.range).card * 2 ^ Module.finrank F g.ker =
          1 * 2 ^ Module.finrank F g.ker := by simpa only [one_mul] using he
      obtain ⟨p, hW⟩ := hplane.mp (Nat.eq_of_mul_eq_mul_right hp hEq)
      have hle : L ≤ (blindPlane p).comap f := by
        intro x hx
        change f x ∈ blindPlane p
        rw [← hW]
        exact ⟨⟨x, hx⟩, rfl⟩
      have hdim := finrank_comap_add_four f hf (blindPlane p)
      rw [finrank_blindPlane] at hdim
      exact ⟨p, Submodule.eq_of_le_of_finrank_le hle (by omega)⟩
    · rintro ⟨p, hLp⟩
      rw [hplane.mpr ⟨p, hpre p hLp⟩, one_mul]
  · have hle := hyperplane_detection_count g.range h₃
    have hlt : 2 ^ (3 - 2) * 2 ^ Module.finrank F g.ker <
        (imageDetections g.range).card * 2 ^ Module.finrank F g.ker :=
      Nat.mul_lt_mul_of_pos_right (by omega) hp
    rw [h₃]
    refine ⟨hlt.le, ⟨fun he => False.elim (hlt.ne he.symm), ?_⟩⟩
    rintro ⟨p, hLp⟩
    have hc := h₃
    rw [hpre p hLp, finrank_blindPlane] at hc
    omega
  · have hd := full_detection_count g.range h₄
    have hlt : 2 ^ (4 - 2) * 2 ^ Module.finrank F g.ker <
        (imageDetections g.range).card * 2 ^ Module.finrank F g.ker :=
      Nat.mul_lt_mul_of_pos_right (by omega) hp
    rw [h₄]
    refine ⟨hlt.le, ⟨fun he => False.elim (hlt.ne he.symm), ?_⟩⟩
    rintro ⟨p, hLp⟩
    have hc := h₄
    rw [hpre p hLp, finrank_blindPlane] at hc
    omega

omit [DecidableEq V] [FiniteDimensional F V] in
theorem card_complement (L : Submodule F V)
    (hL : Module.finrank F L + 2 = Module.finrank F V) :
    (complement L).card = 3 * 2 ^ (Module.finrank F V - 2) := by
  classical
  let : Fintype L := Fintype.ofFinite _
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (· ∈ L)
  have hc : (Finset.univ.filter (fun v : V => v ∈ L)).card = Fintype.card L :=
    (Fintype.card_of_subtype _ (by simp)).symm
  have hk : Module.finrank F V - 2 = Module.finrank F L := by omega
  change (Finset.univ.filter (fun v : V => v ∈ L)).card + (complement L).card =
    Fintype.card V at h
  rw [hc, card_two_pow_finrank L, card_two_pow_finrank V, ← hL, pow_add] at h
  rw [hk]
  norm_num at h
  omega

omit [DecidableEq V] in
theorem card_support_of_surjective (f : V →ₗ[F] Matrix2) (hf : Function.Surjective f) :
    (support f).card = 5 * 2 ^ (Module.finrank F V - 3) := by
  have hker := finrank_ker_add_four f hf
  have hr : Module.finrank F f.range = 4 := by
    rw [LinearMap.range_eq_top.mpr hf, finrank_top, finrank_matrix2]
  have he : Module.finrank F V - 3 = Module.finrank F f.ker + 1 := by omega
  rw [card_support, full_detection_count _ hr, he, pow_add, pow_one]
  ring

theorem ten_neighbors (f : V →ₗ[F] Matrix2) (hf : Function.Surjective f) :
    ∃ N : Fin 10 → Finset V, Function.Injective N ∧
      (∀ i, ∃ L : Submodule F V, Module.finrank F L + 2 = Module.finrank F V ∧ N i = complement L) ∧
      (∀ L : Submodule F V, Module.finrank F L + 2 = Module.finrank F V →
        (((support f) \ (complement L)).card = 2 ^ (Module.finrank F V - 4) ↔
          ∃ i, N i = complement L)) ∧
      (∀ i, (N i).card = 3 * 2 ^ (Module.finrank F V - 2)) ∧
      (∀ x ∈ support f, ∃! i, x ∉ N i) := by
  classical
  let e := (Fintype.equivFinOfCardEq card_blindPair).symm
  let N := fun i => complement ((blindPlane (e i)).comap f)
  have hcomp : Function.Injective (complement : Submodule F V → Finset V) := by
    intro L M h
    ext x
    have he : x ∈ complement L ↔ x ∈ complement M := by rw [h]
    simp only [mem_complement] at he
    exact not_iff_not.mp he
  have hdim (i : Fin 10) :
      Module.finrank F ((blindPlane (e i)).comap f) + 2 = Module.finrank F V := by
    have h := finrank_comap_add_four f hf (blindPlane (e i))
    rw [finrank_blindPlane] at h
    omega
  refine ⟨N, ?_, fun i => ⟨_, hdim i, rfl⟩, ?_, fun i => card_complement _ (hdim i), ?_⟩
  · intro i j h
    have he := hcomp h
    apply e.injective
    apply blindPlane_injective
    rw [← range_on_comap f hf (blindPlane (e i)), ← range_on_comap f hf (blindPlane (e j)), he]
  · intro L hL
    rw [(directed_loss f hf L hL).2]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨e.symm p, by simp [N, hp]⟩
    · rintro ⟨i, hi⟩
      exact ⟨e i, (hcomp hi).symm⟩
  · intro x hx
    have hd := mem_support.mp hx
    obtain ⟨p, hp⟩ := (detected_iff_exists_pairSum (f x)).mp hd
    have hmem (i : Fin 10) : x ∉ N i ↔ f x = pairSum (e i) := by
      simpa only [N, mem_complement, not_not, Submodule.mem_comap, mem_blindPlane] using
        detected_in_blindPlane (e i) (f x) hd
    refine ⟨e.symm p, (hmem _).mpr (by simpa only [Equiv.apply_symm_apply] using hp.symm), ?_⟩
    intro i hi
    apply e.injective
    apply pairSum_injective
    simpa only [Equiv.apply_symm_apply, hp] using ((hmem i).mp hi).symm

end Pullback

end LMeta59477Geometry

namespace LMeta59477Generator

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]
  [FiniteDimensional (ZMod 2) K]

theorem exists_independent_four_powers (hdim : 4 ≤ Module.finrank (ZMod 2) K) :
    ∃ t : K, LinearIndependent (ZMod 2) (fun i : Fin 4 => t ^ i.val) := by
  obtain ⟨t, ht⟩ := Field.exists_primitive_element_of_finite_bot (ZMod 2) K
  let basis : PowerBasis (ZMod 2) K :=
    PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral t) ht
  have hfour : 4 ≤ basis.dim := by simpa only [basis.finrank] using hdim
  let embed := Fin.castLEEmb hfour
  refine ⟨basis.gen, ?_⟩
  have hind := basis.basis.linearIndependent.comp embed embed.injective
  convert hind using 1
  funext i
  exact (basis.basis_eq_pow (embed i)).symm

private theorem eval_mul_surjective {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {v : ι → E} (hv : LinearIndependent F v)
    (bit : E →ₗ[F] F) (hbit : bit ≠ 0) :
    Function.Surjective (fun (w : E) (i : ι) => bit (v i * w)) := by
  classical
  let pairing : E →ₗ[F] Module.Dual F E :=
    (bit.compRight F).comp (LinearMap.mul F E).flip
  obtain ⟨a, ha⟩ : ∃ a, bit a ≠ 0 := by
    simpa [Ne, LinearMap.ext_iff] using hbit
  have hinj : Function.Injective pairing := by
    refine (LinearMap.ker_eq_bot (f := pairing)).mp
      ((LinearMap.ker_eq_bot' (f := pairing)).mpr ?_)
    intro w hw
    by_contra hne
    have heval := DFunLike.congr_fun hw (a / w)
    change bit ((a / w) * w) = 0 at heval
    exact ha (by simpa only [div_mul_cancel₀ a hne] using heval)
  have hsurj : Function.Surjective pairing :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := pairing)
      (Subspace.dual_finrank_eq (K := F) (V := E)).symm).mp hinj
  intro target
  let vectors := Finsupp.linearCombination F v

  obtain ⟨f, hf⟩ := LinearMap.dualMap_surjective_of_injective
    (f := vectors) hv.finsuppLinearCombination_injective
    (Finsupp.linearCombination F target)
  obtain ⟨w, hw⟩ := hsurj f
  refine ⟨w, funext fun i => ?_⟩
  have heval := DFunLike.congr_fun hf (Finsupp.single i 1)
  change f (vectors (Finsupp.single i 1)) =
    Finsupp.linearCombination F target (Finsupp.single i 1) at heval
  rw [← hw] at heval
  change bit (vectors (Finsupp.single i 1) * w) = _ at heval
  simpa only [vectors, Finsupp.linearCombination_single, one_smul] using heval

theorem four_bit_map_surjective (t : K)
    (ht : LinearIndependent (ZMod 2) (fun i : Fin 4 => t ^ i.val))
    (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0) :
    Function.Surjective (fun w : K => ((bit w, bit (t * w)), (bit (t ^ 2 * w), bit (t ^ 3 * w)))) := by
  rintro ⟨⟨b₀, b₁⟩, ⟨b₂, b₃⟩⟩
  let target : Fin 4 → ZMod 2 := ![b₀, b₁, b₂, b₃]
  obtain ⟨w, hw⟩ := eval_mul_surjective ht bit hbit target
  have h₀ : bit (t ^ (0 : ℕ) * w) = b₀ := congrFun hw 0
  have h₁ : bit (t ^ (1 : ℕ) * w) = b₁ := congrFun hw 1
  have h₂ : bit (t ^ (2 : ℕ) * w) = b₂ := congrFun hw 2
  have h₃ : bit (t ^ (3 : ℕ) * w) = b₃ := congrFun hw 3
  exact ⟨w, Prod.ext
    (Prod.ext (by simpa only [pow_zero, one_mul] using h₀) (by simpa only [pow_one] using h₁))
    (Prod.ext h₂ h₃)⟩

end LMeta59477Generator

namespace LMeta59477Lift

open LMeta59477Geometry
open LMeta59477Bridge (PairIndex)

variable {K : Type} [Field K] [Algebra F K]

def pencil (u : PairIndex → K) (f : PairIndex → K →ₗ[F] F) : K →ₗ[F] Matrix2 :=
  let entry := fun i j => (f i).comp (LinearMap.mulRight F (u j))
  ((entry (0,0) (0,0)).prod (entry (0,0) (0,1))).prod
    ((entry (0,1) (0,0)).prod (entry (0,1) (0,1)))

def invertSet (S : Finset K) : Finset K := S.map ⟨Inv.inv, inv_injective⟩

@[simp] theorem mem_invertSet {S : Finset K} {x : K} : x ∈ invertSet S ↔ x⁻¹ ∈ S := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h
    simpa using hy
  · intro h
    exact Finset.mem_map.mpr ⟨x⁻¹, h, inv_inv x⟩

@[simp] theorem invertSet_invertSet (S : Finset K) : invertSet (invertSet S) = S := by
  ext x
  simp

@[simp] theorem invertSet_card (S : Finset K) : (invertSet S).card = S.card := Finset.card_map _

@[simp] theorem invertSet_subset {S T : Finset K} : invertSet S ⊆ invertSet T ↔ S ⊆ T :=
  Finset.map_subset_map

theorem invertSet_injective : Function.Injective (invertSet (K := K)) :=
  Finset.map_injective _

@[simp] theorem invertSet_sdiff [DecidableEq K] (S T : Finset K) :
    invertSet (S \ T) = invertSet S \ invertSet T := by
  ext x
  simp

private theorem det_rename (H : Matrix PairIndex PairIndex F) :
    H.det = H (0,0) (0,0) * H (0,1) (0,1) - H (0,0) (0,1) * H (0,1) (0,0) := by
  let e : Fin 2 ≃ PairIndex := (Equiv.uniqueProd (Fin 2) (Fin 1)).symm
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  rfl

variable [DecidableEq K] [FiniteDimensional F K] [Fintype K]

theorem support_eq (u : PairIndex → K) (f : PairIndex → K →ₗ[F] F) :
    LMeta59477Bridge.support u f = invertSet (support (pencil u f)) := by
  ext z
  rw [LMeta59477Bridge.mem_support_iff_det, mem_invertSet, mem_support,
    det_rename, sub_eq_zero]
  have h : ((1 + LMeta59477Bridge.evaluation u f z) (0,0) (0,0) *
    (1 + LMeta59477Bridge.evaluation u f z) (0,1) (0,1) =
    (1 + LMeta59477Bridge.evaluation u f z) (0,0) (0,1) *
    (1 + LMeta59477Bridge.evaluation u f z) (0,1) (0,0)) ↔
    Detected (pencil u f z⁻¹) := by
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide :
      ((0,0) : PairIndex) ≠ (0,1)), Matrix.one_apply_ne (by decide :
      ((0,1) : PairIndex) ≠ (0,0)), zero_add]
    rfl
  rw [h]
  refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
  rintro rfl
  exact not_detected_zero (by simpa using hz)

def IsMax (S : Finset K) : Prop :=
  (∃ u f, S = support (pencil u f)) ∧ ∀ u f, S ⊆ support (pencil u f) → S = support (pencil u f)

theorem maximal_iff {k : ℕ} (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F)
    (hb : bit ≠ 0) (ho : k % 2 = 1) (Z : Finset K) :
    LMeta59477Bridge.Maximal basis bit Z ↔ IsMax (invertSet Z) := by
  rw [LMeta59477Bridge.maximal_iff_maximal_support basis bit hb ho, IsMax]
  have hh (T : Finset K) : Z = invertSet T ↔ invertSet Z = T := by
    constructor
    · rintro rfl
      simp
    · rintro rfl
      simp
  have hs (T : Finset K) : Z ⊆ invertSet T ↔ invertSet Z ⊆ T := by
    rw [← invertSet_subset (S := Z) (T := invertSet T), invertSet_invertSet]
  simp only [support_eq, hh, hs]

end LMeta59477Lift

namespace LMeta59477Small

open Submodule
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

theorem mem_line (v x : V) :
    x ∈ Submodule.span (ZMod 2) {v} ↔ x = 0 ∨ x = v := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) t with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

theorem three (basis : Module.Basis (Fin 3) (ZMod 2) V) :
    ∃ L M : Submodule (ZMod 2) V, Module.finrank (ZMod 2) L = 1 ∧
      Module.finrank (ZMod 2) M = 1 ∧
      ∃ v : V, ∀ x, (x ∉ L ∧ x ∈ M) ↔ x = v := by
  let v := basis 0
  let w := basis 1
  have hn : w ≠ v := fun h => (by decide : (1 : Fin 3) ≠ 0) (basis.injective h)
  have hw : w ≠ 0 := basis.ne_zero 1
  refine ⟨Submodule.span (ZMod 2) {v}, Submodule.span (ZMod 2) {w},
    finrank_span_singleton (basis.ne_zero 0), finrank_span_singleton hw, w, ?_⟩
  intro x
  simp only [mem_line]
  constructor
  · rintro ⟨hl, hx | hx⟩
    · exact (hl (Or.inl hx)).elim
    · exact hx
  · rintro rfl
    exact ⟨fun h => h.elim hw hn, Or.inr rfl⟩

end LMeta59477Small

namespace LMeta59477Model

variable {V : Type*} {A Full Cod : Finset V → Prop} {n m : ℕ}

def Maximal (A : Finset V → Prop) (S : Finset V) : Prop :=
  A S ∧ ∀ T, A T → S ⊆ T → S = T

theorem classify
    (split : ∀ T, A T → Full T ∨ ∃ C, Cod C ∧ T ⊆ C)
    (af : ∀ T, Full T → A T) (ac : ∀ T, Cod T → A T)
    (fn : ∀ T, Full T → T.card = n) (cm : ∀ T, Cod T → T.card = m)
    (lt : n < m) (esc : ∀ S C, Full S → Cod C → ¬ S ⊆ C)
    (S : Finset V) : Maximal A S ↔ Full S ∨ Cod S := by
  constructor
  · rintro ⟨hS, hmax⟩
    obtain h | ⟨C, hc, sub⟩ := split S hS
    · exact Or.inl h
    · exact Or.inr (hmax C (ac C hc) sub ▸ hc)
  · intro sc
    refine ⟨sc.elim (af S) (ac S), ?_⟩
    intro T ht st
    obtain f | ⟨C, hc, tc⟩ := split T ht
    · apply Finset.eq_of_subset_of_card_le st
      rcases sc with fs | cs
      · rw [fn T f, fn S fs]
      · rw [fn T f, cm S cs]
        exact lt.le
    · rcases sc with fs | cs
      · exact (esc S C fs hc (st.trans tc)).elim
      · have he : S = C := Finset.eq_of_subset_of_card_le (st.trans tc) (by rw [cm S cs, cm C hc])
        exact Finset.Subset.antisymm st (he ▸ tc)

theorem sdiff_nonempty_of_not_subset [DecidableEq V] {S T : Finset V} (h : ¬ S ⊆ T) :
    (S \ T).Nonempty := Finset.sdiff_nonempty.mpr h

end LMeta59477Model

namespace LMeta59477Lift

open LMeta59477Geometry

variable {K : Type} [Field K] [DecidableEq K]

def Result (k : ℕ) (M : Finset K → Prop) : Prop :=
  let δ := 2^(k-4)
  (∀ S T : Finset K, M S → M T → S ≠ T → δ ≤ (S \ T).card) ∧
  (∃ S T : Finset K, M S ∧ M T ∧ S ≠ T ∧ (S \ T).card = δ) ∧
  (5 ≤ k → ∀ S : Finset K, M S → S.card = 5*2^(k-3) →
    ∃ N : Fin 10 → Finset K, Function.Injective N ∧
      (∀ T : Finset K, (M T ∧ (S \ T).card = δ) ↔ ∃ i, N i = T) ∧
      (∀ i, (N i).card = 3*2^(k-2)) ∧
      (∀ z ∈ S, ∃! i : Fin 10, z ∉ N i))

theorem transport {k : ℕ} {M P : Finset K → Prop}
    (h : ∀ S, M S ↔ P (invertSet S)) (base : Result k P) : Result k M := by
  obtain ⟨bound, attain, neighbors⟩ := base
  have memInv {S : Finset K} {z : K} : z ∈ invertSet S ↔ z⁻¹ ∈ S :=
    Finset.mem_map_equiv (f := Equiv.inv K)
  have invInv (S : Finset K) : invertSet (invertSet S) = S := by
    ext z
    simp only [memInv, inv_inv]
  have invInj : Function.Injective (invertSet (K := K)) :=
    Function.LeftInverse.injective invInv
  have cardInv (S : Finset K) : (invertSet S).card = S.card := Finset.card_map _
  have hc (S T : Finset K) : (invertSet S \ invertSet T).card = (S \ T).card := by
    simp only [invertSet, ← Finset.map_sdiff, Finset.card_map]
  refine ⟨?_, ?_, ?_⟩
  · intro S T hS hT hne
    rw [← hc S T]
    exact bound _ _ ((h S).mp hS) ((h T).mp hT) (fun e => hne (invInj e))
  · obtain ⟨S, T, hS, hT, hne, hd⟩ := attain
    exact ⟨invertSet S, invertSet T, (h _).mpr (by simpa only [invInv] using hS),
      (h _).mpr (by simpa only [invInv] using hT), fun e => hne (invInj e), (hc S T).trans hd⟩
  · intro hk S hS hs
    obtain ⟨N, hi, hall, hcard, hp⟩ :=
      neighbors hk (invertSet S) ((h S).mp hS) ((cardInv S).trans hs)
    refine ⟨fun i => invertSet (N i), invInj.comp hi, ?_, ?_, ?_⟩
    · intro T
      rw [h T, ← hc S T, hall (invertSet T)]
      exact exists_congr fun i => ⟨fun e => (congrArg invertSet e).trans (invInv T),
        fun e => invInj (e.trans (invInv T).symm)⟩
    · intro i
      exact (cardInv (N i)).trans (hcard i)
    · intro z hz
      obtain ⟨i, hzi, hu⟩ := hp z⁻¹ (memInv.mpr (by simpa only [inv_inv] using hz))
      exact ⟨i, fun e => hzi (memInv.mp e), fun j hj => hu j (fun e => hj (memInv.mpr e))⟩

end LMeta59477Lift

namespace LMeta59477Lift

open LMeta59477Geometry
open LMeta59477Bridge (PairIndex)

variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K] [Fintype K]

def Admitted (S : Finset K) : Prop := ∃ u f, S = support (pencil u f)

def Full (S : Finset K) : Prop :=
  ∃ u f, Function.Surjective (pencil u f) ∧ S = support (pencil u f)

def Cod (S : Finset K) : Prop :=
  ∃ L : Submodule F K, Module.finrank F L + 2 = Module.finrank F K ∧ S = complement L

theorem numeric (k : ℕ) (hk : 3 ≤ k) : 5 * 2^(k-3) < 3 * 2^(k-2) := by
  have h : k-2 = k-3+1 := by omega
  rw [h, pow_succ]
  have : 0 < (2:ℕ)^(k-3) := pow_pos (by decide) _
  omega

theorem classify_of_data
    (hk : 3 ≤ Module.finrank F K)
    (lower : ∀ (u : PairIndex → K) (f : PairIndex → K →ₗ[F] F),
      ¬Function.Surjective (pencil u f) → ∃ T, Cod T ∧ support (pencil u f) ⊆ T)
    (realize : ∀ C : Finset K, Cod C → Admitted C)
    (fcard : ∀ S : Finset K, Full S → S.card = 5 * 2^(Module.finrank F K-3))
    (ccard : ∀ S : Finset K, Cod S → S.card = 3 * 2^(Module.finrank F K-2))
    (outside : ∀ S C : Finset K, Full S → Cod C → ¬ S ⊆ C)
    (S : Finset K) : IsMax S ↔ Full S ∨ Cod S := by
  have split (T : Finset K) (h : Admitted T) : Full T ∨ ∃ C, Cod C ∧ T ⊆ C := by
    obtain ⟨u, f, rfl⟩ := h
    by_cases hh : Function.Surjective (pencil u f)
    · exact Or.inl ⟨u, f, hh, rfl⟩
    · exact Or.inr (lower u f hh)
  have liftF (T : Finset K) (h : Full T) : Admitted T := by
    obtain ⟨u, f, _, rfl⟩ := h
    exact ⟨u, f, rfl⟩
  rw [← LMeta59477Model.classify split liftF realize fcard ccard (numeric _ hk) outside S]
  constructor
  · rintro ⟨s, m⟩
    refine ⟨s, ?_⟩
    rintro T ⟨u, f, rfl⟩ st
    exact m u f st
  · rintro ⟨s, m⟩
    exact ⟨s, fun u f => m _ ⟨u, f, rfl⟩⟩

end LMeta59477Lift

namespace LMeta59477Lift

open LMeta59477Geometry

variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K] [Fintype K] [DecidableEq K]

def Near (k : ℕ) (S : Finset K) : Prop :=
  ∃ N : Fin 10 → Finset K, Function.Injective N ∧
    (∀ i, Cod (N i)) ∧
    (∀ C, Cod C → ((S \ C).card = 2^(k-4) ↔ ∃ i, N i = C)) ∧
    (∀ i, (N i).card = 3*2^(k-2)) ∧ (∀ x ∈ S, ∃! i, x ∉ N i)

theorem finish {k : ℕ} (hk : 3 ≤ k) (ho : k%2=1)
    (classify : ∀ S : Finset K, IsMax S ↔ Full S ∨ Cod S)
    (bound : ∀ S T : Finset K, IsMax S → IsMax T → S ≠ T → 2^(k-4) ≤ (S \ T).card)
    (small : k = 3 → ∃ S T : Finset K, Cod S ∧ Cod T ∧ (S \ T).card = 1)
    (exFull : 5 ≤ k → ∃ S : Finset K, Full S)
    (ccard : ∀ C : Finset K, Cod C → C.card = 3*2^(k-2))
    (near : ∀ S : Finset K, Full S → Near k S)
    (apart : 5 ≤ k → ∀ S T : Finset K, Full S → Full T → S ≠ T → (S \ T).card ≠ 2^(k-4)) :
    Result k (IsMax (K := K)) := by
  have diff (S T : Finset K) (he : (S \ T).card = 2^(k-4)) : S ≠ T := by
    rintro rfl
    have hzero : 0 = (2 : ℕ) ^ (k - 4) := by simpa using he
    exact (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hzero.symm
  refine ⟨bound, ?_, ?_⟩
  · by_cases hs : k = 3
    · obtain ⟨S, T, cS, cT, hd⟩ := small hs
      have he : (S \ T).card = 2^(k-4) := by simpa [hs] using hd
      exact ⟨S, T, (classify S).mpr (.inr cS), (classify T).mpr (.inr cT), diff _ _ he, he⟩
    · obtain ⟨S, fs⟩ := exFull (by omega)
      obtain ⟨N, _, ci, hn, _, _⟩ := near S fs
      have he := (hn (N 0) (ci 0)).mpr ⟨0, rfl⟩
      exact ⟨S, N 0, (classify _).mpr (.inl fs), (classify _).mpr (.inr (ci 0)), diff _ _ he, he⟩
  · intro hk5 S ms hs
    have fs : Full S := (classify _).mp ms |>.resolve_right (fun c =>
      (numeric k hk).ne (hs.symm.trans (ccard S c)))
    obtain ⟨N, hi, ci, hn, hc, hp⟩ := near S fs
    refine ⟨N, hi, ?_, hc, hp⟩
    intro T
    constructor
    · rintro ⟨ht, he⟩
      rcases (classify _).mp ht with ft | ct
      · exact (apart hk5 S T fs ft (diff S T he) he).elim
      · exact (hn T ct).mp he
    · rintro ⟨i, rfl⟩
      exact ⟨(classify _).mpr (.inr (ci i)), (hn _ (ci i)).mpr ⟨i, rfl⟩⟩

end LMeta59477Lift

namespace LMeta59477Field

open LMeta59477Bridge (PairIndex)
open LMeta59477Geometry (F Detected)
open LMeta59477Lift (pencil)

theorem exists_annihilator_pair {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (L : Submodule F V)
    (hL : Module.finrank F L + 2 = Module.finrank F V) :
    ∃ ℓ₀ ℓ₁ : V →ₗ[F] F,
      Function.Surjective (fun w => (ℓ₀ w, ℓ₁ w)) ∧
      ∀ w, w ∈ L ↔ ℓ₀ w = 0 ∧ ℓ₁ w = 0 := by
  have hq := L.finrank_quotient_add_finrank
  have hdim : Module.finrank F (V ⧸ L) = Module.finrank F (F × F) := by
    rw [Module.finrank_prod, Module.finrank_self]
    omega
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim
  let q := e.toLinearMap.comp L.mkQ
  refine ⟨(LinearMap.fst F F F).comp q, (LinearMap.snd F F F).comp q, ?_, ?_⟩
  · exact e.surjective.comp L.mkQ_surjective
  · intro w
    change w ∈ L ↔ (e (L.mkQ w)).1 = 0 ∧ (e (L.mkQ w)).2 = 0
    rw [← Submodule.Quotient.mk_eq_zero L, ← L.mkQ_apply, ← e.map_eq_zero_iff]
    exact Prod.ext_iff

variable {K : Type} [Field K] [Algebra F K]

private def mulForm (bit : K →ₗ[F] F) : K →ₗ[F] (K →ₗ[F] F) :=
  (LinearMap.mul F K).compr₂ₛₗ bit

@[simp] private theorem mulForm_apply (bit : K →ₗ[F] F) (A w : K) :
    mulForm bit A w = bit (A * w) := rfl

variable [FiniteDimensional F K]

private theorem mulForm_surjective (bit : K →ₗ[F] F) (hbit : bit ≠ 0) :
    Function.Surjective (mulForm bit) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := mulForm bit) (Subspace.dual_finrank_eq (K := F) (V := K)).symm).mp
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro A hA
  by_contra hn
  apply hbit
  apply LinearMap.ext
  intro w
  simpa [← mul_assoc, hn] using LinearMap.congr_fun hA (A⁻¹ * w)

private theorem detected_rows : ∀ a b c : F,
    Detected ((a, b), (a + b, b + c)) ↔ a ≠ 0 ∨ c ≠ 0 := by decide

theorem exists_pencil_for_pair (bit ℓ₀ ℓ₁ : K →ₗ[F] F) (hbit : bit ≠ 0) (h₀ : ℓ₀ ≠ 0) :
    ∃ (u : PairIndex → K) (f : PairIndex → K →ₗ[F] F),
      ∀ w, Detected (pencil u f w) ↔ ℓ₀ w ≠ 0 ∨ ℓ₁ w ≠ 0 := by
  obtain ⟨A, rfl⟩ := mulForm_surjective bit hbit ℓ₀
  obtain ⟨B, rfl⟩ := mulForm_surjective bit hbit ℓ₁
  have hA : A ≠ 0 := by
    rintro rfl
    exact h₀ (map_zero (mulForm bit))
  let : Finite K := Module.finite_of_finite F
  let : CharP K 2 := charP_of_injective_ringHom (algebraMap F K).injective 2
  obtain ⟨t, ht⟩ := surjective_frobenius K 2 (A⁻¹ * B)
  change t ^ 2 = A⁻¹ * B at ht
  have hAt : A * t ^ 2 = B := by rw [ht, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]
  refine ⟨fun i => ![1, t] i.2, fun i => ![mulForm bit A, mulForm bit (A * (1 + t))] i.2, ?_⟩
  intro w
  let a := bit (A * w)
  let b := bit (A * t * w)
  let c := bit (B * w)
  have h₀₁ : bit (A * (w * t)) = b := by rw [mul_comm w t, ← mul_assoc]
  have h₁₀ : bit (A * (1 + t) * w) = a + b := by simp [a, b, mul_add, add_mul]
  have h₁₁ : bit (A * (1 + t) * (w * t)) = b + c := by
    have h : A * (1 + t) * (w * t) = A * t * w + (A * t ^ 2) * w := by ring
    simp only [h, hAt, map_add, b, c]
  change Detected ((bit (A * (w * 1)), bit (A * (w * t))),
      (bit (A * (1 + t) * (w * 1)), bit (A * (1 + t) * (w * t)))) ↔ a ≠ 0 ∨ c ≠ 0
  simpa only [mul_one, h₀₁, h₁₀, h₁₁] using (detected_rows a b c)

theorem exists_pencil_support_eq_complement [Fintype K] (bit : K →ₗ[F] F) (hbit : bit ≠ 0)
    (L : Submodule F K) (hL : Module.finrank F L + 2 = Module.finrank F K) :
    ∃ (u : PairIndex → K) (f : PairIndex → K →ₗ[F] F),
      LMeta59477Geometry.support (pencil u f) = LMeta59477Geometry.complement L := by
  obtain ⟨ℓ₀, ℓ₁, hsurj, hmem⟩ := exists_annihilator_pair L hL
  have h₀ : ℓ₀ ≠ 0 := by
    intro he
    obtain ⟨w, hw⟩ := hsurj (1, 0)
    simpa [he] using congrArg Prod.fst hw
  obtain ⟨u, f, hf⟩ := exists_pencil_for_pair bit ℓ₀ ℓ₁ hbit h₀
  refine ⟨u, f, Finset.ext fun w => ?_⟩
  simp only [LMeta59477Geometry.mem_support, LMeta59477Geometry.mem_complement, hf, hmem,
    not_and_or]

theorem exists_bridge_support_eq_invertSet_complement [DecidableEq K] [Fintype K]
    (bit : K →ₗ[F] F) (hbit : bit ≠ 0) (L : Submodule F K)
    (hL : Module.finrank F L + 2 = Module.finrank F K) :
    ∃ (u : PairIndex → K) (f : PairIndex → K →ₗ[F] F),
      LMeta59477Bridge.support u f =
        LMeta59477Lift.invertSet (LMeta59477Geometry.complement L) := by
  obtain ⟨u, f, h⟩ := exists_pencil_support_eq_complement bit hbit L hL
  exact ⟨u, f, by rw [LMeta59477Lift.support_eq, h]⟩

end LMeta59477Field

namespace LMeta59477Bridge

open scoped symmDiff

section NonzeroPoints

variable {V R : Type*} [Fintype V] [Zero R] [DecidableEq R]

def nonzeroPoints (f : V → R) : Finset V :=
  Finset.univ.filter (fun x => f x ≠ 0)

@[simp] theorem mem_nonzeroPoints {f : V → R} {x : V} :
    x ∈ nonzeroPoints f ↔ f x ≠ 0 := by
  simp [nonzeroPoints]

end NonzeroPoints

section DifferenceDegree

variable {V R : Type*} [AddCommGroup V] [CommRing R]

def DegreeLE : ℕ → (V → R) → Prop
  | 0, f => ∀ x y, f x = f y
  | d + 1, f => ∀ h, DegreeLE d (fwdDiff h f)

theorem DegreeLE.succ {d : ℕ} {f : V → R} (hf : DegreeLE d f) : DegreeLE (d + 1) f := by
  induction d generalizing f with
  | zero =>
    intro h x y
    simp only [fwdDiff, hf (x + h) x, hf (y + h) y, sub_self]
  | succ d ih =>
    intro h
    exact ih (hf h)

theorem DegreeLE.const (d : ℕ) (c : R) : DegreeLE d (fun _ : V => c) := by
  induction d with
  | zero => intro x y; rfl
  | succ d ih => exact ih.succ

theorem DegreeLE.add {d : ℕ} {f g : V → R} (hf : DegreeLE d f) (hg : DegreeLE d g) :
    DegreeLE d (f + g) := by
  induction d generalizing f g with
  | zero =>
    intro x y
    simp only [Pi.add_apply, hf x y, hg x y]
  | succ d ih =>
    intro h
    rw [fwdDiff_add]
    exact ih (hf h) (hg h)

theorem DegreeLE.smul {d : ℕ} {f : V → R} (hf : DegreeLE d f) (c : R) :
    DegreeLE d (c • f) := by
  induction d generalizing f with
  | zero =>
    intro x y
    change c • f x = c • f y
    rw [hf x y]
  | succ d ih =>
    intro h
    rw [fwdDiff_const_smul]
    exact ih (hf h)

theorem DegreeLE.sub {d : ℕ} {f g : V → R} (hf : DegreeLE d f) (hg : DegreeLE d g) :
    DegreeLE d (f - g) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hf.add (hg.smul (-1))

theorem DegreeLE.translate {d : ℕ} {f : V → R} (hf : DegreeLE d f) (t : V) :
    DegreeLE d (fun x => f (x + t)) := by
  induction d generalizing f with
  | zero =>
    intro x y
    exact hf (x + t) (y + t)
  | succ d ih =>
    intro h
    have heq : fwdDiff h (fun x => f (x + t)) = fun x => fwdDiff h f (x + t) :=
      funext (fwdDiff_comp_add h f t)
    rw [heq]
    exact ih (hf h)

theorem DegreeLE.mul {d e : ℕ} {f g : V → R} (hf : DegreeLE d f) (hg : DegreeLE e g) :
    DegreeLE (d + e) (f * g) := by
  induction d generalizing e f g with
  | zero =>
    have heq : f * g = f 0 • g := by
      funext x
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hf x 0]
    simpa only [Nat.zero_add, heq] using hg.smul (f 0)
  | succ d ih =>
    induction e generalizing g with
    | zero =>
      have heq : f * g = g 0 • f := by
        funext x
        simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hg x 0, mul_comm]
      simpa only [Nat.add_zero, heq] using hf.smul (g 0)
    | succ e ihe =>
      intro h
      have heq : fwdDiff h (f * g) =
          f * fwdDiff h g + fwdDiff h f * (fun x => g (x + h)) := by
        funext x
        simp only [fwdDiff, Pi.mul_apply, Pi.add_apply]
        ring
      rw [heq]
      apply (ihe (hg h)).add
      rw [Nat.succ_add, ← Nat.add_succ]
      exact ih (hf h) (hg.translate h)

variable [Fintype V] [DecidableEq R]

private theorem nonzeroPoints_eq_univ {f : V → R} (hf : DegreeLE 0 f)
    (hnz : (nonzeroPoints f).Nonempty) : nonzeroPoints f = Finset.univ := by
  obtain ⟨x, hx⟩ := hnz
  ext y
  simp [hf y x, mem_nonzeroPoints.mp hx]

private theorem fwdDiff_card_le (h : V) (f : V → R) :
    (nonzeroPoints (fwdDiff h f)).card ≤ 2 * (nonzeroPoints f).card := by
  classical
  let translated : Finset V := nonzeroPoints (fun x => f (x + h))
  have htranslate : translated = (nonzeroPoints f).map (Equiv.addRight h).symm.toEmbedding := by
    ext x
    simp only [translated, mem_nonzeroPoints, Finset.mem_map_equiv, Equiv.symm_symm,
      Equiv.coe_addRight]
  have hsub : nonzeroPoints (fwdDiff h f) ⊆ translated ∪ nonzeroPoints f := by
    intro x hx
    simp only [translated, Finset.mem_union, mem_nonzeroPoints] at hx ⊢
    by_contra! hn
    exact hx (sub_eq_zero.mpr (hn.1.trans hn.2.symm))
  calc
    _ ≤ (translated ∪ nonzeroPoints f).card := Finset.card_le_card hsub
    _ ≤ translated.card + (nonzeroPoints f).card := Finset.card_union_le _ _
    _ = _ := by rw [htranslate, Finset.card_map, two_mul]

theorem card_le_pow_mul_weight {d : ℕ} {f : V → R} (hf : DegreeLE d f)
    (hnz : (nonzeroPoints f).Nonempty) : Fintype.card V ≤ 2 ^ d * (nonzeroPoints f).card := by
  induction d generalizing f with
  | zero => simp [nonzeroPoints_eq_univ hf hnz]
  | succ d ih =>
    by_cases hc : ∀ x y, f x = f y
    · rw [nonzeroPoints_eq_univ hc hnz, Finset.card_univ]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    · push Not at hc
      obtain ⟨x, y, hxy⟩ := hc
      have hdiff : (nonzeroPoints (fwdDiff (y - x) f)).Nonempty := by
        refine ⟨x, mem_nonzeroPoints.mpr ?_⟩
        have hxy' : x + (y - x) = y := by abel
        simpa only [fwdDiff, hxy'] using sub_ne_zero.mpr hxy.symm
      calc
        Fintype.card V ≤ 2 ^ d * (nonzeroPoints (fwdDiff (y - x) f)).card :=
          ih (hf (y - x)) hdiff
        _ ≤ 2 ^ d * (2 * (nonzeroPoints f).card) := Nat.mul_le_mul_left _ (fwdDiff_card_le _ _)
        _ = _ := by rw [pow_succ, mul_assoc]

end DifferenceDegree

variable {K : Type} [Field K] [Algebra (ZMod 2) K]

noncomputable def indicator (u : PairIndex → K) (f : PairIndex → K →ₗ[(ZMod 2)] (ZMod 2)) (w : K) : (ZMod 2) :=
  score (fun i j => f i (w * u j))

private theorem indicator_apply (u : PairIndex → K) (f : PairIndex → K →ₗ[(ZMod 2)] (ZMod 2)) (w : K) :
    indicator u f w =
      f (0, 0) (w * u (0, 0)) + f (0, 1) (w * u (0, 1)) +
        (f (0, 0) (w * u (0, 0)) * f (0, 1) (w * u (0, 1)) -
         f (0, 0) (w * u (0, 1)) * f (0, 1) (w * u (0, 0))) := by
  let H : Matrix PairIndex PairIndex (ZMod 2) := fun i j => f i (w * u j)
  change score H = _
  rw [score_eq_diagonal_add_det H, det_pair H]

@[simp] theorem indicator_zero (u : PairIndex → K) (f : PairIndex → K →ₗ[(ZMod 2)] (ZMod 2)) :
    indicator u f 0 = 0 := by
  simp [indicator_apply]

theorem indicator_degree (u : PairIndex → K) (f : PairIndex → K →ₗ[(ZMod 2)] (ZMod 2)) :
    DegreeLE 2 (indicator u f) := by
  let entry (i j : PairIndex) : K → (ZMod 2) := fun w => f i (w * u j)
  have hentry (i j : PairIndex) : DegreeLE 1 (entry i j) := by
    intro t x y
    simp only [entry, fwdDiff, add_mul, map_add, add_sub_cancel_left]
  have hpoly : indicator u f = entry (0, 0) (0, 0) + entry (0, 1) (0, 1) +
      (entry (0, 0) (0, 0) * entry (0, 1) (0, 1) - entry (0, 0) (0, 1) * entry (0, 1) (0, 0)) :=
    funext (indicator_apply u f)
  rw [hpoly]
  exact ((hentry (0, 0) (0, 0)).succ.add (hentry (0, 1) (0, 1)).succ).add
    (((hentry (0, 0) (0, 0)).mul (hentry (0, 1) (0, 1))).sub
      ((hentry (0, 0) (0, 1)).mul (hentry (0, 1) (0, 0))))

variable [DecidableEq K] [FiniteDimensional (ZMod 2) K]

theorem inv_mem_support_iff {u : PairIndex → K} {f : PairIndex → K →ₗ[(ZMod 2)] (ZMod 2)} {w : K} :
    w⁻¹ ∈ support u f ↔ indicator u f w ≠ 0 := by
  have heval : score (evaluation u f w⁻¹) = indicator u f w := by
    change score (fun i j => f i ((w⁻¹)⁻¹ * u j)) = indicator u f w
    rw [inv_inv]
    rfl
  rw [mem_support, heval]
  refine ⟨And.right, fun hw => ⟨inv_ne_zero ?_, hw⟩⟩
  rintro rfl
  exact hw (indicator_zero u f)

section FiniteDomain

variable [Fintype K]

omit [DecidableEq K] [FiniteDimensional (ZMod 2) K] in
private theorem pow_sub_le_weight {k d : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K) (hd : d ≤ k)
    {p : K → (ZMod 2)} (hp : DegreeLE d p) (hnz : (nonzeroPoints p).Nonempty) :
    2 ^ (k - d) ≤ (nonzeroPoints p).card := by
  have hcard : Fintype.card K = 2 ^ k := by
    rw [Module.card_eq_pow_finrank (K := (ZMod 2)), Module.finrank_eq_card_basis basis, Fintype.card_fin,
      ZMod.card]
  have h := card_le_pow_mul_weight hp hnz
  rw [hcard, ← Nat.add_sub_of_le hd, pow_add] at h
  exact Nat.le_of_mul_le_mul_left h (by positivity)

private theorem nonzeroPoints_sub_indicator (u v : PairIndex → K)
    (f g : PairIndex → K →ₗ[(ZMod 2)] (ZMod 2)) :
    nonzeroPoints (indicator u f - indicator v g) =
      (support u f ∆ support v g).map (Equiv.inv K).toEmbedding := by
  ext w
  simp only [mem_nonzeroPoints, Pi.sub_apply, Finset.mem_map_equiv, Equiv.inv_symm,
    Equiv.inv_apply, Finset.mem_symmDiff, inv_mem_support_iff]
  exact (show ∀ a b : (ZMod 2), a - b ≠ 0 ↔ (a ≠ 0 ∧ ¬ b ≠ 0) ∨ (b ≠ 0 ∧ ¬ a ≠ 0) by decide) _ _

private theorem nonzeroPoints_sdiff_indicator (u v : PairIndex → K)
    (f g : PairIndex → K →ₗ[(ZMod 2)] (ZMod 2)) :
    nonzeroPoints (indicator u f * ((fun _ : K => (1 : (ZMod 2))) - indicator v g)) =
      (support u f \ support v g).map (Equiv.inv K).toEmbedding := by
  ext w
  simp only [mem_nonzeroPoints, Pi.mul_apply, Pi.sub_apply, Finset.mem_map_equiv,
    Equiv.inv_symm, Equiv.inv_apply, Finset.mem_sdiff, inv_mem_support_iff]
  exact (show ∀ a b : (ZMod 2), a * (1 - b) ≠ 0 ↔ a ≠ 0 ∧ ¬ b ≠ 0 by decide) _ _

end FiniteDomain

theorem card_symmDiff_support_ge {k : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K) (hk : 2 ≤ k)
    {u v : PairIndex → K} {f g : PairIndex → K →ₗ[(ZMod 2)] (ZMod 2)} (hne : support u f ≠ support v g) :
    2 ^ (k - 2) ≤ (support u f ∆ support v g).card := by
  let _ : Finite K := Module.finite_of_finite (ZMod 2)
  let _ := Fintype.ofFinite K
  have hnz : (nonzeroPoints (indicator u f - indicator v g)).Nonempty := by
    rw [nonzeroPoints_sub_indicator, Finset.map_nonempty]
    exact Finset.symmDiff_nonempty.mpr hne
  simpa only [nonzeroPoints_sub_indicator, Finset.card_map] using
    pow_sub_le_weight basis hk ((indicator_degree u f).sub (indicator_degree v g)) hnz

theorem card_sdiff_support_ge_of_card_eq {k : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K) (hk : 3 ≤ k)
    {u v : PairIndex → K} {f g : PairIndex → K →ₗ[(ZMod 2)] (ZMod 2)} (hne : support u f ≠ support v g)
    (hcard : (support u f).card = (support v g).card) :
    2 ^ (k - 3) ≤ (support u f \ support v g).card := by
  have hsame := Finset.card_sdiff_eq_card_sdiff_iff.mpr hcard
  have hsymm : (support u f ∆ support v g).card = 2 * (support u f \ support v g).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, ← hsame, two_mul]
  have hbound := card_symmDiff_support_ge basis (by omega) hne
  have hpow : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
    rw [show k - 2 = (k - 3) + 1 by omega, pow_succ, mul_comm]
  rw [hpow, hsymm] at hbound
  exact Nat.le_of_mul_le_mul_left hbound (by decide)

theorem card_sdiff_maximal_ge {k : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K)
    (bit : K →ₗ[(ZMod 2)] (ZMod 2)) (hbit : bit ≠ 0) (hk : 3 ≤ k) (odd : k % 2 = 1)
    (S T : Finset K) (hS : Maximal basis bit S) (hT : Maximal basis bit T) (hne : S ≠ T) :
    2 ^ (k - 4) ≤ (S \ T).card := by
  obtain ⟨⟨u, f, hS_eq⟩, hS_max⟩ := (maximal_iff_maximal_support basis bit hbit odd S).mp hS
  obtain ⟨⟨v, g, hT_eq⟩, _⟩ := (maximal_iff_maximal_support basis bit hbit odd T).mp hT
  have hnonempty : (S \ T).Nonempty := Finset.sdiff_nonempty.mpr fun hsub =>
    hne ((hS_max v g (hsub.trans hT_eq.le)).trans hT_eq.symm)
  by_cases hk4 : 4 ≤ k
  · let _ : Finite K := Module.finite_of_finite (ZMod 2)
    let _ := Fintype.ofFinite K
    let p : K → (ZMod 2) := indicator u f * ((fun _ : K => (1 : (ZMod 2))) - indicator v g)
    have hp : DegreeLE 4 p :=
      (indicator_degree u f).mul ((DegreeLE.const 2 (1 : (ZMod 2))).sub (indicator_degree v g))
    have hpoints : nonzeroPoints p = (S \ T).map (Equiv.inv K).toEmbedding := by
      dsimp only [p]
      rw [nonzeroPoints_sdiff_indicator, ← hS_eq, ← hT_eq]
    have hnz : (nonzeroPoints p).Nonempty := by
      rw [hpoints, Finset.map_nonempty]
      exact hnonempty
    simpa only [hpoints, Finset.card_map] using pow_sub_le_weight basis hk4 hp hnz
  · have hk3 : k = 3 := by omega
    simpa [hk3] using Finset.card_pos.mpr hnonempty

end LMeta59477Bridge

namespace LMeta59477Actual

open LMeta59477Bridge (PairIndex)
open LMeta59477Geometry
open LMeta59477Lift (pencil Full Cod)

variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

theorem exists_surjective_pencil (bit : K →ₗ[F] F) (hbit : bit ≠ 0)
    (hk : 4 ≤ Module.finrank F K) :
    ∃ (u : PairIndex → K) (f : PairIndex → K →ₗ[F] F), Function.Surjective (pencil u f) := by
  obtain ⟨t, ht⟩ := LMeta59477Generator.exists_independent_four_powers hk
  let u : PairIndex → K := fun j => if j.2 = 0 then 1 else t
  let f : PairIndex → K →ₗ[F] F := fun i =>
    if i.2 = 0 then bit else bit.comp (LinearMap.mulRight F (t ^ 2))
  have heval (w : K) :
      pencil u f w = ((bit w, bit (t * w)), (bit (t ^ 2 * w), bit (t ^ 3 * w))) := by
    change ((bit (w * 1), bit (w * t)), (bit (w * 1 * t ^ 2), bit (w * t * t ^ 2))) = _
    have h₃ : w * t * t ^ 2 = t ^ 3 * w := by ring
    rw [h₃]
    simp only [mul_one, mul_comm w t, mul_comm w (t ^ 2)]
  refine ⟨u, f, fun H => ?_⟩
  obtain ⟨w, hw⟩ := LMeta59477Generator.four_bit_map_surjective t ht bit hbit H
  exact ⟨w, (heval w).trans hw⟩

variable [Fintype K]

theorem exists_full (bit : K →ₗ[F] F) (hbit : bit ≠ 0)
    (hk : 5 ≤ Module.finrank F K) : ∃ S : Finset K, Full S := by
  obtain ⟨u, f, hf⟩ := exists_surjective_pencil bit hbit (by omega)
  exact ⟨support (pencil u f), u, f, hf, rfl⟩

theorem lower_cover (hk : 3 ≤ Module.finrank F K)
    (u : PairIndex → K) (f : PairIndex → K →ₗ[F] F)
    (hf : ¬ Function.Surjective (pencil u f)) :
    ∃ T : Finset K, Cod T ∧ support (pencil u f) ⊆ T := by
  obtain ⟨L, hL, hsub⟩ := non_surjective_support_covered (pencil u f) hf (by omega)
  exact ⟨complement L, ⟨L, hL, rfl⟩, hsub⟩

theorem full_card (S : Finset K) (hS : Full S) :
    S.card = 5 * 2 ^ (Module.finrank F K - 3) := by
  obtain ⟨u, f, hf, rfl⟩ := hS
  exact card_support_of_surjective (pencil u f) hf

omit [FiniteDimensional F K] in
theorem cod_card (S : Finset K) (hS : Cod S) :
    S.card = 3 * 2 ^ (Module.finrank F K - 2) := by
  obtain ⟨L, hL, rfl⟩ := hS
  exact card_complement L hL

variable [DecidableEq K]

theorem full_cod_loss (S C : Finset K) (hS : Full S) (hC : Cod C) :
    2 ^ (Module.finrank F K - 4) ≤ (S \ C).card := by
  obtain ⟨u, f, hf, rfl⟩ := hS
  obtain ⟨L, hL, rfl⟩ := hC
  exact (directed_loss (pencil u f) hf L hL).1

theorem outside (S C : Finset K) (hS : Full S) (hC : Cod C) : ¬ S ⊆ C := by
  intro hsub
  have hloss := full_cod_loss S C hS hC
  rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty] at hloss
  exact (not_le_of_gt (pow_pos (by decide : (0 : ℕ) < 2) _)) hloss

theorem near (S : Finset K) (hS : Full S) :
    ∃ N : Fin 10 → Finset K, Function.Injective N ∧
      (∀ i, Cod (N i)) ∧
      (∀ C : Finset K, Cod C →
        ((S \ C).card = 2 ^ (Module.finrank F K - 4) ↔ ∃ i, N i = C)) ∧
      (∀ i, (N i).card = 3 * 2 ^ (Module.finrank F K - 2)) ∧
      (∀ x ∈ S, ∃! i, x ∉ N i) := by
  obtain ⟨u, f, hf, rfl⟩ := hS
  obtain ⟨N, hinj, hcod, hclose, hcard, hpart⟩ := ten_neighbors (pencil u f) hf
  refine ⟨N, hinj, fun i => hcod i, ?_, hcard, hpart⟩
  rintro C ⟨L, hL, rfl⟩
  exact hclose L hL

theorem small (hk : Module.finrank F K = 3) :
    ∃ S T : Finset K, Cod S ∧ Cod T ∧ (S \ T).card = 1 := by
  let basis := (Module.finBasis F K).reindex (finCongr hk)
  obtain ⟨L, M, hL, hM, v, hv⟩ := LMeta59477Small.three basis
  have he : complement L \ complement M = {v} := by
    ext x
    simpa only [Finset.mem_sdiff, mem_complement, not_not, Finset.mem_singleton] using hv x
  have hcod (P : Submodule F K) (hP : Module.finrank F P = 1) :
      Module.finrank F P + 2 = Module.finrank F K :=
    (congrArg (· + 2) hP).trans hk.symm
  exact ⟨complement L, complement M, ⟨L, hcod L hL, rfl⟩, ⟨M, hcod M hM, rfl⟩,
    by rw [he, Finset.card_singleton]⟩

end LMeta59477Actual

namespace LMeta59477Lift

open LMeta59477Geometry

variable {K : Type} [Field K] [Algebra F K] [DecidableEq K] [FiniteDimensional F K] [Fintype K]

theorem inv_diff_card (S T : Finset K) :
    (invertSet S \ invertSet T).card = (S \ T).card := by
  calc
    _ = (invertSet (S \ T)).card := congrArg Finset.card (invertSet_sdiff S T).symm
    _ = _ := invertSet_card _

theorem bound_actual {k : ℕ} (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F)
    (hb : bit ≠ 0) (hk : 3 ≤ k) (ho : k % 2 = 1) (S T : Finset K)
    (hS : IsMax S) (hT : IsMax T) (hne : S ≠ T) : 2^(k-4) ≤ (S \ T).card := by
  have BS := (maximal_iff basis bit hb ho (invertSet S)).mpr (by simpa using hS)
  have BT := (maximal_iff basis bit hb ho (invertSet T)).mpr (by simpa using hT)
  have val := LMeta59477Bridge.card_sdiff_maximal_ge basis bit hb hk ho (invertSet S) (invertSet T) BS BT
      (fun h => hne (invertSet_injective h))
  simpa only [inv_diff_card] using val

theorem apart_actual {k : ℕ} (basis : Module.Basis (Fin k) F K) (hk : 4 ≤ k)
    {S T : Finset K} (hS : Full S) (hT : Full T) (hne : S ≠ T) (hc : S.card = T.card) :
    (S \ T).card ≠ 2^(k-4) := by
  obtain ⟨u, f, _, rfl⟩ := hS
  obtain ⟨v, g, _, rfl⟩ := hT
  have a : LMeta59477Bridge.support u f ≠ LMeta59477Bridge.support v g := by
    simpa only [support_eq] using (fun h => hne (invertSet_injective h) :
      invertSet (support (pencil u f)) ≠ invertSet (support (pencil v g)))
  have c : (LMeta59477Bridge.support u f).card = (LMeta59477Bridge.support v g).card := by
    simpa only [support_eq, invertSet_card] using hc
  have h := LMeta59477Bridge.card_sdiff_support_ge_of_card_eq basis (by omega) a c
  rw [support_eq, support_eq, inv_diff_card] at h
  have he : k-3 = k-4+1 := by omega
  rw [he, pow_succ] at h
  have hp : 0 < (2:ℕ)^(k-4) := pow_pos (by decide) _
  omega

end LMeta59477Lift

namespace LMeta59477Solution

open LMeta59477Geometry LMeta59477Lift LMeta59477Actual

variable {K : Type} [Field K] [Algebra F K] [DecidableEq K] [FiniteDimensional F K] [Fintype K]

theorem solve (basis : Module.Basis (Fin (Module.finrank F K)) F K) (bit : K →ₗ[F] F)
    (hb : bit ≠ 0) (hk : 3 ≤ Module.finrank F K) (ho : Module.finrank F K % 2 = 1) :
    Result (Module.finrank F K) (LMeta59477Bridge.Maximal basis bit) := by
  have realize (C : Finset K) (h : Cod C) : Admitted C := by
    obtain ⟨L, hL, rfl⟩ := h
    obtain ⟨u, f, he⟩ := LMeta59477Field.exists_pencil_support_eq_complement bit hb L hL
    exact ⟨u, f, he.symm⟩
  apply transport (fun Z => maximal_iff basis bit hb ho Z)
  refine finish hk ho (classify_of_data hk (lower_cover hk) realize full_card cod_card outside)
    (bound_actual basis bit hb hk ho) small (exists_full bit hb) cod_card near ?_
  intro h5 S T hS hT hne
  exact apart_actual basis (by omega) hS hT hne ((full_card S hS).trans (full_card T hT).symm)

end LMeta59477Solution

end PEqualNP.Outside.L_meta_59477_aux

open PEqualNP.Outside.L_meta_59477_aux in
theorem PEqualNP.Outside.L_meta_59477 : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  3 ≤ k → k % 2 = 1 →
    ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
      let M := maximal basis bit
      let delta : ℕ := 2^(k-4)
      (∀ S T : Finset K, M S → M T → S ≠ T → delta ≤ (S \ T).card) ∧
      (∃ S T : Finset K, M S ∧ M T ∧ S ≠ T ∧ (S \ T).card = delta) ∧
      (5 ≤ k → ∀ S : Finset K, M S → S.card = 5*2^(k-3) →
        ∃ N : Fin 10 → Finset K, Function.Injective N ∧
          (∀ T : Finset K, (M T ∧ (S \ T).card = delta) ↔ ∃ i, N i = T) ∧
          (∀ i, (N i).card = 3*2^(k-2)) ∧
          (∀ z ∈ S, ∃! i : Fin 10, z ∉ N i))) := by
  intro nonlinear depths fits F K instK decK alg fd k serves maximal hk ho basis bit hb
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI := Fintype.ofFinite K
  exact LMeta59477Solution.solve basis bit hb hk ho
