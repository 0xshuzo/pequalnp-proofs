import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.LinearAlgebra.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_796_aux

-- The complete bipartite inputs and their edge encoding.

namespace MatchingCut796

variable {N : ℕ}

abbrev Left (side : Fin N → Bool) := { v : Fin N // side v = false }
abbrev Right (side : Fin N → Bool) := { v : Fin N // side v = true }

def Matches (side : Fin N → Bool) : Prop :=
  ∃ p : Equiv.Perm (Fin N), ∀ v : Fin N,
    p (p v) = v ∧ p v ≠ v ∧ (v < p v → side v ≠ side (p v))

private theorem switches {side : Fin N → Bool} {p : Equiv.Perm (Fin N)}
    (h : ∀ v, p (p v) = v ∧ p v ≠ v ∧ (v < p v → side v ≠ side (p v)))
    (v : Fin N) : side (p v) = !side v := by
  have different : side v ≠ side (p v) := by
    rcases lt_or_gt_of_ne (h v).2.1.symm with forward | backward
    · exact (h v).2.2 forward
    · have reverse : p v < p (p v) := by simpa [(h v).1] using backward
      have different := (h (p v)).2.2 reverse
      rw [(h v).1] at different
      exact different.symm
  cases vColor : side v <;> cases pColor : side (p v) <;> simp_all

private def exchange {side : Fin N → Bool} (e : Left side ≃ Right side) (v : Fin N) : Fin N :=
  if color : side v = false then
    (e ⟨v, color⟩).val
  else
    (e.symm ⟨v, by cases value : side v <;> simp_all⟩).val

private theorem exchange_involution {side : Fin N → Bool} (e : Left side ≃ Right side) :
    Function.Involutive (exchange e) := by
  intro v
  by_cases low : side v = false
  · have high : side (e ⟨v, low⟩).val = true := (e ⟨v, low⟩).property
    simp [exchange, low, high]
  · have high : side v = true := by cases value : side v <;> simp_all
    have moved : side (e.symm ⟨v, high⟩).val = false := (e.symm ⟨v, high⟩).property
    simp [exchange, high, moved]

private theorem exchange_switches {side : Fin N → Bool} (e : Left side ≃ Right side)
    (v : Fin N) : side (exchange e v) = !side v := by
  by_cases low : side v = false
  · have high : side (e ⟨v, low⟩).val = true := (e ⟨v, low⟩).property
    simp [exchange, low, high]
  · have high : side v = true := by cases value : side v <;> simp_all
    have moved : side (e.symm ⟨v, high⟩).val = false := (e.symm ⟨v, high⟩).property
    simp [exchange, high, moved]

theorem matching_iff_balanced (side : Fin N → Bool) :
    Matches side ↔ Fintype.card (Left side) = Fintype.card (Right side) := by
  classical
  constructor
  · rintro ⟨p, h⟩
    let f (v : Left side) : Right side :=
      ⟨p v.val, by simp [switches h, v.property]⟩
    let g (v : Right side) : Left side :=
      ⟨p v.val, by simp [switches h, v.property]⟩
    apply Fintype.card_congr (α := Left side) (β := Right side)
    exact ⟨f, g, (fun v => Subtype.ext (h v.val).1), (fun v => Subtype.ext (h v.val).1)⟩
  · intro card
    let e : Left side ≃ Right side := Fintype.equivOfCardEq card
    let f := exchange e
    have inverse : Function.Involutive f := exchange_involution e
    let p : Equiv.Perm (Fin N) := ⟨f, f, inverse, inverse⟩
    refine ⟨p, ?_⟩
    intro v
    change f (f v) = v ∧ f v ≠ v ∧ (v < f v → side v ≠ side (f v))
    have different : side v ≠ side (f v) := by
      have flip : side (f v) = !side v := exchange_switches e v
      rw [flip]
      cases side v <;> decide
    exact ⟨inverse v, fun fixed => different (congrArg side fixed).symm, fun _ => different⟩

theorem matching_iff_balanced_of_edges (side : Fin N → Bool) (edge : Fin N → Fin N → Bool)
    (cut : ∀ v w, v < w → (edge v w = true ↔ side v ≠ side w)) :
    (∃ p : Equiv.Perm (Fin N), ∀ v : Fin N,
      p (p v) = v ∧ p v ≠ v ∧ (v < p v → edge v (p v) = true)) ↔
      Fintype.card (Left side) = Fintype.card (Right side) := by
  rw [← matching_iff_balanced]
  constructor
  · rintro ⟨p, h⟩
    exact ⟨p, fun v => ⟨(h v).1, (h v).2.1, fun lt => (cut v (p v) lt).mp ((h v).2.2 lt)⟩⟩
  · rintro ⟨p, h⟩
    exact ⟨p, fun v => ⟨(h v).1, (h v).2.1, fun lt => (cut v (p v) lt).mpr ((h v).2.2 lt)⟩⟩

open PEqualNP.UniformTemplate (pairIdx)

private theorem triangle_step (j : ℕ) : (j + 1).choose 2 = j.choose 2 + j := by
  simpa [Nat.choose_one_right, Nat.add_comm] using Nat.choose_succ_succ' j 1

private theorem ordered_index {i j : ℕ} (h : i < j) : pairIdx i j = j.choose 2 + i := by
  simp [pairIdx, Nat.min_eq_left h.le, Nat.max_eq_right h.le, Nat.choose_two_right]

private theorem index_lt_blocks {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    pairIdx i j < k.choose 2 := by
  rw [ordered_index hij]
  calc
    j.choose 2 + i < (j + 1).choose 2 := by
      rw [triangle_step]
      exact Nat.add_lt_add_left hij _
    _ ≤ k.choose 2 := Nat.choose_le_choose 2 (Nat.succ_le_of_lt hjk)

private theorem ordered_index_injective {i j a b : ℕ} (hij : i < j) (hab : a < b)
    (equal : pairIdx i j = pairIdx a b) : i = a ∧ j = b := by
  have hi : j = b := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with less | greater
    · have h := index_lt_blocks hij less
      rw [equal, ordered_index hab] at h
      omega
    · have h := index_lt_blocks hab greater
      rw [← equal, ordered_index hij] at h
      omega
  rw [ordered_index hij, ordered_index hab, hi] at equal
  exact ⟨Nat.add_left_cancel equal, hi⟩

def edgeCount (N : ℕ) : ℕ := N * (N - 1) / 2

theorem pairIdx_comm (a b : ℕ) : pairIdx a b = pairIdx b a := by
  simp [pairIdx, Nat.min_comm, Nat.max_comm]

theorem pairIdx_bound (v w : Fin N) (hne : v ≠ w) : pairIdx v.val w.val < edgeCount N := by
  rw [edgeCount, ← Nat.choose_two_right]
  rcases lt_or_gt_of_ne hne with hvw | hwv
  · exact index_lt_blocks hvw w.isLt
  · rw [pairIdx_comm]
    exact index_lt_blocks hwv v.isLt

private theorem exists_ordered_pair (k N : ℕ) (hk : k < N.choose 2) :
    ∃ i j : Fin N, i < j ∧ pairIdx i.val j.val = k := by
  induction N with
  | zero => simp at hk
  | succ N ih =>
      by_cases h : k < N.choose 2
      · obtain ⟨i, j, less, eq⟩ := ih h
        exact ⟨i.castSucc, j.castSucc, less, eq⟩
      · rw [triangle_step] at hk
        have ilt : k - N.choose 2 < N := by omega
        refine ⟨⟨k - N.choose 2, by omega⟩, ⟨N, by omega⟩, ilt, ?_⟩
        rw [ordered_index ilt]
        omega

theorem pairIdx_surjective (k : ℕ) (hk : k < edgeCount N) :
    ∃ i j : Fin N, i < j ∧ pairIdx i.val j.val = k :=
  exists_ordered_pair k N (by simpa only [edgeCount, Nat.choose_two_right] using hk)

def cutInput (side : Fin N → Bool) (k : Fin (edgeCount N)) : Bool :=
  decide (∃ v w : Fin N, v < w ∧ pairIdx v.val w.val = k.val ∧ side v ≠ side w)

theorem cutInput_edge (side : Fin N → Bool) (v w : Fin N) (less : v < w) :
    (List.ofFn (cutInput side)).getD (pairIdx v.val w.val) false = true ↔ side v ≠ side w := by
  have hk : pairIdx v.val w.val < edgeCount N := by
    simpa only [edgeCount, ← Nat.choose_two_right] using index_lt_blocks less w.isLt
  have hl : pairIdx v.val w.val < (List.ofFn (cutInput side)).length := by simpa using hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  simp only [Option.getD_some, List.getElem_ofFn, cutInput, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, ab, equal, different⟩
    obtain ⟨av, bw⟩ := ordered_index_injective ab less equal
    have ha : a = v := Fin.ext av
    have hb : b = w := Fin.ext bw
    simpa [ha, hb] using different
  · exact fun different => ⟨v, w, less, rfl, different⟩

theorem cutInput_matching_iff_balanced (side : Fin N → Bool) :
    (∃ p : Equiv.Perm (Fin N), ∀ v : Fin N,
      p (p v) = v ∧ p v ≠ v ∧ (v < p v →
        (List.ofFn (cutInput side)).getD (pairIdx v.val (p v).val) false = true)) ↔
      Fintype.card (Left side) = Fintype.card (Right side) :=
  matching_iff_balanced_of_edges side _ (cutInput_edge side)

end MatchingCut796

-- A subgroup of small index contains all three-cycles outside a small set.

namespace SmallIndex796

open Function

private def signScalar (K : Type*) [Field K] (b : Bool) : K := if b then 1 else -1

private theorem signScalar_injective {K : Type*} [Field K] (h : (1 : K) ≠ -1) :
    Injective (signScalar K) := by
  intro x y same
  cases x <;> cases y <;> simp_all [signScalar]

theorem sign_family_card_le
    {K V I T : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I] [Fintype T]
    (charNeTwo : (1 : K) ≠ -1)
    (v : I → V) (nonzero : ∀ i, v i ≠ 0)
    (spans : Submodule.span K (Set.range v) = ⊤)
    (signs : T → I → Bool) (injectiveSigns : Injective signs)
    (action : T → V →ₗ[K] V)
    (diagonal : ∀ t i, action t (v i) = signScalar K (signs t i) • v i) :
    Fintype.card T ≤ 2 ^ Module.finrank K V := by
  classical
  obtain ⟨J, choose, injectiveChoose, spanEq, independent⟩ := exists_linearIndependent' K v
  let _ : Fintype J := Fintype.ofInjective choose injectiveChoose
  have top : ⊤ ≤ Submodule.span K (Set.range (v ∘ choose)) := by rw [spanEq, spans]
  let basis : Module.Basis J K V := Module.Basis.mk independent top
  have basisEntry (j : J) : basis j = v (choose j) := Module.Basis.mk_apply _ _ _
  have restrictInjective : Injective (fun t : T => fun j : J => signs t (choose j)) := by
    intro a b same
    have sameAction : action a = action b := basis.ext fun j => by
      have sameSign : signs a (choose j) = signs b (choose j) := congrFun same j
      rw [basisEntry, diagonal, diagonal, sameSign]
    apply injectiveSigns
    funext i
    have equal : action a (v i) = action b (v i) := by rw [sameAction]
    rw [diagonal, diagonal] at equal
    exact signScalar_injective charNeTwo (smul_left_injective K (nonzero i) equal)
  have cardinal := Fintype.card_le_of_injective _ restrictInjective
  simpa only [Fintype.card_fun, Fintype.card_bool, ← Module.finrank_eq_card_basis basis] using cardinal

theorem sign_family_card_le_quotient
    {K V I T : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I] [Fintype T]
    (charNeTwo : (1 : K) ≠ -1) (U : Submodule K V)
    (v : I → V) (outside : ∀ i, v i ∉ U)
    (spans : Submodule.span K (Set.range v) = ⊤)
    (signs : T → I → Bool) (injectiveSigns : Injective signs)
    (action : T → V →ₗ[K] V)
    (preserves : ∀ t, U ≤ U.comap (action t))
    (diagonal : ∀ t i, action t (v i) = signScalar K (signs t i) • v i) :
    Fintype.card T ≤ 2 ^ Module.finrank K (V ⧸ U) := by
  let projected (i : I) := U.mkQ (v i)
  have nonzero (i : I) : projected i ≠ 0 := by
    intro vanishes
    apply outside i
    rw [← U.ker_mkQ]
    exact vanishes
  have imageEq : Set.range projected = U.mkQ '' Set.range v := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨v i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  have quotientSpans : Submodule.span K (Set.range projected) = ⊤ := by
    rw [imageEq, ← Submodule.map_span, spans, Submodule.map_top, U.range_mkQ]
  refine sign_family_card_le charNeTwo projected nonzero quotientSpans signs injectiveSigns
    (fun t => U.mapQ U (action t) (preserves t)) ?_
  intro t i
  change U.mkQ (action t (v i)) = signScalar K (signs t i) • U.mkQ (v i)
  rw [diagonal, map_smul]

private def coordinateAction {I : Type*} (ε : I → Bool) :
    (I → ZMod 3) →ₗ[ZMod 3] (I → ZMod 3) where
  toFun v i := signScalar (ZMod 3) (ε i) * v i
  map_add' u v := by ext i; exact mul_add _ _ _
  map_smul' a v := by
    ext i
    change _ * (a * v i) = a * (_ * v i)
    rw [mul_left_comm]

set_option maxHeartbeats 900000 in
theorem index_of_excluded_coordinates
    {I P B : Type*} [Fintype I] [DecidableEq I] [Group P] [Finite P] [Group B] [Fintype B]
    (K : Subgroup P) (sign : P →* B) (surjectiveSign : Surjective sign)
    (bits : B → I → Bool) (injectiveBits : Injective bits)
    (cardB : Fintype.card B = 2 ^ Fintype.card I)
    (rotation : Multiplicative (I → ZMod 3) →* P) (rangeRotation : rotation.range = sign.ker)
    (conjugates : ∀ g (v : I → ZMod 3),
      g * rotation (Multiplicative.ofAdd v) * g⁻¹ =
        rotation (Multiplicative.ofAdd (coordinateAction (bits (sign g)) v)))
    (outside : ∀ i, rotation (Multiplicative.ofAdd (Pi.single i 1)) ∉ K) :
    2 ^ Fintype.card I ≤ K.index := by
  classical
  let U : Submodule (ZMod 3) (I → ZMod 3) :=
    AddSubgroup.toZModSubmodule 3 (K.comap rotation).toAddSubgroup
  let v (i : I) : I → ZMod 3 := Pi.single i 1
  let T := K.map sign
  let _ : Fintype T := Fintype.ofFinite T
  let _ : Fintype ((I → ZMod 3) ⧸ U) := Fintype.ofFinite _
  have outsideU (i : I) : v i ∉ U := outside i
  have spans : Submodule.span (ZMod 3) (Set.range v) = ⊤ := by
    have basisEq : (Pi.basisFun (ZMod 3) I : I → I → ZMod 3) = v :=
      funext fun i => Pi.basisFun_apply _ _ i
    rw [← basisEq]
    exact (Pi.basisFun (ZMod 3) I).span_eq
  have rankBound : Fintype.card T ≤ 2 ^ Module.finrank (ZMod 3) ((I → ZMod 3) ⧸ U) := by
    refine sign_family_card_le_quotient (by decide) U v outsideU spans
      (fun t : T => bits t) (fun _ _ h => Subtype.ext (injectiveBits h))
      (fun t => coordinateAction (bits t)) ?_ ?_
    · rintro ⟨b, ⟨g, hg, rfl⟩⟩ x hx
      change rotation (Multiplicative.ofAdd (coordinateAction (bits (sign g)) x)) ∈ K
      rw [← conjugates]
      exact K.mul_mem (K.mul_mem hg hx) (K.inv_mem hg)
    · intro t i
      ext j
      by_cases h : j = i
      · subst j
        simp [coordinateAction, v]
      · simp [coordinateAction, v, Pi.single_eq_of_ne h]
  have rotationsIndex : K.relIndex sign.ker =
      3 ^ Module.finrank (ZMod 3) ((I → ZMod 3) ⧸ U) := by
    rw [← rangeRotation, ← K.index_comap rotation, Subgroup.index]
    change Nat.card ((I → ZMod 3) ⧸ U) = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
  have signIndex : sign.ker.index = 2 ^ Fintype.card I := by
    rw [Subgroup.index_ker, sign.range_eq_top_of_surjective surjectiveSign,
      Subgroup.card_top, Nat.card_eq_fintype_card, cardB]
  have product : (2 ^ Fintype.card I) *
      (3 ^ Module.finrank (ZMod 3) ((I → ZMod 3) ⧸ U)) = K.index * Fintype.card T := by
    rw [← signIndex, ← rotationsIndex, ← Nat.card_eq_fintype_card, ← Subgroup.relIndex_ker]
    rw [mul_comm sign.ker.index, mul_comm K.index,
      ← Subgroup.inf_relIndex_right K sign.ker, Subgroup.relIndex_mul_index inf_le_right,
      ← Subgroup.inf_relIndex_left K sign.ker, Subgroup.relIndex_mul_index inf_le_left]
  have pos : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨1⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [← product]
  exact Nat.mul_le_mul_left _ (rankBound.trans (Nat.pow_le_pow_left (by decide) _))

private def translate3 (v : ZMod 3) : Equiv.Perm (ZMod 3) where
  toFun x := v + x
  invFun x := -v + x
  left_inv x := by simp [← add_assoc]
  right_inv x := by simp [← add_assoc]

private theorem sign_translate3 :
    ∀ (g : Equiv.Perm (ZMod 3)), Equiv.Perm.sign g = 1 ↔ g = translate3 (g 0) := by
  decide

private theorem conj_translate3 :
    ∀ (g : Equiv.Perm (ZMod 3)) (v : ZMod 3),
      g * translate3 v * g⁻¹ =
        translate3 (signScalar (ZMod 3) (decide (Equiv.Perm.sign g = 1)) * v) := by
  decide

private def rotations (I : Type*) : Multiplicative (I → ZMod 3) →* I → Equiv.Perm (ZMod 3) where
  toFun v i := translate3 (Multiplicative.toAdd v i)
  map_one' := by funext i; ext x; exact zero_add x
  map_mul' u v := by funext i; ext x; exact add_assoc _ _ _

private def signs (I : Type*) : (I → Equiv.Perm (ZMod 3)) →* I → ℤˣ where
  toFun g i := Equiv.Perm.sign (g i)
  map_one' := by funext i; exact map_one _
  map_mul' g h := by funext i; exact map_mul _ _ _

private theorem signs_surjective (I : Type*) : Surjective (signs I) := by
  intro b
  refine ⟨fun i => if b i = 1 then 1 else Equiv.swap 0 1, ?_⟩
  funext i
  change Equiv.Perm.sign (if b i = 1 then 1 else Equiv.swap (0 : ZMod 3) 1) = b i
  rcases Int.units_eq_one_or (b i) with h | h
  · simp [h]
  · rw [ite_eq_right (by rw [h]; decide), h, Equiv.Perm.sign_swap (by decide)]

private theorem rotations_range (I : Type*) : (rotations I).range = (signs I).ker := by
  ext g
  constructor
  · rintro ⟨v, rfl⟩
    change signs I (rotations I v) = 1
    funext i
    change Equiv.Perm.sign (translate3 (Multiplicative.toAdd v i)) = 1
    exact (sign_translate3 _).mpr (by simp [translate3])
  · intro hg
    change signs I g = 1 at hg
    refine ⟨Multiplicative.ofAdd (fun i => g i 0), ?_⟩
    funext i
    exact ((sign_translate3 (g i)).mp (congrFun hg i)).symm

theorem index_of_disjoint_cycles
    {I α : Type*} [Fintype I] [DecidableEq I] [Finite α]
    (K : Subgroup (Equiv.Perm α)) (e : (Σ _ : I, ZMod 3) ↪ α)
    (outside : ∀ i, Equiv.Perm.viaEmbedding
      (Equiv.sigmaCongrRight (fun j => translate3 ((Pi.single i 1 : I → ZMod 3) j))) e ∉ K) :
    2 ^ Fintype.card I ≤ K.index := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let lift := (Equiv.Perm.viaEmbeddingHom e).comp (Equiv.Perm.sigmaCongrRightHom (fun _ : I => ZMod 3))
  have lower : 2 ^ Fintype.card I ≤ (K.comap lift).index := by
    refine index_of_excluded_coordinates (K.comap lift) (signs I) (signs_surjective I)
      (fun b i => decide (b i = 1)) ?_ (by rw [Fintype.card_fun, Fintype.card_units_int])
      (rotations I) (rotations_range I) ?_ outside
    · intro b c same
      funext i
      have h := congrFun same i
      change decide (b i = 1) = decide (c i = 1) at h
      rcases Int.units_eq_one_or (b i) with hb | hb <;>
        rcases Int.units_eq_one_or (c i) with hc | hc <;>
        simp_all
    · intro g v
      funext i
      exact conj_translate3 (g i) (v i)
  apply lower.trans
  rw [Subgroup.index_comap, ← Subgroup.relIndex_top_right K]
  exact Subgroup.relIndex_le_of_le_right le_top (by
    rw [Subgroup.relIndex_top_right]
    exact K.index_ne_zero_of_finite)

section ThreeCycles

variable {α : Type*} [DecidableEq α]

def tri (a b c : α) : Equiv.Perm α := Equiv.swap a c * Equiv.swap a b

theorem tri_at_first {a b c : α} (ab : a ≠ b) (bc : b ≠ c) : tri a b c a = b := by
  simp [tri, Equiv.swap_apply_of_ne_of_ne, ab.symm, bc]

theorem tri_at_second (a b c : α) : tri a b c b = c := by
  simp [tri]

theorem tri_at_third {a b c : α} (ac : a ≠ c) (bc : b ≠ c) : tri a b c c = a := by
  simp [tri, Equiv.swap_apply_of_ne_of_ne, ac.symm, bc.symm]

theorem tri_away {a b c x : α} (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) :
    tri a b c x = x := by simp [tri, Equiv.swap_apply_of_ne_of_ne, xa, xb, xc]

private theorem tri_rotate {a b c : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    tri a b c = tri b c a := by
  ext x
  rcases eq_or_ne x a with rfl | xa
  · rw [tri_at_first ab bc, tri_at_third ab.symm ac.symm]
  · rcases eq_or_ne x b with rfl | xb
    · rw [tri_at_second, tri_at_first bc ac.symm]
    · rcases eq_or_ne x c with rfl | xc
      · rw [tri_at_third ac bc, tri_at_second]
      · rw [tri_away xa xb xc, tri_away xb xc xa]

private theorem tri_reverse (a b c : α) : tri a c b = (tri a b c)⁻¹ := by
  simp [tri, mul_inv_rev]

private theorem tri_reverse_first {a b c : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    tri b a c = (tri a b c)⁻¹ := by
  rw [tri_rotate ab.symm bc ac, tri_reverse]

private theorem tri_conj (g : Equiv.Perm α) (a b c : α) :
    g * tri a b c * g⁻¹ = tri (g a) (g b) (g c) := by
  unfold tri
  rw [Equiv.swap_apply_apply g a c, Equiv.swap_apply_apply g a b]
  simp only [mul_assoc, inv_mul_cancel_left]

private def related (K : Subgroup (Equiv.Perm α)) (a b : α) : Prop :=
  a = b ∨ ∃ d, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ tri a b d ∈ K

private theorem related_symm {K : Subgroup (Equiv.Perm α)} {a b : α}
    (h : related K a b) : related K b a := by
  rcases h with rfl | ⟨c, ab, ac, bc, hc⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨c, ab.symm, bc, ac, by rwa [tri_reverse_first ab ac bc, inv_mem_iff]⟩

private theorem related_trans {K : Subgroup (Equiv.Perm α)} {a b c : α}
    (h₁ : related K a b) (h₂ : related K b c) : related K a c := by
  rcases h₁ with rfl | ⟨d, ab, ad, bd, hd⟩
  · exact h₂
  rcases h₂ with rfl | ⟨e, bc, be, ce, he⟩
  · exact Or.inr ⟨d, ab, ad, bd, hd⟩
  rcases eq_or_ne a c with rfl | ac
  · exact Or.inl rfl
  rcases eq_or_ne c d with rfl | cd
  · exact Or.inr ⟨b, ad, ab, bd.symm, by rwa [tri_reverse, inv_mem_iff]⟩
  let g := tri b a d
  have hg : g ∈ K := by dsimp [g]; rwa [tri_reverse_first ab ad bd, inv_mem_iff]
  have gb : g b = a := tri_at_first ab.symm ad
  have gc : g c = c := tri_away bc.symm ac.symm cd
  have good : tri (g b) (g c) (g e) ∈ K := by
    rw [← tri_conj]
    exact K.mul_mem (K.mul_mem hg he) (K.inv_mem hg)
  refine Or.inr ⟨g e, ac, ?_, ?_, ?_⟩
  · simpa only [gb] using g.injective.ne be
  · simpa only [gc] using g.injective.ne ce
  · simpa only [gb, gc] using good

private theorem tri_of_related {K : Subgroup (Equiv.Perm α)} {a b c : α}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h₁ : related K a b) (h₂ : related K a c) : tri a b c ∈ K := by
  rcases h₁.resolve_left ab with ⟨d, _, ad, bd, hd⟩
  rcases h₂.resolve_left ac with ⟨e, _, ae, ce, he⟩
  rcases eq_or_ne c d with rfl | cd
  · exact hd
  rcases eq_or_ne e b with rfl | eb
  · rwa [← inv_mem_iff, ← tri_reverse]
  let g := tri a b d
  have ga : g a = b := tri_at_first ab bd
  have gc : g c = c := tri_away ac.symm bc.symm cd
  have transported : tri (g a) (g c) (g e) ∈ K := by
    rw [← tri_conj]
    exact K.mul_mem (K.mul_mem hd he) (K.inv_mem hd)
  rw [ga, gc] at transported
  rcases eq_or_ne e d with same | ed
  · rw [same, show g d = a from tri_at_third ad bd] at transported
    rwa [tri_rotate ab ac bc]
  rw [show g e = e from tri_away ae.symm eb ed] at transported
  let f := tri a e c
  have hf : f ∈ K := by dsimp [f]; rwa [tri_reverse, inv_mem_iff]
  have hflip : tri (f b) (f c) (f e) ∈ K := by
    rw [← tri_conj]
    exact K.mul_mem (K.mul_mem hf transported) (K.inv_mem hf)
  rw [show f b = b from tri_away ab.symm eb.symm bc,
    show f c = a from tri_at_third ac ce.symm, show f e = c from tri_at_second a e c,
    tri_reverse_first ab ac bc, inv_mem_iff] at hflip
  exact hflip

private theorem threeValues : ∀ k : ZMod 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide

private theorem viaEmbedding_translation {I : Type*} [DecidableEq I]
    (e : (Σ _ : I, ZMod 3) ↪ α) (i : I) :
    Equiv.Perm.viaEmbedding
      (Equiv.sigmaCongrRight (fun j => translate3 ((Pi.single i 1 : I → ZMod 3) j))) e =
      tri (e ⟨i, 0⟩) (e ⟨i, 1⟩) (e ⟨i, 2⟩) := by
  have sameFiber : Injective (fun k : ZMod 3 => e ⟨i, k⟩) := by
    intro k l h
    exact congrArg (fun x : Σ _ : I, ZMod 3 => x.2) (e.injective h)
  have ne01 := sameFiber.ne (show (0 : ZMod 3) ≠ 1 by decide)
  have ne02 := sameFiber.ne (show (0 : ZMod 3) ≠ 2 by decide)
  have ne12 := sameFiber.ne (show (1 : ZMod 3) ≠ 2 by decide)
  ext x
  by_cases h : x ∈ Set.range e
  · obtain ⟨⟨j, k⟩, rfl⟩ := h
    rw [Equiv.Perm.viaEmbedding_apply]
    change e ⟨j, (Pi.single i 1 : I → ZMod 3) j + k⟩ = _
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same]
      rcases threeValues k with hk | hk | hk
      · rw [hk, show (1 : ZMod 3) + 0 = 1 by decide, tri_at_first ne01 ne12]
      · rw [hk, show (1 : ZMod 3) + 1 = 2 by decide, tri_at_second]
      · rw [hk, show (1 : ZMod 3) + 2 = 0 by decide, tri_at_third ne02 ne12]
    · rw [Pi.single_eq_of_ne hj, zero_add]
      have away (l : ZMod 3) : e ⟨j, k⟩ ≠ e ⟨i, l⟩ := fun he =>
        hj (congrArg Sigma.fst (e.injective he))
      rw [tri_away (away 0) (away 1) (away 2)]
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h]
    have away (l : ZMod 3) : x ≠ e ⟨i, l⟩ := fun he => h ⟨⟨i, l⟩, he.symm⟩
    rw [tri_away (away 0) (away 1) (away 2)]

private theorem index_of_separated_set [Fintype α] (K : Subgroup (Equiv.Perm α))
    {t : ℕ} (enough : 3 * t ≤ Fintype.card α) (s : Finset α)
    (hs : t ≤ s.card) (hc : t ≤ sᶜ.card)
    (closed : ∀ a ∈ s, ∀ b, related K a b → b ∈ s) :
    2 ^ t ≤ K.index := by
  classical
  have ha : Nonempty (Fin t ↪ s) := Function.Embedding.nonempty_iff_card_le.mpr
    (by simpa only [Fintype.card_fin, Fintype.card_coe] using hs)
  have hb : Nonempty (Fin t ↪ ↥sᶜ) := Function.Embedding.nonempty_iff_card_le.mpr
    (by simpa only [Fintype.card_fin, Fintype.card_coe] using hc)
  obtain ⟨a₀⟩ := ha
  obtain ⟨b₀⟩ := hb
  let a := a₀.trans (Function.Embedding.subtype _)
  let b := b₀.trans (Function.Embedding.subtype _)
  let sa := Finset.univ.map a
  let sb := Finset.univ.map b
  let sc := (sa ∪ sb)ᶜ
  have largeEnough : t ≤ sc.card := by
    change t ≤ (sa ∪ sb)ᶜ.card
    rw [Finset.card_compl]
    have ha' : sa.card = t := by simp [sa]
    have hb' : sb.card = t := by simp [sb]
    have h := Finset.card_union_le sa sb
    omega
  have hc' : Nonempty (Fin t ↪ sc) := Function.Embedding.nonempty_iff_card_le.mpr
    (by simpa only [Fintype.card_fin, Fintype.card_coe] using largeEnough)
  obtain ⟨c₀⟩ := hc'
  let c := c₀.trans (Function.Embedding.subtype _)
  have ab (i j : Fin t) : a i ≠ b j := by
    intro h
    change (a₀ i : α) = (b₀ j : α) at h
    exact (Finset.mem_compl.mp (b₀ j).property) (h ▸ (a₀ i).property)
  have ac (i j : Fin t) : a i ≠ c j := fun h =>
    (Finset.mem_compl.mp (c₀ j).property)
      (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, h⟩))
  have bc (i j : Fin t) : b i ≠ c j := fun h =>
    (Finset.mem_compl.mp (c₀ j).property)
      (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, h⟩))
  let f (q : Σ _ : Fin t, ZMod 3) : α :=
    if q.2 = 0 then a q.1 else if q.2 = 1 then b q.1 else c q.1
  have f0 (i : Fin t) : f ⟨i, 0⟩ = a i := by simp [f]
  have f1 (i : Fin t) : f ⟨i, 1⟩ = b i := by
    simp [f, show (1 : ZMod 3) ≠ 0 by decide]
  have f2 (i : Fin t) : f ⟨i, 2⟩ = c i := by
    simp [f, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]
  let emb : (Σ _ : Fin t, ZMod 3) ↪ α := ⟨f, by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    rcases threeValues u with rfl | rfl | rfl <;> rcases threeValues v with rfl | rfl | rfl <;>
      simp only [f0, f1, f2] at h
    · cases a.injective h; rfl
    · exact (ab i j h).elim
    · exact (ac i j h).elim
    · exact (ab j i h.symm).elim
    · cases b.injective h; rfl
    · exact (bc i j h).elim
    · exact (ac j i h.symm).elim
    · exact (bc j i h.symm).elim
    · cases c.injective h; rfl⟩
  rw [← Fintype.card_fin t]
  refine index_of_disjoint_cycles K emb fun i h => ?_
  rw [viaEmbedding_translation] at h
  have hh : tri (a i) (b i) (c i) ∈ K := by
    change tri (f ⟨i, 0⟩) (f ⟨i, 1⟩) (f ⟨i, 2⟩) ∈ K at h
    simpa only [f0, f1, f2] using h
  exact (Finset.mem_compl.mp (b₀ i).property)
    (closed (a i) (a₀ i).property (b i) (Or.inr ⟨c i, ab i i, ac i i, bc i i, hh⟩))

theorem threeCycleSupport [Fintype α] (K : Subgroup (Equiv.Perm α)) {t : ℕ}
    (positive : 0 < t) (enough : 3 * t ≤ Fintype.card α) (small : K.index < 2 ^ t) :
    ∃ S : Finset α, S.card < t ∧
      ∀ a b c, a ∉ S → b ∉ S → c ∉ S → a ≠ b → a ≠ c → b ≠ c → tri a b c ∈ K := by
  classical
  let closed (s : Finset α) := ∀ a ∈ s, ∀ b, related K a b → b ∈ s
  let block (a : α) := Finset.univ.filter (related K a)
  have mem_block (a b : α) : b ∈ block a ↔ related K a b := by simp [block]
  have blockClosed (a : α) : closed (block a) := by
    intro b hb c hbc
    exact (mem_block a c).mpr (related_trans ((mem_block a b).mp hb) hbc)
  have complementSmall (s : Finset α) (hs : closed s) (large : t ≤ s.card) : sᶜ.card < t := by
    by_contra! hc
    exact (Nat.not_le_of_gt small) (index_of_separated_set K enough s large hc hs)
  let admissible (k : ℕ) := ∃ s : Finset α, closed s ∧ t ≤ s.card ∧ s.card = k
  have existsAdmissible : ∃ k, admissible k := by
    refine ⟨_, Finset.univ, ?_, ?_, rfl⟩
    · intro _ _ _ _
      exact Finset.mem_univ _
    · rw [Finset.card_univ]
      omega
  obtain ⟨s, hs, large, hsmin⟩ := Nat.find_spec existsAdmissible
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (positive.trans_le large)
  have pBlock : block p ⊆ s := fun b hb => hs p hp b ((mem_block p b).mp hb)
  have bigBlock : t ≤ (block p).card := by
    by_contra! smaller
    have counts := Finset.card_add_card_compl s
    have hscomp := complementSmall s hs large
    have removed : (s \ block p).card = s.card - (block p).card :=
      Finset.card_sdiff_of_subset pBlock
    have remainsLarge : t ≤ (s \ block p).card := by omega
    have remainsClosed : closed (s \ block p) := by
      intro a ha b hab
      rw [Finset.mem_sdiff, mem_block] at ha ⊢
      exact ⟨hs a ha.1 b hab, fun hb => ha.2 (related_trans hb (related_symm hab))⟩
    have strict : (s \ block p).card < s.card := by
      have blockPos : 0 < (block p).card := Finset.card_pos.mpr ⟨p, (mem_block p p).mpr (Or.inl rfl)⟩
      omega
    exact (Nat.not_le_of_gt (hsmin ▸ strict))
      (Nat.find_min' existsAdmissible ⟨s \ block p, remainsClosed, remainsLarge, rfl⟩)
  refine ⟨(block p)ᶜ, complementSmall (block p) (blockClosed p) bigBlock,
    fun a b c ha hb hc ab ac bc => ?_⟩
  rw [Finset.notMem_compl, mem_block] at ha hb hc
  exact tri_of_related ab ac bc (related_trans (related_symm ha) hb)
    (related_trans (related_symm ha) hc)

end ThreeCycles

end SmallIndex796

-- Permuting vertices transports wire values and lets a gate ignore one changed vertex.

namespace SymmetricMatching796

open PEqualNP.CircuitLowerBounds
open PEqualNP.UniformTemplate (pairIdx)
open MatchingCut796 SmallIndex796

abbrev Wire (N : ℕ) (C : Circuit) := Fin (edgeCount N + C.gates.length)

def op (N : ℕ) (C : Circuit) (w : ℕ) : GateOp :=
  (C.gates.map Gate.op).getD (w - edgeCount N) GateOp.and

def rd (N : ℕ) (C : Circuit) (w : ℕ) : List ℕ :=
  (C.gates.map Gate.inputs).getD (w - edgeCount N) []

def Earlier (N : ℕ) (C : Circuit) : Prop :=
  ∀ w : ℕ, edgeCount N ≤ w → w < edgeCount N + C.gates.length → ∀ r ∈ rd N C w, r < w

def Plain (N : ℕ) (C : Circuit) : Prop :=
  ∀ w : ℕ, edgeCount N ≤ w → w < edgeCount N + C.gates.length →
    op N C w ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
    (op N C w = GateOp.not → (rd N C w).length = 1)

def Sym (N : ℕ) (C : Circuit) (π : Equiv.Perm (Fin N)) : Prop :=
  ∃ σ : ℕ → ℕ,
    (∀ i j : Fin N, i < j → σ (pairIdx i.val j.val) = pairIdx (π i).val (π j).val) ∧
    (∀ w : ℕ, edgeCount N ≤ w → w < edgeCount N + C.gates.length →
      edgeCount N ≤ σ w ∧ σ w < edgeCount N + C.gates.length ∧ op N C (σ w) = op N C w ∧
      (rd N C (σ w)).toFinset = (rd N C w).toFinset.image σ) ∧
    (∀ w w' : ℕ, w < edgeCount N + C.gates.length → w' < edgeCount N + C.gates.length →
      σ w = σ w' → w = w') ∧ σ C.output = C.output

variable {N : ℕ} {C : Circuit}

private def edgeWire (i j : Fin N) (hne : i ≠ j) : Wire N C :=
  ⟨pairIdx i.val j.val, (pairIdx_bound i j hne).trans_le (Nat.le_add_right _ _)⟩

private abbrev Pair (N : ℕ) (C : Circuit) := Equiv.Perm (Fin N) × Equiv.Perm (Wire N C)

private def Respects (g : Pair N C) : Prop :=
  (∀ i j (hne : i ≠ j),
    g.2 (edgeWire (C := C) i j hne) = edgeWire (g.1 i) (g.1 j) (g.1.injective.ne hne)) ∧
  (∀ w : Wire N C, edgeCount N ≤ (g.2 w).val ↔ edgeCount N ≤ w.val) ∧
  (∀ w : Wire N C, edgeCount N ≤ w.val → op N C (g.2 w).val = op N C w.val) ∧
  (∀ w r : Wire N C, edgeCount N ≤ w.val →
    ((g.2 r).val ∈ rd N C (g.2 w).val ↔ r.val ∈ rd N C w.val)) ∧
  (∀ h : C.output < edgeCount N + C.gates.length, g.2 ⟨C.output, h⟩ = ⟨C.output, h⟩)

namespace Respects

variable {g : Pair N C}

private theorem input (h : Respects g) (i j : Fin N) (hne : i ≠ j) :
    g.2 (edgeWire (C := C) i j hne) = edgeWire (g.1 i) (g.1 j) (g.1.injective.ne hne) := h.1 i j hne
private theorem gate (h : Respects g) (w : Wire N C) :
    edgeCount N ≤ (g.2 w).val ↔ edgeCount N ≤ w.val := h.2.1 w
private theorem label (h : Respects g) (w : Wire N C) (gate : edgeCount N ≤ w.val) :
    op N C (g.2 w).val = op N C w.val := h.2.2.1 w gate
private theorem reads (h : Respects g) (w r : Wire N C) (gate : edgeCount N ≤ w.val) :
    (g.2 r).val ∈ rd N C (g.2 w).val ↔ r.val ∈ rd N C w.val := h.2.2.2.1 w r gate
private theorem output (h : Respects g) (ho : C.output < edgeCount N + C.gates.length) :
    g.2 ⟨C.output, ho⟩ = ⟨C.output, ho⟩ := h.2.2.2.2 ho

end Respects

private def automorphisms (N : ℕ) (C : Circuit) : Subgroup (Pair N C) where
  carrier := { g | Respects g }
  one_mem' := ⟨fun _ _ _ => rfl, fun _ => Iff.rfl, fun _ _ => rfl,
    fun _ _ _ => Iff.rfl, fun _ => rfl⟩
  mul_mem' := by
    intro g h hg hh
    change Respects g at hg
    change Respects h at hh
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j ne
      simp only [Prod.snd_mul, Prod.fst_mul, Equiv.Perm.mul_apply, hh.input, hg.input]
    · intro w
      exact (hg.gate (h.2 w)).trans (hh.gate w)
    · intro w hw
      exact (hg.label (h.2 w) ((hh.gate w).mpr hw)).trans (hh.label w hw)
    · intro w r hw
      exact (hg.reads (h.2 w) (h.2 r) ((hh.gate w).mpr hw)).trans (hh.reads w r hw)
    · intro hw
      simp only [Prod.snd_mul, Equiv.Perm.mul_apply, hh.output, hg.output]
  inv_mem' := by
    intro g hg
    change Respects g at hg
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j ne
      apply g.2.injective
      simp only [Prod.snd_inv, Prod.fst_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply, hg.input]
    · intro w
      simpa only [Prod.snd_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply] using (hg.gate (g.2⁻¹ w)).symm
    · intro w hw
      have h : edgeCount N ≤ (g.2⁻¹ w).val := (hg.gate _).mp
        (by simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply])
      simpa only [Prod.snd_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply] using (hg.label (g.2⁻¹ w) h).symm
    · intro w r hw
      have h : edgeCount N ≤ (g.2⁻¹ w).val := (hg.gate _).mp
        (by simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply])
      simpa only [Prod.snd_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply] using
        (hg.reads (g.2⁻¹ w) (g.2⁻¹ r) h).symm
    · intro hw
      apply g.2.injective
      simp only [Prod.snd_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply, hg.output]

private def vertexHom (N : ℕ) (C : Circuit) : automorphisms N C →* Equiv.Perm (Fin N) where
  toFun g := g.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

private def wireHom (N : ℕ) (C : Circuit) : automorphisms N C →* Equiv.Perm (Wire N C) where
  toFun g := g.val.2
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem vertexHom_surjective (early : Earlier N C)
    (sym : ∀ π : Equiv.Perm (Fin N), Sym N C π) : Function.Surjective (vertexHom N C) := by
  intro π
  obtain ⟨σ, σinput, σgate, σinj, σout⟩ := sym π
  have edge (i j : Fin N) (ne : i ≠ j) :
      σ (pairIdx i.val j.val) = pairIdx (π i).val (π j).val := by
    rcases lt_or_gt_of_ne ne with less | greater
    · exact σinput i j less
    · rw [pairIdx_comm i.val j.val, σinput j i greater, pairIdx_comm]
  have inputBound (w : ℕ) (hw : w < edgeCount N) : σ w < edgeCount N := by
    obtain ⟨i, j, hij, rfl⟩ := pairIdx_surjective w hw
    rw [σinput i j hij]
    exact pairIdx_bound _ _ (π.injective.ne hij.ne)
  let f (w : Wire N C) : Wire N C :=
    ⟨σ w.val, by
      rcases lt_or_ge w.val (edgeCount N) with inp | gate
      · exact (inputBound w.val inp).trans_le (Nat.le_add_right _ _)
      · exact (σgate w.val gate w.isLt).2.1⟩
  have finj : Function.Injective f := fun a b h =>
    Fin.ext (σinj a.val b.val a.isLt b.isLt (congrArg Fin.val h))
  let τ : Equiv.Perm (Wire N C) := Equiv.ofBijective f ⟨finj, Finite.surjective_of_injective finj⟩
  have respected : Respects (π, τ) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j ne
      exact Fin.ext (edge i j ne)
    · intro w
      change edgeCount N ≤ σ w.val ↔ edgeCount N ≤ w.val
      exact ⟨fun h => Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge h (inputBound w.val lt),
        fun h => (σgate w.val h w.isLt).1⟩
    · intro w hw
      exact (σgate w.val hw w.isLt).2.2.1
    · intro w r hw
      change σ r.val ∈ rd N C (σ w.val) ↔ r.val ∈ rd N C w.val
      have h := (σgate w.val hw w.isLt).2.2.2
      have memEq : σ r.val ∈ (rd N C (σ w.val)).toFinset ↔
          σ r.val ∈ (rd N C w.val).toFinset.image σ := by rw [h]
      simp only [List.mem_toFinset, Finset.mem_image] at memEq
      rw [memEq]
      constructor
      · rintro ⟨z, hz, equal⟩
        have hzw := early w.val hw w.isLt z hz
        rwa [σinj z r.val (hzw.trans w.isLt) r.isLt equal] at hz
      · intro hmem
        exact ⟨r.val, hmem, rfl⟩
    · intro h
      exact Fin.ext σout
  exact ⟨⟨(π, τ), respected⟩, rfl⟩

private def step (values : List Bool) (g : Gate) : List Bool :=
  values ++ [g.op.eval (g.inputs.map fun r => values.getD r false)]

private theorem foldLength (gates : List Gate) (values : List Bool) :
    (gates.foldl step values).length = values.length + gates.length := by
  induction gates generalizing values with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, List.length_cons, ih, step, List.length_append]; simp; omega

private theorem foldAppend (gates : List Gate) (values : List Bool) :
    ∃ suffix, gates.foldl step values = values ++ suffix := by
  induction gates generalizing values with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
      obtain ⟨suffix, same⟩ := ih (step values g)
      exact ⟨_ :: suffix, by simpa [step, List.append_assoc] using same⟩

private theorem wiresLength (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.gates.length := foldLength C.gates x

private theorem wiresInput (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (C.wires x).getD w false = x.getD w false := by
  obtain ⟨suffix, h⟩ : ∃ suffix, C.wires x = x ++ suffix := foldAppend C.gates x
  rw [h, List.getD_append _ _ _ _ hw]

private theorem wiresGate (x : List Bool) (size : x.length = edgeCount N) (early : Earlier N C)
    (w : Wire N C) (gate : edgeCount N ≤ w.val) :
    (C.wires x).getD w.val false =
      (op N C w.val).eval ((rd N C w.val).map fun r => (C.wires x).getD r false) := by
  let j := w.val - edgeCount N
  have hj : j < C.gates.length := by have := w.isLt; dsimp [j]; omega
  let g := C.gates[j]
  let before := (C.gates.take j).foldl step x
  have lengthBefore : before.length = w.val := by
    dsimp [before]
    rw [foldLength, List.length_take, Nat.min_eq_left hj.le, size]
    dsimp [j]
    omega
  have hsplit : C.gates = C.gates.take j ++ g :: C.gates.drop (j+1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have evalSplit : C.wires x = (C.gates.drop (j+1)).foldl step (step before g) := by
    change C.gates.foldl step x = _
    exact congrArg (fun gs : List Gate => gs.foldl step x) hsplit |>.trans
      (by rw [List.foldl_append, List.foldl_cons])
  obtain ⟨suffix, hs⟩ := foldAppend (C.gates.drop (j+1)) (step before g)
  have whole : C.wires x = before ++ g.op.eval (g.inputs.map fun r => before.getD r false) :: suffix := by
    simpa only [step, List.append_assoc, List.singleton_append] using evalSplit.trans hs
  have opEq : op N C w.val = g.op := by
    unfold op
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hj), List.getElem_map]
  have rdEq : rd N C w.val = g.inputs := by
    unfold rd
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hj), List.getElem_map]
  rw [opEq, rdEq, whole, List.getD_append_right _ _ _ _ lengthBefore.le,
    lengthBefore, Nat.sub_self]
  change g.op.eval (g.inputs.map fun r => before.getD r false) = _
  congr 1
  apply List.map_congr_left
  intro r hr
  have rlt : r < before.length := by
    have hr' : r ∈ rd N C w.val := rdEq ▸ hr
    exact lengthBefore ▸ early w.val gate w.isLt r hr'
  exact (List.getD_append _ _ _ _ rlt).symm

private theorem gateEval_congr (g : GateOp) (a b : List Bool)
    (plain : g ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (unaryA : g = GateOp.not → a.length = 1) (unaryB : g = GateOp.not → b.length = 1)
    (mem : ∀ x, x ∈ a ↔ x ∈ b) : g.eval a = g.eval b := by
  cases g with
  | and =>
      apply Bool.eq_iff_iff.mpr
      simp only [GateOp.eval, List.all_eq_true, id_eq, mem]
  | or =>
      apply Bool.eq_iff_iff.mpr
      simp only [GateOp.eval, List.any_eq_true, id_eq, mem]
  | not =>
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (unaryA rfl)
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (unaryB rfl)
      have h : x = y := by simpa using (mem x).mp (by simp)
      simp [h]
  | mod m => simp at plain
  | maj => simp at plain

private def valueAt (C : Circuit) (side : Fin N → Bool) (w : ℕ) : Bool :=
  (C.wires (List.ofFn (cutInput side))).getD w false

private theorem valueAt_gate (early : Earlier N C) (side : Fin N → Bool)
    (w : Wire N C) (gate : edgeCount N ≤ w.val) :
    valueAt C side w.val = (op N C w.val).eval ((rd N C w.val).map (valueAt C side)) :=
  wiresGate _ (by simp) early w gate

private theorem valueAt_edge (side : Fin N → Bool) (i j : Fin N) (ne : i ≠ j) :
    valueAt C side (pairIdx i.val j.val) = decide (side i ≠ side j) := by
  unfold valueAt
  have h := pairIdx_bound i j ne
  rw [wiresInput _ _ (by simpa using h)]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  rcases lt_or_gt_of_ne ne with less | greater
  · exact cutInput_edge side i j less
  · rw [pairIdx_comm i.val j.val, cutInput_edge side j i greater, ne_comm]

private theorem valueAt_transport (early : Earlier N C) (plain : Plain N C)
    (g : Pair N C) (res : Respects g) (side : Fin N → Bool) (w : Wire N C) :
    valueAt C (side ∘ g.1) w.val = valueAt C side (g.2 w).val := by
  obtain ⟨w, hw⟩ := w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      let k : Wire N C := ⟨w, hw⟩
      rcases lt_or_ge w (edgeCount N) with inp | gate
      · obtain ⟨i, j, hij, hi⟩ := pairIdx_surjective w inp
        have eq : k = edgeWire i j hij.ne := Fin.ext hi.symm
        change valueAt C (side ∘ g.1) k.val = valueAt C side (g.2 k).val
        rw [eq, res.input]
        exact (valueAt_edge (side ∘ g.1) i j hij.ne).trans
          (valueAt_edge side (g.1 i) (g.1 j) (g.1.injective.ne hij.ne)).symm
      · have gate' := (res.gate k).mpr gate
        change valueAt C (side ∘ g.1) k.val = valueAt C side (g.2 k).val
        rw [valueAt_gate early _ k gate, valueAt_gate early _ (g.2 k) gate', res.label k gate]
        obtain ⟨allowed, unary⟩ := plain k.val gate k.isLt
        obtain ⟨_, unary'⟩ := plain (g.2 k).val gate' (g.2 k).isLt
        refine gateEval_congr _ _ _ allowed (by simpa only [List.length_map]) ?_ ?_
        · intro ht
          rw [List.length_map]
          exact unary' ((res.label k gate).trans ht)
        · intro x
          simp only [List.mem_map]
          constructor
          · rintro ⟨r, hr, rh⟩
            have rwlt : r < w := early w gate hw r hr
            let p : Wire N C := ⟨r, rwlt.trans hw⟩
            exact ⟨(g.2 p).val, (res.reads k p gate).mpr hr, (ih r rwlt p.isLt).symm.trans rh⟩
          · rintro ⟨r, hr, rh⟩
            have rwlt := early (g.2 k).val gate' (g.2 k).isLt r hr
            let p : Wire N C := g.2.symm ⟨r, rwlt.trans (g.2 k).isLt⟩
            have pEq : (g.2 p).val = r := congrArg Fin.val (g.2.apply_symm_apply _)
            have pr : p.val ∈ rd N C w := (res.reads k p gate).mp (pEq.symm ▸ hr)
            have pwlt := early w gate hw p.val pr
            refine ⟨p.val, pr, (ih p.val pwlt p.isLt).trans ?_⟩
            simpa only [pEq] using rh

private def Supports (w : Wire N C) (s : Finset (Fin N)) : Prop :=
  ∀ a b c, a ∉ s → b ∉ s → c ∉ s → a ≠ b → a ≠ c → b ≠ c →
    ∃ g : Pair N C, Respects g ∧ g.1 = tri a b c ∧ g.2 w = w

private def CarriesEndpoints (w : Wire N C) (s : Finset (Fin N)) : Prop :=
  w.val < edgeCount N → ∃ i j : Fin N, i < j ∧ pairIdx i.val j.val = w.val ∧ i ∈ s ∧ j ∈ s

private theorem existsSupport (early : Earlier N C) (sym : ∀ π, Sym N C π)
    {t : ℕ} (pos : 0 < t) (enough : 3 * t ≤ N) (small : C.size < 2 ^ t)
    (w : Wire N C) : ∃ s : Finset (Fin N),
      s.card ≤ max 2 (t - 1) ∧ CarriesEndpoints w s ∧ Supports w s := by
  classical
  let _ : MulAction (automorphisms N C) (Wire N C) := MulAction.compHom _ (wireHom N C)
  rcases lt_or_ge w.val (edgeCount N) with input | gate
  · obtain ⟨i, j, ij, equal⟩ := pairIdx_surjective w.val input
    have eqW : edgeWire i j ij.ne = w := Fin.ext equal
    refine ⟨{i, j}, by simp [ij.ne], fun _ => ⟨i, j, ij, equal, by simp, by simp⟩, ?_⟩
    intro a b c ha hb hc ab ac bc
    obtain ⟨g, hg⟩ := vertexHom_surjective early sym (tri a b c)
    have res : Respects g.val := g.property
    change g.val.1 = tri a b c at hg
    refine ⟨g.val, res, hg, ?_⟩
    have fixesI : g.val.1 i = i := by
      rw [hg]
      apply tri_away <;> intro eq <;> subst_vars <;> simp_all
    have fixesJ : g.val.1 j = j := by
      rw [hg]
      apply tri_away <;> intro eq <;> subst_vars <;> simp_all
    have wireMoves := res.input i j ij.ne
    rw [eqW] at wireMoves
    apply wireMoves.trans
    rw [← eqW]
    exact Fin.ext (congrArg₂ (fun v z : Fin N => pairIdx v.val z.val) fixesI fixesJ)
  · let stab := MulAction.stabilizer (automorphisms N C) w
    let K := stab.map (vertexHom N C)
    have indexLe : K.index ≤ stab.index :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero stab.index_ne_zero_of_finite)
        (stab.index_map_dvd (vertexHom_surjective early sym))
    have indexGates : stab.index ≤ C.gates.length := by
      rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq]
      let f (u : MulAction.orbit (automorphisms N C) w) : Fin C.gates.length :=
        ⟨u.val.val - edgeCount N, by have := u.val.isLt; omega⟩
      have inj : Function.Injective f := by
        intro u v eq
        have bounded (z : MulAction.orbit (automorphisms N C) w) : edgeCount N ≤ z.val.val := by
          obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp z.property
          change g.val.2 w = z.val at hg
          rw [← hg]
          have h : Respects g.val := g.property
          exact (h.gate w).mpr gate
        have bu := bounded u
        have bv := bounded v
        have eqVal : u.val.val - edgeCount N = v.val.val - edgeCount N := congrArg Fin.val eq
        exact Subtype.ext (Fin.ext (by omega))
      exact (Nat.card_le_card_of_injective f inj).trans_eq (by simp)
    have bound : K.index < 2 ^ t := indexLe.trans_lt (indexGates.trans_lt small)
    obtain ⟨s, hs, fixes⟩ := threeCycleSupport K pos (by simpa using enough) bound
    refine ⟨s, (Nat.le_sub_one_of_lt hs).trans (le_max_right _ _),
      fun h => (Nat.not_lt_of_ge gate h).elim, ?_⟩
    intro a b c ha hb hc ab ac bc
    obtain ⟨g, hg, heq⟩ := fixes a b c ha hb hc ab ac bc
    exact ⟨g.val, g.property, heq, hg⟩

private def colorClass (side : Fin N → Bool) (color : Bool) : Finset (Fin N) :=
  Finset.univ.filter fun v => side v = color

private theorem mem_colorClass (side : Fin N → Bool) (color : Bool) (v : Fin N) :
    v ∈ colorClass side color ↔ side v = color := by simp [colorClass]

private theorem colorClass_transport (side : Fin N → Bool) (p : Equiv.Perm (Fin N)) (color : Bool) :
    (colorClass (side ∘ p) color).card = (colorClass side color).card := by
  have h : (colorClass (side ∘ p) color).map p.toEmbedding = colorClass side color := by
    ext v
    rw [Finset.mem_map, mem_colorClass]
    constructor
    · rintro ⟨_, h, rfl⟩
      exact (mem_colorClass (side ∘ p) color _).mp h
    · intro h
      refine ⟨p.symm v, (mem_colorClass _ _ _).mpr ?_, p.apply_symm_apply v⟩
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
  rw [← h, Finset.card_map]

private def LargeColor (b : ℕ) (side : Fin N → Bool) (u : Fin N) : Prop :=
  2 * b < (colorClass side (side u)).card

private theorem moveDisagreement {b : ℕ} (b2 : 2 ≤ b) (a z : Finset (Fin N))
    (asize : a.card ≤ b) (zsize : z.card ≤ b) (x y : Fin N → Bool) (u : Fin N)
    (ua : u ∉ a) (uz : u ∈ z) (bigX : LargeColor b x u) (bigY : LargeColor b y u)
    (same : ∀ v, v ≠ u → x v = y v) :
    ∃ v w, v ∉ a ∧ v ∉ z ∧ w ∉ a ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w ∧
      LargeColor b x v ∧ LargeColor b (y ∘ tri v u w) v ∧
      ∀ i, i ≠ v → x i = (y ∘ tri v u w) i := by
  have ha : (a ∪ z).card < (colorClass x (x u)).card := by
    have unionBound := Finset.card_union_le a z
    unfold LargeColor at bigX
    omega
  obtain ⟨v, vc, vNo⟩ := Finset.exists_mem_notMem_of_card_lt_card ha
  rw [Finset.mem_union, not_or] at vNo
  have hb : (insert u (insert v a)).card < (colorClass x (x u)).card := by
    have hu := Finset.card_insert_le u (insert v a)
    have hv := Finset.card_insert_le v a
    unfold LargeColor at bigX
    omega
  obtain ⟨w, wc, wNo⟩ := Finset.exists_mem_notMem_of_card_lt_card hb
  simp only [Finset.mem_insert, not_or] at wNo
  have vu : v ≠ u := fun h => vNo.2 (h.symm ▸ uz)
  have vw : v ≠ w := fun h => wNo.2.1 h.symm
  have uw : u ≠ w := fun h => wNo.1 h.symm
  have xvu := (mem_colorClass _ _ _).mp vc
  have xwu := (mem_colorClass _ _ _).mp wc
  let π := tri v u w
  have pAtV : π v = u := tri_at_first vu uw
  have pAtU : π u = w := tri_at_second v u w
  have pAtW : π w = v := tri_at_third vw uw
  have fixesColor (i : Fin N) : x (π i) = x i := by
    rcases eq_or_ne i v with rfl | iv
    · rwa [pAtV, eq_comm]
    rcases eq_or_ne i u with rfl | iu
    · rwa [pAtU]
    rcases eq_or_ne i w with rfl | iw
    · rw [pAtW, xvu, xwu]
    rw [tri_away iv iu iw]
  refine ⟨v, w, vNo.1, vNo.2, wNo.2.2, vu, vw, uw, ?_, ?_, ?_⟩
  · dsimp [LargeColor]
    rwa [xvu]
  · change 2 * b < (colorClass (y ∘ π) (y (π v))).card
    rwa [pAtV, colorClass_transport]
  · intro i iv
    have piNe : π i ≠ u := by rw [← pAtV]; exact π.injective.ne iv
    exact (fixesColor i).symm.trans (same (π i) piNe)

private theorem valueAt_singleChange (early : Earlier N C) (plain : Plain N C)
    {b : ℕ} (b2 : 2 ≤ b) (support : Wire N C → Finset (Fin N))
    (bound : ∀ w, (support w).card ≤ b)
    (hasEndpoints : ∀ w, CarriesEndpoints w (support w))
    (supported : ∀ w, Supports w (support w)) (w : Wire N C) :
    ∀ x y : Fin N → Bool, ∀ u : Fin N, u ∉ support w → LargeColor b x u → LargeColor b y u →
      (∀ v, v ≠ u → x v = y v) → valueAt C x w.val = valueAt C y w.val := by
  obtain ⟨w, hw⟩ := w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro x y u outside bigX bigY same
      let k : Wire N C := ⟨w, hw⟩
      rcases lt_or_ge w (edgeCount N) with inp | gate
      · obtain ⟨i, j, ij, idx, hi, hj⟩ := hasEndpoints k inp
        change pairIdx i.val j.val = w at idx
        change valueAt C x w = valueAt C y w
        rw [← idx, valueAt_edge _ _ _ ij.ne, valueAt_edge _ _ _ ij.ne]
        have hi' := same i (fun h => outside (h ▸ hi))
        have hj' := same j (fun h => outside (h ▸ hj))
        rw [hi', hj']
      · obtain ⟨allowed, unary⟩ := plain w gate hw
        change valueAt C x k.val = valueAt C y k.val
        rw [valueAt_gate early _ k gate, valueAt_gate early _ k gate]
        refine gateEval_congr _ _ _ allowed (by simpa only [List.length_map])
          (by simpa only [List.length_map]) ?_
        have neighbor (a z : Fin N → Bool) (bigA : LargeColor b a u) (bigZ : LargeColor b z u)
            (agree : ∀ v, v ≠ u → a v = z v) (r : ℕ) (hr : r ∈ rd N C w) :
            ∃ r' ∈ rd N C w, valueAt C a r = valueAt C z r' := by
          have rlt : r < w := early w gate hw r hr
          let p : Wire N C := ⟨r, rlt.trans hw⟩
          by_cases uinside : u ∈ support p
          · obtain ⟨v, z', va, vz, za, vu, vne, une, av, zv, together⟩ :=
              moveDisagreement b2 (support k) (support p) (bound k) (bound p) a z u
                outside uinside bigA bigZ agree
            obtain ⟨g, res, πeq, fixed⟩ := supported k v u z' va outside za vu vne une
            have mapped : (g.2 p).val ∈ rd N C w := by
              simpa only [fixed] using (res.reads k p gate).mpr hr
            refine ⟨(g.2 p).val, mapped, (ih r rlt p.isLt a (z ∘ tri v u z') v vz av zv together).trans ?_⟩
            simpa only [πeq] using valueAt_transport early plain g res z p
          · exact ⟨r, hr, ih r rlt p.isLt a z u uinside bigA bigZ agree⟩
        intro v
        simp only [List.mem_map]
        constructor
        · rintro ⟨r, hr, eq⟩
          obtain ⟨r', hr', ie⟩ := neighbor x y bigX bigY same r hr
          exact ⟨r', hr', ie.symm.trans eq⟩
        · rintro ⟨r, hr, eq⟩
          obtain ⟨r', hr', ie⟩ := neighbor y x bigY bigX (fun v hv => (same v hv).symm) r hr
          exact ⟨r', hr', ie.symm.trans eq⟩

private theorem colorClass_card_subtype (side : Fin N → Bool) (color : Bool) :
    (colorClass side color).card = Fintype.card {v : Fin N // side v = color} :=
  (Fintype.card_of_subtype _ fun v => mem_colorClass side color v).symm

private theorem colorClass_false_compl (side : Fin N → Bool) :
    colorClass side false = (colorClass side true)ᶜ := by
  ext v
  simp only [Finset.mem_compl, mem_colorClass]
  cases side v <;> simp

private def split (m : ℕ) (v : Fin N) : Bool := decide (v.val < m)

private theorem split_card (m : ℕ) (hm : m ≤ N) : (colorClass (split (N := N) m) true).card = m := by
  let e : Fin m ≃ ↥(colorClass (split (N := N) m) true) :=
    { toFun := fun v => ⟨v.castLE hm, (mem_colorClass _ _ _).mpr (decide_eq_true v.isLt)⟩
      invFun := fun v => ⟨v.val.val, of_decide_eq_true ((mem_colorClass _ _ _).mp v.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  simpa only [Fintype.card_fin, Fintype.card_coe] using h.symm

theorem lowerBound
    (N : ℕ) (C : Circuit) (even : N % 2 = 0) (large : 10 ≤ N)
    (early : Earlier N C) (plain : Plain N C) (sym : ∀ π, Sym N C π)
    (correct : ∀ y : Fin (edgeCount N) → Bool, C.eval (List.ofFn y) = true ↔
      ∃ p : Equiv.Perm (Fin N), ∀ v : Fin N, p (p v) = v ∧ p v ≠ v ∧
        (v < p v → (List.ofFn y).getD (pairIdx v.val (p v).val) false = true)) :
    2 ^ ((N / 2 - 1) / 4 + 1) ≤ C.size := by
  classical
  by_contra! small
  let t := (N / 2 - 1) / 4 + 1
  let b := max 2 (t - 1)
  have tPos : 0 < t := by dsimp [t]; omega
  have tFits : 3 * t ≤ N := by dsimp [t]; omega
  have bMin : 2 ≤ b := le_max_left _ _
  have bFits : 2 * b < N / 2 := by dsimp [b, t]; omega
  choose support bound hasEndpoints supported using
    fun w : Wire N C => existsSupport early sym tPos tFits small w
  let x : Fin N → Bool := split (N / 2)
  have xtrue : (colorClass x true).card = N / 2 := split_card _ (by omega)
  have xfalse : (colorClass x false).card = N / 2 := by
    rw [colorClass_false_compl, Finset.card_compl, Fintype.card_fin, xtrue]
    omega
  have validX : C.eval (List.ofFn (cutInput x)) = true := by
    apply (correct _).mpr
    apply (cutInput_matching_iff_balanced x).mpr
    change Fintype.card {v : Fin N // x v = false} = Fintype.card {v : Fin N // x v = true}
    rw [← colorClass_card_subtype, ← colorClass_card_subtype, xfalse, xtrue]
  have outputRange : C.output < edgeCount N + C.gates.length := by
    by_contra! h
    have hl : (C.wires (List.ofFn (cutInput x))).length ≤ C.output := by
      simpa only [wiresLength, List.length_ofFn] using h
    unfold Circuit.eval at validX
    rw [List.getD_eq_default _ _ hl] at validX
    contradiction
  let w : Wire N C := ⟨C.output, outputRange⟩
  have smaller : (support w).card < (colorClass x true).card := by
    rw [xtrue]
    have := bound w
    change (support w).card ≤ b at this
    omega
  obtain ⟨u, ux, outside⟩ := Finset.exists_mem_notMem_of_card_lt_card smaller
  have uxtrue : x u = true := (mem_colorClass _ _ _).mp ux
  let y : Fin N → Bool := fun v => if v = u then false else x v
  have uyfalse : y u = false := by simp [y]
  have same (v : Fin N) (vne : v ≠ u) : x v = y v := by simp [y, vne]
  have ytrue : colorClass y true = (colorClass x true).erase u := by
    ext v
    simp only [mem_colorClass, Finset.mem_erase]
    rcases eq_or_ne v u with rfl | h
    · simp [uyfalse]
    · simp [same v h, h]
  have yfalse : colorClass y false = insert u (colorClass x false) := by
    ext v
    simp only [mem_colorClass, Finset.mem_insert]
    rcases eq_or_ne v u with rfl | h
    · simp [uyfalse]
    · simp [same v h, h]
  have ytrueCount : (colorClass y true).card = N / 2 - 1 := by
    rw [ytrue, Finset.card_erase_of_mem ux, xtrue]
  have yfalseCount : (colorClass y false).card = N / 2 + 1 := by
    rw [yfalse, Finset.card_insert_of_notMem (by simp [mem_colorClass, uxtrue]), xfalse]
  have bigX : LargeColor b x u := by unfold LargeColor; rwa [uxtrue, xtrue]
  have bigY : LargeColor b y u := by unfold LargeColor; rw [uyfalse, yfalseCount]; omega
  have equal := valueAt_singleChange early plain bMin support bound hasEndpoints supported w
    x y u outside bigX bigY same
  change C.eval (List.ofFn (cutInput x)) = C.eval (List.ofFn (cutInput y)) at equal
  have unbalanced := (cutInput_matching_iff_balanced y).mp ((correct _).mp (equal.symm.trans validX))
  change Fintype.card {v : Fin N // y v = false} = Fintype.card {v : Fin N // y v = true} at unbalanced
  rw [← colorClass_card_subtype, ← colorClass_card_subtype, yfalseCount, ytrueCount] at unbalanced
  omega

end SymmetricMatching796

end PEqualNP.Outside.L_clb_796_aux

theorem PEqualNP.Outside.L_clb_796 :
  ∀ (N : ℕ),
    let n := N * (N - 1) / 2
    let op := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) => (D.gates.map PEqualNP.CircuitLowerBounds.Gate.op).getD (w - n) PEqualNP.CircuitLowerBounds.GateOp.and
    let rd := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) => (D.gates.map PEqualNP.CircuitLowerBounds.Gate.inputs).getD (w - n) []
    let Earlier := fun (D : PEqualNP.CircuitLowerBounds.Circuit) => ∀ w : ℕ, n ≤ w → w < n + D.gates.length → ∀ r ∈ rd D w, r < w
    let Plain := fun (D : PEqualNP.CircuitLowerBounds.Circuit) => ∀ w : ℕ, n ≤ w → w < n + D.gates.length → op D w ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧ (op D w = PEqualNP.CircuitLowerBounds.GateOp.not → (rd D w).length = 1)
    let Sym := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (π : Equiv.Perm (Fin N)) => ∃ σ : ℕ → ℕ,
      (∀ i j : Fin N, i < j → σ (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) = PEqualNP.UniformTemplate.pairIdx ((π i : Fin N) : ℕ) ((π j : Fin N) : ℕ)) ∧
      (∀ w : ℕ, n ≤ w → w < n + D.gates.length → n ≤ σ w ∧ σ w < n + D.gates.length ∧ op D (σ w) = op D w ∧
        (rd D (σ w)).toFinset = (rd D w).toFinset.image σ) ∧
      (∀ w w' : ℕ, w < n + D.gates.length → w' < n + D.gates.length → σ w = σ w' → w = w') ∧
      σ D.output = D.output
    let edge := fun (y : Fin n → Bool) (i j : Fin N) => (List.ofFn y).getD (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) false
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    N % 2 = 0 → 10 ≤ N →
    Earlier C → Plain C →
    (∀ π : Equiv.Perm (Fin N), Sym C π) →
    (∀ y : Fin n → Bool, C.eval (List.ofFn y) = true ↔
      ∃ p : Equiv.Perm (Fin N), ∀ v : Fin N, p (p v) = v ∧ p v ≠ v ∧ (v < p v → edge y v (p v) = true)) →
    2 ^ ((N / 2 - 1) / 4 + 1) ≤ C.size := by
  intro N
  exact PEqualNP.Outside.L_clb_796_aux.SymmetricMatching796.lowerBound N
