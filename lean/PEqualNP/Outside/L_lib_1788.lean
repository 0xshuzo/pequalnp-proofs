import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1788

theorem h_eq : Real.binEntropy (1/4) = Real.log (4/3) + Real.log 3 / 4 := by
  rw [Real.binEntropy]
  have h4 : Real.log 4 = Real.log (4/3) + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have e1 : ((1:ℝ)/4)⁻¹ = 4 := by norm_num
  have e2 : (1 - (1:ℝ)/4)⁻¹ = 4/3 := by norm_num
  rw [e1, e2, h4]; ring

theorem tangent_sum {ι : Type*} (D : Finset ι) (w : ι → ℝ) (c w0 : ℝ) (hc : 0 ≤ c)
    (hw : ∑ p ∈ D, w p ≤ D.card * w0) :
    (D.card : ℝ) * Real.exp (-c * w0) ≤ ∑ p ∈ D, Real.exp (-c * w p) := by
  have key : ∀ p ∈ D, Real.exp (-c * w0) * (1 - c * (w p - w0)) ≤ Real.exp (-c * w p) := by
    intro p _
    have h1 := Real.add_one_le_exp (-c * (w p - w0))
    have h2 : Real.exp (-c * w p) = Real.exp (-c * w0) * Real.exp (-c * (w p - w0)) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hs := Finset.sum_le_sum key
  have : ∑ p ∈ D, Real.exp (-c * w0) * (1 - c * (w p - w0))
      = Real.exp (-c * w0) * (D.card - c * (∑ p ∈ D, w p - D.card * w0)) := by
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]; simp
  rw [this] at hs
  have hE := (Real.exp_pos (-c * w0)).le
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_nonpos.mpr hw) hc) hE]

theorem powerset_sum {α : Type*} (A : Finset α) :
    ∑ t ∈ A.powerset, Real.exp (-Real.log 3 * t.card) = Real.exp (A.card * Real.log (4/3)) := by
  have e : ∀ t : Finset α, Real.exp (-Real.log 3 * t.card) = (1/3 : ℝ) ^ t.card * 1 ^ (A.card - t.card) := by
    intro t
    rw [one_pow, mul_one, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    congr 1; rw [one_div, Real.log_inv]
  simp_rw [e]
  rw [Finset.sum_pow_mul_eq_add_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
  norm_num; ring


theorem weight_sum (n : ℕ) (A : Finset (Finset (Fin n))) :
    (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      ((A.filter (fun x => p.1 ∈ x ∧ p.2 ∉ x)).card : ℝ)) ≤ A.card * ((n:ℝ)^2 / 4) := by
  classical
  have h1 : ∀ p : Fin n × Fin n, ((A.filter (fun x => p.1 ∈ x ∧ p.2 ∉ x)).card : ℝ)
      = ∑ x ∈ A, if p.1 ∈ x ∧ p.2 ∉ x then (1:ℝ) else 0 := by
    intro p; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]; simp
  simp_rw [h1]
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro x _
  have h2 : (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, if p.1 ∈ x ∧ p.2 ∉ x then (1:ℝ) else 0)
      = ((x ×ˢ xᶜ).card : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext p; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_compl]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨h1, h2⟩; exact ⟨fun e => h2 (e ▸ h1), h1, h2⟩
  rw [h2, Finset.card_product, Finset.card_compl, Fintype.card_fin]
  have hx : x.card ≤ n := by simpa using Finset.card_le_univ x
  push_cast [hx]
  nlinarith [sq_nonneg ((x.card:ℝ) - ((n:ℝ) - x.card))]

theorem count_bound (n : ℕ) (hn : 2 ≤ n) (A : Finset (Finset (Fin n)))
    (hinj : ∀ i j i' j' : Fin n, i ≠ j → i' ≠ j' →
      (∀ x ∈ A, (i ∈ x ∧ j ∉ x ↔ i' ∈ x ∧ j' ∉ x)) → i = i' ∧ j = j') :
    Real.log (n * (n-1)) ≤ A.card * (Real.log (4/3) + Real.log 3 / 4 * (n / (n-1))) := by
  classical
  set D := (Finset.univ : Finset (Fin n)).offDiag with hD
  set g := fun p : Fin n × Fin n => A.filter (fun x => p.1 ∈ x ∧ p.2 ∉ x) with hg
  have hDc : (D.card : ℝ) = n * (n - 1) := by
    rw [hD, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    have : n ≤ n * n := Nat.le_mul_self n
    push_cast [this]; ring
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hinjg : Set.InjOn g D := by
    intro p hp q hq hpq
    simp only [hD, Finset.coe_offDiag, Set.mem_offDiag, Finset.coe_univ, Set.mem_univ,
      true_and] at hp hq
    have := hinj p.1 p.2 q.1 q.2 hp hq (by
      intro x hx
      have := congrArg (fun s => x ∈ s) hpq
      simpa [hg, hx] using this)
    exact Prod.ext this.1 this.2
  set c := Real.log 3
  have hc : 0 ≤ c := Real.log_nonneg (by norm_num)
  set w0 : ℝ := A.card * (n:ℝ)^2 / 4 / (n * (n-1))
  have hpos : (0:ℝ) < n * (n-1) := by nlinarith
  have hw : ∑ p ∈ D, ((g p).card : ℝ) ≤ D.card * w0 := by
    rw [hDc]
    have := weight_sum n A
    have e : (n:ℝ) * (n-1) * w0 = A.card * ((n:ℝ)^2/4) := by
      have : (n:ℝ) - 1 ≠ 0 := by linarith
      simp only [w0]; field_simp
    rw [e]; exact this
  have ht := tangent_sum D (fun p => ((g p).card : ℝ)) c w0 hc hw
  have hup : ∑ p ∈ D, Real.exp (-c * ((g p).card : ℝ))
      ≤ Real.exp (A.card * Real.log (4/3)) := by
    rw [← powerset_sum A, ← Finset.sum_image (f := fun t : Finset (Finset (Fin n)) =>
      Real.exp (-c * t.card)) hinjg]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht
      simp only [Finset.mem_image] at ht
      obtain ⟨p, _, rfl⟩ := ht
      simp [hg]
    · intros; exact (Real.exp_pos _).le
  have hfin := ht.trans hup
  rw [hDc] at hfin
  have hl := Real.log_le_log (mul_pos hpos (Real.exp_pos _)) hfin
  rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hl
  have e2 : c * w0 = A.card * (Real.log 3 / 4 * (n / (n-1))) := by
    simp only [w0, c]; field_simp
  nlinarith [e2]

theorem asym (k : ℝ) (hk : k < 2 * Real.log 2 / Real.binEntropy (1/4)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 2 ≤ n ∧ ∀ m : ℕ,
      Real.log (n * (n-1)) ≤ m * (Real.log (4/3) + Real.log 3 / 4 * (n / (n-1))) →
      k * (Real.log n / Real.log 2) < (m:ℝ) - 2 := by
  rw [h_eq] at hk
  set b := Real.log 3 / 4 with hb
  set h := Real.log (4/3) + b with hh
  have hb0 : 0 < b := by have := Real.log_pos (by norm_num : (1:ℝ) < 3); positivity
  have hh0 : 0 < h := by have := Real.log_pos (by norm_num : (1:ℝ) < 4/3); linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K := max k 0 with hK
  have hKk : k ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := le_max_right _ _
  have hKlt : K * h < 2 * Real.log 2 := by
    rcases le_total k 0 with h0 | h0
    · rw [hK, max_eq_right h0]; nlinarith
    · rw [hK, max_eq_left h0]; rwa [lt_div_iff₀ hh0] at hk
  set δ := 2 - K * h / Real.log 2 with hδ
  have hδ0 : 0 < δ := by
    rw [hδ, sub_pos, div_lt_iff₀ hl2]; linarith
  set C := 2 * h + (K / Real.log 2 + 2) * b + Real.log 2 with hC
  refine ⟨⌈Real.exp (C / δ)⌉₊ + 2, fun n hn => ⟨by omega, fun m hm => ?_⟩⟩
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hnexp : Real.exp (C / δ) < n := by
    have := Nat.le_ceil (Real.exp (C / δ))
    have h3 : ((⌈Real.exp (C / δ)⌉₊ + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h3; linarith
  set L := Real.log n with hL
  have hLgt : C / δ < L := by
    rw [hL, Real.lt_log_iff_exp_lt (by linarith)]; exact hnexp
  have hδL : C < δ * L := by rwa [div_lt_iff₀ hδ0, mul_comm] at hLgt
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hLn : L ≤ n - 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < n by linarith); linarith
  by_contra hcon
  rw [not_lt] at hcon
  have hm1 : (m:ℝ) ≤ K * L / Real.log 2 + 2 := by
    have : k * (L / Real.log 2) ≤ K * (L / Real.log 2) :=
      mul_le_mul_of_nonneg_right hKk (div_nonneg hL0 hl2.le)
    rw [mul_div_assoc]; linarith
  have hlog : 2 * L - Real.log 2 ≤ Real.log (n * (n-1)) := by
    rw [Real.log_mul (by linarith) (by linarith)]
    have : Real.log (n / 2) ≤ Real.log (n - 1) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at this
    linarith
  have hn1 : (0:ℝ) < n - 1 := by linarith
  set t := 1 / ((n:ℝ) - 1) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hn1]; linarith
  have hLt : L * t ≤ 1 := by rw [ht, mul_one_div, div_le_one hn1]; exact hLn
  have hhn : Real.log (4/3) + b * (n / (n-1)) = h + b * t := by
    rw [hh, ht]; field_simp; ring
  rw [hhn] at hm
  have hhn0 : 0 ≤ h + b * t := by positivity
  have h2 : (m:ℝ) * (h + b * t) ≤ (K * L / Real.log 2 + 2) * (h + b * t) :=
    mul_le_mul_of_nonneg_right hm1 hhn0
  have expand : (K * L / Real.log 2 + 2) * (h + b * t)
      = (2 - δ) * L + 2 * h + (K / Real.log 2) * b * (L * t) + 2 * b * t := by
    rw [hδ]; field_simp; ring
  have hKl : 0 ≤ K / Real.log 2 * b := by positivity
  have e3 : (K / Real.log 2) * b * (L * t) ≤ K / Real.log 2 * b := by
    nlinarith
  have e4 : 2 * b * t ≤ 2 * b := by nlinarith
  nlinarith

open PEqualNP.CircuitLowerBounds in
def mkGates (P : List (ℕ × ℕ)) : List Gate := P.map (fun pr => ⟨GateOp.and, [pr.1, pr.2]⟩)

open PEqualNP.CircuitLowerBounds in
theorem fold_mk (x : List Bool) (P : List (ℕ × ℕ))
    (hP : ∀ pr ∈ P, pr.1 < x.length ∧ pr.2 < x.length) (r : List Bool) :
    (mkGates P).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (x ++ r)
      = x ++ r ++ P.map (fun pr => x.getD pr.1 false && x.getD pr.2 false) := by
  induction P generalizing r with
  | nil => simp [mkGates]
  | cons pr P ih =>
    have h1 := hP pr (by simp)
    have h2 : ∀ q ∈ P, q.1 < x.length ∧ q.2 < x.length := fun q hq => hP q (by simp [hq])
    simp only [mkGates, List.map_cons, List.foldl_cons] at ih ⊢
    rw [List.getD_append _ _ _ _ h1.1, List.getD_append _ _ _ _ h1.2]
    rw [List.append_assoc x r, ih h2]
    simp [GateOp.eval]

theorem getD_map_app {α : Type*} (L : List (α → Bool)) (a : ℕ) (y : α) :
    (L.map (fun g => g y)).getD a false = (L.getD a (fun _ => false)) y := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[a]? <;> rfl

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem gen_circuit {α : Type*} (L : List (α → Bool)) (hL : 0 < L.length) (U : List (α → Bool))
    (hU : ∀ f ∈ U, ∃ a < L.length, ∃ b < L.length, ∀ y,
      f y = ((L.getD a (fun _ => false)) y && (L.getD b (fun _ => false)) y)) :
    ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
      C.output < L.length + C.size ∧ C.size = U.length ∧
      (∀ f ∈ U, ∃ j < L.length + C.size, ∀ y,
        (C.wires (L.map (fun g => g y))).getD j false = f y) ∧
      (∀ j < L.length, ∀ y,
        (C.wires (L.map (fun g => g y))).getD j false = (L.getD j (fun _ => false)) y) := by
  classical
  choose a ha b hb hab using hU
  let P : List (ℕ × ℕ) := U.attach.map (fun f => (a f.1 f.2, b f.1 f.2))
  have hP : ∀ pr ∈ P, pr.1 < L.length ∧ pr.2 < L.length := by
    intro pr hpr
    simp only [P, List.mem_map, List.mem_attach, true_and] at hpr
    obtain ⟨⟨f, hf⟩, rfl⟩ := hpr
    exact ⟨ha f hf, hb f hf⟩
  let C : Circuit := ⟨mkGates P, 0⟩
  have hsize : C.size = U.length := by simp [C, Circuit.size, mkGates, P]
  have hw : ∀ y, C.wires (L.map (fun g => g y)) = L.map (fun g => g y) ++
      P.map (fun pr => (L.map (fun g => g y)).getD pr.1 false &&
        (L.map (fun g => g y)).getD pr.2 false) := by
    intro y
    have := fold_mk (L.map (fun g => g y)) P (by simpa using hP) []
    simpa [Circuit.wires, C] using this
  refine ⟨C, ?_, ?_, ?_, hsize, ?_, ?_⟩
  · intro g hg
    simp only [C, mkGates, List.mem_map] at hg
    obtain ⟨pr, _, rfl⟩ := hg
    simp
  · intro j hj i hi
    have hj' : j < P.length := by simpa [C, mkGates] using hj
    have hg : NestedCover.gateAt C j = ⟨GateOp.and, [P[j].1, P[j].2]⟩ := by
      simp [NestedCover.gateAt, C, mkGates, List.getD_eq_getElem?_getD, hj']
    rw [hg] at hi
    have := hP (P[j]) (List.getElem_mem _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> omega
  · show 0 < _; omega
  · intro f hf
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
    refine ⟨L.length + k, by rw [hsize]; omega, fun y => ?_⟩
    rw [hw, List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_map, Nat.add_sub_cancel_left]
    have hkP : k < P.length := by simpa [P] using hk
    rw [List.getD_eq_getElem _ _ (by simpa using hkP), List.getElem_map, getD_map_app,
      getD_map_app, hab U[k] hf y]
    simp [P]
  · intro j hj y
    rw [hw, List.getD_append _ _ _ _ (by simpa using hj), getD_map_app]
end PEqualNP.Outside.L_lib_1788

theorem PEqualNP.Outside.L_lib_1788 :
∀ k : ℝ, k < 2*Real.log 2 / Real.binEntropy (1/4) →
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter fun e => e.1 < e.2
  let color : Fin n → Fin 1 := fun _ => 0
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  ∀ A : Finset W, keeps A →
  k*(Real.log (n : ℝ)/Real.log 2) < ((A.card-2 : ℕ) : ℝ) := by
  intro k hk
  obtain ⟨n₀, hn₀⟩ := PEqualNP.Outside.L_lib_1788.asym k hk
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hn2, hfin⟩ := hn₀ n hn
  intro E color W bit neg same raw need keeps A hA
  have hA' := hA Finset.univ (3 * E.card - 1)
  dsimp only at hA'
  have hcast : (A.card : ℝ) - 2 ≤ ((A.card - 2 : ℕ) : ℝ) := by
    rcases le_or_gt 2 A.card with h | h
    · rw [Nat.cast_sub h]; simp
    · rw [Nat.sub_eq_zero_of_le h.le]
      have : (A.card:ℝ) < 2 := by exact_mod_cast h
      simp only [Nat.cast_zero]; linarith
  refine lt_of_lt_of_le (hfin A.card (PEqualNP.Outside.L_lib_1788.count_bound n hn2 A ?_)) hcast
  intro i j i' j' hij hij' hagree
  by_contra hne
  have hE1 : 1 ≤ E.card := Finset.card_pos.mpr
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.mk_lt_mk.mpr (by omega)⟩
  let F : Fin n → Fin n → W → Bool := fun a b x => bit a x && neg b x
  let T : Finset (W → Bool) := E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  have hTcard : T.card ≤ 3 * E.card := by
    have h1 := Finset.card_union_le (E.image (fun e x => neg e.1 x && neg e.2 x) ∪
      E.image (fun e x => bit e.1 x && neg e.2 x)) (E.image (fun e x => neg e.1 x && bit e.2 x))
    have h2 := Finset.card_union_le (E.image (fun e x => neg e.1 x && neg e.2 x))
      (E.image (fun e x => bit e.1 x && neg e.2 x))
    have h3 := Finset.card_image_le (s := E) (f := fun e x => neg e.1 x && neg e.2 x)
    have h4 := Finset.card_image_le (s := E) (f := fun e x => bit e.1 x && neg e.2 x)
    have h5 := Finset.card_image_le (s := E) (f := fun e x => neg e.1 x && bit e.2 x)
    simp only [T]; omega
  have hFT : ∀ a b, a ≠ b → F a b ∈ T := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · simp only [T, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨(a, b), by simp [E, h], rfl⟩)
    · simp only [T, Finset.mem_union, Finset.mem_image]
      refine Or.inr ⟨(b, a), by simp [E, h], ?_⟩
      funext x; simp only [F]; exact Bool.and_comm _ _
  have hFiff : ∀ a b (x : Finset (Fin n)), F a b x = true ↔ a ∈ x ∧ b ∉ x := by
    intro a b x; simp [F, bit, neg]
  have hFne : F i j ≠ F i' j' := by
    intro h
    apply hne
    have h1 : (i ∈ ({i} : Finset (Fin n)) ∧ j ∉ ({i} : Finset (Fin n))) ↔ (i' ∈ ({i} : Finset (Fin n)) ∧ j' ∉ ({i} : Finset (Fin n))) := by
      rw [← hFiff, ← hFiff, h]
    have hi : i' = i := by
      by_contra hc
      have := h1.mp ⟨Finset.mem_singleton_self i, by simpa [Finset.mem_singleton] using Ne.symm hij⟩
      exact hc (Finset.mem_singleton.mp this.1)
    subst hi
    refine ⟨rfl, ?_⟩
    have h2 : (i' ∈ ({i', j'} : Finset (Fin n)) ∧ j ∉ ({i', j'} : Finset (Fin n))) ↔
        (i' ∈ ({i', j'} : Finset (Fin n)) ∧ j' ∉ ({i', j'} : Finset (Fin n))) := by
      rw [← hFiff, ← hFiff, h]
    by_contra hc
    have := h2.mp ⟨by simp, by simp [Ne.symm hij, hc]⟩
    exact this.2 (by simp)
  have key : ∀ L : List (W → Bool), (∀ g, g ∈ L ↔ g ∈ raw ∨ ∃ a, neg a = g) →
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ 3 * E.card - 1 ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x := by
    intro L hLm
    have hidx : ∀ g, (g ∈ raw ∨ ∃ a, neg a = g) → ∃ a < L.length, L.getD a (fun _ => false) = g := by
      intro g hg
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp ((hLm g).mpr hg)
      exact ⟨a, ha, List.getD_eq_getElem _ _ ha⟩
    have hbitL : ∀ a, bit a ∈ raw := by intro a; simp [raw]
    have hL : 0 < L.length := List.length_pos_of_mem ((hLm _).mpr (Or.inl (hbitL ⟨0, by omega⟩)))
    let U := (T.erase (F i' j')).toList
    have hU : ∀ f ∈ U, ∃ a < L.length, ∃ b < L.length, ∀ y,
        f y = ((L.getD a (fun _ => false)) y && (L.getD b (fun _ => false)) y) := by
      intro f hf
      have hfT : f ∈ T := Finset.mem_of_mem_erase (Finset.mem_toList.mp hf)
      simp only [T, Finset.mem_union, Finset.mem_image] at hfT
      rcases hfT with (⟨e, _, rfl⟩ | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩
      · obtain ⟨a, ha, hga⟩ := hidx _ (Or.inr ⟨e.1, rfl⟩)
        obtain ⟨b, hb, hgb⟩ := hidx _ (Or.inr ⟨e.2, rfl⟩)
        exact ⟨a, ha, b, hb, fun y => by rw [hga, hgb]⟩
      · obtain ⟨a, ha, hga⟩ := hidx _ (Or.inl (hbitL e.1))
        obtain ⟨b, hb, hgb⟩ := hidx _ (Or.inr ⟨e.2, rfl⟩)
        exact ⟨a, ha, b, hb, fun y => by rw [hga, hgb]⟩
      · obtain ⟨a, ha, hga⟩ := hidx _ (Or.inr ⟨e.1, rfl⟩)
        obtain ⟨b, hb, hgb⟩ := hidx _ (Or.inl (hbitL e.2))
        exact ⟨a, ha, b, hb, fun y => by rw [hga, hgb]⟩
    obtain ⟨C, hmono, hread, hout, hsize, htarget, hinput⟩ :=
      PEqualNP.Outside.L_lib_1788.gen_circuit L hL U hU
    refine ⟨C, hmono, hread, hout, ?_, ?_⟩
    · rw [hsize, Finset.length_toList, Finset.card_erase_of_mem (hFT i' j' hij')]
      omega
    · intro f hf
      by_cases hfN : ∃ a, neg a = f
      · obtain ⟨a, ha, hga⟩ := hidx f (Or.inr hfN)
        exact ⟨a, by omega, fun x _ => by rw [hinput a ha x, hga]⟩
      · have hfT : f ∈ T := by
          simp only [need, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
          simp only [T, Finset.mem_union, Finset.mem_image]
          rcases hf with ((hN | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
          · exact absurd hN hfN
          · exact Or.inl (Or.inl ⟨e, he, rfl⟩)
          · exact Or.inl (Or.inr ⟨e, he, rfl⟩)
          · exact Or.inr ⟨e, he, rfl⟩
        by_cases hf2 : f = F i' j'
        · have hmem : F i j ∈ U := Finset.mem_toList.mpr
            (Finset.mem_erase.mpr ⟨hFne, hFT i j hij⟩)
          obtain ⟨w, hw, hwv⟩ := htarget _ hmem
          refine ⟨w, hw, fun x hx => ?_⟩
          rw [hwv x, hf2]
          exact Bool.eq_iff_iff.mpr (by rw [hFiff, hFiff]; exact hagree x hx)
        · have hmem : f ∈ U := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hf2, hfT⟩)
          obtain ⟨w, hw, hwv⟩ := htarget _ hmem
          exact ⟨w, hw, fun x _ => hwv x⟩
  have hR := hA'.mp (key _ (fun g => by simp [Finset.mem_toList]))
  have h2 := hR.2
  rw [Finset.card_univ, Fintype.card_fin] at h2
  omega
