import PEqualNP.Defs
import Mathlib.Analysis.MeanInequalities

namespace PEqualNP.Outside.L_lib_1967

private theorem traceSum {X Q : Type} [Fintype X]
    (P : Q → X → ℚ) (hn : ∀ q, ∑ a, P q a = 1)
    (n : Nat) [tr : Fintype (Fin n → X)] (f : Fin n → (Fin n → X) → Q)
    (hc : ∀ i s t, (∀ j, j < i → s j = t j) → f i s = f i t) :
    ∑ t, ∏ i, P (f i t) (t i) ≤ 1 := by
  classical
  have ht : tr = @Pi.instFintype (Fin n) (fun _ => X) (instDecidableEqFin n) _ (fun _ => inferInstance) :=
    Subsingleton.elim _ _
  subst tr
  by_cases hx : Nonempty X
  · let : Inhabited X := ⟨hx.some⟩
    apply le_of_eq
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      let q := f 0 (fun _ => default)
      have hq (t : Fin (n+1) → X) : f 0 t = q :=
        hc _ _ _ (fun j hj => (Fin.not_lt_zero j hj).elim)
      simp_rw [hq, ← Finset.mul_sum]
      have tail (a : X) : (∑ t : Fin n → X, ∏ i, P (f i.succ (Fin.cons a t)) (t i)) = 1 := by
        apply ih (fun i t => f i.succ (Fin.cons a t))
        intro i s t h
        apply hc
        intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · simp
        · intro hk
          simpa using h k (Fin.succ_lt_succ_iff.mp hk)
      simp_rw [tail, mul_one]
      exact hn _
  · cases n with
    | zero => simp
    | succ n =>
      let : IsEmpty (Fin (n+1) → X) := ⟨fun t => hx ⟨t 0⟩⟩
      simp

private theorem localBound {I : Type} [DecidableEq I] {n s d : Nat}
    (C : Finset I) (hC : C.card = s) (hnd : n*d < s)
    (p : Fin n → ℝ) (b : I → Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hb : ∀ i j, 0 ≤ b i j) (r : ℝ) (hr : 0 < r)
    (h : ∀ j, 0 < p j → ∃ E ⊆ C, E.card ≤ d ∧
      r ≤ (C \ E).prod (fun i => min 1 (b i j / p j))) :
    let m := s-n*d
    (m : ℝ) * (r^n) ^ ((m : ℝ)⁻¹) * (∏ j, p j) ≤ C.sum (fun i => ∏ j, b i j) := by
  classical
  intro m
  by_cases hz : ∃ j, p j = 0
  · obtain ⟨j,hj⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, mul_zero]
    exact Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun j _ => hb i j
  have pos j : 0 < p j := lt_of_le_of_ne (hp j) (fun he => hz ⟨j,he.symm⟩)
  choose E hE hd he using fun j => h j (pos j)
  let U := Finset.univ.biUnion E
  have hU : U.card ≤ n*d := by
    simpa [U] using Finset.card_biUnion_le_card_mul Finset.univ E d (fun j _ => hd j)
  have hu : U ⊆ C := Finset.biUnion_subset.mpr fun j _ => hE j
  have hm : m ≤ (C \ U).card := by rw [Finset.card_sdiff_of_subset hu, hC]; dsimp [m]; omega
  obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq hm
  let v := fun i j => min 1 (b i j / p j)
  have v0 i j : 0 ≤ v i j := le_min zero_le_one (div_nonneg (hb i j) (hp j))
  have hj (j) : r ≤ S.prod (fun i => v i j) := by
    apply (he j).trans
    apply Finset.prod_le_prod_of_subset_of_le_one₀ _ (fun i _ => v0 i j) (fun i _ _ => min_le_left _ _)
    intro i hi
    obtain ⟨hiC,hiU⟩ := Finset.mem_sdiff.mp (hS hi)
    exact Finset.mem_sdiff.mpr ⟨hiC, fun hiE => hiU (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hiE⟩)⟩
  let z := fun i => ∏ j, v i j
  have prod : r^n ≤ S.prod z := by
    dsimp [z]
    rw [Finset.prod_comm]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => hr.le) (fun j _ => hj j)
  have mp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have ag := Real.geom_mean_le_arith_mean S (fun _ => 1) z (by simp)
    (by simpa [hs] using mp) (fun i _ => Finset.prod_nonneg fun j _ => v0 i j)
  simp only [Real.rpow_one, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, hs] at ag
  have root := (Real.rpow_le_rpow (pow_nonneg hr.le n) prod (inv_nonneg.mpr mp.le)).trans ag
  have hsC : S ⊆ C := hS.trans Finset.sdiff_subset
  calc
    _ ≤ S.sum z * (∏ j, p j) := by
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun j _ => hp j)
      simpa [mul_comm] using (le_div_iff₀ mp).mp root
    _ = S.sum (fun i => ∏ j, v i j * p j) := by simp [Finset.sum_mul, Finset.prod_mul_distrib,z]
    _ ≤ S.sum (fun i => ∏ j, b i j) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.prod_le_prod₀ (fun j _ => mul_nonneg (v0 i j) (hp j))
        (fun j _ => (le_div_iff₀ (pos j)).mp (min_le_right _ _))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsC fun i _ _ => Finset.prod_nonneg fun j _ => hb i j

end PEqualNP.Outside.L_lib_1967

set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_1967 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k a q n s d : Nat, s ≤ k → n*d < s →
let I := Fin k
let Q := Fin q
let X := Fin a
let Trace := Fin n → X
∀ P : Finset I → Q → X → ℚ,
(∀ F u, (∀ x, 0 ≤ P F u x) ∧ Finset.univ.sum (P F u) = 1) →
∀ (ρ ε : ℚ), 0 < ρ → ρ ≤ 1 → 0 ≤ ε → ε < 1 →
(∀ (F : Finset I) (u : Q) (x : X), k-F.card = s → 0 < P F u x →
  let closed := (Finset.univ : Finset I) \ F
  ∃ E ⊆ closed, E.card ≤ d ∧
    ρ ≤ (closed \ E).prod (fun i => min 1 (P (insert i F) u x / P F u x))) →
∀ (f : Fin n → Trace → Q) (g : Trace → Finset I),
(∀ (i : Fin n) (t z : Trace), (∀ j : Fin n, j < i → t j = z j) → f i t = f i z) →
(∀ F : Finset I, k-F.card = s ∨ k-F.card = s-1 →
  1-ε ≤ ((Finset.univ : Finset Trace).filter (fun t => g t = F)).sum
    (fun t => Finset.univ.prod (fun i => P F (f i t) (t i)))) →
let m := s-n*d
(((k-s+1 : Nat) : ℚ)*(m : ℚ)*(1-ε))^m * ρ^n ≤ ((s : ℚ)*ε)^m) := by
  classical
  intro k a q n s d hsk hnd I Q X Trace P hn ρ ε hr _ he he1 hloc f g hc hrec m
  let : DecidableEq (Fin n) := fun _ _ => Classical.propDecidable _
  let : DecidableEq I := fun _ _ => Classical.propDecidable _
  let : DecidableEq (Finset I) := fun _ _ => Classical.propDecidable _
  let l := k-s
  let A := (Finset.univ : Finset I).powersetCard l
  let B := (Finset.univ : Finset I).powersetCard (l+1)
  let W := fun (F : Finset I) (t : Trace) => ∏ j, (P F (f j t) (t j) : ℝ)
  let c := (m : ℝ) * ((ρ : ℝ)^n) ^ ((m : ℝ)⁻¹)
  have rpos : (0 : ℝ) < ρ := by exact_mod_cast hr
  have c0 : 0 ≤ c := by dsimp [c]; positivity
  have w0 F t : 0 ≤ W F t := Finset.prod_nonneg fun j _ => by exact_mod_cast (hn F (f j t)).1 (t j)
  have success F (h : k-F.card = s ∨ k-F.card = s-1) :
      1-(ε : ℝ) ≤ (Finset.univ.filter (fun t => g t = F)).sum (W F) := by
    dsimp only [W]
    exact_mod_cast hrec F h
  have total F : ∑ t, W F t ≤ 1 := by
    dsimp only [W]
    exact_mod_cast PEqualNP.Outside.L_lib_1967.traceSum (P F) (fun u => (hn F u).2) n f hc
  have err G (hG : G ∈ B) : (∑ t, if g t = G then 0 else W G t) ≤ (ε : ℝ) := by
    have hg := (Finset.mem_powersetCard.mp hG).2
    have hh := success G (Or.inr (by dsimp [l] at hg; omega))
    rw [Finset.sum_filter] at hh
    have eqn : (∑ t, if g t = G then W G t else 0) +
        (∑ t, if g t = G then 0 else W G t) = ∑ t, W G t := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by split <;> simp
    linarith [total G]
  have step (t : Trace) :
      (∑ F ∈ A, if g t = F then c * W F t else 0) ≤
      ∑ G ∈ B, if g t = G then 0 else W G t := by
    by_cases ht : g t ∈ A
    · let F := g t
      let C := (Finset.univ : Finset I) \ F
      have hf : F.card = l := (Finset.mem_powersetCard.mp ht).2
      have hf' : k-F.card = s := by dsimp [l] at hf; omega
      have hC : C.card = s := by simpa [C, Finset.card_sdiff_of_subset (Finset.subset_univ F), I] using hf'
      have low : c * W F t ≤ ∑ i ∈ C, W (insert i F) t := by
        apply PEqualNP.Outside.L_lib_1967.localBound C hC hnd
          (fun j => (P F (f j t) (t j) : ℝ))
          (fun i j => (P (insert i F) (f j t) (t j) : ℝ))
          (fun j => by exact_mod_cast (hn F (f j t)).1 (t j))
          (fun i j => by exact_mod_cast (hn (insert i F) (f j t)).1 (t j)) _ rpos
        intro j hp
        obtain ⟨E, hE, hd, hrE⟩ := hloc F (f j t) (t j) hf' (by exact_mod_cast hp)
        exact ⟨E,hE,hd,by exact_mod_cast hrE⟩
      rw [Finset.sum_eq_single (g t) (fun G _ h => if_neg (Ne.symm h)) (fun h => (h ht).elim), if_pos rfl]
      apply low.trans
      let D := C.image (fun i => insert i F)
      have hD : D ⊆ B.filter (fun G => g t ≠ G) := by
        intro G h
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        have hnot := (Finset.mem_sdiff.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_insert_of_notMem hnot, hf]
        · intro eqn
          apply hnot
          change i ∈ g t
          rw [eqn]
          exact Finset.mem_insert_self i F
      have hsum : (∑ G ∈ D, W G t) = ∑ i ∈ C, W (insert i F) t :=
        Finset.sum_image fun i hi _ _ h => (Finset.insert_inj (Finset.mem_sdiff.mp hi).2).mp h
      rw [← hsum]
      apply (Finset.sum_le_sum_of_subset_of_nonneg hD (fun G _ _ => w0 G t)).trans_eq
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun G _ => by by_cases h : g t = G <;> simp [h]
    · have hz (F) (hF : F ∈ A) : (if g t = F then c * W F t else 0) = 0 := by
        have h : g t ≠ F := fun h => ht (h.symm ▸ hF)
        simp [h]
      rw [Finset.sum_eq_zero hz]
      exact Finset.sum_nonneg fun G _ => by split <;> first | exact le_rfl | exact w0 _ _
  have bound : (A.card : ℝ) * (c * (1-ε)) ≤ (B.card : ℝ) * ε := by
    calc
      _ = ∑ F ∈ A, c * (1-(ε : ℝ)) := by simp
      _ ≤ ∑ F ∈ A, c * ((Finset.univ.filter (fun t => g t = F)).sum (W F)) := by
        apply Finset.sum_le_sum
        intro F hF
        have hf := (Finset.mem_powersetCard.mp hF).2
        exact mul_le_mul_of_nonneg_left (success F (Or.inl (by dsimp [l] at hf; omega))) c0
      _ = ∑ t, ∑ F ∈ A, if g t = F then c * W F t else 0 := by
        simp_rw [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
        rw [Finset.sum_comm]
      _ ≤ _ := Finset.sum_le_sum fun t _ => step t
      _ = ∑ G ∈ B, ∑ t, if g t = G then 0 else W G t := Finset.sum_comm
      _ ≤ ∑ G ∈ B, (ε : ℝ) := Finset.sum_le_sum fun G hg => err G hg
      _ = _ := by simp
  have ca : A.card = k.choose l := by simp [A,I]
  have cb : B.card = k.choose (l+1) := by simp [B,I]
  have cnt : (B.card : ℝ) * ((l+1 : Nat) : ℝ) = A.card * (s : ℝ) := by
    exact_mod_cast (by rw [ca,cb,Nat.choose_succ_right_eq,show k-l = s by dsimp [l]; omega] :
      B.card * (l+1) = A.card * s)
  have ha : 0 < (A.card : ℝ) := by
    exact_mod_cast (ca ▸ Nat.choose_pos (Nat.sub_le k s) : 0 < A.card)
  have lin : ((l+1 : Nat) : ℝ) * c * (1-ε) ≤ (s : ℝ)*ε := by
    apply le_of_mul_le_mul_left (a := (A.card : ℝ)) _ ha
    calc
      _ = (A.card * (c * (1-(ε : ℝ)))) * ((l+1 : Nat) : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (l+1))
      _ = _ := by rw [mul_right_comm, cnt]; ring
  have mp : m ≠ 0 := by dsimp [m]; omega
  have root := Real.rpow_inv_natCast_pow (pow_nonneg rpos.le n) mp
  have hp : 0 ≤ ((l+1 : Nat) : ℝ) * c * (1-ε) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) c0) (by exact_mod_cast sub_nonneg.mpr he1.le)
  have fin := pow_le_pow_left₀ hp lin m
  have eqn : (((l+1 : Nat) : ℝ) * c * (1-ε))^m =
      (((l+1 : Nat) : ℝ) * (m : ℝ) * (1-ε))^m * (ρ : ℝ)^n := by
    dsimp only [c]
    simp only [mul_pow,root]
    ring
  rw [eqn] at fin
  exact_mod_cast fin
