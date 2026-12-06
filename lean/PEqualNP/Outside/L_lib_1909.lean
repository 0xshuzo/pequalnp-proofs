import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1909_aux

open scoped FinsetFamily

private theorem draw {α : Type} (s : α → Prop) [DecidablePred s]
    (a : Prop) [Decidable a] (Q : Finset α) (x : α) (m : α → ℚ)
    (hm : ∀ y, 0 ≤ m y)
    [Decidable ((∃ y ∈ Q, s y) ∧ (∃ y ∈ Q, ¬ s y) ∧ (s x ↔ a))] :
    let k : α → ℚ := fun y => if s y then 2 else 1
    let b : ℚ := if (∃ y ∈ Q, s y) ∧ (∃ y ∈ Q, ¬ s y) ∧ (s x ↔ a)
      then 2 else 1
    let j := m x / Q.sum m
    let j' := (k x * m x) / Q.sum (fun y => k y * m y)
    (x ∈ Q → a → j' ≤ j * b) ∧ (x ∈ Q → ¬ a → j ≤ j' * b) := by
  classical
  intro k b j j'
  have h1 (y : α) : 1 ≤ k y := by by_cases h : s y <;> simp [k, h]
  have h2 (y : α) : k y ≤ 2 := by by_cases h : s y <;> simp [k, h]
  have hs1 : Q.sum m ≤ Q.sum (fun y => k y * m y) := by
    apply Finset.sum_le_sum
    intro y _
    simpa using mul_le_mul_of_nonneg_right (h1 y) (hm y)
  have hs2 : Q.sum (fun y => k y * m y) ≤ 2 * Q.sum m := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (h2 y) (hm y)
  have hs0 : 0 ≤ Q.sum m := Finset.sum_nonneg fun y _ => hm y
  let D := Q.sum (fun y => k y * m y)
  have lo (v : ℚ) (hv' : 0 ≤ v) : v / D ≤ v / Q.sum m := by
    by_cases hz : Q.sum m = 0
    · have hz' : D = 0 := le_antisymm (by simpa [hz] using hs2) (hs0.trans hs1)
      simp [hz, hz']
    · exact div_le_div_of_nonneg_left hv' (lt_of_le_of_ne hs0 (Ne.symm hz)) hs1
  have hi : m x / Q.sum m ≤ (2 * m x) / D := by
    by_cases hz : Q.sum m = 0
    · rw [hz, div_zero]
      exact div_nonneg (mul_nonneg (by norm_num) (hm x)) (hs0.trans hs1)
    · have hp := lt_of_le_of_ne hs0 (Ne.symm hz)
      rw [div_le_div_iff₀ hp (hp.trans_le hs1)]
      nlinarith [mul_le_mul_of_nonneg_left hs2 (hm x)]
  by_cases hv : (∃ y ∈ Q, s y) ∧ (∃ y ∈ Q, ¬ s y)
  · by_cases ha : a <;> by_cases hx : s x
    · constructor <;> intro _ he
      · change (k x * m x) / D ≤ m x / Q.sum m * b
        rw [show k x = 2 by simp [k, hx], show b = 2 by simp [b, hv.1, hv.2, hx, ha],
          mul_comm (_ / _) 2, ← mul_div_assoc]
        exact lo _ (mul_nonneg (by norm_num) (hm x))
      · contradiction
    · constructor <;> intro _ he
      · change (k x * m x) / D ≤ m x / Q.sum m * b
        rw [show k x = 1 by simp [k, hx], show b = 1 by simp [b, hx, ha], one_mul, mul_one]
        exact lo _ (hm x)
      · contradiction
    · constructor <;> intro _ he
      · contradiction
      · change m x / Q.sum m ≤ (k x * m x) / D * b
        rw [show k x = 2 by simp [k, hx], show b = 1 by simp [b, hx, ha], mul_one]
        exact hi
    · constructor <;> intro _ he
      · contradiction
      · change m x / Q.sum m ≤ (k x * m x) / D * b
        rw [show k x = 1 by simp [k, hx], show b = 2 by simp [b, hv.1, hv.2, hx, ha],
          one_mul, mul_comm (_ / _) 2, ← mul_div_assoc]
        exact hi
  · have hconst (hx : x ∈ Q) :
        Q.sum (fun y => k y * m y) = k x * Q.sum m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      have hxy : s y ↔ s x := by
        constructor <;> intro hp <;> by_contra hn
        · exact hv ⟨⟨y, hy, hp⟩, x, hx, hn⟩
        · exact hv ⟨⟨x, hx, hp⟩, y, hy, hn⟩
      simp [k, hxy]
    have hej (hx : x ∈ Q) : j' = j := by
      change (k x * m x) / _ = _
      rw [hconst hx, mul_div_mul_left _ _ (by linarith [h1 x] : k x ≠ 0)]
    have hb : b = 1 := ite_eq_right fun h => hv ⟨h.1, h.2.1⟩
    constructor <;> intro hx _ <;> simp [hb, hej hx]

private def toggle {α : Type} [DecidableEq α] (G T : Finset α) : Finset α :=
  (G \ T) ∪ (T \ G)

private theorem toggle_mem {α : Type} [DecidableEq α] (G T : Finset α) (e : α) :
    e ∈ toggle G T ↔ (e ∈ G ∧ e ∉ T) ∨ (e ∈ T ∧ e ∉ G) := by
  simp [toggle]

private theorem toggle_twice {α : Type} [DecidableEq α] (G T : Finset α) :
    toggle G (toggle G T) = T := by
  ext e
  by_cases hg : e ∈ G <;> by_cases ht : e ∈ T <;> simp [toggle_mem, hg, ht]

private theorem toggle_subset {α : Type} [DecidableEq α] {G T M : Finset α}
    (hg : G ⊆ M) (ht : T ⊆ M) : toggle G T ⊆ M := by
  intro e he
  rcases (toggle_mem G T e).mp he with h | h
  · exact hg h.1
  · exact ht h.1

private theorem sum_toggle {α : Type} [DecidableEq α] (M G : Finset α)
    (hG : G ⊆ M) (l : Finset α → ℚ) (j : Nat) :
    (M.powerset.filter (fun F => (toggle G F).card ≤ j)).sum l =
      (M.powerset.filter (fun T => T.card ≤ j)).sum (fun T => l (toggle G T)) := by
  refine Finset.sum_bij (fun F _ => toggle G F) ?_ ?_ ?_ ?_
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_powerset] at hF ⊢
    exact ⟨toggle_subset hG hF.1, hF.2⟩
  · intro F _ F' _ hf
    simpa only [toggle_twice] using congrArg (toggle G) hf
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    refine ⟨toggle G T, ?_, toggle_twice G T⟩
    simp only [Finset.mem_filter, Finset.mem_powerset, toggle_twice]
    exact ⟨toggle_subset hG hT.1, hT.2⟩
  · intro F _
    simp [toggle_twice]

private theorem sum_toggle_all {α : Type} [DecidableEq α] (M G : Finset α)
    (hG : G ⊆ M) (l : Finset α → ℚ) :
    M.powerset.sum l = M.powerset.sum (fun T => l (toggle G T)) := by
  have h := sum_toggle M G hG l M.card
  rw [Finset.filter_eq_self.mpr, Finset.filter_eq_self.mpr] at h
  · exact h
  · intro T hT
    exact Finset.card_le_card (Finset.mem_powerset.mp hT)
  · intro F hF
    exact Finset.card_le_card (toggle_subset hG (Finset.mem_powerset.mp hF))

private theorem compare {α : Type} [DecidableEq α] (M : Finset α)
    (l : Finset α → ℚ) (w : α → ℚ) (hl : ∀ T, 0 ≤ l T) (hw : ∀ e, 0 ≤ w e)
    (hstep : ∀ T ⊆ M, ∀ e ∈ M, e ∉ T → l T ≤ l (insert e T) * w e)
    (j : Nat) :
    (M.powerset.filter (fun T => T.card ≤ j)).sum l * M.prod (fun e => 1 + w e)
      ≤ M.powerset.sum l *
        (M.powerset.filter (fun T => T.card ≤ j)).sum (fun T => (M \ T).prod w) := by
  classical
  let b (T : Finset α) := (M \ T).prod w
  have hb (T : Finset α) : 0 ≤ b T := Finset.prod_nonneg fun e _ => hw e
  have hmono (U : Finset α) (hU : U ⊆ M) (T : Finset α) (hTU : T ⊆ U) :
      l T ≤ l U * (U \ T).prod w := by
    have main (S : Finset α) (hS : S ⊆ M) (hs : Disjoint S T) (ht : T ⊆ M) :
        l T ≤ l (S ∪ T) * S.prod w := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert e S he ih =>
        have hSM : S ⊆ M := fun z hz => hS (Finset.mem_insert_of_mem hz)
        have heM : e ∈ M := hS (Finset.mem_insert_self _ _)
        have hs' : Disjoint S T := hs.mono_left (Finset.subset_insert _ _)
        have hne : e ∉ S ∪ T := by
          have ht' := Finset.disjoint_left.mp hs (Finset.mem_insert_self e S)
          simp [he, ht']
        have hlt := hstep (S ∪ T) (Finset.union_subset hSM ht) e heM hne
        rw [Finset.prod_insert he, Finset.insert_union]
        exact (ih hSM hs').trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hlt (Finset.prod_nonneg fun a _ => hw a))
    simpa [Finset.sdiff_union_of_subset hTU] using
      main (U \ T) (Finset.sdiff_subset.trans hU) Finset.sdiff_disjoint (hTU.trans hU)
  have hpair {X Y : Finset α} (hX : X ⊆ M) (hY : Y ⊆ M) :
      l X * b Y ≤ b (X ∩ Y) * l (X ∪ Y) := by
    have h1 : (X ∪ Y) \ X = Y \ X := by
      ext e
      by_cases h : e ∈ X <;> simp [h]
    have h2 : (M \ (X ∩ Y)) \ (M \ Y) = Y \ X := by
      ext e
      by_cases hy : e ∈ Y
      · by_cases h : e ∈ X <;> simp [h, hy, hY hy]
      · by_cases hz : e ∈ M <;> simp [hy, hz]
    have hsub : M \ Y ⊆ M \ (X ∩ Y) :=
      Finset.sdiff_subset_sdiff_right M Finset.inter_subset_right
    have h3 : b (X ∩ Y) = (Y \ X).prod w * b Y := by
      change (M \ (X ∩ Y)).prod w = _
      rw [← Finset.prod_sdiff hsub, h2]
    have h4 := hmono (X ∪ Y) (Finset.union_subset hX hY) X Finset.subset_union_left
    rw [h1] at h4
    rw [h3, mul_comm _ (l (X ∪ Y)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h4 (hb Y)
  let f (T : Finset α) : ℚ := if T.card ≤ j then l T else 0
  let g (T : Finset α) : ℚ := if T.card ≤ j then b T else 0
  have hf : 0 ≤ f := fun T => by dsimp [f]; split <;> simp [hl]
  have hg : 0 ≤ g := fun T => by dsimp [g]; split <;> simp [hb]
  have h := M.four_functions_theorem hf hb hg hl (fun {X} hX {Y} hY => ?_)
    (Finset.Subset.rfl : M.powerset ⊆ M.powerset) Finset.Subset.rfl
  · rw [Finset.powerset_infs_powerset_self, Finset.powerset_sups_powerset_self] at h
    have hcomp : M.powerset.sum b = M.prod (fun e => 1 + w e) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_bij (fun T _ => M \ T) ?_ ?_ ?_ ?_
      · intro T _
        exact Finset.mem_powerset.mpr Finset.sdiff_subset
      · intro T hT U hU he
        simpa only [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT),
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU)] using congrArg (fun V => M \ V) he
      · intro T hT
        exact ⟨M \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩
      · intro T _
        rfl
    rw [hcomp, mul_comm (M.powerset.sum g)] at h
    simpa only [f, g, b, Finset.sum_filter] using h
  · by_cases hj : X.card ≤ j
    · have hj' := (Finset.card_le_card (Finset.inter_subset_left (s₁ := X) (s₂ := Y))).trans hj
      simpa [f, g, hj, hj'] using hpair hX hY
    · simpa [f, hj] using mul_nonneg (hg (X ∩ Y)) (hl (X ∪ Y))

private theorem product_bound {α : Type} (M : Finset α) (l total : ℚ)
    (w : α → ℚ) (W : ℚ) (ht : 0 ≤ total) (hW : 0 ≤ W)
    (hw : ∀ e ∈ M, 0 ≤ w e ∧ w e ≤ W)
    (h : l * M.prod (fun e => 1 + w e) ≤ total * M.prod w) :
    l * (1 + W) ^ M.card ≤ total * W ^ M.card := by
  have hp : 0 < M.prod (fun e => 1 + w e) := by
    apply Finset.prod_pos
    intro e he
    linarith [(hw e he).1]
  have hprod : M.prod (fun e => w e * (1 + W)) ≤ M.prod (fun e => W * (1 + w e)) := by
    refine Finset.prod_le_prod₀ (fun e he => mul_nonneg (hw e he).1 (by positivity)) ?_
    intro e he
    linarith [(hw e he).2]
  simp only [Finset.prod_mul_distrib, Finset.prod_const] at hprod
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (l * M.prod (fun e => 1 + w e)) * (1 + W) ^ M.card := by ring
    _ ≤ (total * M.prod w) * (1 + W) ^ M.card := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod ht

end PEqualNP.Outside.L_lib_1909_aux

theorem PEqualNP.Outside.L_lib_1909 :
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ p n : Nat,
let V := Fin p
  let Mask := Finset V
  let Edge := V × V
  let edges := (Finset.univ : Finset Edge).filter (fun e => e.1 < e.2)
  ∀ M ⊆ edges,
let same := fun (e : Edge) (X : Mask) => (e.1 ∈ X ↔ e.2 ∈ X)
  let mass : Finset Edge → Mask → Nat := fun F X => F.prod (fun e => if same e X then 2 else 1)
  let P : Finset Edge → Finset Mask → Mask → ℚ := fun F Q X =>
  if X ∈ Q then (mass F X : ℚ) / ((Q.sum (mass F) : Nat) : ℚ) else 0
  let Trace := Fin n → Mask
  ∀ Q : Fin n → Trace → Finset Mask,
(∀ i t, (Q i t).Nonempty) → (∀ (i : Fin n) (s t : Trace),
  (∀ j : Fin n, j < i → s j = t j) → Q i s = Q i t) →
∀ (t : Trace) (G : Finset Edge), G ⊆ M →
let law : Finset Edge → ℚ := fun F => Finset.univ.prod (fun i => P F (Q i t) (t i))
  let total := M.powerset.sum law
  let count := fun e : Edge => ((Finset.univ : Finset (Fin n)).filter (fun i =>
  (∃ X ∈ Q i t, same e X) ∧ (∃ Y ∈ Q i t, ¬same e Y) ∧
  (same e (t i) ↔ e ∈ G))).card
  let weight : Edge → ℚ := fun e => (2 : ℚ)^(count e)
  (∀ j : Nat, ((M.powerset.filter (fun F => ((F \ G) ∪ (G \ F)).card ≤ j)).sum law) *
  M.prod (fun e => 1+weight e) ≤ total *
  ((M.powerset.filter (fun T => T.card ≤ j)).sum (fun T => (M \ T).prod weight))) ∧
law G * (1+(2 : ℚ)^n)^M.card ≤ total * ((2 : ℚ)^n)^M.card := by
  letI inst : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro p n V Mask Edge edges M hM same mass P Trace Q hQ hadapt t G hG law total count weight
  have hP (F : Finset Edge) (A : Finset Mask) (X : Mask) : 0 ≤ P F A X := by
    dsimp [P]
    split <;> positivity
  have hl (F : Finset Edge) : 0 ≤ law F := Finset.prod_nonneg fun i _ => hP F (Q i t) (t i)
  have hw (e : Edge) : 0 ≤ weight e := pow_nonneg (by norm_num) _
  let detect (e : Edge) (i : Fin n) :=
    (∃ X ∈ Q i t, same e X) ∧ (∃ Y ∈ Q i t, ¬same e Y) ∧ (same e (t i) ↔ e ∈ G)
  let factor (e : Edge) (i : Fin n) : ℚ := if detect e i then 2 else 1
  have hweight (e : Edge) : Finset.univ.prod (factor e) = weight e := by
    change (Finset.univ.prod fun i : Fin n => if detect e i then (2 : ℚ) else 1) = _
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hdraw (F : Finset Edge) (e : Edge) (he : e ∉ F) (i : Fin n) :
        (e ∈ G → P (insert e F) (Q i t) (t i) ≤ P F (Q i t) (t i) * factor e i) ∧
        (e ∉ G → P F (Q i t) (t i) ≤ P (insert e F) (Q i t) (t i) * factor e i) := by
    let A := Q i t
    let x := t i
    have hmass (y : Mask) : mass (insert e F) y = (if same e y then 2 else 1) * mass F y :=
      Finset.prod_insert he
    have hcast (y : Mask) : (mass (insert e F) y : ℚ) =
        (if same e y then 2 else 1) * (mass F y : ℚ) := by
      rw [hmass, Nat.cast_mul]
      by_cases h : same e y <;> simp [h]
    by_cases hx : x ∈ A
    · have hd := @L_lib_1909_aux.draw Mask (same e) (fun y => inst _) (e ∈ G) (inst _) A x
        (fun y => (mass F y : ℚ)) (fun _ => Nat.cast_nonneg _) (inst _)
      have hxt : t i ∈ Q i t := hx
      simp only [P, ite_eq_left hxt, Nat.cast_sum, hcast]
      exact ⟨hd.1 hx, hd.2 hx⟩
    · have hn : t i ∉ Q i t := hx
      simp [P, hn]
  have hflip (F : Finset Edge) (e : Edge) (he : e ∉ F) :
      (e ∈ G → law (insert e F) ≤ law F * weight e) ∧
      (e ∉ G → law F ≤ law (insert e F) * weight e) := by
    constructor <;> intro hg <;> rw [← hweight e] <;> dsimp [law] <;> rw [← Finset.prod_mul_distrib]
    · exact Finset.prod_le_prod₀ (fun i _ => hP _ _ _) (fun i _ => (hdraw F e he i).1 hg)
    · exact Finset.prod_le_prod₀ (fun i _ => hP _ _ _) (fun i _ => (hdraw F e he i).2 hg)
  let l (T : Finset Edge) := law (L_lib_1909_aux.toggle G T)
  have hstep (T : Finset Edge) (_ : T ⊆ M) (e : Edge) (_ : e ∈ M) (he : e ∉ T) :
      l T ≤ l (insert e T) * weight e := by
    have at_e (S : Finset Edge) (hg : e ∈ G) (hs : e ∈ S) :
        e ∉ L_lib_1909_aux.toggle G S := by simp [L_lib_1909_aux.toggle_mem, hg, hs]
    by_cases hg : e ∈ G
    · have hno := at_e (insert e T) hg (Finset.mem_insert_self _ _)
      have heq : L_lib_1909_aux.toggle G T = insert e (L_lib_1909_aux.toggle G (insert e T)) := by
        ext z
        by_cases h : z = e
        · subst z
          simp [L_lib_1909_aux.toggle_mem, hg, he]
        · simp [L_lib_1909_aux.toggle_mem, h]
      change law (L_lib_1909_aux.toggle G T) ≤ law (L_lib_1909_aux.toggle G (insert e T)) * weight e
      rw [heq]
      exact (hflip _ _ hno).1 hg
    · have hno : e ∉ L_lib_1909_aux.toggle G T := by simp [L_lib_1909_aux.toggle_mem, hg, he]
      have heq : L_lib_1909_aux.toggle G (insert e T) = insert e (L_lib_1909_aux.toggle G T) := by
        ext z
        by_cases h : z = e
        · subst z
          simp [L_lib_1909_aux.toggle_mem, hg, he]
        · simp [L_lib_1909_aux.toggle_mem, h]
      change law (L_lib_1909_aux.toggle G T) ≤ law (L_lib_1909_aux.toggle G (insert e T)) * weight e
      rw [heq]
      exact (hflip _ _ hno).2 hg
  have hmain (j : Nat) :
      (M.powerset.filter (fun T => T.card ≤ j)).sum l * M.prod (fun e => 1 + weight e) ≤
        total * (M.powerset.filter (fun T => T.card ≤ j)).sum (fun T => (M \ T).prod weight) := by
    rw [show total = M.powerset.sum l from L_lib_1909_aux.sum_toggle_all M G hG law]
    convert L_lib_1909_aux.compare M l weight (fun _ => hl _) hw hstep j using 2 <;>
      congr 1 <;> ext T <;> simp only [Finset.mem_filter]
  constructor
  · intro j
    have h' :
        (M.powerset.filter (fun F => (L_lib_1909_aux.toggle G F).card ≤ j)).sum law =
        (M.powerset.filter (fun T => T.card ≤ j)).sum l := by
      convert L_lib_1909_aux.sum_toggle M G hG law j using 2 <;>
        ext T <;> simp only [Finset.mem_filter]
    have hf : (M.powerset.filter (fun F => ((F \ G) ∪ (G \ F)).card ≤ j)) =
        M.powerset.filter (fun F => (L_lib_1909_aux.toggle G F).card ≤ j) := by
      ext F
      rw [Finset.mem_filter, Finset.mem_filter]
      rw [L_lib_1909_aux.toggle, Finset.union_comm]
    rw [hf, h']
    exact hmain j
  · have hzero : M.powerset.filter (fun T => T.card ≤ 0) = {∅} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, nonpos_iff_eq_zero, Finset.card_eq_zero,
        Finset.mem_singleton]
      exact ⟨And.right, fun h => by subst T; exact ⟨Finset.empty_subset _, rfl⟩⟩
    have h := hmain 0
    rw [hzero, Finset.sum_singleton, Finset.sum_singleton, Finset.sdiff_empty] at h
    have hG' : law (L_lib_1909_aux.toggle G ∅) = law G := by simp [L_lib_1909_aux.toggle]
    rw [hG'] at h
    refine L_lib_1909_aux.product_bound M (law G) total weight ((2 : ℚ) ^ n)
      (Finset.sum_nonneg fun F _ => hl F) (by positivity) ?_ h
    intro e _
    refine ⟨hw e, pow_le_pow_right₀ (by norm_num) ?_⟩
    have hc := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (detect e)
    simpa [count, detect] using hc

