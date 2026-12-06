import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3350_aux

open scoped Classical

abbrev V (m : Nat) := Fin 3 × Fin m

noncomputable def classSet (m : Nat) (i : Fin 3) : Finset (V m) :=
  Finset.univ.filter (fun v : V m => v.1 = i)

noncomputable def sSet {m : Nat} (S : Finset (V m)) (i : Fin 3) : Finset (V m) :=
  S.filter (fun v => v.1 = i)

noncomputable def oSet {m : Nat} (S : Finset (V m)) (i : Fin 3) : Finset (V m) :=
  Finset.univ.filter (fun v : V m => v ∉ S ∧ v.1 = i)

noncomputable def sCount {m : Nat} (S : Finset (V m)) (i : Fin 3) : Nat :=
  (sSet S i).card

noncomputable def oCount {m : Nat} (S : Finset (V m)) (i : Fin 3) : Nat :=
  (oSet S i).card

lemma card_classSet (m : Nat) (i : Fin 3) : (classSet m i).card = m := by
  have hEq : classSet m i = Finset.univ.image (fun x : Fin m => (i, x)) := by
    ext ⟨c, x⟩
    simp [classSet, eq_comm]
  rw [hEq, Finset.card_image_of_injective]
  · simp
  · intro x y h
    exact (Prod.mk.inj h).2

lemma sCount_add_oCount {m : Nat} (S : Finset (V m)) (i : Fin 3) :
    sCount S i + oCount S i = m := by
  have h1 : (classSet m i).filter (fun v => v ∈ S) = sSet S i := by
    ext v
    simp [classSet, sSet, and_comm]
  have h2 : (classSet m i).filter (fun v => v ∉ S) = oSet S i := by
    ext v
    simp [classSet, oSet, and_comm]
  have hpart := Finset.card_filter_add_card_filter_not (s := classSet m i) (p := fun v => v ∈ S)
  rw [h1, h2, card_classSet] at hpart
  exact hpart

lemma sCount_sum {m : Nat} (S : Finset (V m)) :
    sCount S 0 + sCount S 1 + sCount S 2 = S.card := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := S) (t := (Finset.univ : Finset (Fin 3))) (f := Prod.fst) (by intro _ _; exact Finset.mem_univ _)
  rw [Fin.sum_univ_three] at h
  simpa [sCount, sSet] using h.symm

lemma cross_card {m : Nat} :
    let U := (Finset.univ : Finset (V m))
    let cross := (U ×ˢ U).filter (fun e => e.1.1 < e.2.1)
    cross.card = 3 * m * m := by
  intro U cross
  let A := classSet m 0 ×ˢ classSet m 1
  let B := classSet m 0 ×ˢ classSet m 2
  let C := classSet m 1 ×ˢ classSet m 2
  have hEq : cross = (A ∪ B) ∪ C := by
    ext ⟨u, v⟩
    simp only [cross, U, A, B, C, classSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and]
    rcases u with ⟨ui, ux⟩
    rcases v with ⟨vi, vx⟩
    fin_cases ui <;> fin_cases vi <;> simp
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ hA hB
    simp [A, B, classSet] at hA hB
    omega
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ hAB hC
    simp [A, B, C, classSet] at hAB hC
    rcases hAB with h | h <;> omega
  rw [hEq, Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB]
  simp only [A, B, C, Finset.card_product, card_classSet]
  ring

lemma cross_miss_card {m : Nat} (S : Finset (V m)) :
    let U := (Finset.univ : Finset (V m))
    let cross := (U ×ˢ U).filter (fun e => e.1.1 < e.2.1)
    (cross.filter (fun e => ¬ (e.1 ∈ S ∨ e.2 ∈ S))).card =
      oCount S 0 * oCount S 1 + oCount S 0 * oCount S 2 + oCount S 1 * oCount S 2 := by
  intro U cross
  let A := oSet S 0 ×ˢ oSet S 1
  let B := oSet S 0 ×ˢ oSet S 2
  let C := oSet S 1 ×ˢ oSet S 2
  have hEq : cross.filter (fun e => ¬ (e.1 ∈ S ∨ e.2 ∈ S)) = (A ∪ B) ∪ C := by
    ext ⟨u, v⟩
    simp only [cross, U, A, B, C, oSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and, not_or]
    rcases u with ⟨ui, ux⟩
    rcases v with ⟨vi, vx⟩
    fin_cases ui <;> fin_cases vi <;> simp
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ hA hB
    simp [A, B, oSet] at hA hB
    omega
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ hAB hC
    simp [A, B, C, oSet] at hAB hC
    rcases hAB with h | h <;> omega
  rw [hEq, Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB]
  simp only [A, B, C, Finset.card_product, oCount]

lemma cross_hit_arith {m hit miss s0 s1 s2 o0 o1 o2 sc : Nat}
    (hpart : hit + miss = 3 * m * m)
    (hmiss : miss = o0 * o1 + o0 * o2 + o1 * o2)
    (h0 : s0 + o0 = m) (h1 : s1 + o1 = m) (h2 : s2 + o2 = m)
    (hsum : s0 + s1 + s2 = sc) :
    hit + (s0 * s1 + s1 * s2 + s2 * s0) = 2 * m * sc := by
  zify at hpart hmiss h0 h1 h2 hsum ⊢
  nlinarith

lemma cross_hit_card {m : Nat} (S : Finset (V m)) :
    let U := (Finset.univ : Finset (V m))
    let cross := (U ×ˢ U).filter (fun e => e.1.1 < e.2.1)
    (cross.filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)).card +
      (sCount S 0 * sCount S 1 + sCount S 1 * sCount S 2 + sCount S 2 * sCount S 0) =
      2 * m * S.card := by
  intro U cross
  have hpart := Finset.card_filter_add_card_filter_not (s := cross) (p := fun e => e.1 ∈ S ∨ e.2 ∈ S)
  rw [cross_card] at hpart
  exact cross_hit_arith hpart (cross_miss_card S)
    (sCount_add_oCount S 0) (sCount_add_oCount S 1) (sCount_add_oCount S 2) (sCount_sum S)

noncomputable def forb {m : Nat} (S : Finset (V m)) (K : Finset (V m × V m)) (c : Fin 3) :
    Finset (V m) :=
  S.filter (fun u => ∃ v, (u, v) ∈ K ∧ v.1 = c)

lemma card_K_le {m : Nat} (S : Finset (V m)) (K : Finset (V m × V m))
    (hK : ∀ e ∈ K, e.1 ∈ S ∧ e.2 ∉ S ∧ e.1.1 ≠ e.2.1) :
    K.card ≤
      (forb S K 0).card * oCount S 0 +
      (forb S K 1).card * oCount S 1 +
      (forb S K 2).card * oCount S 2 := by
  let A0 := forb S K 0 ×ˢ oSet S 0
  let A1 := forb S K 1 ×ˢ oSet S 1
  let A2 := forb S K 2 ×ˢ oSet S 2
  have hsub : K ⊆ (A0 ∪ A1) ∪ A2 := by
    intro ⟨u, v⟩ he
    have ⟨huS, hvS, _⟩ := hK (u, v) he
    have hvc : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 := by
      rcases v with ⟨vi, vx⟩
      fin_cases vi <;> simp
    simp only [A0, A1, A2, forb, oSet, Finset.mem_union, Finset.mem_product,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hvc with h0 | h1 | h2
    · left; left; exact ⟨⟨huS, v, he, h0⟩, hvS, h0⟩
    · left; right; exact ⟨⟨huS, v, he, h1⟩, hvS, h1⟩
    · right; exact ⟨⟨huS, v, he, h2⟩, hvS, h2⟩
  calc K.card
      ≤ ((A0 ∪ A1) ∪ A2).card := Finset.card_le_card hsub
    _ ≤ (A0 ∪ A1).card + A2.card := Finset.card_union_le _ _
    _ ≤ A0.card + A1.card + A2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = (forb S K 0).card * oCount S 0 +
        (forb S K 1).card * oCount S 1 +
        (forb S K 2).card * oCount S 2 := by
      simp only [A0, A1, A2, Finset.card_product, oCount]

lemma fin3_surj_of_inj (π : Fin 3 → Fin 3) (hπ : Function.Injective π) :
    Function.Surjective π :=
  Finite.surjective_of_injective hπ

lemma fin3_exists_third (a b : Fin 3) : ∃ z : Fin 3, z ≠ a ∧ z ≠ b := by
  fin_cases a <;> fin_cases b
  all_goals first
    | exact ⟨0, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩

lemma carries_forcing {m : Nat} (S : Finset (V m)) (K : Finset (V m × V m))
    (hOut : ∀ i : Fin 3, ∃ v ∈ (Finset.univ : Finset (V m)), v ∉ S ∧ v.1 = i)
    (hK : ∀ e ∈ K, e.1 ∈ S ∧ e.2 ∉ S ∧ e.1.1 ≠ e.2.1)
    (hCarry : ∀ G : SimpleGraph (V m),
      let fits := fun f : V m → Fin 3 => ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v
      (∃ f : V m → Fin 3, fits f) ↔
      ∃ g : V m → Fin 3, fits g ∧
        (∀ u ∈ (Finset.univ : Finset (V m)), u ∉ S →
          ∀ v ∈ (Finset.univ : Finset (V m)), v ∉ S → u.1 ≠ v.1 → g u ≠ g v) ∧
        (∀ e ∈ K, g e.1 ≠ g e.2))
    (f : V m → Fin 3) :
    ∃ g : V m → Fin 3, ∃ π : Fin 3 → Fin 3,
      Function.Injective π ∧
      (∀ u ∈ S, ∀ v ∈ S, f u ≠ f v → g u ≠ g v) ∧
      (∀ c : Fin 3, ∀ u ∈ forb S K c, g u ≠ π c) := by
  let G : SimpleGraph (V m) := {
    Adj := fun u v => f u ≠ f v
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => h rfl⟩
  }
  have hfit : ∃ f0 : V m → Fin 3, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f0 u ≠ f0 v :=
    ⟨f, fun _ _ _ _ h => h⟩
  obtain ⟨g, hgFit, hgOut, hgK⟩ := (hCarry G).mp hfit
  choose rep hrep_mem hrep_notS hrep_fst using hOut
  let π : Fin 3 → Fin 3 := fun i => g (rep i)
  have hπ_inj : Function.Injective π := by
    intro i j hij
    by_contra hne
    have hneq := hgOut (rep i) (hrep_mem i) (hrep_notS i) (rep j) (hrep_mem j) (hrep_notS j)
      (by rw [hrep_fst i, hrep_fst j]; exact hne)
    exact hneq hij
  have hg_eq_π : ∀ v : V m, v ∉ S → g v = π v.1 := by
    intro v hvS
    obtain ⟨c, hc⟩ := fin3_surj_of_inj π hπ_inj (g v)
    by_cases hcv : c = v.1
    · rw [← hc, hcv]
    · exfalso
      have hneq := hgOut v (Finset.mem_univ v) hvS (rep c) (hrep_mem c) (hrep_notS c)
        (by rw [hrep_fst c]; exact Ne.symm hcv)
      exact hneq hc.symm
  refine ⟨g, π, hπ_inj, hgFit, ?_⟩
  intro c u hu
  simp only [forb, Finset.mem_filter] at hu
  obtain ⟨_, v, hvK, hvc⟩ := hu
  have hvS : v ∉ S := (hK (u, v) hvK).2.1
  have hgv : g v = π c := by rw [hg_eq_π v hvS, hvc]
  rw [← hgv]
  exact hgK (u, v) hvK

lemma forb_card_le_two {m : Nat} (S : Finset (V m)) (K : Finset (V m × V m))
    (hOut : ∀ i : Fin 3, ∃ v ∈ (Finset.univ : Finset (V m)), v ∉ S ∧ v.1 = i)
    (hK : ∀ e ∈ K, e.1 ∈ S ∧ e.2 ∉ S ∧ e.1.1 ≠ e.2.1)
    (hCarry : ∀ G : SimpleGraph (V m),
      let fits := fun f : V m → Fin 3 => ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v
      (∃ f : V m → Fin 3, fits f) ↔
      ∃ g : V m → Fin 3, fits g ∧
        (∀ u ∈ (Finset.univ : Finset (V m)), u ∉ S →
          ∀ v ∈ (Finset.univ : Finset (V m)), v ∉ S → u.1 ≠ v.1 → g u ≠ g v) ∧
        (∀ e ∈ K, g e.1 ≠ g e.2))
    (c : Fin 3) :
    (forb S K c).card ≤ 2 := by
  by_contra hgt
  have h3 : 2 < (forb S K c).card := by omega
  obtain ⟨u0, hu0, u1, hu1, u2, hu2, h01, h02, h12⟩ := Finset.two_lt_card.mp h3
  let f : V m → Fin 3 := fun x => if x = u0 then 0 else if x = u1 then 1 else 2
  obtain ⟨g, π, _, hgFit, hgForb⟩ := carries_forcing S K hOut hK hCarry f
  have hu0S : u0 ∈ S := (Finset.mem_filter.mp hu0).1
  have hu1S : u1 ∈ S := (Finset.mem_filter.mp hu1).1
  have hu2S : u2 ∈ S := (Finset.mem_filter.mp hu2).1
  have hfu0 : f u0 = 0 := by simp [f]
  have hfu1 : f u1 = 1 := by simp [f, Ne.symm h01]
  have hfu2 : f u2 = 2 := by simp [f, Ne.symm h02, Ne.symm h12]
  have hg01 : g u0 ≠ g u1 := hgFit u0 hu0S u1 hu1S (by rw [hfu0, hfu1]; decide)
  have hg02 : g u0 ≠ g u2 := hgFit u0 hu0S u2 hu2S (by rw [hfu0, hfu2]; decide)
  have hg12 : g u1 ≠ g u2 := hgFit u1 hu1S u2 hu2S (by rw [hfu1, hfu2]; decide)
  have hp0 : g u0 ≠ π c := hgForb c u0 hu0
  have hp1 : g u1 ≠ π c := hgForb c u1 hu1
  have hp2 : g u2 ≠ π c := hgForb c u2 hu2
  have : (g u0).val ≠ (g u1).val := fun h => hg01 (Fin.ext h)
  have : (g u0).val ≠ (g u2).val := fun h => hg02 (Fin.ext h)
  have : (g u1).val ≠ (g u2).val := fun h => hg12 (Fin.ext h)
  have : (g u0).val ≠ (π c).val := fun h => hp0 (Fin.ext h)
  have : (g u1).val ≠ (π c).val := fun h => hp1 (Fin.ext h)
  have : (g u2).val ≠ (π c).val := fun h => hp2 (Fin.ext h)
  omega

lemma exists_forb_zero {m : Nat} (S : Finset (V m)) (K : Finset (V m × V m))
    (hS5 : 5 ≤ S.card)
    (hOut : ∀ i : Fin 3, ∃ v ∈ (Finset.univ : Finset (V m)), v ∉ S ∧ v.1 = i)
    (hK : ∀ e ∈ K, e.1 ∈ S ∧ e.2 ∉ S ∧ e.1.1 ≠ e.2.1)
    (hCarry : ∀ G : SimpleGraph (V m),
      let fits := fun f : V m → Fin 3 => ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v
      (∃ f : V m → Fin 3, fits f) ↔
      ∃ g : V m → Fin 3, fits g ∧
        (∀ u ∈ (Finset.univ : Finset (V m)), u ∉ S →
          ∀ v ∈ (Finset.univ : Finset (V m)), v ∉ S → u.1 ≠ v.1 → g u ≠ g v) ∧
        (∀ e ∈ K, g e.1 ≠ g e.2)) :
    ∃ c : Fin 3, (forb S K c).card = 0 := by
  by_contra hAll
  push Not at hAll
  have hNonempty : ∀ c : Fin 3, (forb S K c).Nonempty :=
    fun c => Finset.card_pos.mp (Nat.pos_of_ne_zero (hAll c))
  choose u hu using hNonempty
  let A : Finset (V m) := {u 0, u 1, u 2}
  have hAcard : A.card ≤ 3 := by
    calc A.card ≤ ({u 1, u 2} : Finset (V m)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({u 2} : Finset (V m)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  have hDiff : 1 < (S \ A).card := by
    have h1 := Finset.le_card_sdiff A S
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hDiff
  have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
  have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
  have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
  have hyA : y ∉ A := (Finset.mem_sdiff.mp hy).2
  let f : V m → Fin 3 := fun v => if v = x then 1 else if v = y then 2 else 0
  obtain ⟨g, π, hπ_inj, hgFit, hgForb⟩ := carries_forcing S K hOut hK hCarry f
  have hfx : f x = 1 := by simp [f]
  have hfy : f y = 2 := by simp [f, Ne.symm hxy]
  have hgxy : g x ≠ g y := hgFit x hxS y hyS (by rw [hfx, hfy]; decide)
  obtain ⟨z, hzx, hzy⟩ := fin3_exists_third (g x) (g y)
  obtain ⟨c, hc⟩ := fin3_surj_of_inj π hπ_inj z
  have hucS : u c ∈ S := (Finset.mem_filter.mp (hu c)).1
  have hucA : u c ∈ A := by
    fin_cases c <;> simp [A]
  have hucx : u c ≠ x := fun h => hxA (h ▸ hucA)
  have hucy : u c ≠ y := fun h => hyA (h ▸ hucA)
  have hfuc : f (u c) = 0 := by simp [f, hucx, hucy]
  have hgucx : g (u c) ≠ g x := hgFit (u c) hucS x hxS (by rw [hfuc, hfx]; decide)
  have hgucy : g (u c) ≠ g y := hgFit (u c) hucS y hyS (by rw [hfuc, hfy]; decide)
  have hgucz : g (u c) ≠ z := by rw [← hc]; exact hgForb c (u c) (hu c)
  have : (g x).val ≠ (g y).val := fun h => hgxy (Fin.ext h)
  have : z.val ≠ (g x).val := fun h => hzx (Fin.ext h)
  have : z.val ≠ (g y).val := fun h => hzy (Fin.ext h)
  have : (g (u c)).val ≠ (g x).val := fun h => hgucx (Fin.ext h)
  have : (g (u c)).val ≠ (g y).val := fun h => hgucy (Fin.ext h)
  have : (g (u c)).val ≠ z.val := fun h => hgucz (Fin.ext h)
  omega

lemma not_two_forb_ge_two {m : Nat} (S : Finset (V m)) (K : Finset (V m × V m))
    (hS5 : 5 ≤ S.card)
    (hOut : ∀ i : Fin 3, ∃ v ∈ (Finset.univ : Finset (V m)), v ∉ S ∧ v.1 = i)
    (hK : ∀ e ∈ K, e.1 ∈ S ∧ e.2 ∉ S ∧ e.1.1 ≠ e.2.1)
    (hCarry : ∀ G : SimpleGraph (V m),
      let fits := fun f : V m → Fin 3 => ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v
      (∃ f : V m → Fin 3, fits f) ↔
      ∃ g : V m → Fin 3, fits g ∧
        (∀ u ∈ (Finset.univ : Finset (V m)), u ∉ S →
          ∀ v ∈ (Finset.univ : Finset (V m)), v ∉ S → u.1 ≠ v.1 → g u ≠ g v) ∧
        (∀ e ∈ K, g e.1 ≠ g e.2))
    (a b : Fin 3) (hab : a ≠ b) :
    ¬ (2 ≤ (forb S K a).card ∧ 2 ≤ (forb S K b).card) := by
  rintro ⟨ha2, hb2⟩
  obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < (forb S K a).card)
  obtain ⟨y1', hy1', y2', hy2', hy12'⟩ := Finset.one_lt_card.mp (by omega : 1 < (forb S K b).card)
  have hPair : ∃ y1 y2, y1 ∈ forb S K b ∧ y2 ∈ forb S K b ∧ y1 ≠ y2 ∧ x1 ≠ y2 ∧ x2 ≠ y1 := by
    by_cases h1 : x1 ≠ y2' ∧ x2 ≠ y1'
    · exact ⟨y1', y2', hy1', hy2', hy12', h1.1, h1.2⟩
    · refine ⟨y2', y1', hy2', hy1', Ne.symm hy12', ?_, ?_⟩
      · intro heq
        apply h1
        exact ⟨by rw [heq]; exact hy12', fun h => hx12 (heq.trans h.symm)⟩
      · intro heq
        apply h1
        exact ⟨fun h => hx12 (h.trans heq.symm), by rw [heq]; exact hy12'.symm⟩
  obtain ⟨y1, y2, hy1, hy2, hy12, hx1y2, hx2y1⟩ := hPair
  let P1 : Finset (V m) := {x1, y1}
  let P2 : Finset (V m) := {x2, y2}
  have hDisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [P1, P2, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
    · exact hx12 h
    · exact hx1y2 h
    · exact hx2y1 h.symm
    · exact hy12 h
  have hUcard : (P1 ∪ P2).card ≤ 4 := by
    calc (P1 ∪ P2).card ≤ P1.card + P2.card := Finset.card_union_le _ _
      _ ≤ 2 + 2 := Nat.add_le_add (Finset.card_le_two) (Finset.card_le_two)
      _ = 4 := rfl
  have hDiff : (S \ (P1 ∪ P2)).Nonempty := by
    apply Finset.card_pos.mp
    have h1 := Finset.le_card_sdiff (P1 ∪ P2) S
    omega
  obtain ⟨z, hz⟩ := hDiff
  have hzS : z ∈ S := (Finset.mem_sdiff.mp hz).1
  have hzP1 : z ∉ P1 := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ h)
  have hzP2 : z ∉ P2 := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ h)
  let f : V m → Fin 3 := fun v => if v ∈ P1 then 0 else if v ∈ P2 then 1 else 2
  obtain ⟨g, π, hπ_inj, hgFit, hgForb⟩ := carries_forcing S K hOut hK hCarry f
  have hx1S : x1 ∈ S := (Finset.mem_filter.mp hx1).1
  have hx2S : x2 ∈ S := (Finset.mem_filter.mp hx2).1
  have hy1S : y1 ∈ S := (Finset.mem_filter.mp hy1).1
  have hy2S : y2 ∈ S := (Finset.mem_filter.mp hy2).1
  have hx1P1 : x1 ∈ P1 := by simp [P1]
  have hy1P1 : y1 ∈ P1 := by simp [P1]
  have hx2P2 : x2 ∈ P2 := by simp [P2]
  have hy2P2 : y2 ∈ P2 := by simp [P2]
  have hx2nP1 : x2 ∉ P1 := Finset.disjoint_right.mp hDisj hx2P2
  have hy2nP1 : y2 ∉ P1 := Finset.disjoint_right.mp hDisj hy2P2
  have hfx1 : f x1 = 0 := by simp [f, hx1P1]
  have hfy1 : f y1 = 0 := by simp [f, hy1P1]
  have hfx2 : f x2 = 1 := by simp [f, hx2nP1, hx2P2]
  have hfy2 : f y2 = 1 := by simp [f, hy2nP1, hy2P2]
  have hfz : f z = 2 := by simp [f, hzP1, hzP2]
  have hgx1x2 : g x1 ≠ g x2 := hgFit x1 hx1S x2 hx2S (by rw [hfx1, hfx2]; decide)
  have hgx1z : g x1 ≠ g z := hgFit x1 hx1S z hzS (by rw [hfx1, hfz]; decide)
  have hgy1x2 : g y1 ≠ g x2 := hgFit y1 hy1S x2 hx2S (by rw [hfy1, hfx2]; decide)
  have hgy1z : g y1 ≠ g z := hgFit y1 hy1S z hzS (by rw [hfy1, hfz]; decide)
  have hgx2z : g x2 ≠ g z := hgFit x2 hx2S z hzS (by rw [hfx2, hfz]; decide)
  have hgy2x1 : g y2 ≠ g x1 := hgFit y2 hy2S x1 hx1S (by rw [hfy2, hfx1]; decide)
  have hgy2z : g y2 ≠ g z := hgFit y2 hy2S z hzS (by rw [hfy2, hfz]; decide)
  have hx1a : g x1 ≠ π a := hgForb a x1 hx1
  have hy1b : g y1 ≠ π b := hgForb b y1 hy1
  have hx2a : g x2 ≠ π a := hgForb a x2 hx2
  have hy2b : g y2 ≠ π b := hgForb b y2 hy2
  have hπab : π a ≠ π b := fun h => hab (hπ_inj h)
  have : (g x1).val ≠ (g x2).val := fun h => hgx1x2 (Fin.ext h)
  have : (g x1).val ≠ (g z).val := fun h => hgx1z (Fin.ext h)
  have : (g y1).val ≠ (g x2).val := fun h => hgy1x2 (Fin.ext h)
  have : (g y1).val ≠ (g z).val := fun h => hgy1z (Fin.ext h)
  have : (g x2).val ≠ (g z).val := fun h => hgx2z (Fin.ext h)
  have : (g y2).val ≠ (g x1).val := fun h => hgy2x1 (Fin.ext h)
  have : (g y2).val ≠ (g z).val := fun h => hgy2z (Fin.ext h)
  have : (g x1).val ≠ (π a).val := fun h => hx1a (Fin.ext h)
  have : (g y1).val ≠ (π b).val := fun h => hy1b (Fin.ext h)
  have : (g x2).val ≠ (π a).val := fun h => hx2a (Fin.ext h)
  have : (g y2).val ≠ (π b).val := fun h => hy2b (Fin.ext h)
  have : (π a).val ≠ (π b).val := fun h => hπab (Fin.ext h)
  omega

lemma exists_perm_forb_bounds (d : Fin 3 → Nat)
    (hLe2 : ∀ c, d c ≤ 2)
    (hZero : ∃ c, d c = 0)
    (hNotTwo : ∀ a b, a ≠ b → ¬ (2 ≤ d a ∧ 2 ≤ d b)) :
    ∃ i j l : Fin 3, i ≠ j ∧ j ≠ l ∧ l ≠ i ∧ d i ≤ 2 ∧ d j ≤ 1 ∧ d l = 0 := by
  obtain ⟨l, hl⟩ := hZero
  have hPair : ∃ a b : Fin 3, a ≠ b ∧ b ≠ l ∧ l ≠ a := by
    fin_cases l
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  obtain ⟨a, b, hab, hbl, hla⟩ := hPair
  have hnb := hNotTwo a b hab
  by_cases hda : d a ≤ 1
  · exact ⟨b, a, l, hab.symm, hla.symm, hbl.symm, hLe2 b, hda, hl⟩
  · have hdb : d b ≤ 1 := by omega
    exact ⟨a, b, l, hab, hbl, hla, hLe2 a, hdb, hl⟩

lemma fin3_perm_sum (f : Fin 3 → Nat) {i j l : Fin 3}
    (hij : i ≠ j) (hjl : j ≠ l) (hli : l ≠ i) :
    f i + f j + f l = f 0 + f 1 + f 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all <;> omega

lemma fin3_perm_sym2 (f : Fin 3 → Nat) {i j l : Fin 3}
    (hij : i ≠ j) (hjl : j ≠ l) (hli : l ≠ i) :
    f i * f j + f j * f l + f l * f i = f 0 * f 1 + f 1 * f 2 + f 2 * f 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all <;> ring

lemma sym2_le_sq_div_three (x y z : Nat) :
    x * y + y * z + z * x ≤ (x + y + z) ^ 2 / 3 := by
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 3)]
  zify
  nlinarith [sq_nonneg ((x : Int) - y), sq_nonneg ((y : Int) - z), sq_nonneg ((z : Int) - x)]

lemma forward_arith {m k T hit Kcard si sj sl oi oj Q : Nat}
    (hT : hit ≤ T + Kcard)
    (hKle : Kcard ≤ 2 * oi + oj)
    (hHit : hit + (si * sj + sj * sl + sl * si) = 2 * m * k)
    (hSum : si + sj + sl = k)
    (hsi : si + oi = m)
    (hsj : sj + oj = m)
    (hDiv : (si + 2) * (sj + 1) + (sj + 1) * sl + sl * (si + 2) ≤ Q) :
    2 * m * k + 3 * k + 2 ≤ T + 3 * m + Q := by
  zify at hT hKle hHit hSum hsi hsj hDiv ⊢
  nlinarith

lemma forward_dir {m k T : Nat} (hk5 : 5 ≤ k)
    (S : Finset (V m)) (K : Finset (V m × V m))
    (hSk : S.card = k)
    (hOut : ∀ i : Fin 3, ∃ v ∈ (Finset.univ : Finset (V m)), v ∉ S ∧ v.1 = i)
    (hK : ∀ e ∈ K, e.1 ∈ S ∧ e.2 ∉ S ∧ e.1.1 ≠ e.2.1)
    (hT : ((((Finset.univ : Finset (V m)) ×ˢ (Finset.univ : Finset (V m))).filter
      (fun e => e.1.1 < e.2.1)).filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)).card ≤ T + K.card)
    (hCarry : ∀ G : SimpleGraph (V m),
      let fits := fun f : V m → Fin 3 => ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v
      (∃ f : V m → Fin 3, fits f) ↔
      ∃ g : V m → Fin 3, fits g ∧
        (∀ u ∈ (Finset.univ : Finset (V m)), u ∉ S →
          ∀ v ∈ (Finset.univ : Finset (V m)), v ∉ S → u.1 ≠ v.1 → g u ≠ g v) ∧
        (∀ e ∈ K, g e.1 ≠ g e.2)) :
    2 * m * k + 3 * k + 2 ≤ T + 3 * m + (k + 3) ^ 2 / 3 := by
  have hS5 : 5 ≤ S.card := by omega
  obtain ⟨i, j, l, hij, hjl, hli, hdi, hdj, hdl⟩ := exists_perm_forb_bounds
    (fun c => (forb S K c).card)
    (forb_card_le_two S K hOut hK hCarry)
    (exists_forb_zero S K hS5 hOut hK hCarry)
    (not_two_forb_ge_two S K hS5 hOut hK hCarry)
  have hKcard := card_K_le S K hK
  have hKperm := fin3_perm_sum (fun c => (forb S K c).card * oCount S c) hij hjl hli
  have hKle : K.card ≤ 2 * oCount S i + oCount S j := by
    have h1 : (forb S K i).card * oCount S i ≤ 2 * oCount S i := Nat.mul_le_mul_right _ hdi
    have h2 : (forb S K j).card * oCount S j ≤ 1 * oCount S j := Nat.mul_le_mul_right _ hdj
    have h3 : (forb S K l).card * oCount S l = 0 := by rw [hdl, Nat.zero_mul]
    omega
  have hHit := cross_hit_card S
  rw [hSk, ← fin3_perm_sym2 (sCount S) hij hjl hli] at hHit
  have hSum := sCount_sum S
  rw [hSk, ← fin3_perm_sum (sCount S) hij hjl hli] at hSum
  have hDiv := sym2_le_sq_div_three (sCount S i + 2) (sCount S j + 1) (sCount S l)
  have hSum3 : (sCount S i + 2) + (sCount S j + 1) + sCount S l = k + 3 := by omega
  rw [hSum3] at hDiv
  exact forward_arith hT hKle hHit hSum (sCount_add_oCount S i) (sCount_add_oCount S j) hDiv

def choosePerm (a b : Fin 3) : Fin 3 → Fin 3 :=
  if a = b then fun x => if x = a then 2 else if x = 2 then a else x
  else fun x => if x = a then 2 else if x = b then 1 else 0

lemma choosePerm_spec (a b : Fin 3) :
    Function.Injective (choosePerm a b) ∧ choosePerm a b a = 2 ∧ choosePerm a b b ≠ 0 := by
  fin_cases a <;> fin_cases b <;> refine ⟨?_, by decide, by decide⟩ <;>
  · intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [choosePerm]

lemma filter_lt_card {m s : Nat} (hs : s < m) :
    ((Finset.univ : Finset (Fin m)).filter (fun x : Fin m => x.val < s)).card = s := by
  have hEq : (Finset.univ : Finset (Fin m)).filter (fun x : Fin m => x.val < s) =
      Finset.Iio (⟨s, hs⟩ : Fin m) := by
    ext x
    simp [Finset.mem_Iio, Fin.lt_def]
  rw [hEq, Fin.card_Iio]

lemma backward_arith {m k T hit Kcard s0 s1 s2 o0 o1 Q : Nat}
    (hHit : hit + (s0 * s1 + s1 * s2 + s2 * s0) = 2 * m * k)
    (hKcard : Kcard = 2 * o0 + o1)
    (h0 : s0 + o0 = m) (h1 : s1 + o1 = m)
    (hSum : s0 + s1 + s2 = k)
    (hQuad : (s0 + 2) * (s1 + 1) + (s1 + 1) * s2 + s2 * (s0 + 2) = Q)
    (hT : 2 * m * k + 3 * k + 2 ≤ T + 3 * m + Q) :
    hit ≤ T + Kcard := by
  zify at hHit hKcard h0 h1 hSum hQuad hT ⊢
  nlinarith

lemma backward_dir {m k T : Nat} (hk5 : 5 ≤ k) (hkm : k + 6 ≤ 3 * m)
    (hT : 2 * m * k + 3 * k + 2 ≤ T + 3 * m + (k + 3) ^ 2 / 3) :
    let C := Fin 3
    let U := (Finset.univ : Finset (V m))
    let cross := (U ×ˢ U).filter (fun e => e.1.1 < e.2.1)
    ∃ S : Finset (V m), ∃ K : Finset (V m × V m),
      S.card = k ∧ (∀ i : C, ∃ v ∈ U, v ∉ S ∧ v.1 = i) ∧
      (∀ e ∈ K, e.1 ∈ S ∧ e.2 ∉ S ∧ e.1.1 ≠ e.2.1) ∧
      (cross.filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)).card ≤ T + K.card ∧
      (∀ G : SimpleGraph (V m),
        let fits := fun f : V m → C => ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v
        (∃ f : V m → C, fits f) ↔
        ∃ g : V m → C, fits g ∧
          (∀ u ∈ U, u ∉ S → ∀ v ∈ U, v ∉ S → u.1 ≠ v.1 → g u ≠ g v) ∧
          (∀ e ∈ K, g e.1 ≠ g e.2)) := by
  intro C U cross
  let q := (k + 3) / 3
  let r := (k + 3) % 3
  have hqr : 3 * q + r = k + 3 := by omega
  have hrlt : r < 3 := Nat.mod_lt _ (by norm_num)
  let s0 : Nat := if r = 0 then q - 2 else q - 1
  let s1 : Nat := if r = 2 then q else q - 1
  let s2 : Nat := q
  have hs0_ge : 1 ≤ s0 := by dsimp [s0]; split_ifs <;> omega
  have hs1_ge : 2 ≤ s1 := by dsimp [s1]; split_ifs <;> omega
  have hs2_ge : 2 ≤ s2 := by dsimp [s2]; omega
  have hs_sum : s0 + s1 + s2 = k := by dsimp [s0, s1, s2]; split_ifs <;> omega
  have hs0_lt : s0 < m := by dsimp [s0]; split_ifs <;> omega
  have hs1_lt : s1 < m := by dsimp [s1]; split_ifs <;> omega
  have hs2_lt : s2 < m := by dsimp [s2]; omega
  have hm2 : 1 < m := by omega
  have hQuad : (s0 + 2) * (s1 + 1) + (s1 + 1) * s2 + s2 * (s0 + 2) = (k + 3) ^ 2 / 3 := by
    have hrCases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hrCases with hr0 | hr1 | hr2
    · have hk3 : k + 3 = 3 * q := by omega
      have hs0e : s0 + 2 = q := by dsimp [s0]; split_ifs; omega
      have hs1e : s1 + 1 = q := by dsimp [s1]; split_ifs <;> omega
      rw [hk3, hs0e, hs1e]
      have hsq : (3 * q) ^ 2 = 3 * (3 * q * q) := by ring
      rw [hsq, Nat.mul_div_right _ (by norm_num)]
      dsimp [s2]; ring
    · have hk3 : k + 3 = 3 * q + 1 := by omega
      have hs0e : s0 + 2 = q + 1 := by dsimp [s0]; split_ifs <;> omega
      have hs1e : s1 + 1 = q := by dsimp [s1]; split_ifs <;> omega
      rw [hk3, hs0e, hs1e]
      have hsq : (3 * q + 1) ^ 2 = 3 * (3 * q * q + 2 * q) + 1 := by ring
      rw [hsq, Nat.mul_add_div (by norm_num)]
      dsimp [s2]; ring
    · have hk3 : k + 3 = 3 * q + 2 := by omega
      have hs0e : s0 + 2 = q + 1 := by dsimp [s0]; split_ifs <;> omega
      have hs1e : s1 + 1 = q + 1 := by dsimp [s1]; split_ifs; omega
      rw [hk3, hs0e, hs1e]
      have hsq : (3 * q + 2) ^ 2 = 3 * (3 * q * q + 4 * q + 1) + 1 := by ring
      rw [hsq, Nat.mul_add_div (by norm_num)]
      dsimp [s2]; ring
  let sFun : Fin 3 → Nat := fun i => match i with
    | ⟨0, _⟩ => s0
    | ⟨1, _⟩ => s1
    | ⟨2, _⟩ => s2
  have hsFun_lt : ∀ i : Fin 3, sFun i < m := by
    intro i; fin_cases i <;> simpa [sFun]
  let S : Finset (V m) := U.filter (fun v => v.2.val < sFun v.1)
  have hsCount_eq : ∀ i : Fin 3, sCount S i = sFun i := by
    intro i
    have hEq : sSet S i =
        ((Finset.univ : Finset (Fin m)).filter (fun x : Fin m => x.val < sFun i)).image
          (fun x => (i, x)) := by
      ext ⟨c, x⟩
      simp only [sSet, S, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, rfl⟩
        exact ⟨x, h1, rfl⟩
      · rintro ⟨y, hy, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact ⟨hy, rfl⟩
    rw [sCount, hEq, Finset.card_image_of_injective]
    · exact filter_lt_card (hsFun_lt i)
    · intro x y h
      exact (Prod.mk.inj h).2
  have hScard : S.card = k := by
    rw [← sCount_sum S, hsCount_eq 0, hsCount_eq 1, hsCount_eq 2]
    exact hs_sum
  have hOut : ∀ i : C, ∃ v ∈ U, v ∉ S ∧ v.1 = i := by
    intro i
    refine ⟨(i, ⟨sFun i, hsFun_lt i⟩), Finset.mem_univ _, ?_, rfl⟩
    simp [S]
  let w : V m := (2, ⟨0, by omega⟩)
  let u : V m := (2, ⟨1, hm2⟩)
  have hwu : w ≠ u := by
    intro h
    have := congrArg (fun p : V m => p.2.val) h
    simp [w, u] at this
  have hwS : w ∈ S := by
    simp only [S, U, Finset.mem_filter, Finset.mem_univ, true_and, w, sFun]
    omega
  have huS : u ∈ S := by
    simp only [S, U, Finset.mem_filter, Finset.mem_univ, true_and, u, sFun]
    omega
  let K1 : Finset (V m × V m) := {w} ×ˢ oSet S 0
  let K2 : Finset (V m × V m) := {w} ×ˢ oSet S 1
  let K3 : Finset (V m × V m) := {u} ×ˢ oSet S 0
  let K : Finset (V m × V m) := (K1 ∪ K2) ∪ K3
  have hD12 : Disjoint K1 K2 := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp [K1, K2, oSet] at h1 h2
    omega
  have hD123 : Disjoint (K1 ∪ K2) K3 := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h12 h3
    simp only [K1, K2, K3, Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at h12 h3
    rcases h12 with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact hwu (ha.symm.trans h3.1)
    · exact hwu (ha.symm.trans h3.1)
  have hKcard : K.card = 2 * oCount S 0 + oCount S 1 := by
    rw [Finset.card_union_of_disjoint hD123, Finset.card_union_of_disjoint hD12]
    simp only [K1, K2, K3, Finset.card_product, Finset.card_singleton, one_mul, oCount]
    ring
  have hKmem : ∀ e ∈ K, e.1 ∈ S ∧ e.2 ∉ S ∧ e.1.1 ≠ e.2.1 := by
    intro ⟨a, b⟩ he
    simp only [K, K1, K2, K3, oSet, Finset.mem_union, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with (⟨rfl, hbS, hb0⟩ | ⟨rfl, hbS, hb1⟩) | ⟨rfl, hbS, hb0⟩
    · exact ⟨hwS, hbS, by simp [w, hb0]⟩
    · exact ⟨hwS, hbS, by simp [w, hb1]⟩
    · exact ⟨huS, hbS, by simp [u, hb0]⟩
  have hBound : (cross.filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)).card ≤ T + K.card := by
    have hHit := cross_hit_card S
    rw [hScard, hsCount_eq 0, hsCount_eq 1, hsCount_eq 2] at hHit
    have h0 := sCount_add_oCount S 0
    have h1 := sCount_add_oCount S 1
    rw [hsCount_eq 0] at h0
    rw [hsCount_eq 1] at h1
    exact backward_arith hHit hKcard h0 h1 hs_sum hQuad hT
  refine ⟨S, K, hScard, hOut, hKmem, hBound, ?_⟩
  intro G
  dsimp only
  constructor
  · rintro ⟨f, hf⟩
    let σ := choosePerm (f w) (f u)
    have ⟨hσ_inj, hσw, hσu⟩ := choosePerm_spec (f w) (f u)
    let g : V m → C := fun v => if v ∈ S then σ (f v) else v.1
    refine ⟨g, ?_, ?_, ?_⟩
    · intro x hx y hy hadj
      simp only [g, hx, hy, ↓reduceIte]
      exact fun heq => hf x hx y hy hadj (hσ_inj heq)
    · intro x _ hx y _ hy hne
      simp only [g, hx, hy, ↓reduceIte]
      exact hne
    · intro ⟨a, b⟩ he
      simp only [K, K1, K2, K3, oSet, Finset.mem_union, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with (⟨rfl, hbS, hb0⟩ | ⟨rfl, hbS, hb1⟩) | ⟨rfl, hbS, hb0⟩
      · simp only [g, hwS, hbS, ↓reduceIte, hb0]
        change choosePerm (f w) (f u) (f w) ≠ 0
        rw [hσw]
        decide
      · simp only [g, hwS, hbS, ↓reduceIte, hb1]
        change choosePerm (f w) (f u) (f w) ≠ 1
        rw [hσw]
        decide
      · simp only [g, huS, hbS, ↓reduceIte, hb0]
        exact hσu
  · rintro ⟨g, hg, _, _⟩
    exact ⟨g, hg⟩

end PEqualNP.Outside.L_lib_3350_aux

theorem PEqualNP.Outside.L_lib_3350 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ m k T : Nat, 5 ≤ k → k+6 ≤ 3*m →
    let C := Fin 3
    let V := C × Fin m
    let U := (Finset.univ : Finset V)
    let cross := (U ×ˢ U).filter (fun e => e.1.1 < e.2.1)
    ( (∃ S : Finset V, ∃ K : Finset (V × V),
        S.card = k ∧ (∀ i : C, ∃ v ∈ U, v ∉ S ∧ v.1 = i) ∧
        (∀ e ∈ K, e.1 ∈ S ∧ e.2 ∉ S ∧ e.1.1 ≠ e.2.1) ∧
        (cross.filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)).card ≤ T + K.card ∧
        (∀ G : SimpleGraph V,
          let fits := fun f : V → C => ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v
          (∃ f : V → C, fits f) ↔
          ∃ g : V → C, fits g ∧
            (∀ u ∈ U, u ∉ S → ∀ v ∈ U, v ∉ S → u.1 ≠ v.1 → g u ≠ g v) ∧
            (∀ e ∈ K, g e.1 ≠ g e.2))) ↔
      2*m*k+3*k+2 ≤ T+3*m+(k+3)^2/3 )
  ) := by
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro m k T hk5 hkm
  constructor
  · rintro ⟨S, K, hSk, hOut, hK, hT, hCarry⟩
    exact PEqualNP.Outside.L_lib_3350_aux.forward_dir hk5 S K hSk hOut hK
      (by convert hT) hCarry
  · intro hT
    obtain ⟨S, K, hSk, hOut, hK, hBound, hCarry⟩ :=
      PEqualNP.Outside.L_lib_3350_aux.backward_dir hk5 hkm hT
    exact ⟨S, K, hSk, hOut, hK, by convert hBound, hCarry⟩
