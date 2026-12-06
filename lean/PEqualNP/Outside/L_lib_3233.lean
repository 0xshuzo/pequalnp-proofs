import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic

namespace PEqualNP.Outside.L_lib_3233

noncomputable section
open Classical

def ok (k n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Fin k, ∀ u v, G.Adj u v → f u ≠ f v

def HasDiamond (q n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ a : Fin (q - 1) → Fin n, Function.Injective a ∧
    (∀ i j, i ≠ j → G.Adj (a i) (a j)) ∧
    ∃ x y : Fin n, x ≠ y ∧ ∀ i, G.Adj x (a i) ∧ G.Adj y (a i)

lemma ok_mono {k1 k2 n : ℕ} (hk : k1 ≤ k2) {G : SimpleGraph (Fin n)} (h : ok k1 n G) :
    ok k2 n G := by
  rcases h with ⟨f, hf⟩
  refine ⟨fun u => Fin.castLE hk (f u), ?_⟩
  intro u v huv heq
  exact hf u v huv (Fin.castLE_injective hk heq)

lemma not_ok_of_clique {k n m : ℕ} (hmk : k < m) {G : SimpleGraph (Fin n)}
    (emb : Fin m → Fin n) (hcl : ∀ i j : Fin m, i ≠ j → G.Adj (emb i) (emb j)) :
    ¬ ok k n G := by
  rintro ⟨f, hf⟩
  have hinj : Function.Injective (fun i : Fin m => f (emb i)) := by
    intro i j hij
    by_contra hne
    exact hf _ _ (hcl i j hne) hij
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hle
  omega

lemma not_diamond_of_ok_pred {q n : ℕ} (hq : 3 ≤ q) {G : SimpleGraph (Fin n)}
    (hok : ok (q - 1) n G) : ¬ HasDiamond q n G := by
  rintro ⟨a, _, hacl, x, _, _, hx⟩
  let emb : Fin q → Fin n := fun i =>
    if h : i.val < q - 1 then a ⟨i.val, h⟩ else x
  have hcl : ∀ i j : Fin q, i ≠ j → G.Adj (emb i) (emb j) := by
    intro i j hij
    by_cases hi : i.val < q - 1
    · by_cases hj : j.val < q - 1
      · simp only [emb, hi, hj, ↓reduceDIte]
        apply hacl
        intro heq
        have hv : i.val = j.val := congrArg (Fin.val : Fin (q - 1) → ℕ) heq
        exact hij (Fin.ext hv)
      · simp only [emb, hi, hj, ↓reduceDIte]
        exact G.symm.1 _ _ (hx ⟨i.val, hi⟩).1
    · by_cases hj : j.val < q - 1
      · simp only [emb, hi, hj, ↓reduceDIte]
        exact (hx ⟨j.val, hj⟩).1
      · exfalso
        apply hij
        apply Fin.ext
        have := i.isLt
        have := j.isLt
        omega
  exact not_ok_of_clique (by omega : q - 1 < q) emb hcl hok

lemma diamond_forces_eq {q n : ℕ} (hq : 3 ≤ q) {G : SimpleGraph (Fin n)}
    {a : Fin (q - 1) → Fin n} (hacl : ∀ i j, i ≠ j → G.Adj (a i) (a j))
    {x y : Fin n} (hxy : ∀ i, G.Adj x (a i) ∧ G.Adj y (a i))
    {f : Fin n → Fin q} (hf : ∀ u v, G.Adj u v → f u ≠ f v) :
    f x = f y := by
  let img : Finset (Fin q) := Finset.univ.image (fun i : Fin (q - 1) => f (a i))
  have hinj : Function.Injective (fun i : Fin (q - 1) => f (a i)) := by
    intro i j hij
    by_contra hne
    exact hf _ _ (hacl i j hne) hij
  have himg_card : img.card = q - 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hx_not : f x ∉ img := by
    simp only [img, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    exact hf _ _ (hxy i).1 hi.symm
  have hy_not : f y ∉ img := by
    simp only [img, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    exact hf _ _ (hxy i).2 hi.symm
  have hcompl : ((Finset.univ : Finset (Fin q)) \ img).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ img),
      Finset.card_univ, Fintype.card_fin, himg_card]
    omega
  obtain ⟨c0, hc0⟩ := Finset.card_eq_one.mp hcompl
  have hx_in : f x ∈ ({c0} : Finset (Fin q)) := by
    rw [← hc0]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_not⟩
  have hy_in : f y ∈ ({c0} : Finset (Fin q)) := by
    rw [← hc0]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_not⟩
  rw [Finset.mem_singleton.mp hx_in, Finset.mem_singleton.mp hy_in]

def extGraph {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (Fin (n + 1)) where
  Adj u v :=
    if hu : u.val < n then
      if hv : v.val < n then G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else ⟨u.val, hu⟩ ∈ S
    else
      if hv : v.val < n then ⟨v.val, hv⟩ ∈ S
      else False
  symm := ⟨by
    intro u v h
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [hu, hv, ↓reduceDIte] at h ⊢
      exact G.symm.1 _ _ h
    · simp only [hu, hv, ↓reduceDIte] at h ⊢
      exact h
    · simp only [hu, hv, ↓reduceDIte] at h ⊢
      exact h
    · simp only [hu, hv, ↓reduceDIte] at h⟩
  loopless := ⟨by
    intro u h
    by_cases hu : u.val < n
    · simp only [hu, ↓reduceDIte] at h
      exact G.loopless.1 _ h
    · simp only [hu, ↓reduceDIte] at h⟩

lemma extGraph_castSucc {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (u v : Fin n) :
    (extGraph G S).Adj u.castSucc v.castSucc ↔ G.Adj u v := by
  simp only [extGraph, Fin.val_castSucc, u.isLt, v.isLt, ↓reduceDIte, Fin.eta]

lemma extGraph_last_castSucc {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (u : Fin n) :
    (extGraph G S).Adj (Fin.last n) u.castSucc ↔ u ∈ S := by
  have hnl : ¬ (Fin.last n).val < n := by simp
  simp only [extGraph, hnl, Fin.val_castSucc, u.isLt, ↓reduceDIte, Fin.eta]

lemma extGraph_inj {n : ℕ} {G1 G2 : SimpleGraph (Fin n)} {S1 S2 : Finset (Fin n)}
    (h : extGraph G1 S1 = extGraph G2 S2) : G1 = G2 ∧ S1 = S2 := by
  constructor
  · ext u v
    have h1 := congrArg (fun H : SimpleGraph (Fin (n + 1)) => H.Adj u.castSucc v.castSucc) h
    have h2 : (extGraph G1 S1).Adj u.castSucc v.castSucc ↔ (extGraph G2 S2).Adj u.castSucc v.castSucc :=
      iff_of_eq h1
    simpa only [extGraph_castSucc] using h2
  · ext u
    have h1 := congrArg (fun H : SimpleGraph (Fin (n + 1)) => H.Adj (Fin.last n) u.castSucc) h
    have h2 : (extGraph G1 S1).Adj (Fin.last n) u.castSucc ↔ (extGraph G2 S2).Adj (Fin.last n) u.castSucc :=
      iff_of_eq h1
    simpa only [extGraph_last_castSucc] using h2

lemma sum_le_sum_nat {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ s, f x ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    omega

lemma exists_large_color_class {q n : ℕ} (hq : 3 ≤ q) (f : Fin n → Fin q) :
    ∃ c0 : Fin q, n / q ≤ (Finset.univ.filter (fun u : Fin n => f u = c0)).card := by
  by_contra hall
  have hlt : ∀ c : Fin q, (Finset.univ.filter (fun u : Fin n => f u = c)).card < n / q := by
    intro c
    by_contra hge
    exact hall ⟨c, by omega⟩
  have hsum_eq : ∑ c : Fin q, (Finset.univ.filter (fun u : Fin n => f u = c)).card = n := by
    have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin q))) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hpos : 1 ≤ n / q := by
    have h0 := hlt ⟨0, by omega⟩
    omega
  have hsum_le : ∑ c : Fin q, (Finset.univ.filter (fun u : Fin n => f u = c)).card ≤
      ∑ _c : Fin q, (n / q - 1) := by
    apply sum_le_sum_nat
    intro c _
    have := hlt c
    omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_le
  have hmul : q * (n / q) ≤ n := Nat.mul_div_le n q
  have hsub : q * (n / q - 1) + q = q * (n / q) := by
    calc q * (n / q - 1) + q = q * (n / q - 1) + q * 1 := by omega
      _ = q * ((n / q - 1) + 1) := (Nat.mul_add q _ 1).symm
      _ = q * (n / q) := by congr 1; omega
  omega

lemma extGraph_in_A {q n : ℕ} (hq : 3 ≤ q) {G : SimpleGraph (Fin n)}
    (f : Fin n → Fin q) (hf : ∀ u v, G.Adj u v → f u ≠ f v)
    (hnoD : ¬ HasDiamond q n G) (c0 : Fin q)
    (S : Finset (Fin n)) (hS : ∀ u ∈ S, f u = c0) :
    ok q (n + 1) (extGraph G S) ∧ ¬ HasDiamond q (n + 1) (extGraph G S) := by
  constructor
  · let c1 : Fin q := if c0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hc1_ne : c1 ≠ c0 := by
      intro h
      have hv := congrArg Fin.val h
      by_cases h0 : c0.val = 0
      · simp [c1, h0] at hv
      · simp [c1, h0] at hv; omega
    let f' : Fin (n + 1) → Fin q := fun u =>
      if hu : u.val < n then f ⟨u.val, hu⟩ else c1
    refine ⟨f', ?_⟩
    intro u v huv
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [extGraph, hu, hv, ↓reduceDIte] at huv
      simp only [f', hu, hv, ↓reduceDIte]
      exact hf _ _ huv
    · simp only [extGraph, hu, hv, ↓reduceDIte] at huv
      simp only [f', hu, hv, ↓reduceDIte]
      rw [hS _ huv]
      exact hc1_ne.symm
    · simp only [extGraph, hu, hv, ↓reduceDIte] at huv
      simp only [f', hu, hv, ↓reduceDIte]
      rw [hS _ huv]
      exact hc1_ne
    · simp only [extGraph, hu, hv, ↓reduceDIte] at huv
  · rintro ⟨a, hainj, hacl, x, y, hxy, hxa⟩
    have hno_tri_last : ∀ u v : Fin (n + 1),
        (extGraph G S).Adj (Fin.last n) u → (extGraph G S).Adj (Fin.last n) v →
        ¬ (extGraph G S).Adj u v := by
      intro u v hu hv huv
      have hnl : ¬ (Fin.last n).val < n := by simp
      by_cases hult : u.val < n
      · by_cases hvlt : v.val < n
        · simp only [extGraph, hnl, hult, hvlt, ↓reduceDIte] at hu hv huv
          exact hf _ _ huv ((hS _ hu).trans (hS _ hv).symm)
        · simp only [extGraph, hnl, hvlt, ↓reduceDIte] at hv
      · simp only [extGraph, hnl, hult, ↓reduceDIte] at hu
    have hnot_a : ∀ i : Fin (q - 1), a i ≠ Fin.last n := by
      intro i heq
      let j : Fin (q - 1) := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hij : i ≠ j := by
        intro h; have hv := congrArg Fin.val h
        by_cases h0 : i.val = 0 <;> simp [j, h0] at hv
      have hadj_j : (extGraph G S).Adj (Fin.last n) (a j) := heq ▸ hacl i j hij
      have hadj_x : (extGraph G S).Adj (Fin.last n) x := heq ▸ (extGraph G S).symm.1 _ _ (hxa i).1
      have hadj_xj : (extGraph G S).Adj (a j) x := (extGraph G S).symm.1 _ _ (hxa j).1
      exact hno_tri_last (a j) x hadj_j hadj_x hadj_xj
    have hnot_x : x ≠ Fin.last n := by
      intro heq
      let i0 : Fin (q - 1) := ⟨0, by omega⟩
      let i1 : Fin (q - 1) := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have ha0 : (extGraph G S).Adj (Fin.last n) (a i0) := heq ▸ (hxa i0).1
      have ha1 : (extGraph G S).Adj (Fin.last n) (a i1) := heq ▸ (hxa i1).1
      exact hno_tri_last (a i0) (a i1) ha0 ha1 (hacl i0 i1 h01)
    have hnot_y : y ≠ Fin.last n := by
      intro heq
      let i0 : Fin (q - 1) := ⟨0, by omega⟩
      let i1 : Fin (q - 1) := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have ha0 : (extGraph G S).Adj (Fin.last n) (a i0) := heq ▸ (hxa i0).2
      have ha1 : (extGraph G S).Adj (Fin.last n) (a i1) := heq ▸ (hxa i1).2
      exact hno_tri_last (a i0) (a i1) ha0 ha1 (hacl i0 i1 h01)
    have halt : ∀ i : Fin (q - 1), (a i).val < n := by
      intro i
      have hne := hnot_a i
      have hlt := (a i).isLt
      have hne' : (a i).val ≠ n := fun h => hne (Fin.ext h)
      omega
    have hxlt : x.val < n := by
      have hlt := x.isLt
      have hne' : x.val ≠ n := fun h => hnot_x (Fin.ext h)
      omega
    have hylt : y.val < n := by
      have hlt := y.isLt
      have hne' : y.val ≠ n := fun h => hnot_y (Fin.ext h)
      omega
    apply hnoD
    refine ⟨fun i => ⟨(a i).val, halt i⟩, ?_, ?_, ⟨x.val, hxlt⟩, ⟨y.val, hylt⟩, ?_, ?_⟩
    · intro i j hij
      apply hainj
      have hv : (a i).val = (a j).val := congrArg (Fin.val : Fin n → ℕ) hij
      exact Fin.ext hv
    · intro i j hij
      have h := hacl i j hij
      simp only [extGraph, halt i, halt j, ↓reduceDIte] at h
      exact h
    · intro h
      have hv : x.val = y.val := congrArg (Fin.val : Fin n → ℕ) h
      exact hxy (Fin.ext hv)
    · intro i
      have h1 := (hxa i).1
      have h2 := (hxa i).2
      simp only [extGraph, hxlt, hylt, halt i, ↓reduceDIte] at h1 h2
      exact ⟨h1, h2⟩

def contStd (q n : ℕ) (G : SimpleGraph (Fin n)) : Finset (SimpleGraph (Fin n)) :=
  (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun J => ok q n (G ⊔ J))

def CStd (q n : ℕ) : ℕ :=
  (((Finset.univ : Finset (SimpleGraph (Fin n))).filter (ok q n)).image (contStd q n)).card

def BStd (q n : ℕ) : ℕ :=
  ((Finset.univ : Finset (SimpleGraph (Fin n))).filter (ok (q - 1) n)).card

def AStd (q n : ℕ) : ℕ :=
  ((Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => ok q n G ∧ ¬ HasDiamond q n G)).card

lemma claim1_std (q n : ℕ) (hq : 3 ≤ q) :
    2 ^ (n / q) * AStd q n ≤ AStd q (n + 1) := by
  unfold AStd
  let An : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter (fun G => ok q n G ∧ ¬ HasDiamond q n G)
  let An1 : Finset (SimpleGraph (Fin (n + 1))) :=
    Finset.univ.filter (fun G => ok q (n + 1) G ∧ ¬ HasDiamond q (n + 1) G)
  have hex_fiber : ∀ G ∈ An, ∃ F : Finset (SimpleGraph (Fin (n + 1))),
      F.card = 2 ^ (n / q) ∧ F ⊆ An1 ∧ ∀ H ∈ F, ∃ S, H = extGraph G S := by
    intro G hG
    have hG' := (Finset.mem_filter.mp hG).2
    obtain ⟨f, hf⟩ := hG'.1
    obtain ⟨c0, hc0⟩ := exists_large_color_class hq f
    obtain ⟨T0, hT0sub, hT0card⟩ := Finset.exists_subset_card_eq hc0
    let F : Finset (SimpleGraph (Fin (n + 1))) := T0.powerset.image (fun S => extGraph G S)
    refine ⟨F, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun S1 S2 h => (extGraph_inj h).2),
        Finset.card_powerset, hT0card]
    · intro H hH
      obtain ⟨S, hSpow, rfl⟩ := Finset.mem_image.mp hH
      have hS_sub : S ⊆ Finset.univ.filter (fun u : Fin n => f u = c0) :=
        (Finset.mem_powerset.mp hSpow).trans hT0sub
      have hS_col : ∀ u ∈ S, f u = c0 := fun u hu => (Finset.mem_filter.mp (hS_sub hu)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, extGraph_in_A hq f hf hG'.2 c0 S hS_col⟩
    · intro H hH
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hH
      exact ⟨S, rfl⟩
  let fiber : SimpleGraph (Fin n) → Finset (SimpleGraph (Fin (n + 1))) := fun G =>
    if h : G ∈ An then (hex_fiber G h).choose else ∅
  have hfiber_spec : ∀ G (hG : G ∈ An),
      (fiber G).card = 2 ^ (n / q) ∧ fiber G ⊆ An1 ∧ ∀ H ∈ fiber G, ∃ S, H = extGraph G S := by
    intro G hG
    simp only [fiber, hG, ↓reduceDIte]
    exact (hex_fiber G hG).choose_spec
  have hdisj : Set.PairwiseDisjoint (An : Set (SimpleGraph (Fin n))) fiber := by
    intro G1 hG1 G2 hG2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro H hH1 hH2
    obtain ⟨S1, rfl⟩ := (hfiber_spec G1 hG1).2.2 H hH1
    obtain ⟨S2, hEq⟩ := (hfiber_spec G2 hG2).2.2 _ hH2
    exact hne (extGraph_inj hEq).1
  have hsub : An.biUnion fiber ⊆ An1 := by
    intro H hH
    obtain ⟨G, hG, hHG⟩ := Finset.mem_biUnion.mp hH
    exact (hfiber_spec G hG).2.1 hHG
  have hcard_eq : (An.biUnion fiber).card = 2 ^ (n / q) * An.card := by
    rw [Finset.card_biUnion hdisj]
    calc ∑ G ∈ An, (fiber G).card = ∑ _G ∈ An, 2 ^ (n / q) :=
          Finset.sum_congr rfl (fun G hG => (hfiber_spec G hG).1)
      _ = An.card * 2 ^ (n / q) := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 ^ (n / q) * An.card := Nat.mul_comm _ _
  change 2 ^ (n / q) * An.card ≤ An1.card
  rw [← hcard_eq]
  exact Finset.card_le_card hsub

lemma exists_surj_coloring_rest {q n : ℕ} (hq : 3 ≤ q) (hnl : q < n)
    (G : SimpleGraph (Fin n)) (hok : ok (q - 1) n G) (u v : Fin n) (huv : u ≠ v) :
    ∃ f : {z : Fin n // z ≠ u ∧ z ≠ v} → Fin (q - 1),
      (∀ x y, G.Adj x.val y.val → f x ≠ f y) ∧ Function.Surjective f := by
  let V := {z : Fin n // z ≠ u ∧ z ≠ v}
  have hVcard : Fintype.card V = n - 2 := by
    rw [Fintype.card_subtype]
    have heq : Finset.univ.filter (fun z : Fin n => z ≠ u ∧ z ≠ v) =
        (Finset.univ : Finset (Fin n)) \ {u, v} := by
      ext z
      simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_pair huv]
  let Cols : Finset (V → Fin (q - 1)) :=
    Finset.univ.filter (fun f => ∀ x y : V, G.Adj x.val y.val → f x ≠ f y)
  have hCols_ne : Cols.Nonempty := by
    obtain ⟨f0, hf0⟩ := hok
    exact ⟨fun x => f0 x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x y h => hf0 _ _ h⟩⟩
  obtain ⟨f, hfCols, hfMax⟩ :=
    Finset.exists_max_image Cols (fun g => (Finset.univ.image g).card) hCols_ne
  have hfValid : ∀ x y : V, G.Adj x.val y.val → f x ≠ f y := (Finset.mem_filter.mp hfCols).2
  refine ⟨f, hfValid, ?_⟩
  by_contra hnsurj
  have hex_miss : ∃ d : Fin (q - 1), d ∉ Finset.univ.image f := by
    by_contra hall
    apply hnsurj
    intro d
    have hmem : d ∈ Finset.univ.image f := by
      by_contra hnd; exact hall ⟨d, hnd⟩
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
    exact ⟨x, hx⟩
  obtain ⟨d, hdnot⟩ := hex_miss
  have himg_lt : (Finset.univ.image f).card < q - 1 := by
    have hss : Finset.univ.image f ⊂ (Finset.univ : Finset (Fin (q - 1))) :=
      Finset.ssubset_univ_iff.mpr (fun heq => hdnot (heq ▸ Finset.mem_univ d))
    have hlt := Finset.card_lt_card hss
    rwa [Finset.card_univ, Fintype.card_fin] at hlt
  have hcard_lt : (Finset.univ.image f).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ, hVcard]
    omega
  obtain ⟨x1, _, x2, _, hx12, hfx12⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt (fun x _ => Finset.mem_image_of_mem f (Finset.mem_univ x))
  let f' : V → Fin (q - 1) := fun x => if x = x2 then d else f x
  have hf'_mem : f' ∈ Cols := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro x y hxy
    have hd_ne : ∀ z : V, f z ≠ d := fun z hz => hdnot (hz ▸ Finset.mem_image_of_mem f (Finset.mem_univ z))
    by_cases hx : x = x2 <;> by_cases hy : y = x2
    · subst hx; subst hy; exact absurd hxy (G.loopless.1 _)
    · simp only [f', hx, hy, ↓reduceIte]; exact (hd_ne y).symm
    · simp only [f', hx, hy, ↓reduceIte]; exact hd_ne x
    · simp only [f', hx, hy, ↓reduceIte]; exact hfValid x y hxy
  have himg_eq : Finset.univ.image f' = insert d (Finset.univ.image f) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x = x2
      · left; simp [f', hx]
      · right; exact ⟨x, by simp [f', hx]⟩
    · rintro (rfl | ⟨x, rfl⟩)
      · exact ⟨x2, by simp [f']⟩
      · by_cases hx : x = x2
        · subst hx
          exact ⟨x1, by simp [f', hx12, hfx12]⟩
        · exact ⟨x, by simp [f', hx]⟩
  have hle := hfMax f' hf'_mem
  rw [himg_eq, Finset.card_insert_of_notMem hdnot] at hle
  omega

lemma exists_sep_of_adj_not_adj {q n : ℕ} (hq : 3 ≤ q) (hnl : q < n)
    {G1 G2 : SimpleGraph (Fin n)} (h2ok : ok (q - 1) n G2)
    {u v : Fin n} (h1adj : G1.Adj u v) (h2nadj : ¬ G2.Adj u v) :
    ∃ J : SimpleGraph (Fin n), ok q n (G2 ⊔ J) ∧ ¬ ok q n (G1 ⊔ J) := by
  have huv : u ≠ v := G1.ne_of_adj h1adj
  obtain ⟨f0, hf0valid, hf0surj⟩ := exists_surj_coloring_rest hq hnl G2 h2ok u v huv
  let cTop : Fin q := ⟨q - 1, by omega⟩
  let g : Fin n → Fin q := fun z =>
    if hz : z ≠ u ∧ z ≠ v then ⟨(f0 ⟨z, hz⟩).val, by have := (f0 ⟨z, hz⟩).isLt; omega⟩
    else cTop
  let J : SimpleGraph (Fin n) := {
    Adj := fun x y => g x ≠ g y
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => h rfl⟩
  }
  refine ⟨J, ?_, ?_⟩
  · refine ⟨g, ?_⟩
    intro x y hxy
    rcases hxy with hG2 | hJ
    · by_cases hx : x ≠ u ∧ x ≠ v
      · by_cases hy : y ≠ u ∧ y ≠ v
        · dsimp only [g]
          rw [dif_pos hx, dif_pos hy]
          intro heq
          have hv : (f0 ⟨x, hx⟩).val = (f0 ⟨y, hy⟩).val := congrArg (Fin.val : Fin q → ℕ) heq
          exact hf0valid ⟨x, hx⟩ ⟨y, hy⟩ hG2 (Fin.ext hv)
        · dsimp only [g]
          rw [dif_pos hx, dif_neg hy]
          intro heq
          have hv : (f0 ⟨x, hx⟩).val = q - 1 := congrArg (Fin.val : Fin q → ℕ) heq
          have hlt := (f0 ⟨x, hx⟩).isLt
          omega
      · by_cases hy : y ≠ u ∧ y ≠ v
        · dsimp only [g]
          rw [dif_neg hx, dif_pos hy]
          intro heq
          have hv : q - 1 = (f0 ⟨y, hy⟩).val := congrArg (Fin.val : Fin q → ℕ) heq
          have hlt := (f0 ⟨y, hy⟩).isLt
          omega
        · exfalso
          have hxu : x = u ∨ x = v := by
            by_contra hno; exact hx ⟨fun h => hno (Or.inl h), fun h => hno (Or.inr h)⟩
          have hyu : y = u ∨ y = v := by
            by_contra hno; exact hy ⟨fun h => hno (Or.inl h), fun h => hno (Or.inr h)⟩
          rcases hxu with rfl | rfl <;> rcases hyu with rfl | rfl
          · exact G2.loopless.1 _ hG2
          · exact h2nadj hG2
          · exact h2nadj (G2.symm.1 _ _ hG2)
          · exact G2.loopless.1 _ hG2
    · exact hJ
  · let w : Fin (q - 1) → Fin n := fun c => (hf0surj c).choose.val
    have hw_prop : ∀ c : Fin (q - 1), g (w c) = ⟨c.val, by have := c.isLt; omega⟩ := by
      intro c
      have hspec := (hf0surj c).choose_spec
      have hne : (hf0surj c).choose.val ≠ u ∧ (hf0surj c).choose.val ≠ v := (hf0surj c).choose.property
      dsimp only [g, w]
      rw [dif_pos hne]
      have hv : (f0 (hf0surj c).choose).val = c.val := congrArg (Fin.val : Fin (q - 1) → ℕ) hspec
      exact Fin.ext hv
    have hgu : g u = cTop := by simp [g]
    have hgv : g v = cTop := by simp [g]
    let emb : Fin (q + 1) → Fin n := fun i =>
      if h : i.val < q - 1 then w ⟨i.val, h⟩
      else if i.val = q - 1 then u
      else v
    have hcl : ∀ i j : Fin (q + 1), i ≠ j → (G1 ⊔ J).Adj (emb i) (emb j) := by
      intro i j hij
      by_cases hi : i.val < q - 1
      · by_cases hj : j.val < q - 1
        · right
          dsimp only [emb, J]
          rw [dif_pos hi, dif_pos hj, hw_prop, hw_prop]
          intro heq
          have hv : i.val = j.val := congrArg (Fin.val : Fin q → ℕ) heq
          exact hij (Fin.ext hv)
        · right
          by_cases hj' : j.val = q - 1
          · dsimp only [emb, J]
            rw [dif_pos hi, dif_neg hj, if_pos hj', hw_prop, hgu]
            intro heq
            have hv : i.val = q - 1 := congrArg (Fin.val : Fin q → ℕ) heq
            omega
          · dsimp only [emb, J]
            rw [dif_pos hi, dif_neg hj, if_neg hj', hw_prop, hgv]
            intro heq
            have hv : i.val = q - 1 := congrArg (Fin.val : Fin q → ℕ) heq
            omega
      · by_cases hj : j.val < q - 1
        · right
          by_cases hi' : i.val = q - 1
          · dsimp only [emb, J]
            rw [dif_neg hi, dif_pos hj, if_pos hi', hw_prop, hgu]
            intro heq
            have hv : q - 1 = j.val := congrArg (Fin.val : Fin q → ℕ) heq
            omega
          · dsimp only [emb, J]
            rw [dif_neg hi, dif_pos hj, if_neg hi', hw_prop, hgv]
            intro heq
            have hv : q - 1 = j.val := congrArg (Fin.val : Fin q → ℕ) heq
            omega
        · left
          have hi_lt := i.isLt
          have hj_lt := j.isLt
          by_cases hi' : i.val = q - 1
          · have hj' : j.val ≠ q - 1 := fun h => hij (Fin.ext (hi'.trans h.symm))
            dsimp only [emb]
            rw [dif_neg hi, dif_neg hj, if_pos hi', if_neg hj']
            exact h1adj
          · have hj' : j.val = q - 1 := by
              by_contra hjn; apply hij; apply Fin.ext; omega
            dsimp only [emb]
            rw [dif_neg hi, dif_neg hj, if_neg hi', if_pos hj']
            exact G1.symm.1 _ _ h1adj
    exact not_ok_of_clique (by omega : q < q + 1) emb hcl

def skipY {n : ℕ} (y : Fin (n + 1)) (u : Fin n) : Fin (n + 1) :=
  if h : u.val < y.val then ⟨u.val, by have := u.isLt; omega⟩
  else ⟨u.val + 1, by have := u.isLt; omega⟩

def piXY {n : ℕ} (x y : Fin (n + 1)) (hxy : x < y) (z : Fin (n + 1)) : Fin n :=
  if hzy : z = y then ⟨x.val, by have := y.isLt; have : x.val < y.val := hxy; omega⟩
  else if hlt : z.val < y.val then ⟨z.val, by have := y.isLt; omega⟩
  else ⟨z.val - 1, by
    have := z.isLt
    have hne : z.val ≠ y.val := fun h => hzy (Fin.ext h)
    omega⟩

lemma piXY_y_eq_x {n : ℕ} {x y : Fin (n + 1)} (hxy : x < y) :
    piXY x y hxy y = piXY x y hxy x := by
  have hxne : x ≠ y := ne_of_lt hxy
  have hxlt : x.val < y.val := hxy
  simp only [piXY, ↓reduceDIte, hxne, hxlt]

lemma piXY_skipY {n : ℕ} {x y : Fin (n + 1)} (hxy : x < y) (u : Fin n) :
    piXY x y hxy (skipY y u) = u := by
  apply Fin.ext
  by_cases h : u.val < y.val
  · have hne : (⟨u.val, by have := u.isLt; omega⟩ : Fin (n + 1)) ≠ y := by
      intro heq; have : u.val = y.val := congrArg Fin.val heq; omega
    simp only [skipY, h, ↓reduceDIte, piXY, hne]
  · have hne : (⟨u.val + 1, by have := u.isLt; omega⟩ : Fin (n + 1)) ≠ y := by
      intro heq; have : u.val + 1 = y.val := congrArg Fin.val heq; omega
    have hnotlt : ¬ u.val + 1 < y.val := by omega
    simp only [skipY, h, ↓reduceDIte, piXY, hne, hnotlt]
    omega

lemma skipY_piXY {n : ℕ} {x y : Fin (n + 1)} (hxy : x < y) {z : Fin (n + 1)} (hz : z ≠ y) :
    skipY y (piXY x y hxy z) = z := by
  apply Fin.ext
  have hne : z.val ≠ y.val := fun h => hz (Fin.ext h)
  by_cases hlt : z.val < y.val
  · simp only [piXY, hz, hlt, ↓reduceDIte, skipY]
  · have hnotlt : ¬ z.val - 1 < y.val := by omega
    simp only [piXY, hz, hlt, ↓reduceDIte, skipY, hnotlt]
    omega

lemma piXY_eq_iff {n : ℕ} {x y : Fin (n + 1)} (hxy : x < y) (a b : Fin (n + 1)) :
    piXY x y hxy a = piXY x y hxy b ↔ a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  constructor
  · intro h
    by_cases ha : a = y
    · by_cases hb : b = y
      · left; exact ha.trans hb.symm
      · right; right
        refine ⟨ha, ?_⟩
        rw [ha, piXY_y_eq_x hxy] at h
        have hxne : x ≠ y := ne_of_lt hxy
        have h1 := congrArg (skipY y) h
        rw [skipY_piXY hxy hxne, skipY_piXY hxy hb] at h1
        exact h1.symm
    · by_cases hb : b = y
      · right; left
        refine ⟨?_, hb⟩
        rw [hb, piXY_y_eq_x hxy] at h
        have hxne : x ≠ y := ne_of_lt hxy
        have h1 := congrArg (skipY y) h
        rw [skipY_piXY hxy ha, skipY_piXY hxy hxne] at h1
        exact h1
      · left
        have h1 := congrArg (skipY y) h
        rw [skipY_piXY hxy ha, skipY_piXY hxy hb] at h1
        exact h1
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (piXY_y_eq_x hxy).symm
    · exact piXY_y_eq_x hxy

def contractGraph {n : ℕ} (x y : Fin (n + 1)) (hxy : x < y)
    (G : SimpleGraph (Fin (n + 1))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ a b : Fin (n + 1), piXY x y hxy a = u ∧ piXY x y hxy b = v ∧ G.Adj a b
  symm := ⟨fun _ _ ⟨hne, a, b, ha, hb, hab⟩ => ⟨hne.symm, b, a, hb, ha, G.symm.1 _ _ hab⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

lemma contractGraph_congr {n : ℕ} {p1 p2 : Fin (n + 1) × Fin (n + 1)}
    (hp : p1 = p2) (h1 : p1.1 < p1.2) (h2 : p2.1 < p2.2) (J : SimpleGraph (Fin (n + 1))) :
    contractGraph p1.1 p1.2 h1 J = contractGraph p2.1 p2.2 h2 J := by
  cases hp; rfl

lemma ok_union_iff_contract {q n : ℕ} (_hq : 3 ≤ q) {x y : Fin (n + 1)} (hxy : x < y)
    {G : SimpleGraph (Fin (n + 1))}
    (hforce : ∀ f : Fin (n + 1) → Fin q, (∀ a b, G.Adj a b → f a ≠ f b) → f x = f y)
    (hnadjG : ¬ G.Adj x y) (J : SimpleGraph (Fin (n + 1))) :
    ok q (n + 1) (G ⊔ J) ↔
      ¬ J.Adj x y ∧ ok q n (contractGraph x y hxy G ⊔ contractGraph x y hxy J) := by
  constructor
  · rintro ⟨f, hf⟩
    have hfxy : f x = f y := hforce f (fun a b h => hf a b (Or.inl h))
    have hnadjJ : ¬ J.Adj x y := fun h => hf x y (Or.inr h) hfxy
    refine ⟨hnadjJ, fun u => f (skipY y u), ?_⟩
    have hfpi : ∀ z : Fin (n + 1), f (skipY y (piXY x y hxy z)) = f z := by
      intro z
      by_cases hz : z = y
      · rw [hz, piXY_y_eq_x hxy, skipY_piXY hxy (ne_of_lt hxy), hfxy]
      · rw [skipY_piXY hxy hz]
    intro u v huv
    rcases huv with ⟨_, a, b, ha, hb, hab⟩ | ⟨_, a, b, ha, hb, hab⟩
    · rw [← ha, ← hb]; dsimp only; rw [hfpi a, hfpi b]; exact hf a b (Or.inl hab)
    · rw [← ha, ← hb]; dsimp only; rw [hfpi a, hfpi b]; exact hf a b (Or.inr hab)
  · rintro ⟨hnadjJ, f', hf'⟩
    refine ⟨fun z => f' (piXY x y hxy z), ?_⟩
    intro a b hab
    have hpi_ne : piXY x y hxy a ≠ piXY x y hxy b := by
      intro hpeq
      rcases (piXY_eq_iff hxy a b).mp hpeq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (G ⊔ J).loopless.1 _ hab
      · rcases hab with hG | hJ
        · exact hnadjG hG
        · exact hnadjJ hJ
      · rcases hab with hG | hJ
        · exact hnadjG (G.symm.1 _ _ hG)
        · exact hnadjJ (J.symm.1 _ _ hJ)
    rcases hab with hG | hJ
    · exact hf' _ _ (Or.inl ⟨hpi_ne, a, b, rfl, rfl, hG⟩)
    · exact hf' _ _ (Or.inr ⟨hpi_ne, a, b, rfl, rfl, hJ⟩)

lemma contract_has_clique {q n : ℕ} (_hq : 3 ≤ q) {x y : Fin (n + 1)} (hxy : x < y)
    {G : SimpleGraph (Fin (n + 1))}
    {a : Fin (q - 1) → Fin (n + 1)} (hacl : ∀ i j, i ≠ j → G.Adj (a i) (a j))
    (hxa : ∀ i, G.Adj x (a i) ∧ G.Adj y (a i)) :
    ∃ emb : Fin q → Fin n, ∀ i j : Fin q, i ≠ j → (contractGraph x y hxy G).Adj (emb i) (emb j) := by
  let emb : Fin q → Fin n := fun i =>
    if h : i.val < q - 1 then piXY x y hxy (a ⟨i.val, h⟩) else piXY x y hxy x
  refine ⟨emb, ?_⟩
  have hpi_ne_ax : ∀ i : Fin (q - 1), piXY x y hxy (a i) ≠ piXY x y hxy x := by
    intro i h
    rcases (piXY_eq_iff hxy (a i) x).mp h with heq | ⟨_, heq⟩ | ⟨heq, _⟩
    · exact G.loopless.1 x (heq ▸ (hxa i).1)
    · exact ne_of_lt hxy heq
    · exact G.loopless.1 y (heq ▸ (hxa i).2)
  have hpi_ne_aa : ∀ i j : Fin (q - 1), i ≠ j → piXY x y hxy (a i) ≠ piXY x y hxy (a j) := by
    intro i j hij h
    rcases (piXY_eq_iff hxy (a i) (a j)).mp h with heq | ⟨heq, _⟩ | ⟨heq, _⟩
    · exact G.loopless.1 (a i) (heq ▸ hacl i j hij)
    · exact G.loopless.1 x (heq ▸ (hxa i).1)
    · exact G.loopless.1 y (heq ▸ (hxa i).2)
  intro i j hij
  by_cases hi : i.val < q - 1
  · by_cases hj : j.val < q - 1
    · simp only [emb, hi, hj, ↓reduceDIte]
      have hij' : (⟨i.val, hi⟩ : Fin (q - 1)) ≠ ⟨j.val, hj⟩ :=
        fun h => hij (Fin.ext (congrArg (Fin.val : Fin (q - 1) → ℕ) h))
      exact ⟨hpi_ne_aa _ _ hij', a ⟨i.val, hi⟩, a ⟨j.val, hj⟩, rfl, rfl, hacl _ _ hij'⟩
    · simp only [emb, hi, hj, ↓reduceDIte]
      exact ⟨hpi_ne_ax _, a ⟨i.val, hi⟩, x, rfl, rfl, G.symm.1 _ _ (hxa _).1⟩
  · by_cases hj : j.val < q - 1
    · simp only [emb, hi, hj, ↓reduceDIte]
      exact ⟨(hpi_ne_ax _).symm, x, a ⟨j.val, hj⟩, rfl, rfl, (hxa _).1⟩
    · exfalso
      apply hij
      apply Fin.ext
      have := i.isLt
      have := j.isLt
      omega

lemma exists_sep_clique_vs_ok_pred {q n : ℕ} (hq : 3 ≤ q) (hnl : q < n)
    {G' H : SimpleGraph (Fin n)} (hHok : ok (q - 1) n H)
    (emb : Fin q → Fin n) (hcl : ∀ i j : Fin q, i ≠ j → G'.Adj (emb i) (emb j)) :
    ∃ J : SimpleGraph (Fin n), ok q n (H ⊔ J) ∧ ¬ ok q n (G' ⊔ J) := by
  let K : Finset (Fin n) := Finset.univ.image emb
  have hKcard : K.card ≤ q := by
    calc K.card ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_image_le
      _ = q := by rw [Finset.card_univ, Fintype.card_fin]
  have hlt : K.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  have hne : ((Finset.univ : Finset (Fin n)) \ K).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ K)]
    omega
  obtain ⟨z0, hz0⟩ := hne
  have hz0_not : z0 ∉ K := (Finset.mem_sdiff.mp hz0).2
  let J : SimpleGraph (Fin n) := {
    Adj := fun u v => (u = z0 ∧ v ∈ K) ∨ (v = z0 ∧ u ∈ K)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨by rintro u (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact hz0_not h⟩
  }
  refine ⟨J, ?_, ?_⟩
  · obtain ⟨fH, hfH⟩ := hHok
    let cTop : Fin q := ⟨q - 1, by omega⟩
    let g : Fin n → Fin q := fun u =>
      if u = z0 then cTop else ⟨(fH u).val, by have := (fH u).isLt; omega⟩
    refine ⟨g, ?_⟩
    intro u v huv
    rcases huv with hH | hJ
    · by_cases hu : u = z0 <;> by_cases hv : v = z0
      · subst hu; subst hv; exact absurd hH (H.loopless.1 _)
      · simp only [g, hu, hv, ↓reduceIte]
        intro heq
        have hval : q - 1 = (fH v).val := congrArg (Fin.val : Fin q → ℕ) heq
        have := (fH v).isLt
        omega
      · simp only [g, hu, hv, ↓reduceIte]
        intro heq
        have hval : (fH u).val = q - 1 := congrArg (Fin.val : Fin q → ℕ) heq
        have := (fH u).isLt
        omega
      · simp only [g, hu, hv, ↓reduceIte]
        intro heq
        have hval : (fH u).val = (fH v).val := congrArg (Fin.val : Fin q → ℕ) heq
        exact hfH u v hH (Fin.ext hval)
    · rcases hJ with ⟨huz, hvK⟩ | ⟨hvz, huK⟩
      · have hvne : v ≠ z0 := fun h => hz0_not (h ▸ hvK)
        simp only [g, huz, hvne, ↓reduceIte]
        intro heq
        have hval : q - 1 = (fH v).val := congrArg (Fin.val : Fin q → ℕ) heq
        have := (fH v).isLt
        omega
      · have hune : u ≠ z0 := fun h => hz0_not (h ▸ huK)
        simp only [g, hvz, hune, ↓reduceIte]
        intro heq
        have hval : (fH u).val = q - 1 := congrArg (Fin.val : Fin q → ℕ) heq
        have := (fH u).isLt
        omega
  · let emb' : Fin (q + 1) → Fin n := fun i =>
      if h : i.val < q then emb ⟨i.val, h⟩ else z0
    have hcl' : ∀ i j : Fin (q + 1), i ≠ j → (G' ⊔ J).Adj (emb' i) (emb' j) := by
      intro i j hij
      by_cases hi : i.val < q
      · by_cases hj : j.val < q
        · left
          simp only [emb', hi, hj, ↓reduceDIte]
          exact hcl _ _ (fun h => hij (Fin.ext (congrArg (Fin.val : Fin q → ℕ) h)))
        · right
          dsimp only [emb', J]
          rw [dif_pos hi, dif_neg hj]
          exact Or.inr ⟨rfl, Finset.mem_image_of_mem emb (Finset.mem_univ (⟨i.val, hi⟩ : Fin q))⟩
      · by_cases hj : j.val < q
        · right
          dsimp only [emb', J]
          rw [dif_neg hi, dif_pos hj]
          exact Or.inl ⟨rfl, Finset.mem_image_of_mem emb (Finset.mem_univ (⟨j.val, hj⟩ : Fin q))⟩
        · exfalso
          apply hij
          apply Fin.ext
          have := i.isLt
          have := j.isLt
          omega
    exact not_ok_of_clique (by omega : q < q + 1) emb' hcl'

lemma card_lt_pairs (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)).card = Nat.choose m 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let P := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter (fun p => p.1 < p.2)
    let P1 := P.filter (fun p => p.2 = Fin.last m)
    let P2 := P.filter (fun p => p.2 ≠ Fin.last m)
    have hdisj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
    have hunion : P1 ∪ P2 = P := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, P1, P2]
      by_cases h : p.2 = Fin.last m <;> simp [h]
    have hcard1 : P1.card = m := by
      have heq : P1 = (Finset.univ : Finset (Fin m)).image (fun i => (i.castSucc, Fin.last m)) := by
        ext ⟨a, b⟩
        simp only [P1, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hab, rfl⟩
          have halt : a.val < m := hab
          refine ⟨⟨a.val, halt⟩, ?_⟩
          apply Prod.ext
          · apply Fin.ext; rfl
          · rfl
        · rintro ⟨i, hi⟩
          rcases Prod.mk.inj hi with ⟨rfl, rfl⟩
          exact ⟨i.isLt, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (fun i j h => Fin.castSucc_injective m (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have hcard2 : P2.card = Nat.choose m 2 := by
      let Q := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)
      have heq : P2 = Q.image (fun p => (p.1.castSucc, p.2.castSucc)) := by
        ext ⟨a, b⟩
        simp only [P2, P, Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hab, hbne⟩
          have hblt : b.val < m := by
            have := b.isLt
            have hne' : b.val ≠ m := fun h => hbne (Fin.ext h)
            omega
          have halt : a.val < m := by have : a.val < b.val := hab; omega
          refine ⟨(⟨a.val, halt⟩, ⟨b.val, hblt⟩), hab, ?_⟩
          apply Prod.ext <;> apply Fin.ext <;> rfl
        · rintro ⟨⟨i, j⟩, hij, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          refine ⟨hij, ?_⟩
          intro hlast
          have hv : j.val = m := congrArg Fin.val hlast
          have := j.isLt
          omega
      rw [heq, Finset.card_image_of_injective _ (fun p1 p2 h => by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Fin.castSucc_injective m h1) (Fin.castSucc_injective m h2)), ih]
    have hchoose : Nat.choose (m + 1) 2 = Nat.choose m 2 + m := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    calc P.card = (P1 ∪ P2).card := by rw [hunion]
      _ = P1.card + P2.card := Finset.card_union_of_disjoint hdisj
      _ = m + Nat.choose m 2 := by rw [hcard1, hcard2]
      _ = Nat.choose (m + 1) 2 := by omega

lemma contStd_inj_on_B {q n : ℕ} (hq : 3 ≤ q) (hnl : q < n) :
    Set.InjOn (contStd q n)
      (((Finset.univ : Finset (SimpleGraph (Fin n))).filter (ok (q - 1) n)) : Set (SimpleGraph (Fin n))) := by
  intro G1 hG1 G2 hG2 heq
  have h1ok : ok (q - 1) n G1 := (Finset.mem_filter.mp hG1).2
  have h2ok : ok (q - 1) n G2 := (Finset.mem_filter.mp hG2).2
  by_contra hne
  have hex : ∃ u v : Fin n, (G1.Adj u v ∧ ¬ G2.Adj u v) ∨ (G2.Adj u v ∧ ¬ G1.Adj u v) := by
    by_contra hall
    apply hne
    ext u v
    by_cases h1 : G1.Adj u v <;> by_cases h2 : G2.Adj u v
    · simp [h1, h2]
    · exact absurd ⟨u, v, Or.inl ⟨h1, h2⟩⟩ hall
    · exact absurd ⟨u, v, Or.inr ⟨h2, h1⟩⟩ hall
    · simp [h1, h2]
  rcases hex with ⟨u, v, ⟨h1a, h2na⟩ | ⟨h2a, h1na⟩⟩
  · obtain ⟨J, h2J, h1nJ⟩ := exists_sep_of_adj_not_adj hq hnl h2ok h1a h2na
    have hmem2 : J ∈ contStd q n G2 := by
      unfold contStd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2J⟩
    rw [← heq] at hmem2
    unfold contStd at hmem2
    exact h1nJ (Finset.mem_filter.mp hmem2).2
  · obtain ⟨J, h1J, h2nJ⟩ := exists_sep_of_adj_not_adj hq hnl h1ok h2a h1na
    have hmem1 : J ∈ contStd q n G1 := by
      unfold contStd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1J⟩
    rw [heq] at hmem1
    unfold contStd at hmem1
    exact h2nJ (Finset.mem_filter.mp hmem1).2

lemma claim2_std {q n : ℕ} (hq : 3 ≤ q) (hnl : q < n) : BStd q n ≤ CStd q n := by
  unfold BStd CStd
  let Bset : Finset (SimpleGraph (Fin n)) := Finset.univ.filter (ok (q - 1) n)
  let Okset : Finset (SimpleGraph (Fin n)) := Finset.univ.filter (ok q n)
  have hsub : Bset.image (contStd q n) ⊆ Okset.image (contStd q n) := by
    apply Finset.image_subset_image
    intro G hG
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ok_mono (by omega : q - 1 ≤ q) (Finset.mem_filter.mp hG).2⟩
  have hcard : (Bset.image (contStd q n)).card = Bset.card :=
    Finset.card_image_of_injOn (contStd_inj_on_B hq hnl)
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  exact hle

lemma B_le_A {q n : ℕ} (hq : 3 ≤ q) : BStd q n ≤ AStd q n := by
  unfold BStd AStd
  apply Finset.card_le_card
  intro G hG
  have hok := (Finset.mem_filter.mp hG).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ok_mono (by omega : q - 1 ≤ q) hok,
    not_diamond_of_ok_pred hq hok⟩

lemma claim3_std {q n : ℕ} (hq : 3 ≤ q) (hnl : q < n) :
    CStd q (n + 1) - BStd q (n + 1) ≤
      (AStd q (n + 1) - BStd q (n + 1)) + Nat.choose (n + 1) 2 * (CStd q n - BStd q n) := by
  have hB_le_A : BStd q (n + 1) ≤ AStd q (n + 1) := B_le_A hq
  have hB_le_C1 : BStd q (n + 1) ≤ CStd q (n + 1) := claim2_std hq (by omega)
  have hB_le_C0 : BStd q n ≤ CStd q n := claim2_std hq hnl
  let Ok1 : Finset (SimpleGraph (Fin (n + 1))) := Finset.univ.filter (ok q (n + 1))
  let A1 : Finset (SimpleGraph (Fin (n + 1))) :=
    Finset.univ.filter (fun G => ok q (n + 1) G ∧ ¬ HasDiamond q (n + 1) G)
  let Cont1 : Finset (Finset (SimpleGraph (Fin (n + 1)))) := Ok1.image (contStd q (n + 1))
  let ImgA1 : Finset (Finset (SimpleGraph (Fin (n + 1)))) := A1.image (contStd q (n + 1))
  let Rest1 : Finset (Finset (SimpleGraph (Fin (n + 1)))) := Cont1 \ ImgA1
  let Ok0 : Finset (SimpleGraph (Fin n)) := Finset.univ.filter (ok q n)
  let B0 : Finset (SimpleGraph (Fin n)) := Finset.univ.filter (ok (q - 1) n)
  let Cont0 : Finset (Finset (SimpleGraph (Fin n))) := Ok0.image (contStd q n)
  let ImgB0 : Finset (Finset (SimpleGraph (Fin n))) := B0.image (contStd q n)
  let Excess0 : Finset (Finset (SimpleGraph (Fin n))) := Cont0 \ ImgB0
  let Pairs : Finset (Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.filter (fun p => p.1 < p.2)
  have hImgB0_sub : ImgB0 ⊆ Cont0 := by
    apply Finset.image_subset_image
    intro G hG
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ok_mono (by omega : q - 1 ≤ q) (Finset.mem_filter.mp hG).2⟩
  have hImgB0_card : ImgB0.card = BStd q n := Finset.card_image_of_injOn (contStd_inj_on_B hq hnl)
  have hCont0_card : Cont0.card = CStd q n := rfl
  have hExcess0_card : Excess0.card = CStd q n - BStd q n := by
    dsimp only [Excess0]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hImgB0_sub, hCont0_card, hImgB0_card]
  have hPairs_card : Pairs.card = Nat.choose (n + 1) 2 := card_lt_pairs (n + 1)
  have hwit : ∀ M ∈ Rest1, ∃ (p : Fin (n + 1) × Fin (n + 1)) (hxy : p.1 < p.2)
      (G : SimpleGraph (Fin (n + 1))),
      ok q (n + 1) G ∧ contStd q (n + 1) G = M ∧
      (∀ f : Fin (n + 1) → Fin q, (∀ u v, G.Adj u v → f u ≠ f v) → f p.1 = f p.2) ∧
      ¬ G.Adj p.1 p.2 ∧
      contStd q n (contractGraph p.1 p.2 hxy G) ∈ Excess0 := by
    intro M hM
    have hM1 : M ∈ Cont1 := (Finset.mem_sdiff.mp hM).1
    have hMnot : M ∉ ImgA1 := (Finset.mem_sdiff.mp hM).2
    obtain ⟨G, hGOk, rfl⟩ := Finset.mem_image.mp hM1
    have hGok : ok q (n + 1) G := (Finset.mem_filter.mp hGOk).2
    have hGD : HasDiamond q (n + 1) G := by
      by_contra hnoD
      apply hMnot
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGok, hnoD⟩)
    obtain ⟨a, _, hacl, x0, y0, hxy0, hxa0⟩ := hGD
    have hordered : ∃ p : Fin (n + 1) × Fin (n + 1), p.1 < p.2 ∧
        ∀ i, G.Adj p.1 (a i) ∧ G.Adj p.2 (a i) := by
      rcases lt_or_gt_of_ne hxy0 with hlt | hgt
      · exact ⟨(x0, y0), hlt, hxa0⟩
      · exact ⟨(y0, x0), hgt, fun i => ⟨(hxa0 i).2, (hxa0 i).1⟩⟩
    obtain ⟨p, hlt, hpa⟩ := hordered
    have hforce : ∀ f : Fin (n + 1) → Fin q, (∀ u v, G.Adj u v → f u ≠ f v) → f p.1 = f p.2 :=
      fun f hf => diamond_forces_eq hq hacl hpa hf
    have hnadj : ¬ G.Adj p.1 p.2 := by
      intro hadj
      obtain ⟨f, hf⟩ := hGok
      exact hf p.1 p.2 hadj (hforce f hf)
    have hG'_ok : ok q n (contractGraph p.1 p.2 hlt G) := by
      have hbot : ok q (n + 1) (G ⊔ ⊥) := by simpa using hGok
      have hiff := (ok_union_iff_contract hq hlt hforce hnadj ⊥).mp hbot
      rcases hiff.2 with ⟨f', hf'⟩
      exact ⟨f', fun u v h => hf' u v (Or.inl h)⟩
    have hG'_mem : contStd q n (contractGraph p.1 p.2 hlt G) ∈ Excess0 := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG'_ok⟩), ?_⟩
      intro hmemB
      obtain ⟨H, hHB, hHeq⟩ := Finset.mem_image.mp hmemB
      have hHok : ok (q - 1) n H := (Finset.mem_filter.mp hHB).2
      obtain ⟨emb, hemb⟩ := contract_has_clique hq hlt hacl hpa
      obtain ⟨J, hHJ, hG'nJ⟩ := exists_sep_clique_vs_ok_pred hq hnl hHok emb hemb
      have hJ_in_H : J ∈ contStd q n H := by
        unfold contStd; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHJ⟩
      rw [hHeq] at hJ_in_H
      unfold contStd at hJ_in_H
      exact hG'nJ (Finset.mem_filter.mp hJ_in_H).2
    exact ⟨p, hlt, G, hGok, rfl, hforce, hnadj, hG'_mem⟩
  let psi : Finset (SimpleGraph (Fin (n + 1))) →
      (Fin (n + 1) × Fin (n + 1)) × Finset (SimpleGraph (Fin n)) := fun M =>
    if h : M ∈ Rest1 then
      let p := (hwit M h).choose
      let hlt := (hwit M h).choose_spec.choose
      let G := (hwit M h).choose_spec.choose_spec.choose
      (p, contStd q n (contractGraph p.1 p.2 hlt G))
    else
      ((⟨0, by omega⟩, ⟨0, by omega⟩), ∅)
  have hpsi_maps : ∀ M ∈ Rest1, psi M ∈ Pairs ×ˢ Excess0 := by
    intro M hM
    dsimp only [psi]
    rw [dif_pos hM]
    have hlt := (hwit M hM).choose_spec.choose
    have hspec := (hwit M hM).choose_spec.choose_spec.choose_spec
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hspec.2.2.2.2⟩
  have hpsi_inj : Set.InjOn psi (Rest1 : Set (Finset (SimpleGraph (Fin (n + 1))))) := by
    intro M1 hM1 M2 hM2 heq
    have hM1' : M1 ∈ Rest1 := Finset.mem_coe.mp hM1
    have hM2' : M2 ∈ Rest1 := Finset.mem_coe.mp hM2
    dsimp only [psi] at heq
    rw [dif_pos hM1', dif_pos hM2'] at heq
    let p1 := (hwit M1 hM1').choose
    let hlt1 := (hwit M1 hM1').choose_spec.choose
    let G1 := (hwit M1 hM1').choose_spec.choose_spec.choose
    have hs1 := (hwit M1 hM1').choose_spec.choose_spec.choose_spec
    let p2 := (hwit M2 hM2').choose
    let hlt2 := (hwit M2 hM2').choose_spec.choose
    let G2 := (hwit M2 hM2').choose_spec.choose_spec.choose
    have hs2 := (hwit M2 hM2').choose_spec.choose_spec.choose_spec
    have hp_eq : p1 = p2 := (Prod.mk.inj heq).1
    have hcont_eq : contStd q n (contractGraph p1.1 p1.2 hlt1 G1) =
        contStd q n (contractGraph p2.1 p2.2 hlt2 G2) := (Prod.mk.inj heq).2
    have hM1_eq : contStd q (n + 1) G1 = M1 := hs1.2.1
    have hM2_eq : contStd q (n + 1) G2 = M2 := hs2.2.1
    have hG12_cont : ∀ J : SimpleGraph (Fin (n + 1)),
        ok q (n + 1) (G1 ⊔ J) ↔ ok q (n + 1) (G2 ⊔ J) := by
      intro J
      rw [ok_union_iff_contract hq hlt1 hs1.2.2.1 hs1.2.2.2.1 J,
          ok_union_iff_contract hq hlt2 hs2.2.2.1 hs2.2.2.2.1 J]
      have hJ_eq : contractGraph p1.1 p1.2 hlt1 J = contractGraph p2.1 p2.2 hlt2 J :=
        contractGraph_congr hp_eq hlt1 hlt2 J
      have hJ_adj_eq : J.Adj p1.1 p1.2 ↔ J.Adj p2.1 p2.2 := by
        rw [hp_eq]
      have hcont_iff : ok q n (contractGraph p1.1 p1.2 hlt1 G1 ⊔ contractGraph p1.1 p1.2 hlt1 J) ↔
          ok q n (contractGraph p2.1 p2.2 hlt2 G2 ⊔ contractGraph p2.1 p2.2 hlt2 J) := by
        rw [hJ_eq]
        have hmem : contractGraph p2.1 p2.2 hlt2 J ∈ contStd q n (contractGraph p1.1 p1.2 hlt1 G1) ↔
            contractGraph p2.1 p2.2 hlt2 J ∈ contStd q n (contractGraph p2.1 p2.2 hlt2 G2) := by
          rw [hcont_eq]
        unfold contStd at hmem
        rw [Finset.mem_filter, Finset.mem_filter] at hmem
        simpa only [Finset.mem_univ, true_and] using hmem
      rw [hJ_adj_eq, hcont_iff]
    rw [← hM1_eq, ← hM2_eq]
    ext J
    unfold contStd
    rw [Finset.mem_filter, Finset.mem_filter]
    simpa only [Finset.mem_univ, true_and] using hG12_cont J
  have hRest1_le : Rest1.card ≤ Nat.choose (n + 1) 2 * (CStd q n - BStd q n) := by
    calc Rest1.card = (Rest1.image psi).card := (Finset.card_image_of_injOn hpsi_inj).symm
      _ ≤ (Pairs ×ˢ Excess0).card := Finset.card_le_card (by
          intro z hz
          obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hz
          exact hpsi_maps M hM)
      _ = Pairs.card * Excess0.card := Finset.card_product Pairs Excess0
      _ = Nat.choose (n + 1) 2 * (CStd q n - BStd q n) := by rw [hPairs_card, hExcess0_card]
  have hImgA1_le : ImgA1.card ≤ AStd q (n + 1) := Finset.card_image_le
  have hCont1_le : CStd q (n + 1) ≤ AStd q (n + 1) + Nat.choose (n + 1) 2 * (CStd q n - BStd q n) := by
    have hsub : Cont1 ⊆ ImgA1 ∪ Rest1 := by
      intro M hM
      by_cases hA : M ∈ ImgA1
      · exact Finset.mem_union_left _ hA
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hM, hA⟩)
    have hC1 : Cont1.card = CStd q (n + 1) := rfl
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ImgA1 Rest1
    omega
  omega

lemma mem_univ_equiv {α : Type*} (f1 f2 : Fintype α) (x : α) :
    x ∈ @Finset.univ α f1 ↔ x ∈ @Finset.univ α f2 :=
  ⟨fun _ => @Finset.mem_univ α f2 x, fun _ => @Finset.mem_univ α f1 x⟩

lemma filter_eq_of_iff {α : Type*} (s1 s2 : Finset α)
    (p1 p2 : α → Prop) (d1 : DecidablePred p1) (d2 : DecidablePred p2)
    (hs : ∀ x, x ∈ s1 ↔ x ∈ s2) (h : ∀ x, p1 x ↔ p2 x) :
    @Finset.filter α p1 d1 s1 = @Finset.filter α p2 d2 s2 := by
  ext x
  rw [@Finset.mem_filter α p1 d1 s1 x, @Finset.mem_filter α p2 d2 s2 x, hs x, h x]

lemma mem_filter_equiv {α : Type*} (s1 s2 : Finset α)
    (p1 p2 : α → Prop) (d1 : DecidablePred p1) (d2 : DecidablePred p2)
    (hs : ∀ x, x ∈ s1 ↔ x ∈ s2) (h : ∀ x, p1 x ↔ p2 x) (x : α) :
    x ∈ @Finset.filter α p1 d1 s1 ↔ x ∈ @Finset.filter α p2 d2 s2 := by
  rw [@Finset.mem_filter α p1 d1 s1 x, @Finset.mem_filter α p2 d2 s2 x, hs x, h x]

lemma card_filter_eq {α : Type*} (s1 s2 : Finset α)
    (p1 p2 : α → Prop) (d1 : DecidablePred p1) (d2 : DecidablePred p2)
    (hs : ∀ x, x ∈ s1 ↔ x ∈ s2) (h : ∀ x, p1 x ↔ p2 x) :
    (@Finset.filter α p1 d1 s1).card = (@Finset.filter α p2 d2 s2).card :=
  congrArg Finset.card (filter_eq_of_iff s1 s2 p1 p2 d1 d2 hs h)

lemma card_image_eq {α β : Type*}
    (s1 s2 : Finset α) (f1 f2 : α → β)
    (d1 : DecidableEq β) (d2 : DecidableEq β)
    (hs : ∀ x, x ∈ s1 ↔ x ∈ s2)
    (hf : ∀ x ∈ s1, f1 x = f2 x) :
    (@Finset.image α β d1 f1 s1).card = (@Finset.image α β d2 f2 s2).card := by
  congr 1
  ext y
  rw [@Finset.mem_image α β d1 f1 s1 y, @Finset.mem_image α β d2 f2 s2 y]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (hs x).mp hx, (hf x hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hx1 : x ∈ s1 := (hs x).mpr hx
    exact ⟨x, hx1, hf x hx1⟩

lemma main_theorem (q : ℕ) (hq : 3 ≤ q) :
    (∀ n : ℕ, 2 ^ (n / q) * AStd q n ≤ AStd q (n + 1)) ∧
    ∀ n : ℕ, q < n → BStd q n ≤ CStd q n ∧
      CStd q (n + 1) - BStd q (n + 1) ≤
        (AStd q (n + 1) - BStd q (n + 1)) + Nat.choose (n + 1) 2 * (CStd q n - BStd q n) :=
  ⟨fun n => claim1_std q n hq, fun _ hnl => ⟨claim2_std hq hnl, claim3_std hq hnl⟩⟩

end

end PEqualNP.Outside.L_lib_3233

theorem PEqualNP.Outside.L_lib_3233 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ q : Nat, 3 ≤ q →
    let gs := fun n : Nat => (Finset.univ : Finset (SimpleGraph (Fin n)))
    let ok := fun (k n : Nat) (G : SimpleGraph (Fin n)) =>
      ∃ f : Fin n → Fin k, ∀ u v, G.Adj u v → f u ≠ f v
    let C := fun n : Nat => (((gs n).filter (ok q n)).image
      (fun G => (gs n).filter (fun J => ok q n (G ⊔ J)))).card
    let B := fun n : Nat => ((gs n).filter (ok (q-1) n)).card
    let A := fun n : Nat => ((gs n).filter (fun G => ok q n G ∧
      ¬ ∃ a : Fin (q-1) → Fin n, Function.Injective a ∧
        (∀ i j, i ≠ j → G.Adj (a i) (a j)) ∧
        ∃ x y : Fin n, x ≠ y ∧ ∀ i, G.Adj x (a i) ∧ G.Adj y (a i))).card
    (∀ n : Nat, 2 ^ (n / q) * A n ≤ A (n+1)) ∧
    ∀ n : Nat, q < n → B n ≤ C n ∧
      C (n+1) - B (n+1) ≤ (A (n+1) - B (n+1)) +
        Nat.choose (n+1) 2 * (C n - B n)
  ) := by
  intro q hq gs ok C B A
  have hmain := PEqualNP.Outside.L_lib_3233.main_theorem q hq
  have hA : ∀ n : Nat, A n = PEqualNP.Outside.L_lib_3233.AStd q n := fun n =>
    PEqualNP.Outside.L_lib_3233.card_filter_eq _ _ _ _ _ _
      (PEqualNP.Outside.L_lib_3233.mem_univ_equiv _ _) (fun _ => Iff.rfl)
  have hB : ∀ n : Nat, B n = PEqualNP.Outside.L_lib_3233.BStd q n := fun n =>
    PEqualNP.Outside.L_lib_3233.card_filter_eq _ _ _ _ _ _
      (PEqualNP.Outside.L_lib_3233.mem_univ_equiv _ _) (fun _ => Iff.rfl)
  have hC : ∀ n : Nat, C n = PEqualNP.Outside.L_lib_3233.CStd q n := fun n =>
    PEqualNP.Outside.L_lib_3233.card_image_eq _ _ _ _ _ _
      (PEqualNP.Outside.L_lib_3233.mem_filter_equiv _ _ _ _ _ _
        (PEqualNP.Outside.L_lib_3233.mem_univ_equiv _ _) (fun _ => Iff.rfl))
      (fun _ _ => PEqualNP.Outside.L_lib_3233.filter_eq_of_iff _ _ _ _ _ _
        (PEqualNP.Outside.L_lib_3233.mem_univ_equiv _ _) (fun _ => Iff.rfl))
  refine ⟨fun n => ?_, fun n hnl => ?_⟩
  · rw [hA n, hA (n + 1)]
    exact hmain.1 n
  · rw [hB n, hC n, hC (n + 1), hB (n + 1), hA (n + 1)]
    exact hmain.2 n hnl
