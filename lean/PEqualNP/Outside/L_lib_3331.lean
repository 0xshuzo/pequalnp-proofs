import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3331

section Counting

lemma two_mul_ordered_card {α : Type*} [LinearOrder α] [Fintype α]
    (P : α → α → Prop) [DecidablePred (fun xy : α × α => xy.1 < xy.2 ∧ P xy.1 xy.2)]
    [DecidablePred (fun xy : α × α => P xy.1 xy.2)]
    (hsym : ∀ x y, P x y → P y x) (hirr : ∀ x, ¬ P x x) :
    2 * (Finset.univ.filter (fun xy : α × α => xy.1 < xy.2 ∧ P xy.1 xy.2)).card =
      (Finset.univ.filter (fun xy : α × α => P xy.1 xy.2)).card := by
  let S1 := Finset.univ.filter (fun xy : α × α => xy.1 < xy.2 ∧ P xy.1 xy.2)
  let S2 := Finset.univ.filter (fun xy : α × α => xy.2 < xy.1 ∧ P xy.1 xy.2)
  let S := Finset.univ.filter (fun xy : α × α => P xy.1 xy.2)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro xy h1 h2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1.1 h2.1
  have hunion : S1 ∪ S2 = S := by
    ext xy
    simp only [S1, S2, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      rcases lt_trichotomy xy.1 xy.2 with hlt | heq | hgt
      · exact Or.inl ⟨hlt, h⟩
      · exfalso; exact hirr xy.1 (heq ▸ h)
      · exact Or.inr ⟨hgt, h⟩
  have hcard : S1.card = S2.card := by
    refine Finset.card_bij (fun xy _ => (xy.2, xy.1)) ?_ ?_ ?_
    · intro xy hxy
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      exact ⟨hxy.1, hsym _ _ hxy.2⟩
    · intro xy1 _ xy2 _ h
      ext <;> simp only [Prod.mk.injEq] at h <;> tauto
    · intro xy hxy
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      refine ⟨(xy.2, xy.1), ?_, rfl⟩
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxy.1, hsym _ _ hxy.2⟩
  change 2 * S1.card = S.card
  rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hcard, two_mul]

lemma two_mul_ordered_sum {α : Type*} [LinearOrder α] [Fintype α]
    (f : α → α → ℕ) (hsym : ∀ x y, f x y = f y x) :
    2 * (Finset.univ : Finset (α × α)).sum (fun xy => if xy.1 < xy.2 then f xy.1 xy.2 else 0) =
      (Finset.univ : Finset (α × α)).sum (fun xy => if xy.1 ≠ xy.2 then f xy.1 xy.2 else 0) := by
  let S1 := (Finset.univ : Finset (α × α)).filter (fun xy => xy.1 < xy.2)
  let S2 := (Finset.univ : Finset (α × α)).filter (fun xy => xy.2 < xy.1)
  let S := (Finset.univ : Finset (α × α)).filter (fun xy => xy.1 ≠ xy.2)
  have h1 : (Finset.univ : Finset (α × α)).sum (fun xy => if xy.1 < xy.2 then f xy.1 xy.2 else 0) =
      S1.sum (fun xy => f xy.1 xy.2) := by
    rw [Finset.sum_filter]
  have h2 : (Finset.univ : Finset (α × α)).sum (fun xy => if xy.1 ≠ xy.2 then f xy.1 xy.2 else 0) =
      S.sum (fun xy => f xy.1 xy.2) := by
    rw [Finset.sum_filter]
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro xy h1 h2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hunion : S1 ∪ S2 = S := by
    ext xy
    simp only [S1, S2, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.symm
  have hsum : S1.sum (fun xy => f xy.1 xy.2) = S2.sum (fun xy => f xy.1 xy.2) := by
    refine Finset.sum_bij (fun xy _ => (xy.2, xy.1)) ?_ ?_ ?_ ?_
    · intro xy hxy
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      exact hxy
    · intro xy1 _ xy2 _ h
      ext <;> simp only [Prod.mk.injEq] at h <;> tauto
    · intro xy hxy
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      exact ⟨(xy.2, xy.1), by simp [S1, hxy], rfl⟩
    · intro xy _
      exact hsym xy.1 xy.2
  rw [h1, h2, ← hunion, Finset.sum_union hdisj, ← hsum, two_mul]

lemma two_mul_edgeFinset_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card =
      (Finset.univ.filter (fun uv : V × V => G.Adj uv.1 uv.2)).card := by
  have hdeg := G.sum_degrees_eq_twice_card_edges
  rw [← hdeg]
  have h1 : ∀ v : V, G.degree v = (Finset.univ.filter (fun u : V => G.Adj v u)).card := by
    intro v
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborSet]
  simp_rw [h1]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
    exact hp
  · intro p1 _ p2 _ h
    cases p1; cases p2
    simp only [Prod.mk.injEq] at h
    congr 1 <;> first | exact h.1 | exact h.2
  · intro uv huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
    exact ⟨⟨uv.1, uv.2⟩, by simp [huv], rfl⟩

end Counting

section LowerBound

open Classical in
lemma lower_bound (n q k : ℕ) (hk : 2 ≤ k)
    (z : Fin n → Fin q)
    (ha : ∀ i : Fin q, k ≤ (Finset.univ.filter (fun v : Fin n => z v = i)).card)
    (H : SimpleGraph (Fin n))
    (hH_prop : ∀ u v, H.Adj u v → z u ≠ z v)
    (hH_stable : ∀ w : Fin n → Fin q,
      (¬ ∃ g : Equiv.Perm (Fin q), ∀ v, w v = g (z v)) →
      k ≤ (Finset.univ.filter (fun uv : Fin n × Fin n =>
        uv.1 < uv.2 ∧ H.Adj uv.1 uv.2 ∧ w uv.1 = w uv.2)).card) :
    k * (Finset.univ : Finset (Fin q × Fin q)).sum (fun ij =>
      if ij.1 < ij.2 then
        max (Finset.univ.filter (fun v : Fin n => z v = ij.1)).card
            (Finset.univ.filter (fun v : Fin n => z v = ij.2)).card
      else 0) ≤ H.edgeFinset.card := by
  let a : Fin q → ℕ := fun i => (Finset.univ.filter (fun v : Fin n => z v = i)).card
  have hdeg : ∀ (i j : Fin q), i ≠ j → ∀ v : Fin n, z v = i →
      k ≤ (Finset.univ.filter (fun u : Fin n => z u = j ∧ H.Adj v u)).card := by
    intro i j hij v hv
    let w : Fin n → Fin q := fun u => if u = v then j else z u
    have hnp : ¬ ∃ g : Equiv.Perm (Fin q), ∀ u, w u = g (z u) := by
      rintro ⟨g, hg⟩
      have hai : 2 ≤ a i := le_trans hk (ha i)
      have hcard_pos : 1 ≤ ((Finset.univ.filter (fun u : Fin n => z u = i)).erase v).card := by
        have hvmem : v ∈ Finset.univ.filter (fun u : Fin n => z u = i) := by simp [hv]
        have := Finset.card_erase_of_mem hvmem
        change _ ≤ (Finset.univ.filter (fun u : Fin n => z u = i)).card at hai
        omega
      rw [Finset.one_le_card] at hcard_pos
      rcases hcard_pos with ⟨u, hu⟩
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hwu' : z u = g (z u) := by
        have := hg u
        dsimp only [w] at this
        simpa [hu.1] using this
      have hwv' : j = g (z v) := by
        have := hg v
        dsimp only [w] at this
        simpa using this
      rw [hu.2] at hwu'
      rw [hv] at hwv'
      exact hij (hwu'.trans hwv'.symm)
    have hcost := hH_stable w hnp
    refine le_trans hcost ?_
    refine Finset.card_le_card_of_injOn (fun (uv : Fin n × Fin n) => if uv.1 = v then uv.2 else uv.1) ?_ ?_
    · intro uv huv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      rcases huv with ⟨hlt, hadj, heq⟩
      have hzne : z uv.1 ≠ z uv.2 := hH_prop uv.1 uv.2 hadj
      by_cases h1 : uv.1 = v
      · have h2 : uv.2 ≠ v := by rintro rfl; exact ne_of_lt hlt h1
        have heq' : j = z uv.2 := by
          dsimp only [w] at heq
          simp only [h1, h2, ite_true, ite_false] at heq
          exact heq
        simp only [h1, ite_true]
        rw [← h1]
        exact ⟨heq'.symm, hadj⟩
      · by_cases h2 : uv.2 = v
        · have heq' : z uv.1 = j := by
            dsimp only [w] at heq
            simp only [h1, h2, ite_true, ite_false] at heq
            exact heq
          simp only [h1, ite_false]
          rw [← h2]
          exact ⟨heq', hadj.symm⟩
        · exfalso
          dsimp only [w] at heq
          simp only [h1, h2, ite_false] at heq
          exact hzne heq
    · intro uv1 huv1 uv2 huv2 hfeq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at huv1 huv2
      rcases huv1 with ⟨hlt1, hadj1, heq1⟩
      rcases huv2 with ⟨hlt2, hadj2, heq2⟩
      have hzne1 : z uv1.1 ≠ z uv1.2 := hH_prop uv1.1 uv1.2 hadj1
      have hzne2 : z uv2.1 ≠ z uv2.2 := hH_prop uv2.1 uv2.2 hadj2
      by_cases h1a : uv1.1 = v <;> by_cases h2a : uv2.1 = v
      · dsimp only at hfeq
        simp only [h1a, h2a, ite_true] at hfeq
        ext <;> [exact congrArg Fin.val (h1a.trans h2a.symm); exact congrArg Fin.val hfeq]
      · have h2b : uv2.2 = v := by
          by_contra h2b
          dsimp only [w] at heq2
          simp only [h2a, h2b, ite_false] at heq2
          exact hzne2 heq2
        dsimp only at hfeq
        simp only [h1a, h2a, ite_true, ite_false] at hfeq
        exfalso
        rw [h1a] at hlt1
        rw [h2b] at hlt2
        rw [hfeq] at hlt1
        exact lt_asymm hlt1 hlt2
      · have h1b : uv1.2 = v := by
          by_contra h1b
          dsimp only [w] at heq1
          simp only [h1a, h1b, ite_false] at heq1
          exact hzne1 heq1
        dsimp only at hfeq
        simp only [h1a, h2a, ite_true, ite_false] at hfeq
        exfalso
        rw [h1b] at hlt1
        rw [h2a] at hlt2
        rw [← hfeq] at hlt2
        exact lt_asymm hlt1 hlt2
      · have h1b : uv1.2 = v := by
          by_contra h1b
          dsimp only [w] at heq1
          simp only [h1a, h1b, ite_false] at heq1
          exact hzne1 heq1
        have h2b : uv2.2 = v := by
          by_contra h2b
          dsimp only [w] at heq2
          simp only [h2a, h2b, ite_false] at heq2
          exact hzne2 heq2
        dsimp only at hfeq
        simp only [h1a, h2a, ite_false] at hfeq
        ext <;> [exact congrArg Fin.val hfeq; exact congrArg Fin.val (h1b.trans h2b.symm)]
  let block : Fin q → Fin q → Finset (Fin n × Fin n) := fun i j =>
    Finset.univ.filter (fun uv => z uv.1 = i ∧ z uv.2 = j ∧ H.Adj uv.1 uv.2)
  have hblock_left : ∀ i j : Fin q, i ≠ j → k * a i ≤ (block i j).card := by
    intro i j hij
    have hsum : (Finset.univ.filter (fun v : Fin n => z v = i)).sum
        (fun v => (Finset.univ.filter (fun u : Fin n => z u = j ∧ H.Adj v u)).card) =
        (block i j).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp.1, hp.2.1, hp.2.2⟩
      · intro p1 _ p2 _ h
        cases p1; cases p2
        simp only [Prod.mk.injEq] at h
        congr 1 <;> first | exact h.1 | exact h.2
      · intro uv huv
        simp only [block, Finset.mem_filter, Finset.mem_univ, true_and] at huv
        exact ⟨⟨uv.1, uv.2⟩, by simp [huv], rfl⟩
    calc k * a i
        = (Finset.univ.filter (fun v : Fin n => z v = i)).sum (fun _ => k) := by
          simp [a, mul_comm]
      _ ≤ (Finset.univ.filter (fun v : Fin n => z v = i)).sum
            (fun v => (Finset.univ.filter (fun u : Fin n => z u = j ∧ H.Adj v u)).card) := by
          refine Finset.sum_le_sum ?_
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact hdeg i j hij v hv
      _ = (block i j).card := hsum
  have hblock_symm : ∀ i j : Fin q, (block i j).card = (block j i).card := by
    intro i j
    refine Finset.card_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_
    · intro uv huv
      simp only [block, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      exact ⟨huv.2.1, huv.1, huv.2.2.symm⟩
    · intro uv1 _ uv2 _ h
      ext <;> simp only [Prod.mk.injEq] at h <;> tauto
    · intro uv huv
      simp only [block, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      exact ⟨(uv.2, uv.1), by simp [block, huv.2.1, huv.1, huv.2.2.symm], rfl⟩
  have hblock_max : ∀ i j : Fin q, i ≠ j → k * max (a i) (a j) ≤ (block i j).card := by
    intro i j hij
    rw [mul_max_of_nonneg _ _ (Nat.zero_le k)]
    refine max_le (hblock_left i j hij) ?_
    rw [hblock_symm i j]
    exact hblock_left j i hij.symm
  have h2 : 2 * (k * (Finset.univ : Finset (Fin q × Fin q)).sum (fun ij =>
      if ij.1 < ij.2 then max (a ij.1) (a ij.2) else 0)) ≤ 2 * H.edgeFinset.card := by
    rw [mul_left_comm, two_mul_ordered_sum (fun i j => max (a i) (a j)) (fun i j => max_comm (a i) (a j))]
    rw [Finset.mul_sum]
    have hsum_eq : (Finset.univ : Finset (Fin q × Fin q)).sum
        (fun ij => if ij.1 ≠ ij.2 then (block ij.1 ij.2).card else 0) =
        (Finset.univ.filter (fun uv : Fin n × Fin n => H.Adj uv.1 uv.2)).card := by
      rw [← Finset.sum_filter]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, block] at hp ⊢
        exact hp.2.2.2
      · intro p1 hp1 p2 hp2 h
        rcases p1 with ⟨f1, s1⟩; rcases p2 with ⟨f2, s2⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, block] at hp1 hp2
        rcases hp1 with ⟨_, hz1a, hz1b, _⟩
        rcases hp2 with ⟨_, hz2a, hz2b, _⟩
        dsimp only at h hz1a hz1b hz2a hz2b
        have hfst : f1 = f2 := by
          ext <;> [exact congrArg Fin.val (hz1a.symm.trans (h ▸ hz2a));
                   exact congrArg Fin.val (hz1b.symm.trans (h ▸ hz2b))]
        subst hfst
        subst h
        rfl
      · intro uv huv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
        refine ⟨⟨(z uv.1, z uv.2), uv⟩, ?_, rfl⟩
        simp [block, hH_prop uv.1 uv.2 huv, huv]
    rw [two_mul_edgeFinset_card H, ← hsum_eq]
    refine Finset.sum_le_sum ?_
    intro ij _
    split_ifs with hij
    · exact hblock_max ij.1 ij.2 hij
    · simp only [mul_zero, le_refl]
  exact Nat.le_of_mul_le_mul_left h2 (by norm_num)

end LowerBound

section Circulant

open Classical

def circAdj (r k : ℕ) (x y : ℕ) : Prop :=
  ∃ s : Fin k, (x + s.val) % r = y

lemma mod_sub_mod_eq {r a b : ℕ} (ha : a < r) (hb : b < r) :
    (a + b) % r = if a + b < r then a + b else a + b - r := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hlt : a + b - r < r := by omega
    have hadd : a + b = r + (a + b - r) := by omega
    conv_lhs => rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]

lemma mod_add_inj {r a b1 b2 : ℕ} (hr : 0 < r) (hb1 : b1 < r) (hb2 : b2 < r)
    (h : (a + b1) % r = (a + b2) % r) : b1 = b2 := by
  rw [Nat.add_mod a b1, Nat.mod_eq_of_lt hb1] at h
  rw [Nat.add_mod a b2, Nat.mod_eq_of_lt hb2] at h
  have ha' : a % r < r := Nat.mod_lt a hr
  rw [mod_sub_mod_eq ha' hb1, mod_sub_mod_eq ha' hb2] at h
  split_ifs at h <;> omega

lemma dist_mod_eq {r j x : ℕ} (hj : j < r) (hx : x < r) :
    (j + r - x) % r = if j < x then j + r - x else j - x := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · have hadd : j + r - x = r + (j - x) := by omega
    rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

lemma circAdj_rev {r k : ℕ} (hr : k ≤ r) {x y : ℕ} (hx : x < r) (hy : y < r) :
    circAdj r k x y ↔ circAdj r k (r - 1 - y) (r - 1 - x) := by
  constructor <;> rintro ⟨s, hs⟩ <;> refine ⟨s, ?_⟩
  · have hs_lt : s.val < r := lt_of_lt_of_le s.isLt hr
    rw [mod_sub_mod_eq hx hs_lt] at hs
    rw [mod_sub_mod_eq (by omega) hs_lt]
    split_ifs at hs ⊢ <;> omega
  · have hs_lt : s.val < r := lt_of_lt_of_le s.isLt hr
    rw [mod_sub_mod_eq (by omega) hs_lt] at hs
    rw [mod_sub_mod_eq hx hs_lt]
    split_ifs at hs ⊢ <;> omega

lemma circNbrs_card {r k : ℕ} (hr : k ≤ r) (hk : 1 ≤ k) (x : ℕ) :
    (Finset.univ.filter (fun y : Fin r => circAdj r k x y.val)).card = k := by
  have hrpos : 0 < r := lt_of_lt_of_le hk hr
  calc (Finset.univ.filter (fun y : Fin r => circAdj r k x y.val)).card
      = (Finset.univ : Finset (Fin k)).card := by
        refine (Finset.card_bij (fun s _ => ⟨(x + s.val) % r, Nat.mod_lt _ hrpos⟩) ?_ ?_ ?_).symm
        · intro s _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨s, rfl⟩
        · intro s1 _ s2 _ h
          ext
          exact mod_add_inj hrpos (lt_of_lt_of_le s1.isLt hr) (lt_of_lt_of_le s2.isLt hr) (congrArg Fin.val h)
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          rcases hy with ⟨s, hs⟩
          exact ⟨s, Finset.mem_univ s, Fin.ext hs⟩
    _ = k := Finset.card_fin k

lemma circRevNbrs_card_finr {r k : ℕ} (hr : k ≤ r) (hk : 1 ≤ k) (y : Fin r) :
    (Finset.univ.filter (fun x : Fin r => circAdj r k x.val y.val)).card = k := by
  have h1 : (Finset.univ.filter (fun x : Fin r => circAdj r k x.val y.val)).card =
      (Finset.univ.filter (fun x : Fin r => circAdj r k (r - 1 - y.val) x.val)).card := by
    refine Finset.card_bij (fun x _ => ⟨r - 1 - x.val, by omega⟩) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (circAdj_rev hr x.isLt y.isLt).mp hx
    · intro x1 _ x2 _ h
      ext
      have := congrArg Fin.val h
      dsimp only at this
      omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨⟨r - 1 - x.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [circAdj_rev hr (by omega) y.isLt]
        have : r - 1 - (r - 1 - x.val) = x.val := by omega
        rwa [this]
      · ext; dsimp only; omega
  rw [h1, circNbrs_card hr hk]

lemma circRevNbrs_card {m r k : ℕ} (hm : r ≤ m) (hr : k ≤ r) (hk : 1 ≤ k) (y : Fin r) :
    k ≤ (Finset.univ.filter (fun x : Fin m => circAdj r k x.val y.val)).card := by
  calc k = (Finset.univ.filter (fun x : Fin r => circAdj r k x.val y.val)).card :=
        (circRevNbrs_card_finr hr hk y).symm
    _ ≤ (Finset.univ.filter (fun x : Fin m => circAdj r k x.val y.val)).card := by
        refine Finset.card_le_card_of_injOn (fun x => ⟨x.val, lt_of_lt_of_le x.isLt hm⟩) ?_ ?_
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx
        · intro x1 _ x2 _ h
          exact Fin.ext (@congrArg (Fin m) ℕ _ _ Fin.val h)

lemma circ_expansion {r k : ℕ} (hr : k ≤ r) (hk : 1 ≤ k) (X : Finset (Fin r)) (hX : X.Nonempty) :
    min r (X.card + k - 1) ≤
      (Finset.univ.filter (fun y : Fin r => ∃ x ∈ X, circAdj r k x.val y.val)).card := by
  let N := Finset.univ.filter (fun y : Fin r => ∃ x ∈ X, circAdj r k x.val y.val)
  change min r (X.card + k - 1) ≤ N.card
  by_cases hfull : N = Finset.univ
  · rw [hfull, Finset.card_fin]
    exact min_le_left r _
  · have hex : ∃ j : Fin r, j ∉ N := by
      by_contra h
      exact hfull (Finset.eq_univ_iff_forall.mpr (fun x => by_contra (fun hx => h ⟨x, hx⟩)))
    rcases hex with ⟨j, hj⟩
    let d : Fin r → ℕ := fun x => (j.val + r - x.val) % r
    have hd_ge : ∀ x ∈ X, k ≤ d x := by
      intro x hx
      by_contra hlt
      have hlt' : d x < k := Nat.lt_of_not_le hlt
      have hmem : j ∈ N := by
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨x, hx, ⟨⟨d x, hlt'⟩, ?_⟩⟩
        change (x.val + d x) % r = j.val
        dsimp only [d]
        rw [dist_mod_eq j.isLt x.isLt]
        split_ifs
        · have : x.val + (j.val + r - x.val) = r + j.val := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
        · have : x.val + (j.val - x.val) = j.val := by omega
          rw [this, Nat.mod_eq_of_lt j.isLt]
      exact hj hmem
    obtain ⟨x0, hx0, hx0_min⟩ := Finset.exists_min_image X d hX
    have hx0_ge : k ≤ d x0 := hd_ge x0 hx0
    have hrpos : 0 < r := lt_of_lt_of_le hk hr
    have hd_lt : d x0 < r := Nat.mod_lt _ hrpos
    let f : Fin (k - 1) → Fin r := fun t => ⟨(x0.val + (t.val + 1)) % r, Nat.mod_lt _ hrpos⟩
    let Y : Finset (Fin r) := Finset.univ.image f
    have hY_card : Y.card = k - 1 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_fin (k - 1)
      · intro t1 t2 h
        have heq : (x0.val + (t1.val + 1)) % r = (x0.val + (t2.val + 1)) % r := congrArg Fin.val h
        have hinj := mod_add_inj hrpos (by omega : t1.val + 1 < r) (by omega : t2.val + 1 < r) heq
        ext; omega
    have hY_sub : Y ⊆ N := by
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨t, _, rfl⟩
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x0, hx0, ⟨⟨t.val + 1, by omega⟩, rfl⟩⟩
    have hX_sub : X ⊆ N := by
      intro x hx
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, hx, ⟨⟨0, hk⟩, by simp [Nat.mod_eq_of_lt x.isLt]⟩⟩
    have hdisj : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro y hyX hyY
      rw [Finset.mem_image] at hyY
      rcases hyY with ⟨t, _, rfl⟩
      have hmin := hx0_min (f t) hyX
      have hy_val : (f t).val = if x0.val + (t.val + 1) < r then x0.val + (t.val + 1)
          else x0.val + (t.val + 1) - r := mod_sub_mod_eq x0.isLt (by omega)
      have hx0_d : d x0 = if j.val < x0.val then j.val + r - x0.val else j.val - x0.val :=
        dist_mod_eq j.isLt x0.isLt
      have hft_d : d (f t) = if j.val < (f t).val then j.val + r - (f t).val else j.val - (f t).val :=
        dist_mod_eq j.isLt (f t).isLt
      change d x0 ≤ d (f t) at hmin
      rw [hx0_d] at hx0_ge hmin
      rw [hft_d, hy_val] at hmin
      split_ifs at hx0_ge hmin <;> omega
    have hunion : X ∪ Y ⊆ N := Finset.union_subset hX_sub hY_sub
    have hle := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, hY_card] at hle
    exact le_trans (min_le_right _ _) (by omega)

lemma circ_edge_ge_nbrs {r k : ℕ} (hr : k ≤ r) (hk : 1 ≤ k) (X Y : Finset (Fin r))
    (hX : X.Nonempty) :
    min r (X.card + k - 1) + Y.card ≤
      ((X ×ˢ Y).filter (fun xy => circAdj r k xy.1.val xy.2.val)).card + r := by
  let N := Finset.univ.filter (fun y : Fin r => ∃ x ∈ X, circAdj r k x.val y.val)
  have h1 : (N ∩ Y).card ≤ ((X ×ˢ Y).filter (fun xy => circAdj r k xy.1.val xy.2.val)).card := by
    have hspec : ∀ y ∈ N ∩ Y, ∃ x ∈ X, circAdj r k x.val y.val := by
      intro y hy
      rw [Finset.mem_inter] at hy
      have hyN := hy.1
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hyN
      exact hyN
    refine Finset.card_le_card_of_injOn
      (fun y => if hy : y ∈ N ∩ Y then (Classical.choose (hspec y hy), y) else (⟨0, lt_of_lt_of_le hk hr⟩, y)) ?_ ?_
    · intro y hy
      have hy' : y ∈ N ∩ Y := hy
      have hch := Classical.choose_spec (hspec y hy')
      have hyY : y ∈ Y := (Finset.mem_inter.mp hy').2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      rw [dite_eq_left_of_eq_true (eq_true hy')]
      exact ⟨⟨hch.1, hyY⟩, hch.2⟩
    · intro y1 hy1 y2 hy2 heq
      have hy1' : y1 ∈ N ∩ Y := hy1
      have hy2' : y2 ∈ N ∩ Y := hy2
      dsimp only at heq
      rw [dite_eq_left_of_eq_true (eq_true hy1'), dite_eq_left_of_eq_true (eq_true hy2')] at heq
      exact (Prod.mk.injEq _ _ _ _).mp heq |>.2
  have h2 := Finset.card_inter_add_card_union N Y
  have h3 : (N ∪ Y).card ≤ r := by
    calc (N ∪ Y).card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
      _ = r := Finset.card_fin r
  have h4 := circ_expansion hr hk X hX
  change min r (X.card + k - 1) ≤ N.card at h4
  omega

lemma circ_two_color_one_side {r k : ℕ} (hk : 2 ≤ k) (hr : k < r)
    (X0 X1 Y0 Y1 : Finset (Fin r))
    (hX : Disjoint X0 X1) (hY : Disjoint Y0 Y1)
    (hX0 : X0.Nonempty) (hX1 : X1.Nonempty) (hY0 : Y0.Nonempty) (_hY1 : Y1.Nonempty)
    (hX0big : r < X0.card + k - 1) (hX1small : X1.card + k - 1 ≤ r) :
    (3 ≤ k → k + 1 ≤ (r - (X0.card + X1.card)) + (r - (Y0.card + Y1.card)) +
      ((X0 ×ˢ Y0).filter (fun xy => circAdj r k xy.1.val xy.2.val)).card +
      ((X1 ×ˢ Y1).filter (fun xy => circAdj r k xy.1.val xy.2.val)).card) ∧
    k ≤ (r - (X0.card + X1.card)) + (r - (Y0.card + Y1.card)) +
      ((X0 ×ˢ Y0).filter (fun xy => circAdj r k xy.1.val xy.2.val)).card +
      ((X1 ×ˢ Y1).filter (fun xy => circAdj r k xy.1.val xy.2.val)).card := by
  let r0 := r - (X0.card + X1.card)
  let r1 := r - (Y0.card + Y1.card)
  let e0 := ((X0 ×ˢ Y0).filter (fun xy => circAdj r k xy.1.val xy.2.val)).card
  let e1 := ((X1 ×ˢ Y1).filter (fun xy => circAdj r k xy.1.val xy.2.val)).card
  have hXsum : X0.card + X1.card ≤ r := by
    rw [← Finset.card_union_of_disjoint hX]
    exact (Finset.card_le_univ _).trans_eq (Finset.card_fin r)
  have hYsum : Y0.card + Y1.card ≤ r := by
    rw [← Finset.card_union_of_disjoint hY]
    exact (Finset.card_le_univ _).trans_eq (Finset.card_fin r)
  have he0 := circ_edge_ge_nbrs (le_of_lt hr) (by omega) X0 Y0 hX0
  have he1 := circ_edge_ge_nbrs (le_of_lt hr) (by omega) X1 Y1 hX1
  rw [min_eq_left (le_of_lt hX0big)] at he0
  rw [min_eq_right hX1small] at he1
  have hX1_pos : 1 ≤ X1.card := Finset.Nonempty.card_pos hX1
  have hbase : k ≤ r0 + r1 + e0 + e1 := by
    change r + Y0.card ≤ e0 + r at he0
    change X1.card + k - 1 + Y1.card ≤ e1 + r at he1
    omega
  refine ⟨?_, hbase⟩
  intro hk3
  by_cases hcond : 1 ≤ r0 ∨ 2 ≤ X1.card
  · change r + Y0.card ≤ e0 + r at he0
    change X1.card + k - 1 + Y1.card ≤ e1 + r at he1
    omega
  · have hr0 : r0 = 0 := by omega
    have hX1card : X1.card = 1 := by omega
    have hX10 : X0.card + 1 = r := by omega
    have hY0_nbr : ∀ y ∈ Y0, k - 1 ≤ (X0.filter (fun x => circAdj r k x.val y.val)).card := by
      intro y _
      have hfull := circRevNbrs_card_finr (le_of_lt hr) (by omega) y
      have hsub : Finset.univ.filter (fun x : Fin r => circAdj r k x.val y.val) ⊆
          (X0.filter (fun x => circAdj r k x.val y.val)) ∪ X1 := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        by_cases hx0 : x ∈ X0
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx0, hx⟩)
        · have hx1 : x ∈ X1 := by
            have huniv : X0 ∪ X1 = Finset.univ := by
              refine Finset.eq_univ_of_card _ ?_
              rw [Finset.card_union_of_disjoint hX]
              simp only [Fintype.card_fin]
              omega
            have hmem : x ∈ X0 ∪ X1 := huniv ▸ Finset.mem_univ x
            rw [Finset.mem_union] at hmem
            exact hmem.resolve_left hx0
          exact Finset.mem_union_right _ hx1
      have hle := Finset.card_le_card hsub
      have hle2 := le_trans hle (Finset.card_union_le _ _)
      rw [hfull, hX1card] at hle2
      omega
    have he0_deg : (k - 1) * Y0.card ≤ e0 := by
      have he0_eq : e0 = Y0.sum (fun y => (X0.filter (fun x => circAdj r k x.val y.val)).card) := by
        dsimp only [e0]
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun xy _ => ⟨xy.2, xy.1⟩) ?_ ?_ ?_
        · intro xy hxy
          simp only [Finset.mem_filter, Finset.mem_product] at hxy
          simp only [Finset.mem_sigma, Finset.mem_filter]
          exact ⟨hxy.1.2, hxy.1.1, hxy.2⟩
        · intro xy1 _ xy2 _ h
          cases xy1; cases xy2
          simp only [Sigma.mk.inj_iff] at h
          ext <;> [exact congrArg Fin.val (eq_of_heq h.2); exact congrArg Fin.val h.1]
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_filter] at hp
          exact ⟨(p.2, p.1), by simp [hp.1, hp.2.1, hp.2.2], rfl⟩
      calc (k - 1) * Y0.card
          = Y0.sum (fun _ => k - 1) := by simp [mul_comm]
        _ ≤ Y0.sum (fun y => (X0.filter (fun x => circAdj r k x.val y.val)).card) :=
            Finset.sum_le_sum hY0_nbr
        _ = e0 := he0_eq.symm
    by_cases hY0_big : 2 ≤ Y0.card
    · have hk1 : 2 * (k - 1) ≤ (k - 1) * Y0.card := by
        rw [mul_comm 2 (k - 1)]
        exact Nat.mul_le_mul_left (k - 1) hY0_big
      omega
    · have hY0card : Y0.card = 1 := by
        have := Finset.Nonempty.card_pos hY0
        omega
      rw [hY0card, mul_one] at he0_deg
      rcases Finset.card_eq_one.mp hX1card with ⟨x1, hx1⟩
      have hx1_nbr : k ≤ (Finset.univ.filter (fun y : Fin r => circAdj r k x1.val y.val)).card :=
        (circNbrs_card (le_of_lt hr) (by omega) x1.val).ge
      have hsub1 : Finset.univ.filter (fun y : Fin r => circAdj r k x1.val y.val) ⊆
          (Y1.filter (fun y => circAdj r k x1.val y.val)) ∪ Y0 ∪ (Finset.univ \ (Y0 ∪ Y1)) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        by_cases hy0 : y ∈ Y0
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hy0)
        · by_cases hy1 : y ∈ Y1
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy1, hy⟩))
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hy0, hy1]⟩)
      have hle1 := Finset.card_le_card hsub1
      have hle2 := le_trans hle1 (Finset.card_union_le _ _)
      have hle3 := le_trans hle2 (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have hsdiff : (Finset.univ \ (Y0 ∪ Y1)).card = r1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, Finset.card_union_of_disjoint hY]
      have he1_ge : (Y1.filter (fun y => circAdj r k x1.val y.val)).card ≤ e1 := by
        dsimp only [e1]
        rw [hx1]
        refine Finset.card_le_card_of_injOn (fun y => (x1, y)) ?_ ?_
        · intro y hy
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hy ⊢
          exact ⟨⟨by simp, hy.1⟩, hy.2⟩
        · intro y1 _ y2 _ h
          exact (Prod.mk.injEq _ _ _ _).mp h |>.2
      rw [hsdiff, hY0card] at hle3
      omega

lemma circ_two_color_cost {r k : ℕ} (hk : 2 ≤ k) (hr : k < r)
    (X0 X1 Y0 Y1 : Finset (Fin r))
    (hX : Disjoint X0 X1) (hY : Disjoint Y0 Y1)
    (hX0 : X0.Nonempty) (hX1 : X1.Nonempty) (hY0 : Y0.Nonempty) (hY1 : Y1.Nonempty) :
    (3 ≤ k → k + 1 ≤ (r - (X0.card + X1.card)) + (r - (Y0.card + Y1.card)) +
      ((X0 ×ˢ Y0).filter (fun xy => circAdj r k xy.1.val xy.2.val)).card +
      ((X1 ×ˢ Y1).filter (fun xy => circAdj r k xy.1.val xy.2.val)).card) ∧
    k ≤ (r - (X0.card + X1.card)) + (r - (Y0.card + Y1.card)) +
      ((X0 ×ˢ Y0).filter (fun xy => circAdj r k xy.1.val xy.2.val)).card +
      ((X1 ×ˢ Y1).filter (fun xy => circAdj r k xy.1.val xy.2.val)).card := by
  let r0 := r - (X0.card + X1.card)
  let r1 := r - (Y0.card + Y1.card)
  let e0 := ((X0 ×ˢ Y0).filter (fun xy => circAdj r k xy.1.val xy.2.val)).card
  let e1 := ((X1 ×ˢ Y1).filter (fun xy => circAdj r k xy.1.val xy.2.val)).card
  have hXsum : X0.card + X1.card ≤ r := by
    rw [← Finset.card_union_of_disjoint hX]
    exact (Finset.card_le_univ _).trans_eq (Finset.card_fin r)
  have hYsum : Y0.card + Y1.card ≤ r := by
    rw [← Finset.card_union_of_disjoint hY]
    exact (Finset.card_le_univ _).trans_eq (Finset.card_fin r)
  by_cases h0 : X0.card + k - 1 ≤ r
  · by_cases h1 : X1.card + k - 1 ≤ r
    · have he0 := circ_edge_ge_nbrs (le_of_lt hr) (by omega) X0 Y0 hX0
      have he1 := circ_edge_ge_nbrs (le_of_lt hr) (by omega) X1 Y1 hX1
      rw [min_eq_right h0] at he0
      rw [min_eq_right h1] at he1
      change X0.card + k - 1 + Y0.card ≤ e0 + r at he0
      change X1.card + k - 1 + Y1.card ≤ e1 + r at he1
      refine ⟨fun hk3 => by omega, by omega⟩
    · have h1' : r < X1.card + k - 1 := Nat.lt_of_not_le h1
      have hsym := circ_two_color_one_side hk hr X1 X0 Y1 Y0 hX.symm hY.symm hX1 hX0 hY1 hY0 h1' h0
      have hadd1 : X1.card + X0.card = X0.card + X1.card := add_comm _ _
      have hadd2 : Y1.card + Y0.card = Y0.card + Y1.card := add_comm _ _
      rw [hadd1, hadd2] at hsym
      exact ⟨fun hk3 => by linarith [hsym.1 hk3], by linarith [hsym.2]⟩
  · have h0' : r < X0.card + k - 1 := Nat.lt_of_not_le h0
    by_cases h1 : X1.card + k - 1 ≤ r
    · exact circ_two_color_one_side hk hr X0 X1 Y0 Y1 hX hY hX0 hX1 hY0 hY1 h0' h1
    · have h1' : r < X1.card + k - 1 := Nat.lt_of_not_le h1
      have he0 := circ_edge_ge_nbrs (le_of_lt hr) (by omega) X0 Y0 hX0
      have he1 := circ_edge_ge_nbrs (le_of_lt hr) (by omega) X1 Y1 hX1
      rw [min_eq_left (le_of_lt h0')] at he0
      rw [min_eq_left (le_of_lt h1')] at he1
      change r + Y0.card ≤ e0 + r at he0
      change r + Y1.card ≤ e1 + r at he1
      refine ⟨fun _ => by omega, by omega⟩

lemma circ_del_one_proper {m r k : ℕ} (hk : 3 ≤ k) (hr : k < r) (hm : r ≤ m)
    {C : Type*} [DecidableEq C] (wA : Fin m → C) (wB : Fin r → C)
    (xDel : Option (Fin m)) (yDel : Option (Fin r))
    (hdel : (if xDel.isSome then 1 else 0) + (if yDel.isSome then 1 else 0) ≤ 1)
    (hcolors : ((Finset.univ.filter (fun x : Fin m => some x ≠ xDel)).image wA ∪
                (Finset.univ.filter (fun y : Fin r => some y ≠ yDel)).image wB).card ≤ 2)
    (hproper : ∀ x : Fin m, some x ≠ xDel → ∀ y : Fin r, some y ≠ yDel →
      circAdj r k x.val y.val → wA x ≠ wB y) :
    ∃ a b : C, a ≠ b ∧
      (∀ x : Fin m, some x ≠ xDel → wA x = a) ∧
      (∀ y : Fin r, some y ≠ yDel → wB y = b) := by
  let A' := Finset.univ.filter (fun x : Fin m => some x ≠ xDel)
  let B' := Finset.univ.filter (fun y : Fin r => some y ≠ yDel)
  have hB_ne : B'.Nonempty := by
    have hcard : 3 ≤ B'.card := by
      have : r - 1 ≤ B'.card := by
        rcases yDel with _ | y0
        · have : B' = Finset.univ := by ext y; simp [B']
          rw [this, Finset.card_fin]; omega
        · have : B' = Finset.univ.erase y0 := by ext y; simp [B', Finset.mem_erase]
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ y0), Finset.card_fin]
      omega
    exact Finset.card_pos.mp (by omega)
  have htwo : ∀ c1 c2 c3 : C,
      c1 ∈ A'.image wA ∪ B'.image wB →
      c2 ∈ A'.image wA ∪ B'.image wB →
      c3 ∈ A'.image wA ∪ B'.image wB →
      c1 ≠ c2 → c1 ≠ c3 → c2 = c3 := by
    intro c1 c2 c3 h1 h2 h3 h12 h13
    by_contra h23
    have hsub : {c1, c2, c3} ⊆ A'.image wA ∪ B'.image wB := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hsub
    change (A'.image wA ∪ B'.image wB).card ≤ 2 at hcolors
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton] at hcard
    omega
  have hstep1 : ∀ y1 y2 : Fin r, some y1 ≠ yDel → some y2 ≠ yDel →
      y2.val = (y1.val + 1) % r → wB y1 = wB y2 := by
    intro y1 y2 hy1 hy2 hy12
    let x0 : Fin m := ⟨y1.val, lt_of_lt_of_le y1.isLt hm⟩
    let x1 : Fin m := ⟨(y1.val + r - 1) % r, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hm⟩
    have hx01 : x0 ≠ x1 := by
      intro h
      have heq := congrArg Fin.val h
      dsimp only [x0, x1] at heq
      rw [dist_mod_eq (by omega : y1.val < r) (by omega : 1 < r)] at heq
      split_ifs at heq <;> omega
    have hex : ∃ x : Fin m, some x ≠ xDel ∧ (x = x0 ∨ x = x1) := by
      by_cases hx0 : some x0 ≠ xDel
      · exact ⟨x0, hx0, Or.inl rfl⟩
      · refine ⟨x1, ?_, Or.inr rfl⟩
        intro h
        apply hx01
        have hx0' : some x0 = xDel := by by_contra hn; exact hx0 hn
        exact Option.some_injective _ (hx0'.trans h.symm)
    rcases hex with ⟨x, hxA, hx_eq⟩
    have hadj1 : circAdj r k x.val y1.val := by
      rcases hx_eq with rfl | rfl
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp [x0, Nat.mod_eq_of_lt y1.isLt]
      · refine ⟨⟨1, by omega⟩, ?_⟩
        dsimp only [x1]
        rw [dist_mod_eq y1.isLt (by omega : 1 < r)]
        split_ifs with h
        · have : y1.val + r - 1 + 1 = r + y1.val := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt y1.isLt]
        · have : y1.val - 1 + 1 = y1.val := by omega
          rw [this, Nat.mod_eq_of_lt y1.isLt]
    have hadj2 : circAdj r k x.val y2.val := by
      rw [hy12]
      rcases hx_eq with rfl | rfl
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · refine ⟨⟨2, by omega⟩, ?_⟩
        dsimp only [x1]
        have hadd : y1.val + r - 1 + 2 = r + (y1.val + 1) := by omega
        rw [Nat.mod_add_mod, hadd, Nat.add_mod_left]
    have hne1 := hproper x hxA y1 hy1 hadj1
    have hne2 := hproper x hxA y2 hy2 hadj2
    exact htwo (wA x) (wB y1) (wB y2)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩)))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1⟩)))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2⟩)))
      hne1 hne2
  have hstep2 : ∀ y1 y2 : Fin r, some y1 ≠ yDel → some y2 ≠ yDel →
      y2.val = (y1.val + 2) % r → xDel = none → wB y1 = wB y2 := by
    intro y1 y2 hy1 hy2 hy12 hxnone
    let x0 : Fin m := ⟨y1.val, lt_of_lt_of_le y1.isLt hm⟩
    have hxA : some x0 ≠ xDel := by rw [hxnone]; simp
    have hadj1 : circAdj r k x0.val y1.val := ⟨⟨0, by omega⟩, by simp [x0, Nat.mod_eq_of_lt y1.isLt]⟩
    have hadj2 : circAdj r k x0.val y2.val := ⟨⟨2, by omega⟩, by simp [x0, hy12]⟩
    exact htwo (wA x0) (wB y1) (wB y2)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩)))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1⟩)))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2⟩)))
      (hproper x0 hxA y1 hy1 hadj1) (hproper x0 hxA y2 hy2 hadj2)
  rcases hB_ne with ⟨y0, hy0⟩
  simp only [B', Finset.mem_filter, Finset.mem_univ, true_and] at hy0
  have hwalk : ∀ t : ℕ, t < r → ∀ hy : some (⟨(y0.val + t) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) ≠ yDel,
      wB ⟨(y0.val + t) % r, Nat.mod_lt _ (by omega)⟩ = wB y0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rcases t with _ | t
      · intro _ _
        have : (⟨(y0.val + 0) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = y0 := by
          ext; simp [Nat.mod_eq_of_lt y0.isLt]
        rw [this]
      · intro ht ht_mem
        let yt : Fin r := ⟨(y0.val + t) % r, Nat.mod_lt _ (by omega)⟩
        let yt1 : Fin r := ⟨(y0.val + (t + 1)) % r, Nat.mod_lt _ (by omega)⟩
        have hyt1_eq : yt1.val = (yt.val + 1) % r := by
          dsimp only [yt, yt1]
          rw [Nat.mod_add_mod, ← add_assoc]
        by_cases hyt : some yt ≠ yDel
        · exact (hstep1 yt yt1 hyt ht_mem hyt1_eq).symm.trans (ih t (by omega) (by omega) hyt)
        · have hyt_eq : some yt = yDel := by by_contra hn; exact hyt hn
          have hy_some : yDel.isSome := by rw [← hyt_eq]; rfl
          have hxnone : xDel = none := by
            rcases xDel with _ | xd
            · rfl
            · exfalso; simp [hy_some] at hdel
          have ht_pos : 1 ≤ t := by
            by_contra h0
            have ht0 : t = 0 := by omega
            have : yt = y0 := by ext; simp [yt, ht0, Nat.mod_eq_of_lt y0.isLt]
            rw [this] at hyt_eq
            exact hy0 hyt_eq
          let ytm1 : Fin r := ⟨(y0.val + (t - 1)) % r, Nat.mod_lt _ (by omega)⟩
          have hytm1 : some ytm1 ≠ yDel := by
            intro h
            have heq : ytm1 = yt := Option.some_injective _ (h.trans hyt_eq.symm)
            have hval := congrArg Fin.val heq
            dsimp only [ytm1, yt] at hval
            have hinj := mod_add_inj (by omega : 0 < r) (by omega : t - 1 < r) (by omega : t < r) hval
            omega
          have hyt1_eq2 : yt1.val = (ytm1.val + 2) % r := by
            dsimp only [ytm1, yt1]
            rw [Nat.mod_add_mod]
            have : y0.val + (t - 1) + 2 = y0.val + (t + 1) := by omega
            rw [this]
          exact (hstep2 ytm1 yt1 hytm1 ht_mem hyt1_eq2 hxnone).symm.trans
            (ih (t - 1) (by omega) (by omega) hytm1)
  have hBall : ∀ y : Fin r, some y ≠ yDel → wB y = wB y0 := by
    intro y hy
    let t := (y.val + r - y0.val) % r
    have ht_lt : t < r := Nat.mod_lt _ (by omega)
    have hy_eq : y = ⟨(y0.val + t) % r, Nat.mod_lt _ (by omega)⟩ := by
      ext
      dsimp only [t]
      rw [dist_mod_eq y.isLt y0.isLt]
      split_ifs
      · have : y0.val + (y.val + r - y0.val) = r + y.val := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt y.isLt]
      · have : y0.val + (y.val - y0.val) = y.val := by omega
        rw [this, Nat.mod_eq_of_lt y.isLt]
    rw [hy_eq] at hy ⊢
    exact hwalk t ht_lt hy
  have hA_ne : A'.Nonempty := by
    have : m - 1 ≤ A'.card := by
      rcases xDel with _ | x0
      · have : A' = Finset.univ := by ext x; simp [A']
        rw [this, Finset.card_fin]; omega
      · have : A' = Finset.univ.erase x0 := by ext x; simp [A', Finset.mem_erase]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_fin]
    exact Finset.card_pos.mp (by omega)
  have hAx : ∀ x : Fin m, some x ≠ xDel → wA x ≠ wB y0 := by
    intro x hx
    have hnbr := circNbrs_card (le_of_lt hr) (by omega) x.val
    have hex_y : ∃ y : Fin r, some y ≠ yDel ∧ circAdj r k x.val y.val := by
      by_contra h
      rw [not_exists] at h
      have hsub : Finset.univ.filter (fun y : Fin r => circAdj r k x.val y.val) ⊆
          Finset.univ.filter (fun y : Fin r => some y = yDel) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        by_contra hne
        exact h y ⟨hne, hy⟩
      have hcard := Finset.card_le_card hsub
      have hcard1 : (Finset.univ.filter (fun y : Fin r => some y = yDel)).card ≤ 1 := by
        rcases yDel with _ | yd
        · simp
        · have : Finset.univ.filter (fun y : Fin r => some y = some yd) = {yd} := by
            ext y; simp
          rw [this, Finset.card_singleton]
      omega
    rcases hex_y with ⟨y, hy, hadj⟩
    rw [← hBall y hy]
    exact hproper x hx y hy hadj
  rcases hA_ne with ⟨x0, hx0⟩
  simp only [A', Finset.mem_filter, Finset.mem_univ, true_and] at hx0
  refine ⟨wA x0, wB y0, hAx x0 hx0, ?_, hBall⟩
  intro x hx
  by_contra hne
  have hx_mem : wA x ∈ A'.image wA ∪ B'.image wB :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
  have hx0_mem : wA x0 ∈ A'.image wA ∪ B'.image wB :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩))
  have hy0_mem : wB y0 ∈ A'.image wA ∪ B'.image wB :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0⟩))
  exact hne (htwo (wB y0) (wA x0) (wA x) hy0_mem hx0_mem hx_mem (hAx x0 hx0).symm (hAx x hx).symm).symm

lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  revert x; decide

lemma fin2_add1_eq (x a : Fin 2) : x + 1 = a ↔ x = a + 1 := by
  revert x a; decide

lemma circ_mono_B_bound {m r k : ℕ} (hk : 2 ≤ k) (hr : k < r) (hm : r ≤ m)
    (wA : Fin m → Fin 2) (wB : Fin r → Fin 2) (b : Fin 2)
    (hBall : ∀ y : Fin r, wB y = b) :
    let Xb := Finset.univ.filter (fun x : Fin r => wA ⟨x.val, lt_of_lt_of_le x.isLt hm⟩ = b)
    let c := ((Finset.univ : Finset (Fin m × Fin r)).filter
      (fun xy => circAdj r k xy.1.val xy.2.val ∧ wA xy.1 = wB xy.2)).card
    k * Xb.card ≤ c ∧
    (3 ≤ k → c = k → Xb.Nonempty → ∃ x0 : Fin m, wA x0 = b ∧ ∀ x : Fin m, x ≠ x0 → wA x = b + 1) := by
  intro Xb c
  have hXb_le : k * Xb.card ≤ c := by
    have hcard_eq : Xb.sum (fun x => (Finset.univ.filter (fun y : Fin r => circAdj r k x.val y.val)).card) =
        (Finset.univ.filter (fun xy : Fin r × Fin r => xy.1 ∈ Xb ∧ circAdj r k xy.1.val xy.2.val)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact ⟨hp.1, hp.2⟩
      · intro p1 _ p2 _ h; cases p1; cases p2; simp only [Prod.mk.injEq] at h; congr 1 <;> first | exact h.1 | exact h.2
      · intro xy hxy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy; exact ⟨⟨xy.1, xy.2⟩, by simp [hxy.1, hxy.2], rfl⟩
    have hsub : (Finset.univ.filter (fun xy : Fin r × Fin r => xy.1 ∈ Xb ∧ circAdj r k xy.1.val xy.2.val)).card ≤ c := by
      refine Finset.card_le_card_of_injOn (fun xy => (⟨xy.1.val, lt_of_lt_of_le xy.1.isLt hm⟩, xy.2)) ?_ ?_
      · intro xy hxy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Xb] at hxy ⊢
        exact ⟨hxy.2, hxy.1.trans (hBall xy.2).symm⟩
      · intro xy1 _ xy2 _ h
        simp only [Prod.mk.injEq] at h
        ext <;> [exact @congrArg (Fin m) ℕ _ _ Fin.val h.1; exact @congrArg (Fin r) ℕ _ _ Fin.val h.2]
    calc k * Xb.card = Xb.sum (fun _ => k) := by simp [mul_comm]
      _ ≤ Xb.sum (fun x => (Finset.univ.filter (fun y : Fin r => circAdj r k x.val y.val)).card) :=
          Finset.sum_le_sum (fun x _ => (circNbrs_card (le_of_lt hr) (by omega) x.val).ge)
      _ ≤ c := hcard_eq ▸ hsub
  refine ⟨hXb_le, ?_⟩
  intro hk3 hck hXb_ne
  have hXb_pos : 1 ≤ Xb.card := Finset.Nonempty.card_pos hXb_ne
  have hXb_card : Xb.card = 1 := by nlinarith
  rcases Finset.card_eq_one.mp hXb_card with ⟨x0r, hx0r⟩
  let x0 : Fin m := ⟨x0r.val, lt_of_lt_of_le x0r.isLt hm⟩
  have hAx0 : wA x0 = b := by
    have hx0m : x0r ∈ Xb := hx0r ▸ Finset.mem_singleton_self x0r
    exact (Finset.mem_filter.mp hx0m).2
  have hA0_rest : ∀ x : Fin r, x ≠ x0r → wA ⟨x.val, lt_of_lt_of_le x.isLt hm⟩ = b + 1 := by
    intro x hne
    have hnot : x ∉ Xb := by rw [hx0r, Finset.mem_singleton]; exact hne
    simp only [Xb, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    rcases fin2_cases (wA ⟨x.val, lt_of_lt_of_le x.isLt hm⟩) with h0 | h1 <;> rcases fin2_cases b with hb0 | hb1 <;>
      simp_all
  have hA1_rest : ∀ x : Fin m, r ≤ x.val → wA x = b + 1 := by
    intro x hrx
    by_contra hne
    have hxb : wA x = b := by
      rcases fin2_cases (wA x) with h0 | h1 <;> rcases fin2_cases b with hb0 | hb1 <;> simp_all
    let y := (⟨x.val % r, Nat.mod_lt _ (by omega)⟩ : Fin r)
    have hadj : circAdj r k x.val y.val := ⟨⟨0, by omega⟩, by simp [y]⟩
    have hsub_le : (Finset.univ.filter (fun xy : Fin r × Fin r => xy.1 ∈ Xb ∧ circAdj r k xy.1.val xy.2.val)).image
        (fun xy => (⟨xy.1.val, lt_of_lt_of_le xy.1.isLt hm⟩, xy.2)) ⊂
        Finset.univ.filter (fun xy : Fin m × Fin r => circAdj r k xy.1.val xy.2.val ∧ wA xy.1 = wB xy.2) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨(x, y), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hadj, hxb.trans (hBall y).symm⟩
        · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
          rintro ⟨xy, _, h1, _⟩
          have hlt : xy.1.val < r := xy.1.isLt
          have heqv := @congrArg (Fin m) ℕ _ _ Fin.val h1
          dsimp only at heqv
          omega
      · intro uv huv
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Xb] at huv ⊢
        rcases huv with ⟨xy, ⟨hXb', hadj'⟩, rfl⟩
        exact ⟨hadj', hXb'.trans (hBall xy.2).symm⟩
    have hlt_c := Finset.card_lt_card hsub_le
    rw [Finset.card_image_of_injective] at hlt_c
    · have hk_eq : k ≤ (Finset.univ.filter (fun xy : Fin r × Fin r => xy.1 ∈ Xb ∧ circAdj r k xy.1.val xy.2.val)).card := by
        calc k = k * Xb.card := by rw [hXb_card, mul_one]
          _ = Xb.sum (fun _ => k) := by simp [mul_comm]
          _ ≤ Xb.sum (fun x => (Finset.univ.filter (fun y : Fin r => circAdj r k x.val y.val)).card) :=
              Finset.sum_le_sum (fun x _ => (circNbrs_card (le_of_lt hr) (by omega) x.val).ge)
          _ = _ := by
            rw [← Finset.card_sigma]
            refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
            · intro p hp; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact ⟨hp.1, hp.2⟩
            · intro p1 _ p2 _ h; cases p1; cases p2; simp only [Prod.mk.injEq] at h; congr 1 <;> first | exact h.1 | exact h.2
            · intro xy hxy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy; exact ⟨⟨xy.1, xy.2⟩, by simp [hxy.1, hxy.2], rfl⟩
      omega
    · intro p1 p2 h; simp only [Prod.mk.injEq] at h
      ext <;> [exact @congrArg (Fin m) ℕ _ _ Fin.val h.1; exact @congrArg (Fin r) ℕ _ _ Fin.val h.2]
  refine ⟨x0, hAx0, ?_⟩
  intro x hne
  by_cases hx : x.val < r
  · refine hA0_rest ⟨x.val, hx⟩ ?_
    intro heq
    apply hne
    ext
    exact @congrArg (Fin r) ℕ _ _ Fin.val heq
  · exact hA1_rest x (by omega)

lemma circ_full_two_color_aux {m r k : ℕ} (hk : 2 ≤ k) (hr : k < r) (hm : r ≤ m)
    (wA : Fin m → Fin 2) (wB : Fin r → Fin 2)
    (hX0 : ∀ x : Fin r, wA ⟨x.val, lt_of_lt_of_le x.isLt hm⟩ = 1) :
    let c := ((Finset.univ : Finset (Fin m × Fin r)).filter
      (fun xy => circAdj r k xy.1.val xy.2.val ∧ wA xy.1 = wB xy.2)).card
    ((¬ ∃ a b : Fin 2, a ≠ b ∧ (∀ x, wA x = a) ∧ (∀ y, wB y = b)) → k ≤ c) ∧
    (3 ≤ k → c = k → ∃ a b : Fin 2, a ≠ b ∧
      ((∃ x0, wA x0 = b ∧ ∀ x, x ≠ x0 → wA x = a) ∧ (∀ y, wB y = b) ∨
       (∀ x, wA x = a) ∧ (∃ y0, wB y0 = a ∧ ∀ y, y ≠ y0 → wB y = b))) := by
  intro c
  let Y1 := Finset.univ.filter (fun y : Fin r => wB y = 1)
  let A1 := Finset.univ.filter (fun x : Fin m => r ≤ x.val)
  let A1_0 := A1.filter (fun x => wA x = 0)
  have hY1_le : k * Y1.card ≤ c := by
    have hcard_eq : Y1.sum (fun y => (Finset.univ.filter (fun x : Fin r => circAdj r k x.val y.val)).card) =
        (Finset.univ.filter (fun xy : Fin r × Fin r => circAdj r k xy.1.val xy.2.val ∧ wB xy.2 = 1)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Y1] at hp ⊢
        exact ⟨hp.2, hp.1⟩
      · intro p1 _ p2 _ h
        cases p1; cases p2
        simp only [Prod.mk.injEq] at h
        congr 1 <;> first | exact h.2 | exact h.1
      · intro xy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
        exact ⟨⟨xy.2, xy.1⟩, by simp [Y1, hxy.1, hxy.2], rfl⟩
    have hsub : (Finset.univ.filter (fun xy : Fin r × Fin r => circAdj r k xy.1.val xy.2.val ∧ wB xy.2 = 1)).card ≤ c := by
      refine Finset.card_le_card_of_injOn (fun xy => (⟨xy.1.val, lt_of_lt_of_le xy.1.isLt hm⟩, xy.2)) ?_ ?_
      · intro xy hxy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
        exact ⟨hxy.1, (hX0 xy.1).trans hxy.2.symm⟩
      · intro xy1 _ xy2 _ h
        simp only [Prod.mk.injEq] at h
        ext <;> [exact @congrArg (Fin m) ℕ _ _ Fin.val h.1; exact @congrArg (Fin r) ℕ _ _ Fin.val h.2]
    calc k * Y1.card = Y1.sum (fun _ => k) := by simp [mul_comm]
      _ ≤ Y1.sum (fun y => (Finset.univ.filter (fun x : Fin r => circAdj r k x.val y.val)).card) :=
          Finset.sum_le_sum (fun y _ => (circRevNbrs_card_finr (le_of_lt hr) (by omega) y).ge)
      _ ≤ c := hcard_eq ▸ hsub
  by_cases hY1_empty : Y1 = ∅
  · have hBall0 : ∀ y : Fin r, wB y = 0 := by
      intro y
      have hy : y ∉ Y1 := hY1_empty ▸ Finset.notMem_empty y
      simp only [Y1, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rcases fin2_cases (wB y) with h0 | h1
      · exact h0
      · exact absurd h1 hy
    have hc_eq : k * A1_0.card ≤ c := by
      have hcard_eq : A1_0.sum (fun x => (Finset.univ.filter (fun y : Fin r => circAdj r k x.val y.val)).card) =
          (Finset.univ.filter (fun xy : Fin m × Fin r => xy.1 ∈ A1_0 ∧ circAdj r k xy.1.val xy.2.val)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact ⟨hp.1, hp.2⟩
        · intro p1 _ p2 _ h; cases p1; cases p2; simp only [Prod.mk.injEq] at h; congr 1 <;> first | exact h.1 | exact h.2
        · intro xy hxy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy; exact ⟨⟨xy.1, xy.2⟩, by simp [hxy.1, hxy.2], rfl⟩
      have hsub : (Finset.univ.filter (fun xy : Fin m × Fin r => xy.1 ∈ A1_0 ∧ circAdj r k xy.1.val xy.2.val)).card ≤ c := by
        refine Finset.card_le_card ?_
        intro xy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A1_0] at hxy ⊢
        exact ⟨hxy.2, hxy.1.2.trans (hBall0 xy.2).symm⟩
      calc k * A1_0.card = A1_0.sum (fun _ => k) := by simp [mul_comm]
        _ ≤ A1_0.sum (fun x => (Finset.univ.filter (fun y : Fin r => circAdj r k x.val y.val)).card) :=
            Finset.sum_le_sum (fun x _ => (circNbrs_card (le_of_lt hr) (by omega) x.val).ge)
        _ ≤ c := hcard_eq ▸ hsub
    constructor
    · intro hnp
      by_cases hA1_0 : A1_0 = ∅
      · exfalso
        apply hnp
        refine ⟨1, 0, by decide, ?_, hBall0⟩
        intro x
        by_cases hx : x.val < r
        · exact hX0 ⟨x.val, hx⟩
        · have hxA1 : x ∈ A1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hnot : x ∉ A1_0 := hA1_0 ▸ Finset.notMem_empty x
          simp only [A1_0, Finset.mem_filter, hxA1, true_and] at hnot
          rcases fin2_cases (wA x) with h0 | h1
          · exact absurd h0 hnot
          · exact h1
      · have hpos : 1 ≤ A1_0.card := Finset.Nonempty.card_pos (Finset.nonempty_iff_ne_empty.mpr hA1_0)
        nlinarith
    · intro _ hc_eq_k
      have hA1_card : A1_0.card = 1 := by
        by_contra hne
        have : A1_0.card = 0 ∨ 2 ≤ A1_0.card := by omega
        rcases this with h0 | h2
        · have hA1_empty : A1_0 = ∅ := Finset.card_eq_zero.mp h0
          have hc0 : c = 0 := by
            rw [Finset.card_eq_zero]
            ext xy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨_, heq⟩
            rw [hBall0 xy.2] at heq
            by_cases hx : xy.1.val < r
            · have := hX0 ⟨xy.1.val, hx⟩
              rw [this] at heq; exact absurd heq (by decide)
            · have hxA1 : xy.1 ∈ A1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
              have hnot : xy.1 ∉ A1_0 := hA1_empty ▸ Finset.notMem_empty _
              simp only [A1_0, Finset.mem_filter, hxA1, true_and] at hnot
              exact hnot heq
          omega
        · nlinarith
      rcases Finset.card_eq_one.mp hA1_card with ⟨x0, hx0⟩
      refine ⟨1, 0, by decide, Or.inl ⟨⟨x0, ?_, ?_⟩, hBall0⟩⟩
      · have hx0m : x0 ∈ A1_0 := hx0 ▸ Finset.mem_singleton_self x0
        exact (Finset.mem_filter.mp hx0m).2
      · intro x hne
        by_cases hx : x.val < r
        · exact hX0 ⟨x.val, hx⟩
        · have hxA1 : x ∈ A1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hnot : x ∉ A1_0 := by rw [hx0, Finset.mem_singleton]; exact hne
          simp only [A1_0, Finset.mem_filter, hxA1, true_and] at hnot
          rcases fin2_cases (wA x) with h0 | h1
          · exact absurd h0 hnot
          · exact h1
  · have hY1_ne : Y1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY1_empty
    have hY1_pos : 1 ≤ Y1.card := Finset.Nonempty.card_pos hY1_ne
    refine ⟨fun _ => by nlinarith, ?_⟩
    intro hk3 hc_eq_k
    have hY1_card : Y1.card = 1 := by nlinarith
    rcases Finset.card_eq_one.mp hY1_card with ⟨y0, hy0⟩
    have hBy0 : wB y0 = 1 := by
      have hy0m : y0 ∈ Y1 := hy0 ▸ Finset.mem_singleton_self y0
      exact (Finset.mem_filter.mp hy0m).2
    have hBother : ∀ y : Fin r, y ≠ y0 → wB y = 0 := by
      intro y hne
      have hnot : y ∉ Y1 := by rw [hy0, Finset.mem_singleton]; exact hne
      simp only [Y1, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      rcases fin2_cases (wB y) with h0 | h1
      · exact h0
      · exact absurd h1 hnot
    have hA1all : ∀ x ∈ A1, wA x = 1 := by
      intro x hx
      by_contra hne
      have hx0 : wA x = 0 := by
        rcases fin2_cases (wA x) with h0 | h1
        · exact h0
        · exact absurd h1 hne
      have hex_y : ∃ y : Fin r, y ≠ y0 ∧ circAdj r k x.val y.val := by
        by_contra h
        rw [not_exists] at h
        have hsub : Finset.univ.filter (fun y : Fin r => circAdj r k x.val y.val) ⊆ {y0} := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hy ⊢
          by_contra hny0
          exact h y ⟨hny0, hy⟩
        have hcard := Finset.card_le_card hsub
        rw [circNbrs_card (le_of_lt hr) (by omega) x.val, Finset.card_singleton] at hcard
        omega
      rcases hex_y with ⟨y, hyne, hadj⟩
      have hdisj_elem : (x, y) ∉ ((Finset.univ.filter (fun xy : Fin r × Fin r =>
          circAdj r k xy.1.val xy.2.val ∧ wB xy.2 = 1)).image
          (fun xy => (⟨xy.1.val, lt_of_lt_of_le xy.1.isLt hm⟩, xy.2))) := by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        rintro ⟨xy, ⟨_, _⟩, h1, _⟩
        simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hlt : xy.1.val < r := xy.1.isLt
        have heqv := @congrArg (Fin m) ℕ _ _ Fin.val h1
        dsimp only at heqv
        omega
      have hsub_le : (Finset.univ.filter (fun xy : Fin r × Fin r =>
          circAdj r k xy.1.val xy.2.val ∧ wB xy.2 = 1) |>.image
          (fun xy => (⟨xy.1.val, lt_of_lt_of_le xy.1.isLt hm⟩, xy.2))) ⊂
          Finset.univ.filter (fun xy : Fin m × Fin r =>
            circAdj r k xy.1.val xy.2.val ∧ wA xy.1 = wB xy.2) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(x, y), ?_, hdisj_elem⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hadj, hx0.trans (hBother y hyne).symm⟩
        · intro uv huv
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
          rcases huv with ⟨xy, ⟨hadj', hB'⟩, rfl⟩
          exact ⟨hadj', (hX0 xy.1).trans hB'.symm⟩
      have hlt_c := Finset.card_lt_card hsub_le
      rw [Finset.card_image_of_injective] at hlt_c
      · have hk_eq : k ≤ (Finset.univ.filter (fun xy : Fin r × Fin r =>
            circAdj r k xy.1.val xy.2.val ∧ wB xy.2 = 1)).card := by
          have hcard_eq : Y1.sum (fun y => (Finset.univ.filter (fun x : Fin r => circAdj r k x.val y.val)).card) =
              (Finset.univ.filter (fun xy : Fin r × Fin r => circAdj r k xy.1.val xy.2.val ∧ wB xy.2 = 1)).card := by
            rw [← Finset.card_sigma]
            refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
            · intro p hp; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Y1] at hp ⊢; exact ⟨hp.2, hp.1⟩
            · intro p1 _ p2 _ h; cases p1; cases p2; simp only [Prod.mk.injEq] at h; congr 1 <;> first | exact h.2 | exact h.1
            · intro xy hxy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy; exact ⟨⟨xy.2, xy.1⟩, by simp [Y1, hxy.1, hxy.2], rfl⟩
          rw [← hcard_eq]
          calc k = k * Y1.card := by rw [hY1_card, mul_one]
            _ = Y1.sum (fun _ => k) := by simp [mul_comm]
            _ ≤ _ := Finset.sum_le_sum (fun y _ => (circRevNbrs_card_finr (le_of_lt hr) (by omega) y).ge)
        omega
      · intro p1 p2 h; simp only [Prod.mk.injEq] at h
        ext <;> [exact @congrArg (Fin m) ℕ _ _ Fin.val h.1; exact @congrArg (Fin r) ℕ _ _ Fin.val h.2]
    refine ⟨1, 0, by decide, Or.inr ⟨?_, ⟨y0, hBy0, hBother⟩⟩⟩
    intro x
    by_cases hx : x.val < r
    · exact hX0 ⟨x.val, hx⟩
    · exact hA1all x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)

lemma circ_full_two_color {m r k : ℕ} (hk : 2 ≤ k) (hr : k < r) (hm : r ≤ m)
    (wA : Fin m → Fin 2) (wB : Fin r → Fin 2) :
    let c := ((Finset.univ : Finset (Fin m × Fin r)).filter
      (fun xy => circAdj r k xy.1.val xy.2.val ∧ wA xy.1 = wB xy.2)).card
    ((¬ ∃ a b : Fin 2, a ≠ b ∧ (∀ x, wA x = a) ∧ (∀ y, wB y = b)) → k ≤ c) ∧
    (3 ≤ k → c = k → ∃ a b : Fin 2, a ≠ b ∧
      ((∃ x0, wA x0 = b ∧ ∀ x, x ≠ x0 → wA x = a) ∧ (∀ y, wB y = b) ∨
       (∀ x, wA x = a) ∧ (∃ y0, wB y0 = a ∧ ∀ y, y ≠ y0 → wB y = b))) := by
  intro c
  let X0 := Finset.univ.filter (fun x : Fin r => wA ⟨x.val, lt_of_lt_of_le x.isLt hm⟩ = 0)
  let X1 := Finset.univ.filter (fun x : Fin r => wA ⟨x.val, lt_of_lt_of_le x.isLt hm⟩ = 1)
  let Y0 := Finset.univ.filter (fun y : Fin r => wB y = 0)
  let Y1 := Finset.univ.filter (fun y : Fin r => wB y = 1)
  by_cases hX0_empty : X0 = ∅
  · have hX0_all1 : ∀ x : Fin r, wA ⟨x.val, lt_of_lt_of_le x.isLt hm⟩ = 1 := by
      intro x
      have hx : x ∉ X0 := hX0_empty ▸ Finset.notMem_empty x
      simp only [X0, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases fin2_cases (wA ⟨x.val, lt_of_lt_of_le x.isLt hm⟩) with h0 | h1
      · exact absurd h0 hx
      · exact h1
    exact circ_full_two_color_aux hk hr hm wA wB hX0_all1
  · by_cases hX1_empty : X1 = ∅
    · have hX1_all0 : ∀ x : Fin r, (wA ⟨x.val, lt_of_lt_of_le x.isLt hm⟩ + 1) = 1 := by
        intro x
        have hx : x ∉ X1 := hX1_empty ▸ Finset.notMem_empty x
        simp only [X1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases fin2_cases (wA ⟨x.val, lt_of_lt_of_le x.isLt hm⟩) with h0 | h1
        · simp [h0]
        · exact absurd h1 hx
      have haux := circ_full_two_color_aux hk hr hm (fun x => wA x + 1) (fun y => wB y + 1) hX1_all0
      have hc_eq : ((Finset.univ : Finset (Fin m × Fin r)).filter
          (fun xy => circAdj r k xy.1.val xy.2.val ∧ wA xy.1 + 1 = wB xy.2 + 1)).card = c := by
        congr 1; ext xy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right (fun _ => add_right_cancel_iff)
      rw [hc_eq] at haux
      constructor
      · intro hnp
        apply haux.1
        rintro ⟨a, b, hab, ha, hb⟩
        apply hnp
        refine ⟨a + 1, b + 1, fun h => hab (add_right_cancel h), ?_, ?_⟩
        · intro x; exact (fin2_add1_eq (wA x) a).mp (ha x)
        · intro y; exact (fin2_add1_eq (wB y) b).mp (hb y)
      · intro hk3 hck
        rcases haux.2 hk3 hck with ⟨a, b, hab, (⟨⟨x0, hx0, hxall⟩, hball⟩ | ⟨hxall, ⟨y0, hy0, hball⟩⟩)⟩
        · refine ⟨a + 1, b + 1, fun h => hab (add_right_cancel h), Or.inl ⟨⟨x0, ?_, ?_⟩, ?_⟩⟩
          · exact (fin2_add1_eq (wA x0) b).mp hx0
          · intro x hx; exact (fin2_add1_eq (wA x) a).mp (hxall x hx)
          · intro y; exact (fin2_add1_eq (wB y) b).mp (hball y)
        · refine ⟨a + 1, b + 1, fun h => hab (add_right_cancel h), Or.inr ⟨?_, ⟨y0, ?_, ?_⟩⟩⟩
          · intro x; exact (fin2_add1_eq (wA x) a).mp (hxall x)
          · exact (fin2_add1_eq (wB y0) a).mp hy0
          · intro y hy; exact (fin2_add1_eq (wB y) b).mp (hball y hy)
    · have hX0_ne : X0.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX0_empty
      have hX1_ne : X1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX1_empty
      by_cases hY0_empty : Y0 = ∅
      · have hBall1 : ∀ y : Fin r, wB y = 1 := by
          intro y
          have hy : y ∉ Y0 := hY0_empty ▸ Finset.notMem_empty y
          simp only [Y0, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          rcases fin2_cases (wB y) with h0 | h1
          · exact absurd h0 hy
          · exact h1
        have hm1 := circ_mono_B_bound hk hr hm wA wB 1 hBall1
        change k * X1.card ≤ c ∧ _ at hm1
        have hX1_pos : 1 ≤ X1.card := Finset.Nonempty.card_pos hX1_ne
        refine ⟨fun _ => by nlinarith [hm1.1], ?_⟩
        intro hk3 hck
        rcases hm1.2 hk3 hck hX1_ne with ⟨x0, hx0, hxall⟩
        refine ⟨0, 1, by decide, Or.inl ⟨⟨x0, hx0, ?_⟩, hBall1⟩⟩
        intro x hne
        have := hxall x hne
        simpa using this
      · by_cases hY1_empty : Y1 = ∅
        · have hBall0 : ∀ y : Fin r, wB y = 0 := by
            intro y
            have hy : y ∉ Y1 := hY1_empty ▸ Finset.notMem_empty y
            simp only [Y1, Finset.mem_filter, Finset.mem_univ, true_and] at hy
            rcases fin2_cases (wB y) with h0 | h1
            · exact h0
            · exact absurd h1 hy
          have hm0 := circ_mono_B_bound hk hr hm wA wB 0 hBall0
          change k * X0.card ≤ c ∧ _ at hm0
          have hX0_pos : 1 ≤ X0.card := Finset.Nonempty.card_pos hX0_ne
          refine ⟨fun _ => by nlinarith [hm0.1], ?_⟩
          intro hk3 hck
          rcases hm0.2 hk3 hck hX0_ne with ⟨x0, hx0, hxall⟩
          refine ⟨1, 0, by decide, Or.inl ⟨⟨x0, hx0, ?_⟩, hBall0⟩⟩
          intro x hne
          have := hxall x hne
          simpa using this
        · have hY0_ne : Y0.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY0_empty
          have hY1_ne : Y1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY1_empty
          have hXdisj : Disjoint X0 X1 := by
            rw [Finset.disjoint_left]
            intro x hx0 hx1
            simp only [X0, X1, Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hx1
            rw [hx0] at hx1; exact absurd hx1 (by decide)
          have hYdisj : Disjoint Y0 Y1 := by
            rw [Finset.disjoint_left]
            intro y hy0 hy1
            simp only [Y0, Y1, Finset.mem_filter, Finset.mem_univ, true_and] at hy0 hy1
            rw [hy0] at hy1; exact absurd hy1 (by decide)
          have hXcov : X0.card + X1.card = r := by
            rw [← Finset.card_union_of_disjoint hXdisj]
            have : X0 ∪ X1 = Finset.univ := by
              ext x; simp only [X0, X1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact fin2_cases (wA ⟨x.val, lt_of_lt_of_le x.isLt hm⟩)
            rw [this, Finset.card_fin]
          have hYcov : Y0.card + Y1.card = r := by
            rw [← Finset.card_union_of_disjoint hYdisj]
            have : Y0 ∪ Y1 = Finset.univ := by
              ext y; simp only [Y0, Y1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact fin2_cases (wB y)
            rw [this, Finset.card_fin]
          have h2c := circ_two_color_cost hk hr X0 X1 Y0 Y1 hXdisj hYdisj hX0_ne hX1_ne hY0_ne hY1_ne
          rw [hXcov, hYcov, Nat.sub_self, zero_add, zero_add] at h2c
          have he_le : ((X0 ×ˢ Y0).filter (fun xy => circAdj r k xy.1.val xy.2.val)).card +
              ((X1 ×ˢ Y1).filter (fun xy => circAdj r k xy.1.val xy.2.val)).card ≤ c := by
            have hdisj_e : Disjoint
                (((X0 ×ˢ Y0).filter (fun xy => circAdj r k xy.1.val xy.2.val)).image
                  (fun xy : Fin r × Fin r => ((⟨xy.1.val, lt_of_lt_of_le xy.1.isLt hm⟩ : Fin m), xy.2)))
                (((X1 ×ˢ Y1).filter (fun xy => circAdj r k xy.1.val xy.2.val)).image
                  (fun xy : Fin r × Fin r => ((⟨xy.1.val, lt_of_lt_of_le xy.1.isLt hm⟩ : Fin m), xy.2))) := by
              rw [Finset.disjoint_left]
              intro uv h0 h1
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product,
                X0, X1, Y0, Y1, Finset.mem_univ, true_and] at h0 h1
              rcases h0 with ⟨xy0, ⟨⟨h0a, _⟩, _⟩, rfl⟩
              rcases h1 with ⟨xy1, ⟨⟨h1a, _⟩, _⟩, h1_eq⟩
              have hval : xy1.1 = xy0.1 := Fin.ext (@congrArg (Fin m) ℕ _ _ Fin.val (congrArg Prod.fst h1_eq))
              rw [hval, h0a] at h1a
              exact absurd h1a (by decide)
            have hunion_sub : (((X0 ×ˢ Y0).filter (fun xy => circAdj r k xy.1.val xy.2.val)).image
                  (fun xy : Fin r × Fin r => ((⟨xy.1.val, lt_of_lt_of_le xy.1.isLt hm⟩ : Fin m), xy.2))) ∪
                (((X1 ×ˢ Y1).filter (fun xy => circAdj r k xy.1.val xy.2.val)).image
                  (fun xy : Fin r × Fin r => ((⟨xy.1.val, lt_of_lt_of_le xy.1.isLt hm⟩ : Fin m), xy.2))) ⊆
                Finset.univ.filter (fun xy : Fin m × Fin r => circAdj r k xy.1.val xy.2.val ∧ wA xy.1 = wB xy.2) := by
              intro uv huv
              rw [Finset.mem_union] at huv
              rcases huv with h0 | h1
              · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product,
                  X0, Y0, Finset.mem_univ, true_and] at h0 ⊢
                rcases h0 with ⟨xy, ⟨⟨hx0, hy0⟩, hadj⟩, rfl⟩
                exact ⟨hadj, hx0.trans hy0.symm⟩
              · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product,
                  X1, Y1, Finset.mem_univ, true_and] at h1 ⊢
                rcases h1 with ⟨xy, ⟨⟨hx1, hy1⟩, hadj⟩, rfl⟩
                exact ⟨hadj, hx1.trans hy1.symm⟩
            have hle := Finset.card_le_card hunion_sub
            rw [Finset.card_union_of_disjoint hdisj_e,
                Finset.card_image_of_injective _ (fun p1 p2 h => by
                  simp only [Prod.mk.injEq] at h; ext <;> [exact @congrArg (Fin m) ℕ _ _ Fin.val h.1; exact @congrArg (Fin r) ℕ _ _ Fin.val h.2]),
                Finset.card_image_of_injective _ (fun p1 p2 h => by
                  simp only [Prod.mk.injEq] at h; ext <;> [exact @congrArg (Fin m) ℕ _ _ Fin.val h.1; exact @congrArg (Fin r) ℕ _ _ Fin.val h.2])] at hle
            exact hle
          exact ⟨fun _ => le_trans h2c.2 he_le, fun hk3 hck => absurd (le_trans (h2c.1 hk3) he_le) (by omega)⟩

end Circulant

section GoodConfig

open Classical

structure GoodCfg {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (k : ℕ) (z : V → I) (G : SimpleGraph V) : Prop where
  hk : 2 ≤ k
  hq : 2 ≤ Fintype.card I
  adj_ne : ∀ u v, G.Adj u v → z u ≠ z v
  size_ge : ∀ i : I, k ≤ (Finset.univ.filter (fun v => z v = i)).card
  at_most_two_big : (Finset.univ.filter (fun i : I =>
    k < (Finset.univ.filter (fun v => z v = i)).card)).card ≤ 2
  complete_if_small : ∀ i j : I, i ≠ j →
    ¬ (k < (Finset.univ.filter (fun v => z v = i)).card ∧
       k < (Finset.univ.filter (fun v => z v = j)).card) →
    ∀ u v, z u = i → z v = j → G.Adj u v
  circ_if_both_big : ∀ i j : I, i ≠ j →
    k < (Finset.univ.filter (fun v => z v = i)).card →
    k < (Finset.univ.filter (fun v => z v = j)).card →
    (Finset.univ.filter (fun v => z v = j)).card ≤ (Finset.univ.filter (fun v => z v = i)).card →
    ∃ (eA : {v : V // z v = i} ≃ Fin (Finset.univ.filter (fun v => z v = i)).card)
      (eB : {v : V // z v = j} ≃ Fin (Finset.univ.filter (fun v => z v = j)).card),
      ∀ (u : {v : V // z v = i}) (v : {v : V // z v = j}),
        G.Adj u.1 v.1 ↔ circAdj (Finset.univ.filter (fun v => z v = j)).card k (eA u).val (eB v).val

noncomputable def pairCost {V C : Type*} [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) (w : V → C) (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter (fun uv => G.Adj uv.1 uv.2 ∧ w uv.1 = w uv.2)).card

noncomputable def halfCost {V C : Type*} [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) (w : V → C) (S : Finset V) : ℕ :=
  (pairCost G w S S) / 2

lemma pairCost_comm {V C : Type*} [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) (w : V → C) (A B : Finset V) :
    pairCost G w A B = pairCost G w B A := by
  refine Finset.card_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_
  · intro uv huv
    simp only [Finset.mem_filter, Finset.mem_product] at huv ⊢
    exact ⟨⟨huv.1.2, huv.1.1⟩, huv.2.1.symm, huv.2.2.symm⟩
  · intro uv1 _ uv2 _ h
    ext <;> simp only [Prod.mk.injEq] at h <;> tauto
  · intro uv huv
    simp only [Finset.mem_filter, Finset.mem_product] at huv
    exact ⟨(uv.2, uv.1), by simp [huv.1.2, huv.1.1, huv.2.1.symm, huv.2.2.symm], rfl⟩

lemma pairCost_union_left {V C : Type*} [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) (w : V → C) {A1 A2 B : Finset V} (hdisj : Disjoint A1 A2) :
    pairCost G w (A1 ∪ A2) B = pairCost G w A1 B + pairCost G w A2 B := by
  dsimp only [pairCost]
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro uv h1 h2
  simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
  exact Finset.disjoint_left.mp hdisj h1.1.1 h2.1.1

lemma pairCost_union_right {V C : Type*} [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) (w : V → C) {A B1 B2 : Finset V} (hdisj : Disjoint B1 B2) :
    pairCost G w A (B1 ∪ B2) = pairCost G w A B1 + pairCost G w A B2 := by
  rw [pairCost_comm, pairCost_union_left G w hdisj, pairCost_comm G w B1 A, pairCost_comm G w B2 A]

lemma pairCost_le_of_subset {V C : Type*} [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) (w : V → C) {A1 A2 B1 B2 : Finset V} (hA : A1 ⊆ A2) (hB : B1 ⊆ B2) :
    pairCost G w A1 B1 ≤ pairCost G w A2 B2 := by
  refine Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hA hB))

lemma two_mul_halfCost {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) (w : V → C) (S : Finset V) :
    2 * halfCost G w S = pairCost G w S S := by
  dsimp only [halfCost, pairCost]
  let e := Fintype.equivFin V
  letI : LinearOrder V := LinearOrder.lift' e e.injective
  have hcard := two_mul_ordered_card
    (fun u v : V => u ∈ S ∧ v ∈ S ∧ G.Adj u v ∧ w u = w v)
    (fun u v ⟨hu, hv, hadj, heq⟩ => ⟨hv, hu, hadj.symm, heq.symm⟩)
    (fun u ⟨_, _, hadj, _⟩ => G.loopless.irrefl u hadj)
  have heq : (Finset.univ.filter (fun uv : V × V => uv.1 ∈ S ∧ uv.2 ∈ S ∧ G.Adj uv.1 uv.2 ∧ w uv.1 = w uv.2)).card =
      ((S ×ˢ S).filter (fun uv => G.Adj uv.1 uv.2 ∧ w uv.1 = w uv.2)).card := by
    congr 1; ext uv
    simp [Finset.mem_filter, Finset.mem_product, and_assoc]
  rw [heq] at hcard
  omega

lemma halfCost_union {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) (w : V → C) {S1 S2 : Finset V} (hdisj : Disjoint S1 S2) :
    halfCost G w (S1 ∪ S2) = halfCost G w S1 + pairCost G w S1 S2 + halfCost G w S2 := by
  have h1 := two_mul_halfCost G w (S1 ∪ S2)
  have h2 := two_mul_halfCost G w S1
  have h3 := two_mul_halfCost G w S2
  have hp : pairCost G w (S1 ∪ S2) (S1 ∪ S2) =
      pairCost G w S1 S1 + 2 * pairCost G w S1 S2 + pairCost G w S2 S2 := by
    rw [pairCost_union_left G w hdisj, pairCost_union_right G w hdisj,
        pairCost_union_right G w hdisj, pairCost_comm G w S2 S1]
    ring
  omega

lemma halfCost_fin_eq_cost {n : ℕ} {C : Type*} [DecidableEq C]
    (G : SimpleGraph (Fin n)) (w : Fin n → C) :
    halfCost G w Finset.univ =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun uv => uv.1 < uv.2 ∧ G.Adj uv.1 uv.2 ∧ w uv.1 = w uv.2)).card := by
  have h1 := two_mul_halfCost G w Finset.univ
  have h2 := two_mul_ordered_card
    (fun u v : Fin n => G.Adj u v ∧ w u = w v)
    (fun u v ⟨hadj, heq⟩ => ⟨hadj.symm, heq.symm⟩)
    (fun u ⟨hadj, _⟩ => G.loopless.irrefl u hadj)
  have heq : (Finset.univ.filter (fun uv : Fin n × Fin n => G.Adj uv.1 uv.2 ∧ w uv.1 = w uv.2)).card =
      pairCost G w Finset.univ Finset.univ := by
    dsimp only [pairCost]
    congr 1
  omega

lemma halfCost_subset_mono {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) (w : V → C) {S1 S2 : Finset V} (h : S1 ⊆ S2) :
    halfCost G w S1 ≤ halfCost G w S2 := by
  have h1 := two_mul_halfCost G w S1
  have h2 := two_mul_halfCost G w S2
  have hp := pairCost_le_of_subset G w h h
  omega

lemma halfCost_class_eq_zero {V I C : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] [DecidableEq C]
    {k : ℕ} {z : V → I} {G : SimpleGraph V} (hcfg : GoodCfg k z G) (w : V → C) (i : I) :
    halfCost G w (Finset.univ.filter (fun v => z v = i)) = 0 := by
  have h1 := two_mul_halfCost G w (Finset.univ.filter (fun v => z v = i))
  have hp : pairCost G w (Finset.univ.filter (fun v => z v = i)) (Finset.univ.filter (fun v => z v = i)) = 0 := by
    rw [pairCost, Finset.card_eq_zero]
    ext uv
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨⟨h1, h2⟩, hadj, _⟩
    exact hcfg.adj_ne uv.1 uv.2 hadj (h1.trans h2.symm)
  omega

lemma good_deg_ge {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {k : ℕ} {z : V → I} {G : SimpleGraph V} (hcfg : GoodCfg k z G)
    {i j : I} (hij : i ≠ j) {v : V} (hv : z v = i) :
    k ≤ (Finset.univ.filter (fun u : V => z u = j ∧ G.Adj v u)).card := by
  have hk2 := hcfg.hk
  let Vi := Finset.univ.filter (fun u : V => z u = i)
  let Vj := Finset.univ.filter (fun u : V => z u = j)
  by_cases hbig : k < Vi.card ∧ k < Vj.card
  · dsimp only [Vi, Vj] at hbig
    by_cases hle : Vj.card ≤ Vi.card
    · dsimp only [Vi, Vj] at hle
      rcases hcfg.circ_if_both_big i j hij hbig.1 hbig.2 hle with ⟨eA, eB, he⟩
      have hcard := circNbrs_card (le_of_lt hbig.2) (by omega : 1 ≤ k) (eA ⟨v, hv⟩).val
      rw [← hcard]
      refine Finset.card_le_card_of_injOn (fun y => (eB.symm y).1) ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        refine ⟨(eB.symm y).2, ?_⟩
        rw [he ⟨v, hv⟩ (eB.symm y)]
        simpa using hy
      · intro y1 _ y2 _ h
        exact eB.symm.injective (Subtype.ext h)
    · dsimp only [Vi, Vj] at hle
      have hle' : (Finset.univ.filter (fun u : V => z u = i)).card ≤
          (Finset.univ.filter (fun u : V => z u = j)).card := by omega
      rcases hcfg.circ_if_both_big j i hij.symm hbig.2 hbig.1 hle' with ⟨eA, eB, he⟩
      have hcard := circRevNbrs_card hle' (le_of_lt hbig.1) (by omega : 1 ≤ k) (eB ⟨v, hv⟩)
      refine le_trans hcard ?_
      refine Finset.card_le_card_of_injOn (fun x => (eA.symm x).1) ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨(eA.symm x).2, ?_⟩
        have hadj := (he (eA.symm x) ⟨v, hv⟩).mpr (by simpa using hx)
        exact hadj.symm
      · intro x1 _ x2 _ h
        exact eA.symm.injective (Subtype.ext h)
  · have hsub : Vj ⊆ Finset.univ.filter (fun u : V => z u = j ∧ G.Adj v u) := by
      intro u hu
      simp only [Vj, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨hu, hcfg.complete_if_small i j hij hbig v u hv hu⟩
    exact le_trans (hcfg.size_ge j) (Finset.card_le_card hsub)

lemma good_pairCost_complete {V I C : Type*} [Fintype V] [Fintype I] [Fintype C]
    [DecidableEq V] [DecidableEq I] [DecidableEq C]
    {k : ℕ} {z : V → I} {G : SimpleGraph V} (hcfg : GoodCfg k z G) (w : V → C)
    {i j : I} (hij : i ≠ j)
    (hsmall : ¬ (k < (Finset.univ.filter (fun v => z v = i)).card ∧
                 k < (Finset.univ.filter (fun v => z v = j)).card)) :
    pairCost G w (Finset.univ.filter (fun v => z v = i)) (Finset.univ.filter (fun v => z v = j)) =
      Finset.univ.sum (fun c : C =>
        (Finset.univ.filter (fun v => z v = i ∧ w v = c)).card *
        (Finset.univ.filter (fun v => z v = j ∧ w v = c)).card) := by
  let Vi := Finset.univ.filter (fun v => z v = i)
  let Vj := Finset.univ.filter (fun v => z v = j)
  have hpart : pairCost G w Vi Vj =
      ((Finset.univ : Finset C).biUnion (fun c =>
        (Vi.filter (fun v => w v = c)) ×ˢ (Vj.filter (fun v => w v = c)))).card := by
    dsimp only [pairCost]
    congr 1; ext uv
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and, Vi, Vj]
    constructor
    · rintro ⟨⟨hi, hj⟩, _, heq⟩
      exact ⟨w uv.1, ⟨⟨hi, rfl⟩, ⟨hj, heq.symm⟩⟩⟩
    · rintro ⟨c, ⟨⟨hi, hc1⟩, ⟨hj, hc2⟩⟩⟩
      exact ⟨⟨hi, hj⟩, hcfg.complete_if_small i j hij hsmall uv.1 uv.2 hi hj, hc1.trans hc2.symm⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro c _
    rw [Finset.card_product]
    congr 1 <;> congr 1 <;> ext v <;> simp [Vi, Vj]
  · intro c1 _ c2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro uv h1 h2
    simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
    exact hne (h1.1.2.symm.trans h2.1.2)

lemma good_proper_del_one {V I C : Type*} [Fintype V] [Fintype I] [Fintype C]
    [DecidableEq V] [DecidableEq I] [DecidableEq C]
    {k : ℕ} (hk3 : 3 ≤ k) {z : V → I} {G : SimpleGraph V}
    (hcard_eq : Fintype.card I = Fintype.card C)
    (hI_pos : 1 ≤ Fintype.card I)
    (hadj_ne : ∀ u v, G.Adj u v → z u ≠ z v)
    (hsize : ∀ i : I, k ≤ (Finset.univ.filter (fun v => z v = i)).card)
    (hbig2 : (Finset.univ.filter (fun i : I => k < (Finset.univ.filter (fun v => z v = i)).card)).card ≤ 2)
    (hcomp : ∀ i j : I, i ≠ j →
      ¬ (k < (Finset.univ.filter (fun v => z v = i)).card ∧
         k < (Finset.univ.filter (fun v => z v = j)).card) →
      ∀ u v, z u = i → z v = j → G.Adj u v)
    (hcirc : ∀ i j : I, i ≠ j →
      k < (Finset.univ.filter (fun v => z v = i)).card →
      k < (Finset.univ.filter (fun v => z v = j)).card →
      (Finset.univ.filter (fun v => z v = j)).card ≤ (Finset.univ.filter (fun v => z v = i)).card →
      ∃ (eA : {v : V // z v = i} ≃ Fin (Finset.univ.filter (fun v => z v = i)).card)
        (eB : {v : V // z v = j} ≃ Fin (Finset.univ.filter (fun v => z v = j)).card),
        ∀ (u : {v : V // z v = i}) (v : {v : V // z v = j}),
          G.Adj u.1 v.1 ↔ circAdj (Finset.univ.filter (fun v => z v = j)).card k (eA u).val (eB v).val)
    (w : V → C) (v0 : V)
    (hzero : halfCost G w (Finset.univ.erase v0) = 0) :
    ∃ g : I ≃ C, ∀ v : V, v ≠ v0 → w v = g (z v) := by
  let V' : I → Finset V := fun i => (Finset.univ.filter (fun v => z v = i)).erase v0
  let U : I → Finset C := fun i => (V' i).image w
  have hV'_ne : ∀ i : I, (V' i).Nonempty := by
    intro i
    have h1 := hsize i
    have h2 : (Finset.univ.filter (fun v => z v = i)).card - 1 ≤ (V' i).card := by
      by_cases hv : v0 ∈ Finset.univ.filter (fun v => z v = i)
      · dsimp only [V']
        rw [Finset.card_erase_of_mem hv]
      · dsimp only [V']
        rw [Finset.erase_eq_of_notMem hv]; omega
    exact Finset.card_pos.mp (by omega)
  have hU_ne : ∀ i : I, (U i).Nonempty := fun i => (hV'_ne i).image w
  have hproper : ∀ u v : V, u ≠ v0 → v ≠ v0 → G.Adj u v → w u ≠ w v := by
    intro u v hu hv hadj heq
    have h2 := two_mul_halfCost G w (Finset.univ.erase v0)
    rw [hzero, mul_zero] at h2
    have hmem : (u, v) ∈ ((Finset.univ.erase v0) ×ˢ (Finset.univ.erase v0)).filter
        (fun uv => G.Adj uv.1 uv.2 ∧ w uv.1 = w uv.2) := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨⟨hu, hv⟩, hadj, heq⟩
    have hpos : 0 < pairCost G w (Finset.univ.erase v0) (Finset.univ.erase v0) :=
      Finset.card_pos.mpr ⟨(u, v), hmem⟩
    omega
  have hU_disj : ∀ i j : I, i ≠ j →
      ¬ (k < (Finset.univ.filter (fun v => z v = i)).card ∧
         k < (Finset.univ.filter (fun v => z v = j)).card) →
      Disjoint (U i) (U j) := by
    intro i j hij hsmall
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rw [Finset.mem_image] at hc1 hc2
    rcases hc1 with ⟨u, hu, rfl⟩
    rcases hc2 with ⟨v, hv, heq⟩
    simp only [V', Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact hproper u v hu.1 hv.1 (hcomp i j hij hsmall u v hu.2 hv.2) heq.symm
  let B := Finset.univ.filter (fun i : I => k < (Finset.univ.filter (fun v => z v = i)).card)
  let S := Finset.univ.filter (fun i : I => ¬ (k < (Finset.univ.filter (fun v => z v = i)).card))
  have hSdisj : Disjoint S B := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2)
  have hSunion : S ∪ B = Finset.univ := by
    ext i; simp only [S, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em' _
  have hU_card1_of_S : ∀ i ∈ S, (U i).card = 1 → True := fun _ _ _ => trivial
  have hU_mono : ∀ i : I, (U i).card = 1 := by
    by_cases hB2 : B.card = 2
    · rcases Finset.card_eq_two.mp hB2 with ⟨b1, b2, hbne, hBeq⟩
      have hb1 : k < (Finset.univ.filter (fun v => z v = b1)).card := by
        have : b1 ∈ B := by rw [hBeq]; simp
        exact (Finset.mem_filter.mp this).2
      have hb2 : k < (Finset.univ.filter (fun v => z v = b2)).card := by
        have : b2 ∈ B := by rw [hBeq]; simp
        exact (Finset.mem_filter.mp this).2
      have hSU_disj : (S : Set I).PairwiseDisjoint U := by
        intro i hi j hj hij
        refine hU_disj i j hij ?_
        intro ⟨hbi, _⟩
        have : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi⟩
        exact Finset.disjoint_left.mp hSdisj hi this
      have hSB_disj : Disjoint (S.biUnion U) (U b1 ∪ U b2) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        rw [Finset.mem_biUnion] at hc1
        rcases hc1 with ⟨i, hi, hci⟩
        have hnotB : i ∉ B := Finset.disjoint_left.mp hSdisj hi
        have hsmall_i : ¬ (k < (Finset.univ.filter (fun v => z v = i)).card) := by
          intro hb; exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        rw [Finset.mem_union] at hc2
        rcases hc2 with hcb1 | hcb2
        · have hne1 : i ≠ b1 := by rintro rfl; exact hsmall_i hb1
          exact Finset.disjoint_left.mp (hU_disj i b1 hne1 (fun h => hsmall_i h.1)) hci hcb1
        · have hne2 : i ≠ b2 := by rintro rfl; exact hsmall_i hb2
          exact Finset.disjoint_left.mp (hU_disj i b2 hne2 (fun h => hsmall_i h.1)) hci hcb2
      have hScard_sum : S.card ≤ (S.biUnion U).card := by
        rw [Finset.card_biUnion hSU_disj]
        calc S.card = S.sum (fun _ => 1) := by simp
          _ ≤ S.sum (fun i => (U i).card) := Finset.sum_le_sum (fun i _ => Finset.one_le_card.mpr (hU_ne i))
      have hB_colors : (U b1 ∪ U b2).card ≤ 2 := by
        have hle := Finset.card_le_univ (S.biUnion U ∪ (U b1 ∪ U b2))
        rw [Finset.card_union_of_disjoint hSB_disj, ← hcard_eq] at hle
        have hq_eq : S.card + 2 = Fintype.card I := by
          rw [← hB2, ← Finset.card_union_of_disjoint hSdisj, hSunion, Finset.card_univ]
        omega
      have hB_res : ∀ (i j : I), i ≠ j →
          k < (Finset.univ.filter (fun v => z v = i)).card →
          k < (Finset.univ.filter (fun v => z v = j)).card →
          (Finset.univ.filter (fun v => z v = j)).card ≤ (Finset.univ.filter (fun v => z v = i)).card →
          (U i ∪ U j).card ≤ 2 →
          (U i).card = 1 ∧ (U j).card = 1 ∧ Disjoint (U i) (U j) := by
        intro i j hij hbi hbj hle hcol
        rcases hcirc i j hij hbi hbj hle with ⟨eA, eB, he⟩
        let xDel : Option (Fin (Finset.univ.filter (fun v => z v = i)).card) :=
          if hv : z v0 = i then some (eA ⟨v0, hv⟩) else none
        let yDel : Option (Fin (Finset.univ.filter (fun v => z v = j)).card) :=
          if hv : z v0 = j then some (eB ⟨v0, hv⟩) else none
        have hdel : (if xDel.isSome then 1 else 0) + (if yDel.isSome then 1 else 0) ≤ 1 := by
          have hxy : ¬ (xDel.isSome = true ∧ yDel.isSome = true) := by
            dsimp only [xDel, yDel]
            split_ifs with h1 h2
            · intro _; exact hij (h1.symm.trans h2)
            · simp
            · simp
            · simp
          by_cases hx : xDel.isSome = true <;> by_cases hy : yDel.isSome = true
          · exact absurd ⟨hx, hy⟩ hxy
          · simp [hx, hy]
          · simp [hx, hy]
          · simp [hx, hy]
        let wA : Fin (Finset.univ.filter (fun v => z v = i)).card → C := fun x => w (eA.symm x).1
        let wB : Fin (Finset.univ.filter (fun v => z v = j)).card → C := fun y => w (eB.symm y).1
        have hA_im : (Finset.univ.filter (fun x => some x ≠ xDel)).image wA = U i := by
          ext c
          simp only [U, V', Finset.mem_image, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨(eA.symm x).1, ⟨?_, (eA.symm x).2⟩, rfl⟩
            intro heqv
            apply hx
            dsimp only [xDel]
            have hz : z v0 = i := heqv ▸ (eA.symm x).2
            rw [dite_eq_left_of_eq_true (eq_true hz)]
            congr 1
            exact (Equiv.symm_apply_eq eA).mp (Subtype.ext heqv)
          · rintro ⟨u, ⟨hne, hzu⟩, rfl⟩
            refine ⟨eA ⟨u, hzu⟩, ?_, by simp only [wA, Equiv.symm_apply_apply]⟩
            dsimp only [xDel]
            split_ifs with hzi
            · intro hsome
              have heq := Option.some_injective _ hsome
              exact hne (congrArg Subtype.val (eA.injective heq))
            · simp
        have hB_im : (Finset.univ.filter (fun y => some y ≠ yDel)).image wB = U j := by
          ext c
          simp only [U, V', Finset.mem_image, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨y, hy, rfl⟩
            refine ⟨(eB.symm y).1, ⟨?_, (eB.symm y).2⟩, rfl⟩
            intro heqv
            apply hy
            dsimp only [yDel]
            have hz : z v0 = j := heqv ▸ (eB.symm y).2
            rw [dite_eq_left_of_eq_true (eq_true hz)]
            congr 1
            exact (Equiv.symm_apply_eq eB).mp (Subtype.ext heqv)
          · rintro ⟨v, ⟨hne, hzv⟩, rfl⟩
            refine ⟨eB ⟨v, hzv⟩, ?_, by simp only [wB, Equiv.symm_apply_apply]⟩
            dsimp only [yDel]
            split_ifs with hzj
            · intro hsome
              have heq := Option.some_injective _ hsome
              exact hne (congrArg Subtype.val (eB.injective heq))
            · simp
        have hcol' : ((Finset.univ.filter (fun x => some x ≠ xDel)).image wA ∪
            (Finset.univ.filter (fun y => some y ≠ yDel)).image wB).card ≤ 2 := by
          rwa [hA_im, hB_im]
        have hprop' : ∀ x, some x ≠ xDel → ∀ y, some y ≠ yDel →
            circAdj (Finset.univ.filter (fun v => z v = j)).card k x.val y.val → wA x ≠ wB y := by
          intro x hx y hy hadj
          have hadjG : G.Adj (eA.symm x).1 (eB.symm y).1 := by
            rw [he]
            simpa using hadj
          have hnx : (eA.symm x).1 ≠ v0 := by
            intro h
            apply hx
            dsimp only [xDel]
            have hz : z v0 = i := h ▸ (eA.symm x).2
            rw [dite_eq_left_of_eq_true (eq_true hz)]
            congr 1
            exact (Equiv.symm_apply_eq eA).mp (Subtype.ext h)
          have hny : (eB.symm y).1 ≠ v0 := by
            intro h
            apply hy
            dsimp only [yDel]
            have hz : z v0 = j := h ▸ (eB.symm y).2
            rw [dite_eq_left_of_eq_true (eq_true hz)]
            congr 1
            exact (Equiv.symm_apply_eq eB).mp (Subtype.ext h)
          exact hproper _ _ hnx hny hadjG
        rcases circ_del_one_proper hk3 hbj hle wA wB xDel yDel hdel hcol' hprop' with ⟨ca, cb, hcab, ha, hb⟩
        have hUi_sub : U i ⊆ {ca} := by
          intro c hc
          rw [← hA_im, Finset.mem_image] at hc
          rcases hc with ⟨x, hx, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rw [Finset.mem_singleton]
          exact ha x hx
        have hUj_sub : U j ⊆ {cb} := by
          intro c hc
          rw [← hB_im, Finset.mem_image] at hc
          rcases hc with ⟨y, hy, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          rw [Finset.mem_singleton]
          exact hb y hy
        have hUi1 : (U i).card = 1 := by
          have := (hU_ne i).card_pos
          have := Finset.card_le_card hUi_sub
          rw [Finset.card_singleton] at this
          omega
        have hUj1 : (U j).card = 1 := by
          have := (hU_ne j).card_pos
          have := Finset.card_le_card hUj_sub
          rw [Finset.card_singleton] at this
          omega
        refine ⟨hUi1, hUj1, ?_⟩
        rw [Finset.disjoint_left]
        intro c hci hcj
        have hca := Finset.mem_singleton.mp (hUi_sub hci)
        have hcb := Finset.mem_singleton.mp (hUj_sub hcj)
        exact hcab (hca.symm.trans hcb)
      have hB12 : (U b1).card = 1 ∧ (U b2).card = 1 ∧ Disjoint (U b1) (U b2) := by
        by_cases hle : (Finset.univ.filter (fun v => z v = b2)).card ≤ (Finset.univ.filter (fun v => z v = b1)).card
        · exact hB_res b1 b2 hbne hb1 hb2 hle hB_colors
        · have hle' : (Finset.univ.filter (fun v => z v = b1)).card ≤ (Finset.univ.filter (fun v => z v = b2)).card := by omega
          rw [Finset.union_comm] at hB_colors
          have hr := hB_res b2 b1 hbne.symm hb2 hb1 hle' hB_colors
          exact ⟨hr.2.1, hr.1, hr.2.2.symm⟩
      have hB_card2 : (U b1 ∪ U b2).card = 2 := by
        rw [Finset.card_union_of_disjoint hB12.2.2, hB12.1, hB12.2.1]
      have hScard_eq : (S.biUnion U).card = S.card := by
        have hle1 := Finset.card_le_univ (S.biUnion U ∪ (U b1 ∪ U b2))
        rw [Finset.card_union_of_disjoint hSB_disj, hB_card2, ← hcard_eq] at hle1
        have hq_eq : S.card + 2 = Fintype.card I := by
          rw [← hB2, ← Finset.card_union_of_disjoint hSdisj, hSunion, Finset.card_univ]
        omega
      intro i
      by_cases hiB : i ∈ B
      · rw [hBeq] at hiB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hiB
        rcases hiB with rfl | rfl
        · exact hB12.1
        · exact hB12.2.1
      · have hiS : i ∈ S := by
          have := hSunion ▸ Finset.mem_univ i
          rw [Finset.mem_union] at this
          exact this.resolve_right hiB
        have hsum_eq : S.sum (fun j => (U j).card) = S.card := by
          rw [← Finset.card_biUnion hSU_disj, hScard_eq]
        by_contra hne1
        have hge2 : 2 ≤ (U i).card := by have := (hU_ne i).card_pos; omega
        have hlt : S.card < S.sum (fun j => (U j).card) := by
          calc S.card = (S.erase i).sum (fun _ => 1) + 1 := by
                rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hiS]
                have := Finset.Nonempty.card_pos ⟨i, hiS⟩; omega
            _ < (S.erase i).sum (fun j => (U j).card) + (U i).card := by
                have hle_er : (S.erase i).sum (fun _ => 1) ≤ (S.erase i).sum (fun j => (U j).card) :=
                  Finset.sum_le_sum (fun j _ => Finset.one_le_card.mpr (hU_ne j))
                omega
            _ = S.sum (fun j => (U j).card) := Finset.sum_erase_add S (fun j => (U j).card) hiS
        omega
    · have hB_le1 : B.card ≤ 1 := by
        have := hbig2
        change B.card ≤ 2 at this
        omega
      have hpw : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint U := by
        intro i _ j _ hij
        refine hU_disj i j hij ?_
        intro ⟨hbi, hbj⟩
        have hsub : {i, j} ⊆ B := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hij]), Finset.card_singleton] at hle
        omega
      have hsum_le : (Finset.univ : Finset I).sum (fun i => (U i).card) ≤ Fintype.card I := by
        rw [← Finset.card_biUnion (fun i _ j _ hij => hpw (Finset.mem_univ i) (Finset.mem_univ j) hij), hcard_eq]
        exact Finset.card_le_univ _
      intro i
      by_contra hne1
      have hge2 : 2 ≤ (U i).card := by have := (hU_ne i).card_pos; omega
      have hlt : Fintype.card I < (Finset.univ : Finset I).sum (fun j => (U j).card) := by
        calc Fintype.card I = (Finset.univ.erase i).sum (fun _ => 1) + 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
              omega
          _ < (Finset.univ.erase i).sum (fun j => (U j).card) + (U i).card := by
              have hle_er : (Finset.univ.erase i).sum (fun _ => 1) ≤ (Finset.univ.erase i).sum (fun j => (U j).card) :=
                Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ.erase i) => Finset.one_le_card.mpr (hU_ne j))
              omega
          _ = (Finset.univ : Finset I).sum (fun j => (U j).card) :=
              Finset.sum_erase_add Finset.univ (fun j => (U j).card) (Finset.mem_univ i)
      omega
  have hU_disj_all : ∀ i j : I, i ≠ j → Disjoint (U i) (U j) := by
    intro i j hij
    by_cases hbig : k < (Finset.univ.filter (fun v => z v = i)).card ∧
                    k < (Finset.univ.filter (fun v => z v = j)).card
    · have hB_le2 : B.card = 2 := by
        have hsub : {i, j} ⊆ B := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbig.1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbig.2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hij]), Finset.card_singleton] at hle
        have : B.card ≤ 2 := hbig2
        omega
      have hi1 := hU_mono i
      have hj1 := hU_mono j
      rcases Finset.card_eq_one.mp hi1 with ⟨ci, hci⟩
      rcases Finset.card_eq_one.mp hj1 with ⟨cj, hcj⟩
      have hne_c : ci ≠ cj := by
        intro heq
        subst heq
        have h1 : ∃ u ∈ V' i, w u = ci := by
          have : ci ∈ U i := hci ▸ Finset.mem_singleton_self ci
          exact Finset.mem_image.mp this
        have h2 : ∃ v ∈ V' j, w v = ci := by
          have : ci ∈ U j := hcj ▸ Finset.mem_singleton_self ci
          exact Finset.mem_image.mp this
        rcases h1 with ⟨u, hu, hwu⟩
        rcases h2 with ⟨v, hv, hwv⟩
        simp only [V', Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        have hex_edge : ∃ u0 ∈ V' i, ∃ v0' ∈ V' j, G.Adj u0 v0' := by
          by_cases hle : (Finset.univ.filter (fun v => z v = j)).card ≤ (Finset.univ.filter (fun v => z v = i)).card
          · rcases hcirc i j hij hbig.1 hbig.2 hle with ⟨eA, eB, he⟩
            have hex_x : ∃ x, (eA.symm x).1 ≠ v0 := by
              by_contra h
              rw [not_exists] at h
              have hle1 : (Finset.univ.filter (fun v => z v = i)).card ≤ 1 := by
                have hsub : Finset.univ.filter (fun v => z v = i) ⊆ {v0} := by
                  intro v hv
                  rw [Finset.mem_singleton]
                  have := h (eA ⟨v, (Finset.mem_filter.mp hv).2⟩)
                  simpa using this
                exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
              omega
            rcases hex_x with ⟨x, hxne⟩
            have hnbr := circNbrs_card (le_of_lt hbig.2) (by omega : 1 ≤ k) x.val
            have hex_y : ∃ y, (eB.symm y).1 ≠ v0 ∧ circAdj (Finset.univ.filter (fun v => z v = j)).card k x.val y.val := by
              by_contra h
              rw [not_exists] at h
              have hsub : Finset.univ.filter (fun y : Fin (Finset.univ.filter (fun v => z v = j)).card =>
                  circAdj (Finset.univ.filter (fun v => z v = j)).card k x.val y.val) ⊆
                  Finset.univ.filter (fun y => (eB.symm y).1 = v0) := by
                intro y hy
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
                by_contra hne
                exact h y ⟨hne, hy⟩
              have hle1 : (Finset.univ.filter (fun y : Fin (Finset.univ.filter (fun v => z v = j)).card =>
                  (eB.symm y).1 = v0)).card ≤ 1 := by
                refine Finset.card_le_one.mpr ?_
                intro y1 hy1 y2 hy2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
                exact eB.symm.injective (Subtype.ext (hy1.trans hy2.symm))
              have hle2 := Finset.card_le_card hsub
              omega
            rcases hex_y with ⟨y, hyne, hadj⟩
            refine ⟨(eA.symm x).1, Finset.mem_erase.mpr ⟨hxne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eA.symm x).2⟩⟩,
              (eB.symm y).1, Finset.mem_erase.mpr ⟨hyne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eB.symm y).2⟩⟩, ?_⟩
            rw [he]; simpa using hadj
          · have hle' : (Finset.univ.filter (fun v => z v = i)).card ≤ (Finset.univ.filter (fun v => z v = j)).card := by omega
            rcases hcirc j i hij.symm hbig.2 hbig.1 hle' with ⟨eA, eB, he⟩
            have hex_x : ∃ x, (eA.symm x).1 ≠ v0 := by
              by_contra h
              rw [not_exists] at h
              have hle1 : (Finset.univ.filter (fun v => z v = j)).card ≤ 1 := by
                have hsub : Finset.univ.filter (fun v => z v = j) ⊆ {v0} := by
                  intro v hv
                  rw [Finset.mem_singleton]
                  have := h (eA ⟨v, (Finset.mem_filter.mp hv).2⟩)
                  simpa using this
                exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
              omega
            rcases hex_x with ⟨x, hxne⟩
            have hnbr := circNbrs_card (le_of_lt hbig.1) (by omega : 1 ≤ k) x.val
            have hex_y : ∃ y, (eB.symm y).1 ≠ v0 ∧ circAdj (Finset.univ.filter (fun v => z v = i)).card k x.val y.val := by
              by_contra h
              rw [not_exists] at h
              have hsub : Finset.univ.filter (fun y : Fin (Finset.univ.filter (fun v => z v = i)).card =>
                  circAdj (Finset.univ.filter (fun v => z v = i)).card k x.val y.val) ⊆
                  Finset.univ.filter (fun y => (eB.symm y).1 = v0) := by
                intro y hy
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
                by_contra hne
                exact h y ⟨hne, hy⟩
              have hle1 : (Finset.univ.filter (fun y : Fin (Finset.univ.filter (fun v => z v = i)).card =>
                  (eB.symm y).1 = v0)).card ≤ 1 := by
                refine Finset.card_le_one.mpr ?_
                intro y1 hy1 y2 hy2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
                exact eB.symm.injective (Subtype.ext (hy1.trans hy2.symm))
              have hle2 := Finset.card_le_card hsub
              omega
            rcases hex_y with ⟨y, hyne, hadj⟩
            refine ⟨(eB.symm y).1, Finset.mem_erase.mpr ⟨hyne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eB.symm y).2⟩⟩,
              (eA.symm x).1, Finset.mem_erase.mpr ⟨hxne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eA.symm x).2⟩⟩, ?_⟩
            exact ((he (eA.symm x) (eB.symm y)).mpr (by simpa using hadj)).symm
        rcases hex_edge with ⟨u0, hu0, v0', hv0', hadj0⟩
        have hwu0 : w u0 = ci := Finset.mem_singleton.mp (hci ▸ Finset.mem_image_of_mem w hu0)
        have hwv0' : w v0' = ci := Finset.mem_singleton.mp (hcj ▸ Finset.mem_image_of_mem w hv0')
        simp only [V', Finset.mem_erase] at hu0 hv0'
        exact hproper u0 v0' hu0.1 hv0'.1 hadj0 (hwu0.trans hwv0'.symm)
      rw [hci, hcj]
      exact Finset.disjoint_singleton.mpr hne_c
    · exact hU_disj i j hij hbig
  let gfun : I → C := fun i => Classical.choose (hU_ne i)
  have hgfun_mem : ∀ i : I, gfun i ∈ U i := fun i => Classical.choose_spec (hU_ne i)
  have hgfun_eq : ∀ i : I, ∀ v ∈ V' i, w v = gfun i := by
    intro i v hv
    have h1 := Finset.card_eq_one.mp (hU_mono i)
    rcases h1 with ⟨c, hc⟩
    have hvmem : w v ∈ ({c} : Finset C) := hc ▸ Finset.mem_image_of_mem w hv
    have hgmem : gfun i ∈ ({c} : Finset C) := hc ▸ hgfun_mem i
    rw [Finset.mem_singleton] at hvmem hgmem
    exact hvmem.trans hgmem.symm
  have hgfun_inj : Function.Injective gfun := by
    intro i j heq
    by_contra hij
    have hd := hU_disj_all i j hij
    rw [Finset.disjoint_left] at hd
    exact hd (hgfun_mem i) (heq ▸ hgfun_mem j)
  have hgfun_bij : Function.Bijective gfun :=
    (Fintype.bijective_iff_injective_and_card gfun).mpr ⟨hgfun_inj, hcard_eq⟩
  refine ⟨Equiv.ofBijective gfun hgfun_bij, ?_⟩
  intro v hv
  change w v = gfun (z v)
  exact hgfun_eq (z v) v (Finset.mem_erase.mpr ⟨hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)

lemma nat_two_by_two_ge (k x0 x1 y0 y1 : ℕ) (hxk : k ≤ x0 + x1) (hyk : k ≤ y0 + y1)
    (h1 : ¬ (x0 = 0 ∧ y1 = 0)) (h2 : ¬ (x1 = 0 ∧ y0 = 0)) :
    k ≤ x0 * y0 + x1 * y1 := by
  by_cases hx0 : x0 = 0
  · have hy1 : 1 ≤ y1 := Nat.pos_of_ne_zero (fun h => h1 ⟨hx0, h⟩)
    have hx1 : k ≤ x1 := by omega
    calc k = k * 1 := (mul_one k).symm
      _ ≤ x1 * y1 := Nat.mul_le_mul hx1 hy1
      _ ≤ x0 * y0 + x1 * y1 := Nat.le_add_left _ _
  · by_cases hx1 : x1 = 0
    · have hy0 : 1 ≤ y0 := Nat.pos_of_ne_zero (fun h => h2 ⟨hx1, h⟩)
      have hx0' : k ≤ x0 := by omega
      calc k = k * 1 := (mul_one k).symm
        _ ≤ x0 * y0 := Nat.mul_le_mul hx0' hy0
        _ ≤ x0 * y0 + x1 * y1 := Nat.le_add_right _ _
    · have hx0p : 1 ≤ x0 := Nat.pos_of_ne_zero hx0
      have hx1p : 1 ≤ x1 := Nat.pos_of_ne_zero hx1
      calc k ≤ y0 + y1 := hyk
        _ = 1 * y0 + 1 * y1 := by rw [one_mul, one_mul]
        _ ≤ x0 * y0 + x1 * y1 := add_le_add (Nat.mul_le_mul_right y0 hx0p) (Nat.mul_le_mul_right y1 hx1p)

lemma nat_two_by_two_eq (k x0 x1 y0 y1 : ℕ) (hk3 : 3 ≤ k)
    (hxk : k ≤ x0 + x1) (hyk : k ≤ y0 + y1) (hck : x0 * y0 + x1 * y1 = k) :
    (x0 = 0 ∧ y1 = 1 ∧ x1 = k) ∨ (x1 = 0 ∧ y0 = 1 ∧ x0 = k) ∨
    (y0 = 0 ∧ x1 = 1 ∧ y1 = k) ∨ (y1 = 0 ∧ x0 = 1 ∧ y0 = k) := by
  by_cases hx0 : x0 = 0
  · have hy1p : 1 ≤ y1 := by
      by_contra h
      have : y1 = 0 := by omega
      rw [hx0, this] at hck; omega
    have hx1 : k ≤ x1 := by omega
    have hmul : x1 * y1 = k := by rw [hx0, zero_mul, zero_add] at hck; exact hck
    have hy1_le : y1 ≤ 1 := by nlinarith
    have hy1_eq : y1 = 1 := by omega
    rw [hy1_eq, mul_one] at hmul
    exact Or.inl ⟨hx0, hy1_eq, hmul⟩
  · by_cases hx1 : x1 = 0
    · have hy0p : 1 ≤ y0 := by
        by_contra h
        have : y0 = 0 := by omega
        rw [hx1, this] at hck; omega
      have hx0' : k ≤ x0 := by omega
      have hmul : x0 * y0 = k := by rw [hx1, zero_mul, add_zero] at hck; exact hck
      have hy0_le : y0 ≤ 1 := by nlinarith
      have hy0_eq : y0 = 1 := by omega
      rw [hy0_eq, mul_one] at hmul
      exact Or.inr (Or.inl ⟨hx1, hy0_eq, hmul⟩)
    · by_cases hy0 : y0 = 0
      · have hx1p : 1 ≤ x1 := Nat.pos_of_ne_zero hx1
        have hy1' : k ≤ y1 := by omega
        have hmul : x1 * y1 = k := by rw [hy0, mul_zero, zero_add] at hck; exact hck
        have hx1_le : x1 ≤ 1 := by nlinarith
        have hx1_eq : x1 = 1 := by omega
        rw [hx1_eq, one_mul] at hmul
        exact Or.inr (Or.inr (Or.inl ⟨hy0, hx1_eq, hmul⟩))
      · by_cases hy1 : y1 = 0
        · have hx0p : 1 ≤ x0 := Nat.pos_of_ne_zero hx0
          have hy0' : k ≤ y0 := by omega
          have hmul : x0 * y0 = k := by rw [hy1, mul_zero, add_zero] at hck; exact hck
          have hx0_le : x0 ≤ 1 := by nlinarith
          have hx0_eq : x0 = 1 := by omega
          rw [hx0_eq, one_mul] at hmul
          exact Or.inr (Or.inr (Or.inr ⟨hy1, hx0_eq, hmul⟩))
        · exfalso
          have hx0p : 1 ≤ x0 := Nat.pos_of_ne_zero hx0
          have hx1p : 1 ≤ x1 := Nat.pos_of_ne_zero hx1
          have hy0p : 1 ≤ y0 := Nat.pos_of_ne_zero hy0
          have hy1p : 1 ≤ y1 := Nat.pos_of_ne_zero hy1
          have h1 : x0 + y0 - 1 ≤ x0 * y0 := by
            have := Nat.mul_le_mul (Nat.sub_le x0 0) (Nat.sub_le y0 0)
            nlinarith
          have h2 : x1 + y1 - 1 ≤ x1 * y1 := by nlinarith
          omega

lemma good_q2_ordered {V I C : Type*} [Fintype V] [Fintype I] [Fintype C]
    [DecidableEq V] [DecidableEq I] [DecidableEq C]
    {k : ℕ} {z : V → I} {G : SimpleGraph V} (hcfg : GoodCfg k z G)
    (hq2 : Fintype.card I = 2) (hcard_eq : Fintype.card I = Fintype.card C)
    (i0 i1 : I) (hi01 : i0 ≠ i1)
    (hle_sz : (Finset.univ.filter (fun v => z v = i1)).card ≤
              (Finset.univ.filter (fun v => z v = i0)).card)
    (w : V → C) :
    ((¬ ∃ g : I ≃ C, ∀ v, w v = g (z v)) → k ≤ halfCost G w Finset.univ) ∧
    (3 ≤ k → halfCost G w Finset.univ = k →
      ∃ (g : I ≃ C) (v : V), w v ≠ g (z v) ∧ ∀ u : V, u ≠ v → w u = g (z u)) := by
  have hk2 := hcfg.hk
  have hiall : ∀ i : I, i = i0 ∨ i = i1 := by
    intro i
    by_contra h
    push Not at h
    have hsub : ({i0, i1, i} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hi01, h.1.symm]),
        Finset.card_insert_of_notMem (by simp [h.2.symm]),
        Finset.card_singleton, Finset.card_univ, hq2] at hcard
    omega
  let V0 := Finset.univ.filter (fun v : V => z v = i0)
  let V1 := Finset.univ.filter (fun v : V => z v = i1)
  have hVdisj : Disjoint V0 V1 := by
    rw [Finset.disjoint_left]
    intro v h0 h1
    simp only [V0, V1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    exact hi01 (h0.symm.trans h1)
  have hVcov : V0 ∪ V1 = Finset.univ := by
    ext v
    simp only [V0, V1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hiall (z v)
  have hcost_eq : halfCost G w Finset.univ = pairCost G w V0 V1 := by
    rw [← hVcov, halfCost_union G w hVdisj, halfCost_class_eq_zero hcfg w i0,
        halfCost_class_eq_zero hcfg w i1, zero_add, add_zero]
  let eC : C ≃ Fin 2 := Fintype.equivFinOfCardEq (hcard_eq.symm.trans hq2)
  let c0 := eC.symm 0
  let c1 := eC.symm 1
  have hc01 : c0 ≠ c1 := fun h => by have := eC.symm.injective h; exact absurd this (by decide)
  have hequiv_two : ∀ a b : Fin 2, a ≠ b → ∃ g : I ≃ C, g i0 = eC.symm a ∧ g i1 = eC.symm b := by
    intro a b hab
    let f : I → C := fun i => if i = i0 then eC.symm a else eC.symm b
    have hf_inj : Function.Injective f := by
      intro x y hxy
      rcases hiall x with rfl | rfl <;> rcases hiall y with rfl | rfl
      · rfl
      · exfalso
        simp only [f, if_pos rfl, if_neg hi01.symm] at hxy
        exact hab (eC.symm.injective hxy)
      · exfalso
        simp only [f, if_neg hi01.symm, if_pos rfl] at hxy
        exact hab (eC.symm.injective hxy.symm)
      · rfl
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩
    refine ⟨Equiv.ofBijective f hf_bij, ?_, ?_⟩
    · simp [Equiv.ofBijective, f]
    · simp [Equiv.ofBijective, f, hi01.symm]
  by_cases hbig : k < V0.card ∧ k < V1.card
  · dsimp only [V0, V1] at hbig hle_sz
    rcases hcfg.circ_if_both_big i0 i1 hi01 hbig.1 hbig.2 hle_sz with ⟨eA, eB, he⟩
    let wA : Fin V0.card → Fin 2 := fun x => eC (w (eA.symm x).1)
    let wB : Fin V1.card → Fin 2 := fun y => eC (w (eB.symm y).1)
    have hcirc_eq : pairCost G w V0 V1 =
        ((Finset.univ : Finset (Fin V0.card × Fin V1.card)).filter
          (fun xy => circAdj V1.card k xy.1.val xy.2.val ∧ wA xy.1 = wB xy.2)).card := by
      dsimp only [pairCost]
      refine Finset.card_bij
        (fun uv huv =>
          (eA ⟨uv.1, (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1).2⟩,
           eB ⟨uv.2, (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).2).2⟩))
        ?_ ?_ ?_
      · intro uv huv
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, V0, V1] at huv ⊢
        refine ⟨?_, ?_⟩
        · have hadj := (he ⟨uv.1, huv.1.1⟩ ⟨uv.2, huv.1.2⟩).mp huv.2.1
          simpa using hadj
        · simp [wA, wB, huv.2.2]
      · intro uv1 huv1 uv2 huv2 heq
        simp only [Finset.mem_filter, Finset.mem_product, V0, V1, Finset.mem_univ, true_and] at huv1 huv2
        simp only [Prod.mk.injEq] at heq
        have h1 := congrArg Subtype.val (eA.injective heq.1)
        have h2 := congrArg Subtype.val (eB.injective heq.2)
        ext <;> first | exact h1 | exact h2
      · intro xy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
        refine ⟨((eA.symm xy.1).1, (eB.symm xy.2).1), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_product, V0, V1, Finset.mem_univ, true_and]
        refine ⟨⟨(eA.symm xy.1).2, (eB.symm xy.2).2⟩, ?_, eC.injective hxy.2⟩
        rw [he]
        simpa using hxy.1
    have h2c := circ_full_two_color hk2 hbig.2 hle_sz wA wB
    rw [← hcirc_eq, ← hcost_eq] at h2c
    constructor
    · intro hnp
      apply h2c.1
      rintro ⟨a, b, hab, ha, hb⟩
      rcases hequiv_two a b hab with ⟨g, hg0, hg1⟩
      apply hnp
      refine ⟨g, fun v => ?_⟩
      rcases hiall (z v) with hv0 | hv1
      · rw [hv0, hg0]
        have := ha (eA ⟨v, hv0⟩)
        dsimp only [wA] at this
        simp only [Equiv.symm_apply_apply] at this
        exact eC.injective (by simpa using this)
      · rw [hv1, hg1]
        have := hb (eB ⟨v, hv1⟩)
        dsimp only [wB] at this
        simp only [Equiv.symm_apply_apply] at this
        exact eC.injective (by simpa using this)
    · intro hk3 hck
      rcases h2c.2 hk3 hck with ⟨a, b, hab, (⟨⟨x0, hx0, hxall⟩, hball⟩ | ⟨hxall, ⟨y0, hy0, hball⟩⟩)⟩
      · rcases hequiv_two a b hab with ⟨g, hg0, hg1⟩
        refine ⟨g, (eA.symm x0).1, ?_, ?_⟩
        · rw [(eA.symm x0).2, hg0]
          intro h
          have hx0' : wA x0 = a := by simp [wA, h]
          rw [hx0] at hx0'
          exact hab hx0'.symm
        · intro u hne
          rcases hiall (z u) with hu0 | hu1
          · rw [hu0, hg0]
            have hne' : eA ⟨u, hu0⟩ ≠ x0 := fun h => hne (by
              have := congrArg Subtype.val ((Equiv.eq_symm_apply eA).mpr h)
              simpa using this)
            have := hxall (eA ⟨u, hu0⟩) hne'
            dsimp only [wA] at this
            simp only [Equiv.symm_apply_apply] at this
            exact eC.injective (by simpa using this)
          · rw [hu1, hg1]
            have := hball (eB ⟨u, hu1⟩)
            dsimp only [wB] at this
            simp only [Equiv.symm_apply_apply] at this
            exact eC.injective (by simpa using this)
      · rcases hequiv_two a b hab with ⟨g, hg0, hg1⟩
        refine ⟨g, (eB.symm y0).1, ?_, ?_⟩
        · rw [(eB.symm y0).2, hg1]
          intro h
          have hy0' : wB y0 = b := by simp [wB, h]
          rw [hy0] at hy0'
          exact hab hy0'
        · intro u hne
          rcases hiall (z u) with hu0 | hu1
          · rw [hu0, hg0]
            have := hxall (eA ⟨u, hu0⟩)
            dsimp only [wA] at this
            simp only [Equiv.symm_apply_apply] at this
            exact eC.injective (by simpa using this)
          · rw [hu1, hg1]
            have hne' : eB ⟨u, hu1⟩ ≠ y0 := fun h => hne (by
              have := congrArg Subtype.val ((Equiv.eq_symm_apply eB).mpr h)
              simpa using this)
            have := hball (eB ⟨u, hu1⟩) hne'
            dsimp only [wB] at this
            simp only [Equiv.symm_apply_apply] at this
            exact eC.injective (by simpa using this)
  · have hpc := good_pairCost_complete hcfg w hi01 hbig
    rw [← hcost_eq] at hpc
    let x0 := (Finset.univ.filter (fun v => z v = i0 ∧ w v = c0)).card
    let x1 := (Finset.univ.filter (fun v => z v = i0 ∧ w v = c1)).card
    let y0 := (Finset.univ.filter (fun v => z v = i1 ∧ w v = c0)).card
    let y1 := (Finset.univ.filter (fun v => z v = i1 ∧ w v = c1)).card
    have hc_all : ∀ c : C, c = c0 ∨ c = c1 := by
      intro c
      rcases fin2_cases (eC c) with h0 | h1
      · exact Or.inl (eC.injective (by simp [c0, h0]))
      · exact Or.inr (eC.injective (by simp [c1, h1]))
    have hsum_c : halfCost G w Finset.univ = x0 * y0 + x1 * y1 := by
      rw [hpc]
      have hunivC : (Finset.univ : Finset C) = {c0, c1} := by
        ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact hc_all c
      rw [hunivC, Finset.sum_pair hc01]
    have hx_sum : x0 + x1 = V0.card := by
      have hdisj : Disjoint (Finset.univ.filter (fun v => z v = i0 ∧ w v = c0))
          (Finset.univ.filter (fun v => z v = i0 ∧ w v = c1)) := by
        rw [Finset.disjoint_left]; intro v h0 h1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
        exact hc01 (h0.2.symm.trans h1.2)
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, V0]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases hc_all (w v) with hc | hc <;> [exact Or.inl ⟨h, hc⟩; exact Or.inr ⟨h, hc⟩]
    have hy_sum : y0 + y1 = V1.card := by
      have hdisj : Disjoint (Finset.univ.filter (fun v => z v = i1 ∧ w v = c0))
          (Finset.univ.filter (fun v => z v = i1 ∧ w v = c1)) := by
        rw [Finset.disjoint_left]; intro v h0 h1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
        exact hc01 (h0.2.symm.trans h1.2)
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, V1]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases hc_all (w v) with hc | hc <;> [exact Or.inl ⟨h, hc⟩; exact Or.inr ⟨h, hc⟩]
    have hV0_ge : k ≤ V0.card := hcfg.size_ge i0
    have hV1_ge : k ≤ V1.card := hcfg.size_ge i1
    have hxk : k ≤ x0 + x1 := hx_sum.symm ▸ hV0_ge
    have hyk : k ≤ y0 + y1 := hy_sum.symm ▸ hV1_ge
    have hmono0 : ∀ (a b : Fin 2), a ≠ b → x0 = 0 → y1 = 0 →
        ∀ v, w v = (if z v = i0 then eC.symm 1 else eC.symm 0) := by
      intro _ _ _ hx0_0 hy1_0 v
      rcases hiall (z v) with hv0 | hv1
      · rw [if_pos hv0]
        have hnot : v ∉ Finset.univ.filter (fun u => z u = i0 ∧ w u = c0) := by
          rw [Finset.card_eq_zero.mp hx0_0]; exact Finset.notMem_empty v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv0] at hnot
        rcases hc_all (w v) with h | h
        · exact absurd h hnot
        · exact h
      · rw [if_neg (by rw [hv1]; exact hi01.symm)]
        have hnot : v ∉ Finset.univ.filter (fun u => z u = i1 ∧ w u = c1) := by
          rw [Finset.card_eq_zero.mp hy1_0]; exact Finset.notMem_empty v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv1] at hnot
        rcases hc_all (w v) with h | h
        · exact h
        · exact absurd h hnot
    have hmono1 : x1 = 0 → y0 = 0 →
        ∀ v, w v = (if z v = i0 then eC.symm 0 else eC.symm 1) := by
      intro hx1_0 hy0_0 v
      rcases hiall (z v) with hv0 | hv1
      · rw [if_pos hv0]
        have hnot : v ∉ Finset.univ.filter (fun u => z u = i0 ∧ w u = c1) := by
          rw [Finset.card_eq_zero.mp hx1_0]; exact Finset.notMem_empty v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv0] at hnot
        rcases hc_all (w v) with h | h
        · exact h
        · exact absurd h hnot
      · rw [if_neg (by rw [hv1]; exact hi01.symm)]
        have hnot : v ∉ Finset.univ.filter (fun u => z u = i1 ∧ w u = c0) := by
          rw [Finset.card_eq_zero.mp hy0_0]; exact Finset.notMem_empty v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv1] at hnot
        rcases hc_all (w v) with h | h
        · exact absurd h hnot
        · exact h
    constructor
    · intro hnp
      rw [hsum_c]
      refine nat_two_by_two_ge k x0 x1 y0 y1 hxk hyk ?_ ?_
      · rintro ⟨hx0_0, hy1_0⟩
        rcases hequiv_two 1 0 (by decide) with ⟨g, hg0, hg1⟩
        apply hnp; refine ⟨g, fun v => ?_⟩
        have := hmono0 1 0 (by decide) hx0_0 hy1_0 v
        rcases hiall (z v) with hv | hv
        · rw [hv, hg0]; simpa [hv] using this
        · rw [hv, hg1]; simpa [hv, hi01.symm] using this
      · rintro ⟨hx1_0, hy0_0⟩
        rcases hequiv_two 0 1 (by decide) with ⟨g, hg0, hg1⟩
        apply hnp; refine ⟨g, fun v => ?_⟩
        have := hmono1 hx1_0 hy0_0 v
        rcases hiall (z v) with hv | hv
        · rw [hv, hg0]; simpa [hv] using this
        · rw [hv, hg1]; simpa [hv, hi01.symm] using this
    · intro hk3 hck
      rw [hsum_c] at hck
      rcases nat_two_by_two_eq k x0 x1 y0 y1 hk3 hxk hyk hck with
        ⟨hx0_0, hy1_1, _⟩ | ⟨hx1_0, hy0_1, _⟩ | ⟨hy0_0, hx1_1, _⟩ | ⟨hy1_0, hx0_1, _⟩
      · rcases Finset.card_eq_one.mp hy1_1 with ⟨v0, hv0⟩
        have hv0_mem := hv0 ▸ Finset.mem_singleton_self v0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv0_mem
        rcases hequiv_two 1 0 (by decide) with ⟨g, hg0, hg1⟩
        refine ⟨g, v0, ?_, ?_⟩
        · rw [hv0_mem.1, hg1, hv0_mem.2]; exact hc01.symm
        · intro u hne
          rcases hiall (z u) with hu0 | hu1
          · rw [hu0, hg0]
            have hnot : u ∉ Finset.univ.filter (fun v => z v = i0 ∧ w v = c0) := by
              rw [Finset.card_eq_zero.mp hx0_0]; exact Finset.notMem_empty u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu0] at hnot
            rcases hc_all (w u) with h | h <;> [exact absurd h hnot; exact h]
          · rw [hu1, hg1]
            have hnot : u ∉ Finset.univ.filter (fun v => z v = i1 ∧ w v = c1) := by
              rw [hv0, Finset.mem_singleton]; exact hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu1] at hnot
            rcases hc_all (w u) with h | h <;> [exact h; exact absurd h hnot]
      · rcases Finset.card_eq_one.mp hy0_1 with ⟨v0, hv0⟩
        have hv0_mem := hv0 ▸ Finset.mem_singleton_self v0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv0_mem
        rcases hequiv_two 0 1 (by decide) with ⟨g, hg0, hg1⟩
        refine ⟨g, v0, ?_, ?_⟩
        · rw [hv0_mem.1, hg1, hv0_mem.2]; exact hc01
        · intro u hne
          rcases hiall (z u) with hu0 | hu1
          · rw [hu0, hg0]
            have hnot : u ∉ Finset.univ.filter (fun v => z v = i0 ∧ w v = c1) := by
              rw [Finset.card_eq_zero.mp hx1_0]; exact Finset.notMem_empty u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu0] at hnot
            rcases hc_all (w u) with h | h <;> [exact h; exact absurd h hnot]
          · rw [hu1, hg1]
            have hnot : u ∉ Finset.univ.filter (fun v => z v = i1 ∧ w v = c0) := by
              rw [hv0, Finset.mem_singleton]; exact hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu1] at hnot
            rcases hc_all (w u) with h | h <;> [exact absurd h hnot; exact h]
      · rcases Finset.card_eq_one.mp hx1_1 with ⟨v0, hv0⟩
        have hv0_mem := hv0 ▸ Finset.mem_singleton_self v0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv0_mem
        rcases hequiv_two 0 1 (by decide) with ⟨g, hg0, hg1⟩
        refine ⟨g, v0, ?_, ?_⟩
        · rw [hv0_mem.1, hg0, hv0_mem.2]; exact hc01.symm
        · intro u hne
          rcases hiall (z u) with hu0 | hu1
          · rw [hu0, hg0]
            have hnot : u ∉ Finset.univ.filter (fun v => z v = i0 ∧ w v = c1) := by
              rw [hv0, Finset.mem_singleton]; exact hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu0] at hnot
            rcases hc_all (w u) with h | h <;> [exact h; exact absurd h hnot]
          · rw [hu1, hg1]
            have hnot : u ∉ Finset.univ.filter (fun v => z v = i1 ∧ w v = c0) := by
              rw [Finset.card_eq_zero.mp hy0_0]; exact Finset.notMem_empty u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu1] at hnot
            rcases hc_all (w u) with h | h <;> [exact absurd h hnot; exact h]
      · rcases Finset.card_eq_one.mp hx0_1 with ⟨v0, hv0⟩
        have hv0_mem := hv0 ▸ Finset.mem_singleton_self v0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv0_mem
        rcases hequiv_two 1 0 (by decide) with ⟨g, hg0, hg1⟩
        refine ⟨g, v0, ?_, ?_⟩
        · rw [hv0_mem.1, hg0, hv0_mem.2]; exact hc01
        · intro u hne
          rcases hiall (z u) with hu0 | hu1
          · rw [hu0, hg0]
            have hnot : u ∉ Finset.univ.filter (fun v => z v = i0 ∧ w v = c0) := by
              rw [hv0, Finset.mem_singleton]; exact hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu0] at hnot
            rcases hc_all (w u) with h | h <;> [exact absurd h hnot; exact h]
          · rw [hu1, hg1]
            have hnot : u ∉ Finset.univ.filter (fun v => z v = i1 ∧ w v = c1) := by
              rw [Finset.card_eq_zero.mp hy1_0]; exact Finset.notMem_empty u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu1] at hnot
            rcases hc_all (w u) with h | h <;> [exact h; exact absurd h hnot]

lemma good_q2 {V I C : Type*} [Fintype V] [Fintype I] [Fintype C]
    [DecidableEq V] [DecidableEq I] [DecidableEq C]
    {k : ℕ} {z : V → I} {G : SimpleGraph V} (hcfg : GoodCfg k z G)
    (hq2 : Fintype.card I = 2) (hcard_eq : Fintype.card I = Fintype.card C) (w : V → C) :
    ((¬ ∃ g : I ≃ C, ∀ v, w v = g (z v)) → k ≤ halfCost G w Finset.univ) ∧
    (3 ≤ k → halfCost G w Finset.univ = k →
      ∃ (g : I ≃ C) (v : V), w v ≠ g (z v) ∧ ∀ u : V, u ≠ v → w u = g (z u)) := by
  let eI : I ≃ Fin 2 := Fintype.equivFinOfCardEq hq2
  let i0 := eI.symm 0
  let i1 := eI.symm 1
  have hi01 : i0 ≠ i1 := fun h => by have := eI.symm.injective h; exact absurd this (by decide)
  by_cases hle : (Finset.univ.filter (fun v => z v = i1)).card ≤
                 (Finset.univ.filter (fun v => z v = i0)).card
  · exact good_q2_ordered hcfg hq2 hcard_eq i0 i1 hi01 hle w
  · exact good_q2_ordered hcfg hq2 hcard_eq i1 i0 hi01.symm (by omega) w

lemma good_zero_proper_impossible {V I C : Type*} [Fintype V] [Fintype I] [Fintype C]
    [DecidableEq V] [DecidableEq I] [DecidableEq C]
    {k : ℕ} {z : V → I} {G : SimpleGraph V} (hcfg : GoodCfg k z G) (w : V → C)
    (I0 : Finset I) (Y : I → Finset V)
    (hY_sub : ∀ i ∈ I0, Y i ⊆ Finset.univ.filter (fun v => z v = i))
    (hY_ne : ∀ i ∈ I0, (Y i).Nonempty)
    (C0 : Finset C) (hC0_sub : ∀ i ∈ I0, (Y i).image w ⊆ C0)
    (hC0_card : C0.card < I0.card)
    (hzero : halfCost G w (I0.biUnion Y) = 0) :
    ∃ b1 b2 : I, b1 ∈ I0 ∧ b2 ∈ I0 ∧ b1 ≠ b2 ∧
      k < (Finset.univ.filter (fun v => z v = b1)).card ∧
      k < (Finset.univ.filter (fun v => z v = b2)).card ∧
      2 * k ≤ (Finset.univ.filter (fun v => z v = b1) \ Y b1).card +
              (Finset.univ.filter (fun v => z v = b2) \ Y b2).card := by
  let U : I → Finset C := fun i => (Y i).image w
  have hU_ne : ∀ i ∈ I0, (U i).Nonempty := fun i hi => (hY_ne i hi).image w
  have hpair_zero : ∀ i ∈ I0, ∀ j ∈ I0, i ≠ j → pairCost G w (Y i) (Y j) = 0 := by
    intro i hi j hj hij
    have h2 := two_mul_halfCost G w (I0.biUnion Y)
    rw [hzero, mul_zero] at h2
    have hdisjY : Disjoint (Y i) (Y j) := by
      rw [Finset.disjoint_left]
      intro v hvi hvj
      have hzi := (Finset.mem_filter.mp (hY_sub i hi hvi)).2
      have hzj := (Finset.mem_filter.mp (hY_sub j hj hvj)).2
      exact hij (hzi.symm.trans hzj)
    have hsub : Y i ∪ Y j ⊆ I0.biUnion Y := by
      intro v hv
      rw [Finset.mem_union] at hv
      rw [Finset.mem_biUnion]
      rcases hv with hvi | hvj
      · exact ⟨i, hi, hvi⟩
      · exact ⟨j, hj, hvj⟩
    have hle := pairCost_le_of_subset G w hsub hsub
    have hsum : pairCost G w (Y i) (Y i) + 2 * pairCost G w (Y i) (Y j) + pairCost G w (Y j) (Y j) =
        pairCost G w (Y i ∪ Y j) (Y i ∪ Y j) := by
      rw [pairCost_union_left G w hdisjY, pairCost_union_right G w hdisjY,
          pairCost_union_right G w hdisjY, pairCost_comm G w (Y j) (Y i)]
      ring
    omega
  have hU_disj : ∀ i ∈ I0, ∀ j ∈ I0, i ≠ j →
      ¬ (k < (Finset.univ.filter (fun v => z v = i)).card ∧
         k < (Finset.univ.filter (fun v => z v = j)).card) →
      Disjoint (U i) (U j) := by
    intro i hi j hj hij hsmall
    rw [Finset.disjoint_left]
    intro c hci hcj
    rw [Finset.mem_image] at hci hcj
    rcases hci with ⟨u, hu, rfl⟩
    rcases hcj with ⟨v, hv, heq⟩
    have hzu := (Finset.mem_filter.mp (hY_sub i hi hu)).2
    have hzv := (Finset.mem_filter.mp (hY_sub j hj hv)).2
    have hadj := hcfg.complete_if_small i j hij hsmall u v hzu hzv
    have hpz := hpair_zero i hi j hj hij
    rw [pairCost, Finset.card_eq_zero] at hpz
    have hmem : (u, v) ∈ (Y i ×ˢ Y j).filter (fun uv => G.Adj uv.1 uv.2 ∧ w uv.1 = w uv.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hadj, heq.symm⟩
    rw [hpz] at hmem
    exact Finset.notMem_empty _ hmem
  let B0 := I0.filter (fun i => k < (Finset.univ.filter (fun v => z v = i)).card)
  let S0 := I0.filter (fun i => ¬ (k < (Finset.univ.filter (fun v => z v = i)).card))
  have hB0_le : B0.card ≤ 2 := by
    refine le_trans (Finset.card_le_card ?_) hcfg.at_most_two_big
    intro i hi
    simp only [B0, Finset.mem_filter] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩
  by_cases hB2 : B0.card = 2
  · rcases Finset.card_eq_two.mp hB2 with ⟨b1, b2, hbne, hBeq⟩
    have hb1m : b1 ∈ B0 := hBeq ▸ Finset.mem_insert_self b1 {b2}
    have hb2m : b2 ∈ B0 := hBeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b2)
    have hb1I : b1 ∈ I0 := (Finset.mem_filter.mp hb1m).1
    have hb2I : b2 ∈ I0 := (Finset.mem_filter.mp hb2m).1
    have hb1 : k < (Finset.univ.filter (fun v => z v = b1)).card := (Finset.mem_filter.mp hb1m).2
    have hb2 : k < (Finset.univ.filter (fun v => z v = b2)).card := (Finset.mem_filter.mp hb2m).2
    have hS0disj : Disjoint S0 B0 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2)
    have hS0union : S0 ∪ B0 = I0 := by
      ext i; simp only [S0, B0, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi; by_cases h : k < (Finset.univ.filter (fun v => z v = i)).card <;> [exact Or.inr ⟨hi, h⟩; exact Or.inl ⟨hi, h⟩]
    have hSU_disj : (S0 : Set I).PairwiseDisjoint U := by
      intro i hi j hj hij
      have hi' := Finset.mem_filter.mp hi
      have hj' := Finset.mem_filter.mp hj
      exact hU_disj i hi'.1 j hj'.1 hij (fun h => hi'.2 h.1)
    have hS0_sub : S0.biUnion U ⊆ C0 := by
      rw [Finset.biUnion_subset]
      intro i hi
      exact hC0_sub i (Finset.mem_filter.mp hi).1
    have hS0_card : S0.card ≤ (S0.biUnion U).card := by
      rw [Finset.card_biUnion hSU_disj]
      calc S0.card = S0.sum (fun _ => 1) := by simp
        _ ≤ S0.sum (fun i => (U i).card) := Finset.sum_le_sum (fun i hi => Finset.one_le_card.mpr (hU_ne i (Finset.mem_filter.mp hi).1))
    have hS0_le_C0 : S0.card ≤ C0.card := le_trans hS0_card (Finset.card_le_card hS0_sub)
    have hI0_eq : S0.card + 2 = I0.card := by
      rw [← hB2, ← Finset.card_union_of_disjoint hS0disj, hS0union]
    have hB12_disj : Disjoint (S0.biUnion U) (U b1 ∪ U b2) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      rw [Finset.mem_biUnion] at hc1
      rcases hc1 with ⟨i, hi, hci⟩
      have hi' := Finset.mem_filter.mp hi
      rw [Finset.mem_union] at hc2
      rcases hc2 with hcb1 | hcb2
      · have hne1 : i ≠ b1 := by rintro rfl; exact hi'.2 hb1
        exact Finset.disjoint_left.mp (hU_disj i hi'.1 b1 hb1I hne1 (fun h => hi'.2 h.1)) hci hcb1
      · have hne2 : i ≠ b2 := by rintro rfl; exact hi'.2 hb2
        exact Finset.disjoint_left.mp (hU_disj i hi'.1 b2 hb2I hne2 (fun h => hi'.2 h.1)) hci hcb2
    have hB12_sub : S0.biUnion U ∪ (U b1 ∪ U b2) ⊆ C0 :=
      Finset.union_subset hS0_sub (Finset.union_subset (hC0_sub b1 hb1I) (hC0_sub b2 hb2I))
    have hB_card_le1 : (U b1 ∪ U b2).card ≤ 1 := by
      have hle := Finset.card_le_card hB12_sub
      rw [Finset.card_union_of_disjoint hB12_disj] at hle
      omega
    have hUb1_pos : 1 ≤ (U b1).card := Finset.one_le_card.mpr (hU_ne b1 hb1I)
    have hUb2_pos : 1 ≤ (U b2).card := Finset.one_le_card.mpr (hU_ne b2 hb2I)
    have hUb1_eq : (U b1).card = 1 := by
      have := Finset.card_le_card (Finset.subset_union_left (s₁ := U b1) (s₂ := U b2))
      omega
    have hUb2_eq : (U b2).card = 1 := by
      have := Finset.card_le_card (Finset.subset_union_right (s₁ := U b1) (s₂ := U b2))
      omega
    have hU12_eq : U b1 = U b2 := by
      rcases Finset.card_eq_one.mp hUb1_eq with ⟨c1, hc1⟩
      rcases Finset.card_eq_one.mp hUb2_eq with ⟨c2, hc2⟩
      by_cases hc : c1 = c2
      · rw [hc1, hc2, hc]
      · exfalso
        have h2 : ({c1, c2} : Finset C) ⊆ U b1 ∪ U b2 := by
          rw [hc1, hc2]
          intro c hc'
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hc' ⊢
          exact hc'
        have hle := Finset.card_le_card h2
        rw [Finset.card_insert_of_notMem (by simp [hc]), Finset.card_singleton] at hle
        omega
    rcases hY_ne b1 hb1I with ⟨u0, hu0⟩
    rcases hY_ne b2 hb2I with ⟨v0, hv0⟩
    have hzu0 : z u0 = b1 := (Finset.mem_filter.mp (hY_sub b1 hb1I hu0)).2
    have hzv0 : z v0 = b2 := (Finset.mem_filter.mp (hY_sub b2 hb2I hv0)).2
    have hw_eq_all : ∀ u ∈ Y b1, ∀ v ∈ Y b2, w u = w v := by
      intro u hu v hv
      have h1 : w u ∈ U b1 := Finset.mem_image_of_mem w hu
      have h2 : w v ∈ U b2 := Finset.mem_image_of_mem w hv
      rw [hU12_eq] at h1
      rcases Finset.card_eq_one.mp hUb2_eq with ⟨c0, hc0⟩
      rw [hc0, Finset.mem_singleton] at h1 h2
      exact h1.trans h2.symm
    have hdeg1 := good_deg_ge hcfg hbne hzu0
    have hdeg2 := good_deg_ge hcfg hbne.symm hzv0
    have hsub1 : Finset.univ.filter (fun v => z v = b2 ∧ G.Adj u0 v) ⊆
        Finset.univ.filter (fun v => z v = b2) \ Y b2 := by
      intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨hv.1, ?_⟩
      intro hvY
      have hpz := hpair_zero b1 hb1I b2 hb2I hbne
      rw [pairCost, Finset.card_eq_zero] at hpz
      have hmem : (u0, v) ∈ (Y b1 ×ˢ Y b2).filter (fun uv => G.Adj uv.1 uv.2 ∧ w uv.1 = w uv.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu0, hvY⟩, hv.2, hw_eq_all u0 hu0 v hvY⟩
      rw [hpz] at hmem
      exact Finset.notMem_empty _ hmem
    have hsub2 : Finset.univ.filter (fun u => z u = b1 ∧ G.Adj v0 u) ⊆
        Finset.univ.filter (fun u => z u = b1) \ Y b1 := by
      intro u hu
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      refine ⟨hu.1, ?_⟩
      intro huY
      have hpz := hpair_zero b1 hb1I b2 hb2I hbne
      rw [pairCost, Finset.card_eq_zero] at hpz
      have hmem : (u, v0) ∈ (Y b1 ×ˢ Y b2).filter (fun uv => G.Adj uv.1 uv.2 ∧ w uv.1 = w uv.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huY, hv0⟩, hu.2.symm, hw_eq_all u huY v0 hv0⟩
      rw [hpz] at hmem
      exact Finset.notMem_empty _ hmem
    refine ⟨b1, b2, hb1I, hb2I, hbne, hb1, hb2, ?_⟩
    have hc1 := le_trans hdeg1 (Finset.card_le_card hsub1)
    have hc2 := le_trans hdeg2 (Finset.card_le_card hsub2)
    omega
  · exfalso
    have hB_le1 : B0.card ≤ 1 := by omega
    have hpw : (I0 : Set I).PairwiseDisjoint U := by
      intro i hi j hj hij
      refine hU_disj i hi j hj hij ?_
      intro ⟨hbi, hbj⟩
      have hsub : {i, j} ⊆ B0 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hi, hbi⟩
        · exact Finset.mem_filter.mpr ⟨hj, hbj⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hij]), Finset.card_singleton] at hle
      omega
    have hsub : I0.biUnion U ⊆ C0 := by
      rw [Finset.biUnion_subset]
      exact hC0_sub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_biUnion hpw] at hle
    have hsum : I0.card ≤ I0.sum (fun i => (U i).card) := by
      calc I0.card = I0.sum (fun _ => 1) := by simp
        _ ≤ I0.sum (fun i => (U i).card) := Finset.sum_le_sum (fun i hi => Finset.one_le_card.mpr (hU_ne i hi))
    omega

lemma good_mono_pair_cost {V I C : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] [DecidableEq C]
    {k : ℕ} {z : V → I} {G : SimpleGraph V} (hcfg : GoodCfg k z G) (w : V → C)
    {i j : I} (hij : i ≠ j) (Y1 : Finset V) (hY1 : ∀ u ∈ Y1, z u = i)
    (hmono : ∀ u ∈ Y1, ∀ v : V, z v = j → w u = w v) :
    k * Y1.card ≤ pairCost G w Y1 (Finset.univ.filter (fun v => z v = j)) := by
  let V2 := Finset.univ.filter (fun v => z v = j)
  have heq : Y1.sum (fun u => (V2.filter (fun v => G.Adj u v)).card) = pairCost G w Y1 V2 := by
    rw [pairCost, ← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter] at hp
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2, hmono p.1 hp.1 p.2 (Finset.mem_filter.mp hp.2.1).2⟩
    · intro p1 _ p2 _ h
      rcases p1 with ⟨a1, b1'⟩; rcases p2 with ⟨a2, b2'⟩
      dsimp only at h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      subst h1; subst h2; rfl
    · intro uv huv
      rw [Finset.mem_filter, Finset.mem_product] at huv
      exact ⟨Sigma.mk uv.1 uv.2, Finset.mem_sigma.mpr ⟨huv.1.1, Finset.mem_filter.mpr ⟨huv.1.2, huv.2.1⟩⟩, rfl⟩
  rw [← heq]
  calc k * Y1.card = Y1.sum (fun _ => k) := by simp [mul_comm]
    _ ≤ Y1.sum (fun u => (V2.filter (fun v => G.Adj u v)).card) := by
        refine Finset.sum_le_sum (fun u hu => ?_)
        have hdeg := good_deg_ge hcfg hij (hY1 u hu)
        refine le_trans hdeg (le_of_eq ?_)
        congr 1; ext v; simp [V2]

lemma good_S1_split {V I C : Type*} [Fintype V] [Fintype I] [Fintype C]
    [DecidableEq V] [DecidableEq I] [DecidableEq C]
    {k : ℕ} {z : V → I} {G : SimpleGraph V} (hcfg : GoodCfg k z G)
    (hcard_eq : Fintype.card I = Fintype.card C) (hq3 : 3 ≤ Fintype.card I) (w : V → C)
    (i0 : I) (hi0 : (Finset.univ.filter (fun v => z v = i0)).card = k)
    (hsplit : ∀ c : C, ∃ v, z v = i0 ∧ w v ≠ c)
    (hS1 : (Finset.univ.filter (fun i : I => (Finset.univ.filter (fun v => z v = i)).card = k)).card = 1) :
    k + 1 ≤ halfCost G w Finset.univ := by
  have hk2 := hcfg.hk
  let B := Finset.univ.filter (fun i : I => k < (Finset.univ.filter (fun v => z v = i)).card)
  let S := Finset.univ.filter (fun i : I => (Finset.univ.filter (fun v => z v = i)).card = k)
  have hSdisj : Disjoint S B := by
    rw [Finset.disjoint_left]; intro i hS hB
    simp only [S, B, Finset.mem_filter, Finset.mem_univ, true_and] at hS hB; omega
  have hSunion : S ∪ B = Finset.univ := by
    ext i; simp only [S, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hcfg.size_ge i; omega
  have hq_eq : Fintype.card I = 3 := by
    have := Finset.card_union_of_disjoint hSdisj
    rw [hSunion, Finset.card_univ, hS1] at this
    have := hcfg.at_most_two_big
    change B.card ≤ 2 at this
    omega
  have hB2 : B.card = 2 := by
    have := Finset.card_union_of_disjoint hSdisj
    rw [hSunion, Finset.card_univ, hS1, hq_eq] at this
    omega
  rcases Finset.card_eq_two.mp hB2 with ⟨b1, b2, hbne, hBeq⟩
  have hb1m : b1 ∈ B := hBeq ▸ Finset.mem_insert_self b1 {b2}
  have hb2m : b2 ∈ B := hBeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b2)
  have hb1 : k < (Finset.univ.filter (fun v => z v = b1)).card := (Finset.mem_filter.mp hb1m).2
  have hb2 : k < (Finset.univ.filter (fun v => z v = b2)).card := (Finset.mem_filter.mp hb2m).2
  have hi0b1 : i0 ≠ b1 := by rintro rfl; omega
  have hi0b2 : i0 ≠ b2 := by rintro rfl; omega
  let V0 := Finset.univ.filter (fun v => z v = i0)
  let V1 := Finset.univ.filter (fun v => z v = b1)
  let V2 := Finset.univ.filter (fun v => z v = b2)
  have hV0_eq : V0.card = k := hi0
  have hV1_gt : k < V1.card := hb1
  have hV2_gt : k < V2.card := hb2
  have hV_disj1 : Disjoint V0 (V1 ∪ V2) := by
    rw [Finset.disjoint_left]; intro v h0 h12
    simp only [V0, V1, V2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h12
    rcases h12 with h1 | h2
    · exact hi0b1 (h0.symm.trans h1)
    · exact hi0b2 (h0.symm.trans h2)
  have hV_disj12 : Disjoint V1 V2 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [V1, V2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hbne (h1.symm.trans h2)
  have hV_cov : V0 ∪ (V1 ∪ V2) = Finset.univ := by
    ext v; simp only [V0, V1, V2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hm : z v ∈ S ∪ B := hSunion ▸ Finset.mem_univ (z v)
    rw [Finset.mem_union] at hm
    rcases hm with hS | hB
    · have hS_eq : S = {i0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩,
        fun i hi => by
          have := Finset.card_le_one.mp (le_of_eq hS1) i hi i0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩)
          exact this⟩
      rw [hS_eq, Finset.mem_singleton] at hS
      exact Or.inl hS
    · rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hB
      exact Or.inr hB
  have hcost_eq : halfCost G w Finset.univ =
      pairCost G w V0 V1 + pairCost G w V0 V2 + pairCost G w V1 V2 := by
    rw [← hV_cov, halfCost_union G w hV_disj1, halfCost_union G w hV_disj12,
        pairCost_union_right G w hV_disj12,
        halfCost_class_eq_zero hcfg w i0, halfCost_class_eq_zero hcfg w b1, halfCost_class_eq_zero hcfg w b2]
    ring
  let C0 := V0.image w
  have hC0_ge2 : 2 ≤ C0.card := by
    have hV0_ne : V0.Nonempty := Finset.card_pos.mp (by omega)
    rcases hV0_ne with ⟨u0, hu0⟩
    rcases hsplit (w u0) with ⟨u1, hzu1, hwu1⟩
    have hu1 : u1 ∈ V0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu1⟩
    have hsub : {w u0, w u1} ⊆ C0 := by
      intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> exact Finset.mem_image_of_mem w ‹_›
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hwu1.symm]), Finset.card_singleton] at hle
    exact hle
  let X1 := V1.filter (fun v => w v ∈ C0)
  let Y1 := V1.filter (fun v => w v ∉ C0)
  let X2 := V2.filter (fun v => w v ∈ C0)
  let Y2 := V2.filter (fun v => w v ∉ C0)
  have hX1_le : X1.card ≤ pairCost G w V0 V1 := by
    have hsub : ∀ v ∈ X1, ∃ u ∈ V0, w u = w v := by
      intro v hv
      have hmem : w v ∈ C0 := (Finset.mem_filter.mp hv).2
      exact Finset.mem_image.mp hmem
    refine Finset.card_le_card_of_injOn
      (fun v => if hv : v ∈ X1 then (Classical.choose (hsub v hv), v) else (v, v)) ?_ ?_
    · intro v hv
      have hv' : v ∈ X1 := hv
      have hch := Classical.choose_spec (hsub v hv')
      have hv1 : v ∈ V1 := (Finset.mem_filter.mp hv').1
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      rw [dite_eq_left_of_eq_true (eq_true hv')]
      have hu0 := (Finset.mem_filter.mp hch.1).2
      have hv1' := (Finset.mem_filter.mp hv1).2
      have hadj := hcfg.complete_if_small i0 b1 hi0b1 (fun h => by omega) _ v hu0 hv1'
      exact ⟨⟨hch.1, hv1⟩, hadj, hch.2⟩
    · intro v1 hv1 v2 hv2 heq
      have hv1' : v1 ∈ X1 := hv1
      have hv2' : v2 ∈ X1 := hv2
      dsimp only at heq
      rw [dite_eq_left_of_eq_true (eq_true hv1'), dite_eq_left_of_eq_true (eq_true hv2')] at heq
      exact congrArg Prod.snd heq
  have hX2_le : X2.card ≤ pairCost G w V0 V2 := by
    have hsub : ∀ v ∈ X2, ∃ u ∈ V0, w u = w v := by
      intro v hv
      have hmem : w v ∈ C0 := (Finset.mem_filter.mp hv).2
      exact Finset.mem_image.mp hmem
    refine Finset.card_le_card_of_injOn
      (fun v => if hv : v ∈ X2 then (Classical.choose (hsub v hv), v) else (v, v)) ?_ ?_
    · intro v hv
      have hv' : v ∈ X2 := hv
      have hch := Classical.choose_spec (hsub v hv')
      have hv2 : v ∈ V2 := (Finset.mem_filter.mp hv').1
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      rw [dite_eq_left_of_eq_true (eq_true hv')]
      have hu0 := (Finset.mem_filter.mp hch.1).2
      have hv2' := (Finset.mem_filter.mp hv2).2
      have hadj := hcfg.complete_if_small i0 b2 hi0b2 (fun h => by omega) _ v hu0 hv2'
      exact ⟨⟨hch.1, hv2⟩, hadj, hch.2⟩
    · intro v1 hv1 v2 hv2 heq
      have hv1' : v1 ∈ X2 := hv1
      have hv2' : v2 ∈ X2 := hv2
      dsimp only at heq
      rw [dite_eq_left_of_eq_true (eq_true hv1'), dite_eq_left_of_eq_true (eq_true hv2')] at heq
      exact congrArg Prod.snd heq
  have hXY1 : X1.card + Y1.card = V1.card := by
    have hdisj : Disjoint X1 Y1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext v; simp only [X1, Y1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hc : w v ∈ C0 <;> [exact Or.inl ⟨h, hc⟩; exact Or.inr ⟨h, hc⟩]
  have hXY2 : X2.card + Y2.card = V2.card := by
    have hdisj : Disjoint X2 Y2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext v; simp only [X2, Y2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hc : w v ∈ C0 <;> [exact Or.inl ⟨h, hc⟩; exact Or.inr ⟨h, hc⟩]
  rw [hcost_eq]
  by_cases hY1_empty : Y1 = ∅
  · have h1 : Y1.card = 0 := Finset.card_eq_zero.mpr hY1_empty
    omega
  · by_cases hY2_empty : Y2 = ∅
    · have h2 : Y2.card = 0 := Finset.card_eq_zero.mpr hY2_empty
      omega
    · have hY1_ne : Y1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY1_empty
      have hY2_ne : Y2.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY2_empty
      have hrem_le1 : (Finset.univ \ C0).card ≤ 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ← hcard_eq, hq_eq]
        omega
      have hY_same : ∀ u ∈ Y1, ∀ v ∈ Y2, w u = w v := by
        intro u hu v hv
        have hu' : w u ∈ Finset.univ \ C0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
        have hv' : w v ∈ Finset.univ \ C0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
        exact Finset.card_le_one.mp hrem_le1 (w u) hu' (w v) hv'
      have hY12_le : pairCost G w Y1 Y2 ≤ pairCost G w V1 V2 :=
        pairCost_le_of_subset G w (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      by_cases hX2_empty : X2 = ∅
      · have hX2_0 : X2.card = 0 := Finset.card_eq_zero.mpr hX2_empty
        have hY2_full : Y2 = V2 := by
          ext v; simp only [Y2, Finset.mem_filter]
          constructor
          · intro h; exact h.1
          · intro h; refine ⟨h, fun hc => ?_⟩
            have hmem : v ∈ X2 := Finset.mem_filter.mpr ⟨h, hc⟩
            rw [hX2_empty] at hmem; exact Finset.notMem_empty _ hmem
        have hdeg_sum : k * Y1.card ≤ pairCost G w Y1 Y2 := by
          rw [hY2_full]
          exact good_mono_pair_cost hcfg w hbne Y1
            (fun u hu => (Finset.mem_filter.mp (Finset.filter_subset _ _ hu)).2)
            (fun u hu v hv => hY_same u hu v (hY2_full ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
        have hY1_pos : 1 ≤ Y1.card := Finset.Nonempty.card_pos hY1_ne
        by_cases hX1_empty : X1 = ∅
        · have hX1_0 : X1.card = 0 := Finset.card_eq_zero.mpr hX1_empty
          have : k < Y1.card := by omega
          nlinarith
        · have hX1_pos : 1 ≤ X1.card := Finset.Nonempty.card_pos (Finset.nonempty_iff_ne_empty.mpr hX1_empty)
          nlinarith
      · have hX2_pos : 1 ≤ X2.card := Finset.Nonempty.card_pos (Finset.nonempty_iff_ne_empty.mpr hX2_empty)
        rcases hY2_ne with ⟨v0, hv0⟩
        have hzv0 : z v0 = b2 := (Finset.mem_filter.mp (Finset.filter_subset _ _ hv0)).2
        have hdeg := good_deg_ge hcfg hbne.symm hzv0
        have hsub : Finset.univ.filter (fun u => z u = b1 ∧ G.Adj v0 u) ⊆
            (Y1.filter (fun u => G.Adj v0 u)) ∪ X1 := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          by_cases hmem : w u ∈ C0
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1⟩, hmem⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1⟩, hmem⟩, hu.2⟩)
        have hle := le_trans hdeg (le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _))
        have hY1_deg : (Y1.filter (fun u => G.Adj v0 u)).card ≤ pairCost G w Y1 Y2 := by
          rw [pairCost]
          refine Finset.card_le_card_of_injOn (fun u => (u, v0)) ?_ ?_
          · intro u hu
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hu ⊢
            exact ⟨⟨hu.1, hv0⟩, hu.2.symm, hY_same u hu.1 v0 hv0⟩
          · intro u1 _ u2 _ h; exact congrArg Prod.fst h
        omega

lemma good_big_pair_two_color {V I C : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] [DecidableEq C]
    {k : ℕ} {z : V → I} {G : SimpleGraph V} (hcfg : GoodCfg k z G) (w : V → C)
    {b1 b2 : I} (hbne : b1 ≠ b2)
    (hb1_gt : k < (Finset.univ.filter (fun v => z v = b1)).card)
    (hb2_gt : k < (Finset.univ.filter (fun v => z v = b2)).card)
    (hle : (Finset.univ.filter (fun v => z v = b2)).card ≤ (Finset.univ.filter (fun v => z v = b1)).card)
    {c1 c2 : C} (hc12 : c1 ≠ c2)
    (hB_in_c12 : ∀ v : V, z v = b1 ∨ z v = b2 → w v = c1 ∨ w v = c2) :
    k ≤ pairCost G w (Finset.univ.filter (fun v => z v = b1)) (Finset.univ.filter (fun v => z v = b2)) ∨
      (∃ a b : C, a ≠ b ∧
        (∀ u ∈ Finset.univ.filter (fun v => z v = b1), w u = a) ∧
        (∀ v ∈ Finset.univ.filter (fun v => z v = b2), w v = b)) := by
  let V1 := Finset.univ.filter (fun v => z v = b1)
  let V2 := Finset.univ.filter (fun v => z v = b2)
  rcases hcfg.circ_if_both_big b1 b2 hbne hb1_gt hb2_gt hle with ⟨eA, eB, he⟩
  let wA : Fin V1.card → Fin 2 := fun x => if w (eA.symm x).1 = c1 then 0 else 1
  let wB : Fin V2.card → Fin 2 := fun y => if w (eB.symm y).1 = c1 then 0 else 1
  have hcirc_eq : pairCost G w V1 V2 =
      ((Finset.univ : Finset (Fin V1.card × Fin V2.card)).filter
        (fun xy => circAdj V2.card k xy.1.val xy.2.val ∧ wA xy.1 = wB xy.2)).card := by
    dsimp only [pairCost]
    refine Finset.card_bij
      (fun uv huv =>
        (eA ⟨uv.1, (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1).2⟩,
         eB ⟨uv.2, (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).2).2⟩))
      ?_ ?_ ?_
    · intro uv huv
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, V1, V2] at huv ⊢
      refine ⟨?_, ?_⟩
      · have hadj := (he ⟨uv.1, huv.1.1⟩ ⟨uv.2, huv.1.2⟩).mp huv.2.1
        simpa using hadj
      · simp only [wA, wB, Equiv.symm_apply_apply, huv.2.2]
    · intro uv1 _ uv2 _ heq
      simp only [Prod.mk.injEq] at heq
      have h1 := congrArg Subtype.val (eA.injective heq.1)
      have h2 := congrArg Subtype.val (eB.injective heq.2)
      ext <;> first | exact h1 | exact h2
    · intro xy hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      refine ⟨((eA.symm xy.1).1, (eB.symm xy.2).1), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, V1, V2, Finset.mem_univ, true_and]
      refine ⟨⟨(eA.symm xy.1).2, (eB.symm xy.2).2⟩, ?_, ?_⟩
      · rw [he]; simpa using hxy.1
      · have hA := hB_in_c12 (eA.symm xy.1).1 (Or.inl (eA.symm xy.1).2)
        have hB := hB_in_c12 (eB.symm xy.2).1 (Or.inr (eB.symm xy.2).2)
        have hwxy := hxy.2
        dsimp only [wA, wB] at hwxy
        rcases hA with ha | ha <;> rcases hB with hb | hb <;>
          simp [ha, hb, hc12.symm] at hwxy ⊢
  have h2c := circ_full_two_color hcfg.hk hb2_gt hle wA wB
  rw [← hcirc_eq] at h2c
  by_cases hp2 : ∃ a b : Fin 2, a ≠ b ∧ (∀ x, wA x = a) ∧ (∀ y, wB y = b)
  · rcases hp2 with ⟨a, b, hab, ha, hb⟩
    refine Or.inr ⟨if a = 0 then c1 else c2, if b = 0 then c1 else c2, ?_, ?_, ?_⟩
    · rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
      · exact absurd rfl hab
      · exact hc12
      · exact hc12.symm
      · exact absurd rfl hab
    · intro u hu
      have hzu := (Finset.mem_filter.mp hu).2
      have hAu := ha (eA ⟨u, hzu⟩)
      dsimp only [wA] at hAu
      rw [Equiv.symm_apply_apply] at hAu
      have hBu := hB_in_c12 u (Or.inl hzu)
      rcases fin2_cases a with rfl | rfl <;> rcases hBu with hu1 | hu2
      · exact hu1
      · rw [hu2] at hAu; split_ifs at hAu with h
        · exact absurd h hc12.symm
        · exact absurd hAu (by decide)
      · rw [hu1] at hAu; split_ifs at hAu with h
        · exact absurd hAu (by decide)
        · exact absurd rfl h
      · exact hu2
    · intro v hv
      have hzv := (Finset.mem_filter.mp hv).2
      have hBv := hb (eB ⟨v, hzv⟩)
      dsimp only [wB] at hBv
      rw [Equiv.symm_apply_apply] at hBv
      have hBv2 := hB_in_c12 v (Or.inr hzv)
      rcases fin2_cases b with rfl | rfl <;> rcases hBv2 with hv1 | hv2
      · exact hv1
      · rw [hv2] at hBv; split_ifs at hBv with h
        · exact absurd h hc12.symm
        · exact absurd hBv (by decide)
      · rw [hv1] at hBv; split_ifs at hBv with h
        · exact absurd hBv (by decide)
        · exact absurd rfl h
      · exact hv2
  · exact Or.inl (h2c.1 hp2)

lemma good_S_split_ge2 {V I C : Type*} [Fintype V] [Fintype I] [Fintype C]
    [DecidableEq V] [DecidableEq I] [DecidableEq C]
    {k : ℕ} {z : V → I} {G : SimpleGraph V} (hcfg : GoodCfg k z G)
    (hcard_eq : Fintype.card I = Fintype.card C) (hq3 : 3 ≤ Fintype.card I) (w : V → C)
    (hS2 : 2 ≤ (Finset.univ.filter (fun i : I => (Finset.univ.filter (fun v => z v = i)).card = k)).card)
    (hsplit : ∀ i : I, (Finset.univ.filter (fun v => z v = i)).card = k →
      ∀ c : C, ∃ v, z v = i ∧ w v ≠ c) :
    k ≤ halfCost G w Finset.univ ∧ (3 ≤ k → halfCost G w Finset.univ ≠ k) := by
  have hk2 := hcfg.hk
  let S := Finset.univ.filter (fun i : I => (Finset.univ.filter (fun v => z v = i)).card = k)
  let B := Finset.univ.filter (fun i : I => k < (Finset.univ.filter (fun v => z v = i)).card)
  have hSdisj : Disjoint S B := by
    rw [Finset.disjoint_left]; intro i hS hB
    simp only [S, B, Finset.mem_filter, Finset.mem_univ, true_and] at hS hB; omega
  have hSunion : S ∪ B = Finset.univ := by
    ext i; simp only [S, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hcfg.size_ge i; omega
  let m : I → C → ℕ := fun i c => (Finset.univ.filter (fun v => z v = i ∧ w v = c)).card
  let N : C → ℕ := fun c => (Finset.univ.filter (fun v => w v = c)).card
  let priv : I → Finset C := fun i => Finset.univ.filter (fun c => 1 ≤ m i c ∧ N c = m i c)
  have hm_le_N : ∀ i c, m i c ≤ N c := fun i c =>
    Finset.card_le_card (fun v hv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact hv.2)
  have hm_sum : ∀ i : I, Finset.univ.sum (fun c : C => m i c) =
      (Finset.univ.filter (fun v => z v = i)).card := by
    intro i
    rw [← Finset.card_biUnion (fun c1 _ c2 _ hne => by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.2.symm.trans h2.2))]
    congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h, _⟩; exact h
    · intro h; exact ⟨w v, h, rfl⟩
  have hN_sum : ∀ i c, N c - m i c = (Finset.univ.filter (fun v => z v ≠ i ∧ w v = c)).card := by
    intro i c
    have hdisj : Disjoint (Finset.univ.filter (fun v => z v = i ∧ w v = c))
        (Finset.univ.filter (fun v => z v ≠ i ∧ w v = c)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact h2.1 h1.1
    have hunion : Finset.univ.filter (fun v => z v = i ∧ w v = c) ∪
        Finset.univ.filter (fun v => z v ≠ i ∧ w v = c) =
        Finset.univ.filter (fun v => w v = c) := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h; by_cases hz : z v = i <;> [exact Or.inl ⟨hz, h⟩; exact Or.inr ⟨hz, h⟩]
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hcard
    change N c = m i c + (Finset.univ.filter (fun v => z v ≠ i ∧ w v = c)).card at hcard
    omega
  have hpair_small : ∀ i ∈ S, pairCost G w (Finset.univ.filter (fun v => z v = i))
      (Finset.univ.filter (fun v => z v ≠ i)) =
      Finset.univ.sum (fun c : C => m i c * (N c - m i c)) := by
    intro i hi
    have hi_sz : (Finset.univ.filter (fun v => z v = i)).card = k := (Finset.mem_filter.mp hi).2
    let Vi := Finset.univ.filter (fun v => z v = i)
    let Vni := Finset.univ.filter (fun v => z v ≠ i)
    have hpart : pairCost G w Vi Vni =
        ((Finset.univ : Finset C).biUnion (fun c =>
          (Finset.univ.filter (fun v => z v = i ∧ w v = c)) ×ˢ
          (Finset.univ.filter (fun v => z v ≠ i ∧ w v = c)))).card := by
      dsimp only [pairCost]
      congr 1; ext uv
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and, Vi, Vni]
      constructor
      · rintro ⟨⟨h1, h2⟩, _, heq⟩
        exact ⟨w uv.1, ⟨⟨h1, rfl⟩, ⟨h2, heq.symm⟩⟩⟩
      · rintro ⟨c, ⟨⟨h1, hc1⟩, ⟨h2, hc2⟩⟩⟩
        refine ⟨⟨h1, h2⟩, hcfg.complete_if_small i (z uv.2) (Ne.symm h2) ?_ uv.1 uv.2 h1 rfl, hc1.trans hc2.symm⟩
        intro ⟨hbi, _⟩; omega
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl ?_
      intro c _
      rw [Finset.card_product, hN_sum i c]
    · intro c1 _ c2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro uv h1 h2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
  have hsplit_V : ∀ i : I, halfCost G w Finset.univ =
      pairCost G w (Finset.univ.filter (fun v => z v = i)) (Finset.univ.filter (fun v => z v ≠ i)) +
      halfCost G w (Finset.univ.filter (fun v => z v ≠ i)) := by
    intro i
    have hdisj : Disjoint (Finset.univ.filter (fun v => z v = i)) (Finset.univ.filter (fun v => z v ≠ i)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact h2 h1
    have hunion : Finset.univ.filter (fun v => z v = i) ∪ Finset.univ.filter (fun v => z v ≠ i) = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact Classical.em _
    calc halfCost G w Finset.univ
        = halfCost G w (Finset.univ.filter (fun v => z v = i) ∪ Finset.univ.filter (fun v => z v ≠ i)) := by rw [hunion]
      _ = pairCost G w (Finset.univ.filter (fun v => z v = i)) (Finset.univ.filter (fun v => z v ≠ i)) +
          halfCost G w (Finset.univ.filter (fun v => z v ≠ i)) := by
          rw [halfCost_union G w hdisj, halfCost_class_eq_zero hcfg w i, zero_add]
  by_cases hpriv0 : ∃ i0 ∈ S, (priv i0).card = 0
  · rcases hpriv0 with ⟨i0, hi0S, hpriv_0⟩
    have hi0 : (Finset.univ.filter (fun v => z v = i0)).card = k := (Finset.mem_filter.mp hi0S).2
    let Vi0 := Finset.univ.filter (fun v => z v = i0)
    let Vni0 := Finset.univ.filter (fun v => z v ≠ i0)
    let C0 := Vi0.image w
    have hC0_mem : ∀ c : C, c ∈ C0 ↔ 1 ≤ m i0 c := by
      intro c
      simp only [C0, m, Vi0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.one_le_card]
      exact ⟨fun ⟨v, hv, hwc⟩ => ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hwc⟩⟩,
             fun ⟨v, hv⟩ => ⟨v, (Finset.mem_filter.mp hv).2.1, (Finset.mem_filter.mp hv).2.2⟩⟩
    have hge1 : ∀ c ∈ C0, 1 ≤ N c - m i0 c := by
      intro c hc
      have h1 : 1 ≤ m i0 c := (hC0_mem c).mp hc
      have hnot : c ∉ priv i0 := by rw [Finset.card_eq_zero.mp hpriv_0]; exact Finset.notMem_empty c
      simp only [priv, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have hne : N c ≠ m i0 c := fun heq => hnot ⟨h1, heq⟩
      have hle := hm_le_N i0 c
      omega
    have hpc_ge : k ≤ pairCost G w Vi0 Vni0 := by
      rw [hpair_small i0 hi0S]
      calc k = Finset.univ.sum (fun c : C => m i0 c) := by rw [hm_sum i0, hi0]
        _ ≤ Finset.univ.sum (fun c : C => m i0 c * (N c - m i0 c)) := by
            refine Finset.sum_le_sum (fun c _ => ?_)
            by_cases hc : 1 ≤ m i0 c
            · have := hge1 c ((hC0_mem c).mpr hc)
              nlinarith
            · have hm0 : m i0 c = 0 := by omega
              simp [hm0]
    refine ⟨by rw [hsplit_V i0]; exact le_trans hpc_ge (Nat.le_add_right _ _), ?_⟩
    intro hk3 hcost_k
    have hcost_eq := hsplit_V i0
    rw [hcost_k] at hcost_eq
    change k = pairCost G w Vi0 Vni0 + halfCost G w Vni0 at hcost_eq
    have hpc_eq : pairCost G w Vi0 Vni0 = k := by omega
    have hrem_zero : halfCost G w Vni0 = 0 := by omega
    have hN_eq1 : ∀ c ∈ C0, N c - m i0 c = 1 := by
      intro c hc
      have h1 : 1 ≤ m i0 c := (hC0_mem c).mp hc
      have hge := hge1 c hc
      by_contra hne
      have hge2 : 2 ≤ N c - m i0 c := by omega
      have hlt : Finset.univ.sum (fun c' : C => m i0 c') <
          Finset.univ.sum (fun c' : C => m i0 c' * (N c' - m i0 c')) := by
        rw [← Finset.add_sum_erase Finset.univ (fun c' => m i0 c') (Finset.mem_univ c),
            ← Finset.add_sum_erase Finset.univ (fun c' => m i0 c' * (N c' - m i0 c')) (Finset.mem_univ c)]
        have hrest : (Finset.univ.erase c).sum (fun c' => m i0 c') ≤
            (Finset.univ.erase c).sum (fun c' => m i0 c' * (N c' - m i0 c')) := by
          refine Finset.sum_le_sum (fun c' _ => ?_)
          by_cases hc' : 1 ≤ m i0 c'
          · have := hge1 c' ((hC0_mem c').mpr hc')
            nlinarith
          · have : m i0 c' = 0 := by omega
            simp [this]
        nlinarith
      rw [hm_sum i0, hi0, ← hpair_small i0 hi0S] at hlt
      change k < pairCost G w Vi0 Vni0 at hlt
      omega
    have hC0_ge2 : 2 ≤ C0.card := by
      have hVi0_card : Vi0.card = k := hi0
      have hne : Vi0.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨u0, hu0⟩
      rcases hsplit i0 hi0 (w u0) with ⟨u1, hzu1, hwu1⟩
      have hu1 : u1 ∈ Vi0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu1⟩
      have hsub : {w u0, w u1} ⊆ C0 := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl <;> exact Finset.mem_image_of_mem w ‹_›
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hwu1.symm]), Finset.card_singleton] at hle
      exact hle
    let Y : I → Finset V := fun j => Finset.univ.filter (fun v => z v = j ∧ w v ∉ C0)
    by_cases hY_all : ∀ j : I, j ≠ i0 → (Y j).Nonempty
    · have hI0_eq : (Finset.univ.erase i0).card = Fintype.card I - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ]
      have hC_sdiff : (Finset.univ \ C0).card < (Finset.univ.erase i0).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ← hcard_eq]
        omega
      have hbi_sub : (Finset.univ.erase i0).biUnion Y ⊆ Vni0 := by
        rw [Finset.biUnion_subset]; intro j hj v hv
        simp only [Finset.mem_erase, Finset.mem_univ] at hj
        simp only [Y, Vni0, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact fun heq => hj.1 (hv.1 ▸ heq)
      have hzero_Y : halfCost G w ((Finset.univ.erase i0).biUnion Y) = 0 := by
        have hle := halfCost_subset_mono G w hbi_sub
        omega
      rcases good_zero_proper_impossible hcfg w (Finset.univ.erase i0) Y
          (fun j _ v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩)
          (fun j hj => hY_all j (Finset.mem_erase.mp hj).1)
          (Finset.univ \ C0)
          (fun j _ c hc => by
            rw [Finset.mem_image] at hc; rcases hc with ⟨v, hv, rfl⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩)
          hC_sdiff hzero_Y with ⟨b1, b2, hb1I, hb2I, hbne, _, _, h2k⟩
      have hb1_ne : b1 ≠ i0 := (Finset.mem_erase.mp hb1I).1
      have hb2_ne : b2 ≠ i0 := (Finset.mem_erase.mp hb2I).1
      let X1 := Finset.univ.filter (fun v => z v = b1) \ Y b1
      let X2 := Finset.univ.filter (fun v => z v = b2) \ Y b2
      have hX_disj : Disjoint X1 X2 := by
        rw [Finset.disjoint_left]; intro v h1 h2
        simp only [X1, X2, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hbne (h1.1.symm.trans h2.1)
      have hX_le : (X1 ∪ X2).card ≤ pairCost G w Vi0 Vni0 := by
        have hsub : ∀ v ∈ X1 ∪ X2, ∃ u ∈ Vi0, w u = w v := by
          intro v hv
          rw [Finset.mem_union] at hv
          have hc0 : w v ∈ C0 := by
            rcases hv with h1 | h2
            · simp only [X1, Y, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h1
              by_contra hc; exact h1.2 ⟨h1.1, hc⟩
            · simp only [X2, Y, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h2
              by_contra hc; exact h2.2 ⟨h2.1, hc⟩
          exact Finset.mem_image.mp hc0
        refine Finset.card_le_card_of_injOn
          (fun v => if hv : v ∈ X1 ∪ X2 then (Classical.choose (hsub v hv), v) else (v, v)) ?_ ?_
        · intro v hv
          have hv' : v ∈ X1 ∪ X2 := hv
          have hch := Classical.choose_spec (hsub v hv')
          have hvni0 : v ∈ Vni0 := by
            simp only [Vni0, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [Finset.mem_union] at hv'
            rcases hv' with h1 | h2
            · simp only [X1, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h1
              exact h1.1 ▸ hb1_ne
            · simp only [X2, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h2
              exact h2.1 ▸ hb2_ne
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
          rw [dite_eq_left_of_eq_true (eq_true hv')]
          have hu0 := (Finset.mem_filter.mp hch.1).2
          have hzv_ne : i0 ≠ z v := Ne.symm (Finset.mem_filter.mp hvni0).2
          have hadj := hcfg.complete_if_small i0 (z v) hzv_ne (fun h => by omega) _ v hu0 rfl
          exact ⟨⟨hch.1, hvni0⟩, hadj, hch.2⟩
        · intro v1 hv1 v2 hv2 heq
          have hv1' : v1 ∈ X1 ∪ X2 := hv1
          have hv2' : v2 ∈ X1 ∪ X2 := hv2
          dsimp only at heq
          rw [dite_eq_left_of_eq_true (eq_true hv1'), dite_eq_left_of_eq_true (eq_true hv2')] at heq
          exact congrArg Prod.snd heq
      rw [Finset.card_union_of_disjoint hX_disj] at hX_le
      change 2 * k ≤ X1.card + X2.card at h2k
      omega
    · push Not at hY_all
      rcases hY_all with ⟨j0, hj0_ne, hj0_empty⟩
      have hVj0_C0 : ∀ v : V, z v = j0 → w v ∈ C0 := by
        intro v hv
        by_contra hc
        have : v ∈ Y j0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hc⟩
        rw [hj0_empty] at this
        exact Finset.notMem_empty _ this
      have hw_inj_j0 : Set.InjOn w (Finset.univ.filter (fun v => z v = j0)) := by
        intro u hu v hv heq
        by_contra huv
        have hzu := (Finset.mem_filter.mp hu).2
        have hzv := (Finset.mem_filter.mp hv).2
        have hc0 : w u ∈ C0 := hVj0_C0 u hzu
        have hN1 := hN_eq1 (w u) hc0
        rw [hN_sum i0 (w u)] at hN1
        have hsub : ({u, v} : Finset V) ⊆ Finset.univ.filter (fun x => z x ≠ i0 ∧ w x = w u) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu ▸ hj0_ne, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv ▸ hj0_ne, heq.symm⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton] at hle
        omega
      have hVj0_le_C0 : (Finset.univ.filter (fun v => z v = j0)).card ≤ C0.card := by
        rw [← Finset.card_image_of_injOn hw_inj_j0]
        refine Finset.card_le_card ?_
        intro c hc; rw [Finset.mem_image] at hc; rcases hc with ⟨v, hv, rfl⟩
        exact hVj0_C0 v (Finset.mem_filter.mp hv).2
      have hC0_le_k : C0.card ≤ k := by
        rw [← hi0]
        exact Finset.card_image_le
      have hj0_sz : (Finset.univ.filter (fun v => z v = j0)).card = k := by
        have := hcfg.size_ge j0; omega
      have hC0_eq_k : C0.card = k := by omega
      have him_eq : (Finset.univ.filter (fun v => z v = j0)).image w = C0 := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro c hc; rw [Finset.mem_image] at hc; rcases hc with ⟨v, hv, rfl⟩
          exact hVj0_C0 v (Finset.mem_filter.mp hv).2
        · rw [Finset.card_image_of_injOn hw_inj_j0, hj0_sz, hC0_eq_k]
      have hother_not_C0 : ∀ v : V, z v ≠ i0 → z v ≠ j0 → w v ∉ C0 := by
        intro v hni0 hnj0 hvC0
        rw [← him_eq, Finset.mem_image] at hvC0
        rcases hvC0 with ⟨u, hu, huw⟩
        have hzu := (Finset.mem_filter.mp hu).2
        have hne : u ≠ v := fun h => hnj0 (h ▸ hzu)
        have hN1 := hN_eq1 (w v) (huw ▸ hVj0_C0 u hzu)
        rw [hN_sum i0 (w v)] at hN1
        have hsub : ({u, v} : Finset V) ⊆ Finset.univ.filter (fun x => z x ≠ i0 ∧ w x = w v) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu ▸ hj0_ne, huw⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni0, rfl⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at hle
        omega
      let I0 := (Finset.univ.erase i0).erase j0
      have hI0_card : I0.card = Fintype.card I - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj0_ne, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        omega
      have hC_sdiff : (Finset.univ \ C0).card < I0.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ← hcard_eq, hC0_eq_k, hI0_card]
        omega
      have hbi_sub : I0.biUnion (fun i => Finset.univ.filter (fun v => z v = i)) ⊆ Vni0 := by
        rw [Finset.biUnion_subset]; intro j hj v hv
        have hj' := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp only [Vni0, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hv ▸ hj'
      have hzero_I0 : halfCost G w (I0.biUnion (fun i => Finset.univ.filter (fun v => z v = i))) = 0 := by
        have hle := halfCost_subset_mono G w hbi_sub
        omega
      rcases good_zero_proper_impossible hcfg w I0 (fun i => Finset.univ.filter (fun v => z v = i))
          (fun i _ => Finset.Subset.refl _)
          (fun i _ => Finset.card_pos.mp (by have := hcfg.size_ge i; omega))
          (Finset.univ \ C0)
          (fun j hj c hc => by
            rw [Finset.mem_image] at hc; rcases hc with ⟨v, hv, rfl⟩
            have hnj0 : z v ≠ j0 := (Finset.mem_filter.mp hv).2 ▸ (Finset.mem_erase.mp hj).1
            have hni0 : z v ≠ i0 := (Finset.mem_filter.mp hv).2 ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hother_not_C0 v hni0 hnj0⟩)
          hC_sdiff hzero_I0 with ⟨b1, b2, _, _, _, _, _, h2k⟩
      simp only [Finset.sdiff_self, Finset.card_empty, add_zero] at h2k
      omega
  · push Not at hpriv0
    have hpriv_ge1 : ∀ i ∈ S, 1 ≤ (priv i).card := fun i hi => Nat.pos_of_ne_zero (hpriv0 i hi)
    let S1 := S.filter (fun i => (priv i).card = 1)
    let S2 := S.filter (fun i => 2 ≤ (priv i).card)
    have hS12_disj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
    have hS12_union : S1 ∪ S2 = S := by
      ext i; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi; have := hpriv_ge1 i hi; by_cases h : (priv i).card = 1 <;> [exact Or.inl ⟨hi, h⟩; exact Or.inr ⟨hi, by omega⟩]
    let P := S.biUnion priv
    have hP_disj : (S : Set I).PairwiseDisjoint priv := by
      intro i _ j _ hij
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro c hci hcj
      simp only [priv, Finset.mem_filter, Finset.mem_univ, true_and] at hci hcj
      have hdisj_c : Disjoint (Finset.univ.filter (fun v => z v = i ∧ w v = c))
          (Finset.univ.filter (fun v => z v = j ∧ w v = c)) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hij (h1.1.symm.trans h2.1)
      have hsub : Finset.univ.filter (fun v => z v = i ∧ w v = c) ∪
          Finset.univ.filter (fun v => z v = j ∧ w v = c) ⊆
          Finset.univ.filter (fun v => w v = c) := by
        intro v hv; rw [Finset.mem_union] at hv
        rcases hv with h | h <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj_c] at hle
      change m i c + m j c ≤ N c at hle
      omega
    have hP_card : S1.card + 2 * S2.card ≤ P.card := by
      dsimp only [P]
      rw [Finset.card_biUnion hP_disj, ← hS12_union, Finset.sum_union hS12_disj]
      have h1 : S1.card ≤ S1.sum (fun i => (priv i).card) := by
        calc S1.card = S1.sum (fun _ => 1) := by simp
          _ ≤ _ := Finset.sum_le_sum (fun i hi => by have := (Finset.mem_filter.mp hi).2; omega)
      have h2 : 2 * S2.card ≤ S2.sum (fun i => (priv i).card) := by
        calc 2 * S2.card = S2.sum (fun _ => 2) := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
      omega
    let Rem := Finset.univ \ P
    have hRem_card : Rem.card = Fintype.card I - P.card := by
      dsimp only [Rem]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard_eq]
    have hq_eq : S.card + B.card = Fintype.card I := by
      rw [← Finset.card_union_of_disjoint hSdisj, hSunion, Finset.card_univ]
    have hS_eq : S1.card + S2.card = S.card := by
      rw [← Finset.card_union_of_disjoint hS12_disj, hS12_union]
    have hB_le2 : B.card ≤ 2 := hcfg.at_most_two_big
    have hS1_shared : ∀ i ∈ S1, ∃ v : V, z v = i ∧ w v ∈ Rem := by
      intro i hi
      have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
      have hi_sz : (Finset.univ.filter (fun v => z v = i)).card = k := (Finset.mem_filter.mp hiS).2
      have hp1 : (priv i).card = 1 := (Finset.mem_filter.mp hi).2
      rcases Finset.card_eq_one.mp hp1 with ⟨ci, hci⟩
      rcases hsplit i hi_sz ci with ⟨v, hzv, hwv⟩
      refine ⟨v, hzv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro hvP
      rw [Finset.mem_biUnion] at hvP
      rcases hvP with ⟨j, hjS, hcj⟩
      by_cases hij : j = i
      · rw [hij, hci, Finset.mem_singleton] at hcj
        exact hwv hcj
      · have hm_ge : 1 ≤ m i (w v) := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv, rfl⟩⟩
        have hNj : N (w v) = m j (w v) := (Finset.mem_filter.mp hcj).2.2
        have hdisj_c : Disjoint (Finset.univ.filter (fun u => z u = i ∧ w u = w v))
            (Finset.univ.filter (fun u => z u = j ∧ w u = w v)) := by
          rw [Finset.disjoint_left]; intro u h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hij (h2.1.symm.trans h1.1)
        have hsub : Finset.univ.filter (fun u => z u = i ∧ w u = w v) ∪
            Finset.univ.filter (fun u => z u = j ∧ w u = w v) ⊆
            Finset.univ.filter (fun u => w u = w v) := by
          intro u hu; rw [Finset.mem_union] at hu
          rcases hu with h | h <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj_c] at hle
        change m i (w v) + m j (w v) ≤ N (w v) at hle
        omega
    have hB_in_Rem : ∀ b ∈ B, ∀ v : V, z v = b → w v ∈ Rem := by
      intro b hb v hzv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hvP
      rw [Finset.mem_biUnion] at hvP
      rcases hvP with ⟨j, hjS, hcj⟩
      have hbj : b ≠ j := by
        rintro rfl
        exact Finset.disjoint_left.mp hSdisj hjS hb
      have hm_ge : 1 ≤ m b (w v) := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv, rfl⟩⟩
      have hNj : N (w v) = m j (w v) := (Finset.mem_filter.mp hcj).2.2
      have hdisj_c : Disjoint (Finset.univ.filter (fun u => z u = b ∧ w u = w v))
          (Finset.univ.filter (fun u => z u = j ∧ w u = w v)) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hbj (h1.1.symm.trans h2.1)
      have hsub : Finset.univ.filter (fun u => z u = b ∧ w u = w v) ∪
          Finset.univ.filter (fun u => z u = j ∧ w u = w v) ⊆
          Finset.univ.filter (fun u => w u = w v) := by
        intro u hu; rw [Finset.mem_union] at hu
        rcases hu with h | h <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj_c] at hle
      change m b (w v) + m j (w v) ≤ N (w v) at hle
      omega
    have hgt : k + 1 ≤ halfCost G w Finset.univ := by
      have hP_le : P.card ≤ Fintype.card I := by
        rw [hcard_eq, ← Finset.card_univ]
        exact Finset.card_le_univ P
      by_cases hB0 : B.card = 0
      · exfalso
        have hRem0 : Rem.card = 0 := by omega
        have hS2_0 : S2.card = 0 := by omega
        have hS1_eq : S1.card = S.card := by omega
        have hS1_ne : S1.Nonempty := Finset.card_pos.mp (by omega)
        rcases hS1_ne with ⟨i, hi⟩
        rcases hS1_shared i hi with ⟨v, _, hvr⟩
        have hRem_pos : 0 < Rem.card := Finset.card_pos.mpr ⟨w v, hvr⟩
        omega
      · by_cases hB1 : B.card = 1
        · rcases Finset.card_eq_one.mp hB1 with ⟨b0, hb0⟩
          have hb0m : b0 ∈ B := hb0 ▸ Finset.mem_singleton_self b0
          have hb0_gt : k < (Finset.univ.filter (fun v => z v = b0)).card := (Finset.mem_filter.mp hb0m).2
          have hVb0_ne : (Finset.univ.filter (fun v => z v = b0)).Nonempty := Finset.card_pos.mp (by omega)
          rcases hVb0_ne with ⟨u0, hu0⟩
          have hzu0 : z u0 = b0 := (Finset.mem_filter.mp hu0).2
          have hu0_rem := hB_in_Rem b0 hb0m u0 hzu0
          have hRem_pos : 1 ≤ Rem.card := Finset.card_pos.mpr ⟨w u0, hu0_rem⟩
          have hRem1 : Rem.card = 1 := by omega
          have hS2_0 : S2.card = 0 := by omega
          have hS1_eq : S1.card = S.card := by omega
          let cstar := w u0
          have hRem_eq : Rem = {cstar} := by
            refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hu0_rem, fun c hc => ?_⟩
            exact Finset.card_le_one.mp (le_of_eq hRem1) c hc cstar hu0_rem
          have hVb0_mono : ∀ v : V, z v = b0 → w v = cstar := by
            intro v hzv
            have := hB_in_Rem b0 hb0m v hzv
            rw [hRem_eq, Finset.mem_singleton] at this; exact this
          have hS1_cstar : ∀ i ∈ S1, ∃ v : V, z v = i ∧ w v = cstar := by
            intro i hi
            rcases hS1_shared i hi with ⟨v, hzv, hvr⟩
            rw [hRem_eq, Finset.mem_singleton] at hvr
            exact ⟨v, hzv, hvr⟩
          let Vb0 := Finset.univ.filter (fun v => z v = b0)
          let Vnb0 := Finset.univ.filter (fun v => z v ≠ b0)
          have hdisj_b0 : Disjoint Vb0 Vnb0 := by
            rw [Finset.disjoint_left]; intro v h1 h2
            simp only [Vb0, Vnb0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact h2 h1
          have hunion_b0 : Vb0 ∪ Vnb0 = Finset.univ := by
            ext v; simp only [Vb0, Vnb0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact Classical.em _
          have hcost_ge : pairCost G w Vb0 Vnb0 ≤ halfCost G w Finset.univ := by
            have hu := halfCost_union G w hdisj_b0
            rw [hunion_b0] at hu
            omega
          have hS1_Vnb0 : S1.card * Vb0.card ≤ pairCost G w Vb0 Vnb0 := by
            have hmap : ∀ i ∈ S1, ∃ v : V, z v = i ∧ w v = cstar := hS1_cstar
            let fS : I → V := fun i => if hi : i ∈ S1 then Classical.choose (hmap i hi) else u0
            have hfS_spec : ∀ i (hi : i ∈ S1), z (fS i) = i ∧ w (fS i) = cstar := by
              intro i hi
              dsimp only [fS]
              rw [dite_eq_left_of_eq_true (eq_true hi)]
              exact Classical.choose_spec (hmap i hi)
            have hinj_S : Set.InjOn fS S1 := by
              intro i1 hi1 i2 hi2 heq
              have h1 := (hfS_spec i1 hi1).1
              have h2 := (hfS_spec i2 hi2).1
              rw [heq] at h1
              exact h1.symm.trans h2
            have hsub_prod : (S1.image fS) ×ˢ Vb0 ⊆ Vnb0 ×ˢ Vb0 := by
              refine Finset.product_subset_product ?_ (Finset.Subset.refl _)
              intro v hv
              rw [Finset.mem_image] at hv
              rcases hv with ⟨i, hi, rfl⟩
              have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
              have hne : i ≠ b0 := by rintro rfl; exact Finset.disjoint_left.mp hSdisj hiS hb0m
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfS_spec i hi).1.symm ▸ hne⟩
            have hle_prod : ((S1.image fS) ×ˢ Vb0).card ≤ pairCost G w Vnb0 Vb0 := by
              rw [pairCost]
              refine Finset.card_le_card ?_
              intro uv huv
              have huv' := hsub_prod huv
              rw [Finset.mem_product] at huv huv'
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_product.mpr huv', ?_, ?_⟩
              · have hu1 := huv.1
                rw [Finset.mem_image] at hu1
                rcases hu1 with ⟨i, hi, heqi⟩
                rw [← heqi]
                have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
                have hi_sz : (Finset.univ.filter (fun v => z v = i)).card = k := (Finset.mem_filter.mp hiS).2
                have hne : i ≠ b0 := by rintro rfl; exact Finset.disjoint_left.mp hSdisj hiS hb0m
                have hv_b0 := (Finset.mem_filter.mp huv.2).2
                exact hcfg.complete_if_small i b0 hne (fun h => by omega) _ uv.2 (hfS_spec i hi).1 hv_b0
              · have hu1 := huv.1
                rw [Finset.mem_image] at hu1
                rcases hu1 with ⟨i, hi, heqi⟩
                rw [← heqi]
                exact (hfS_spec i hi).2.trans (hVb0_mono uv.2 (Finset.mem_filter.mp huv.2).2).symm
            rw [Finset.card_product, Finset.card_image_of_injOn hinj_S, pairCost_comm] at hle_prod
            exact hle_prod
          change k < Vb0.card at hb0_gt
          have hS_ge2 : 2 ≤ S.card := hS2
          nlinarith only [hb0_gt, hk2, hS_ge2, hS1_eq, hS1_Vnb0, hcost_ge]
        · have hB2 : B.card = 2 := by omega
          rcases Finset.card_eq_two.mp hB2 with ⟨b1, b2, hbne, hBeq⟩
          have hb1m : b1 ∈ B := hBeq ▸ Finset.mem_insert_self b1 {b2}
          have hb2m : b2 ∈ B := hBeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b2)
          have hb1_gt : k < (Finset.univ.filter (fun v => z v = b1)).card := (Finset.mem_filter.mp hb1m).2
          have hb2_gt : k < (Finset.univ.filter (fun v => z v = b2)).card := (Finset.mem_filter.mp hb2m).2
          let V1 := Finset.univ.filter (fun v => z v = b1)
          let V2 := Finset.univ.filter (fun v => z v = b2)
          change k < V1.card at hb1_gt
          change k < V2.card at hb2_gt
          have hV1_ne : V1.Nonempty := Finset.card_pos.mp (by omega)
          rcases hV1_ne with ⟨u0, hu0⟩
          have hu0_rem := hB_in_Rem b1 hb1m u0 (Finset.mem_filter.mp hu0).2
          have hRem_pos : 1 ≤ Rem.card := Finset.card_pos.mpr ⟨w u0, hu0_rem⟩
          have hRem_le2 : Rem.card ≤ 2 := by omega
          have hV12_disj : Disjoint V1 V2 := by
            rw [Finset.disjoint_left]; intro v h1 h2
            simp only [V1, V2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact hbne (h1.symm.trans h2)
          let VS := Finset.univ.filter (fun v => z v ≠ b1 ∧ z v ≠ b2)
          have hSB_disj : Disjoint VS (V1 ∪ V2) := by
            rw [Finset.disjoint_left]; intro v hS' hB'
            simp only [VS, V1, V2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hS' hB'
            rcases hB' with h1 | h2
            · exact hS'.1 h1
            · exact hS'.2 h2
          have hSB_cov : VS ∪ (V1 ∪ V2) = Finset.univ := by
            ext v; simp only [VS, V1, V2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            by_cases h1 : z v = b1
            · exact Or.inr (Or.inl h1)
            · by_cases h2 : z v = b2
              · exact Or.inr (Or.inr h2)
              · exact Or.inl ⟨h1, h2⟩
          have hcost_split : halfCost G w Finset.univ =
              halfCost G w VS + pairCost G w VS (V1 ∪ V2) + pairCost G w V1 V2 := by
            calc halfCost G w Finset.univ
                = halfCost G w (VS ∪ (V1 ∪ V2)) := by rw [hSB_cov]
              _ = halfCost G w VS + pairCost G w VS (V1 ∪ V2) + pairCost G w V1 V2 := by
                  rw [halfCost_union G w hSB_disj, halfCost_union G w hV12_disj,
                      halfCost_class_eq_zero hcfg w b1, halfCost_class_eq_zero hcfg w b2, zero_add, add_zero]
          by_cases hRem1 : Rem.card = 1
          · let cstar := w u0
            have hRem_eq : Rem = {cstar} := by
              refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hu0_rem, fun c hc => ?_⟩
              exact Finset.card_le_one.mp (le_of_eq hRem1) c hc cstar hu0_rem
            have hV1_mono : ∀ v ∈ V1, w v = cstar := fun v hv => by
              have := hB_in_Rem b1 hb1m v (Finset.mem_filter.mp hv).2
              rw [hRem_eq, Finset.mem_singleton] at this; exact this
            have hV2_mono : ∀ v ∈ V2, w v = cstar := fun v hv => by
              have := hB_in_Rem b2 hb2m v (Finset.mem_filter.mp hv).2
              rw [hRem_eq, Finset.mem_singleton] at this; exact this
            have hdeg_sum : k * V1.card ≤ pairCost G w V1 V2 :=
              good_mono_pair_cost hcfg w hbne V1 (fun u hu => (Finset.mem_filter.mp hu).2)
                (fun u hu v hv => (hV1_mono u hu).trans (hV2_mono v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)).symm)
            nlinarith only [hb1_gt, hk2, hdeg_sum, hcost_split]
          · have hRem2 : Rem.card = 2 := by omega
            have hS2_0 : S2.card = 0 := by omega
            have hS1_eq : S1.card = S.card := by omega
            rcases Finset.card_eq_two.mp hRem2 with ⟨c1, c2, hc12, hRem_eq⟩
            have hB_in_c12 : ∀ v ∈ V1 ∪ V2, w v = c1 ∨ w v = c2 := by
              intro v hv
              have hrem : w v ∈ Rem := by
                rw [Finset.mem_union] at hv
                rcases hv with h1 | h2
                · exact hB_in_Rem b1 hb1m v (Finset.mem_filter.mp h1).2
                · exact hB_in_Rem b2 hb2m v (Finset.mem_filter.mp h2).2
              rwa [hRem_eq, Finset.mem_insert, Finset.mem_singleton] at hrem
            by_cases hc1_used : ∃ v ∈ V1 ∪ V2, w v = c1
            · by_cases hc2_used : ∃ v ∈ V1 ∪ V2, w v = c2
              · rcases hc1_used with ⟨vc1, hvc1_mem, hvc1_eq⟩
                rcases hc2_used with ⟨vc2, hvc2_mem, hvc2_eq⟩
                have hVS_hit : S1.card ≤ pairCost G w VS (V1 ∪ V2) := by
                  have hmap : ∀ i ∈ S1, ∃ v : V, z v = i ∧ w v ∈ Rem := hS1_shared
                  let fS : I → V := fun i => if hi : i ∈ S1 then Classical.choose (hmap i hi) else u0
                  have hfS_spec : ∀ i (hi : i ∈ S1), z (fS i) = i ∧ w (fS i) ∈ Rem := by
                    intro i hi; dsimp only [fS]; rw [dite_eq_left_of_eq_true (eq_true hi)]
                    exact Classical.choose_spec (hmap i hi)
                  let tgt : I → V := fun i => if w (fS i) = c1 then vc1 else vc2
                  have htgt_mem : ∀ i, tgt i ∈ V1 ∪ V2 := fun i => by
                    dsimp only [tgt]; split_ifs <;> assumption
                  have htgt_eq : ∀ i ∈ S1, w (fS i) = w (tgt i) := by
                    intro i hi
                    have hmem := (hfS_spec i hi).2
                    rw [hRem_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
                    dsimp only [tgt]
                    split_ifs with h1
                    · exact h1.trans hvc1_eq.symm
                    · exact (hmem.resolve_left h1).trans hvc2_eq.symm
                  refine Finset.card_le_card_of_injOn
                    (fun i => (fS i, tgt i)) ?_ ?_
                  · intro i hi
                    have hi' : i ∈ S1 := hi
                    have hiS : i ∈ S := (Finset.mem_filter.mp hi').1
                    have hi_sz : (Finset.univ.filter (fun v => z v = i)).card = k := (Finset.mem_filter.mp hiS).2
                    have hne1 : i ≠ b1 := by rintro rfl; exact Finset.disjoint_left.mp hSdisj hiS hb1m
                    have hne2 : i ≠ b2 := by rintro rfl; exact Finset.disjoint_left.mp hSdisj hiS hb2m
                    have hf_mem : fS i ∈ VS := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      (hfS_spec i hi').1.symm ▸ hne1, (hfS_spec i hi').1.symm ▸ hne2⟩
                    have hzt_ne : i ≠ z (tgt i) := by
                      have := htgt_mem i
                      simp only [V1, V2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at this
                      rcases this with h | h <;> rw [h] <;> assumption
                    have hadj := hcfg.complete_if_small i (z (tgt i)) hzt_ne (fun h => by omega)
                      _ (tgt i) (hfS_spec i hi').1 rfl
                    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
                    exact ⟨⟨hf_mem, htgt_mem i⟩, hadj, htgt_eq i hi'⟩
                  · intro i1 hi1 i2 hi2 heq
                    have h1 := (hfS_spec i1 hi1).1
                    have h2 := (hfS_spec i2 hi2).1
                    have hfst : fS i1 = fS i2 := congrArg Prod.fst heq
                    rw [hfst] at h1
                    exact h1.symm.trans h2
                have hB_cost : k ≤ pairCost G w V1 V2 ∨
                    (∃ a b : C, a ≠ b ∧ (∀ u ∈ V1, w u = a) ∧ (∀ v ∈ V2, w v = b)) := by
                  have hB_all : ∀ v : V, z v = b1 ∨ z v = b2 → w v = c1 ∨ w v = c2 := by
                    intro v hv; apply hB_in_c12 v
                    rcases hv with h1 | h2
                    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
                    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
                  by_cases hle : V2.card ≤ V1.card
                  · exact good_big_pair_two_color hcfg w hbne hb1_gt hb2_gt hle hc12 hB_all
                  · have hle' : V1.card ≤ V2.card := by omega
                    have hB_all' : ∀ v : V, z v = b2 ∨ z v = b1 → w v = c1 ∨ w v = c2 :=
                      fun v hv => hB_all v hv.symm
                    rcases good_big_pair_two_color hcfg w hbne.symm hb2_gt hb1_gt hle' hc12 hB_all'
                        with hk_le | ⟨a, b, hab, ha, hb⟩
                    · rw [pairCost_comm] at hk_le; exact Or.inl hk_le
                    · exact Or.inr ⟨b, a, hab.symm, hb, ha⟩
                rcases hB_cost with hBk | ⟨ca, cb, hcab, ha, hb⟩
                · omega
                · have hVS_big : S1.card * (k + 1) ≤ pairCost G w VS (V1 ∪ V2) := by
                    have hmap : ∀ i ∈ S1, ∃ v : V, z v = i ∧ w v ∈ Rem := hS1_shared
                    let fS : I → V := fun i => if hi : i ∈ S1 then Classical.choose (hmap i hi) else u0
                    have hfS_spec : ∀ i (hi : i ∈ S1), z (fS i) = i ∧ w (fS i) ∈ Rem := by
                      intro i hi; dsimp only [fS]; rw [dite_eq_left_of_eq_true (eq_true hi)]
                      exact Classical.choose_spec (hmap i hi)
                    have hinj_S : Set.InjOn fS S1 := by
                      intro i1 hi1 i2 hi2 heq
                      have h1 := (hfS_spec i1 hi1).1; have h2 := (hfS_spec i2 hi2).1
                      rw [heq] at h1; exact h1.symm.trans h2
                    have hca_rem : ca ∈ Rem := by
                      rcases Finset.card_pos.mp (by omega : 0 < V1.card) with ⟨v1, hv1⟩
                      rw [← ha v1 hv1]
                      exact hB_in_Rem b1 hb1m v1 (Finset.mem_filter.mp hv1).2
                    have hcb_rem : cb ∈ Rem := by
                      rcases Finset.card_pos.mp (by omega : 0 < V2.card) with ⟨v2, hv2⟩
                      rw [← hb v2 hv2]
                      exact hB_in_Rem b2 hb2m v2 (Finset.mem_filter.mp hv2).2
                    have hrem_ab : ∀ c ∈ Rem, c = ca ∨ c = cb := by
                      intro c hc
                      have hsub : ({ca, cb} : Finset C) ⊆ Rem := by
                        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                        rcases hx with rfl | rfl <;> assumption
                      have heq_rem : {ca, cb} = Rem := by
                        refine Finset.eq_of_subset_of_card_le hsub ?_
                        rw [Finset.card_insert_of_notMem (by simp [hcab]), Finset.card_singleton, hRem2]
                      rw [← heq_rem, Finset.mem_insert, Finset.mem_singleton] at hc
                      exact hc
                    have hsum_card_eq : S1.sum (fun i => (if w (fS i) = ca then V1 else V2).card) =
                        (S1.biUnion (fun i => {fS i} ×ˢ (if w (fS i) = ca then V1 else V2))).card := by
                      rw [Finset.card_biUnion]
                      · refine Finset.sum_congr rfl ?_
                        intro i _
                        rw [Finset.card_product, Finset.card_singleton, one_mul]
                      · intro i1 hi1 i2 hi2 hne
                        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro uv h1 h2
                        simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
                        exact hne (hinj_S hi1 hi2 (h1.1.symm.trans h2.1))
                    have hsub_p : S1.biUnion (fun i => {fS i} ×ˢ (if w (fS i) = ca then V1 else V2)) ⊆
                        (VS ×ˢ (V1 ∪ V2)).filter (fun uv => G.Adj uv.1 uv.2 ∧ w uv.1 = w uv.2) := by
                      intro uv huv
                      rw [Finset.mem_biUnion] at huv
                      rcases huv with ⟨i, hi, hmem⟩
                      rw [Finset.mem_product, Finset.mem_singleton] at hmem
                      rcases hmem with ⟨hu_eq, hv_mem⟩
                      have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
                      have hi_sz : (Finset.univ.filter (fun v => z v = i)).card = k := (Finset.mem_filter.mp hiS).2
                      have hne1 : i ≠ b1 := by rintro rfl; exact Finset.disjoint_left.mp hSdisj hiS hb1m
                      have hne2 : i ≠ b2 := by rintro rfl; exact Finset.disjoint_left.mp hSdisj hiS hb2m
                      have hf_mem : fS i ∈ VS := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        (hfS_spec i hi).1.symm ▸ hne1, (hfS_spec i hi).1.symm ▸ hne2⟩
                      rw [Finset.mem_filter, Finset.mem_product, hu_eq]
                      split_ifs at hv_mem with hca
                      · refine ⟨⟨hf_mem, Finset.mem_union_left _ hv_mem⟩, ?_, hca.trans (ha uv.2 hv_mem).symm⟩
                        exact hcfg.complete_if_small i b1 hne1 (fun h => by omega) _ uv.2 (hfS_spec i hi).1 (Finset.mem_filter.mp hv_mem).2
                      · have hcb : w (fS i) = cb := (hrem_ab _ (hfS_spec i hi).2).resolve_left hca
                        refine ⟨⟨hf_mem, Finset.mem_union_right _ hv_mem⟩, ?_, hcb.trans (hb uv.2 hv_mem).symm⟩
                        exact hcfg.complete_if_small i b2 hne2 (fun h => by omega) _ uv.2 (hfS_spec i hi).1 (Finset.mem_filter.mp hv_mem).2
                    have hle := Finset.card_le_card hsub_p
                    rw [← hsum_card_eq] at hle
                    have hsum_le : S1.sum (fun i => if w (fS i) = ca then V1.card else V2.card) ≤
                        pairCost G w VS (V1 ∪ V2) := by
                      refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) hle
                      split_ifs <;> rfl
                    have hsum_ge : S1.card * (k + 1) ≤ S1.sum (fun i => if w (fS i) = ca then V1.card else V2.card) := by
                      calc S1.card * (k + 1) = S1.sum (fun _ => k + 1) := by simp [mul_comm]
                        _ ≤ _ := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
                    exact le_trans hsum_ge hsum_le
                  have hS_ge2 : 2 ≤ S.card := hS2
                  nlinarith only [hVS_big, hS_ge2, hS1_eq, hcost_split]
              · have hV12_mono : ∀ v ∈ V1 ∪ V2, w v = c1 := fun v hv =>
                  (hB_in_c12 v hv).resolve_right (fun h => hc2_used ⟨v, hv, h⟩)
                have hdeg_sum : k * V1.card ≤ pairCost G w V1 V2 :=
                  good_mono_pair_cost hcfg w hbne V1 (fun u hu => (Finset.mem_filter.mp hu).2)
                    (fun u hu v hv => (hV12_mono u (Finset.mem_union_left _ hu)).trans
                      (hV12_mono v (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))).symm)
                nlinarith only [hb1_gt, hk2, hdeg_sum, hcost_split]
            · have hV12_mono : ∀ v ∈ V1 ∪ V2, w v = c2 := fun v hv =>
                (hB_in_c12 v hv).resolve_left (fun h => hc1_used ⟨v, hv, h⟩)
              have hdeg_sum : k * V1.card ≤ pairCost G w V1 V2 :=
                good_mono_pair_cost hcfg w hbne V1 (fun u hu => (Finset.mem_filter.mp hu).2)
                  (fun u hu v hv => (hV12_mono u (Finset.mem_union_left _ hu)).trans
                    (hV12_mono v (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))).symm)
              nlinarith only [hb1_gt, hk2, hdeg_sum, hcost_split]
    exact ⟨by omega, fun _ h => by omega⟩

def extendEquiv {I C : Type*} [DecidableEq I] [DecidableEq C]
    (i0 : I) (c0 : C) (g' : {i : I // i ≠ i0} ≃ {c : C // c ≠ c0}) : I ≃ C where
  toFun i := if h : i = i0 then c0 else (g' ⟨i, h⟩).1
  invFun c := if h : c = c0 then i0 else (g'.symm ⟨c, h⟩).1
  left_inv i := by
    dsimp only
    by_cases h : i = i0
    · subst h; simp
    · have h2 := (g' ⟨i, h⟩).2
      simp [h, h2]
  right_inv c := by
    dsimp only
    by_cases h : c = c0
    · subst h; simp
    · have h2 := (g'.symm ⟨c, h⟩).2
      simp [h, h2]

lemma extendEquiv_self {I C : Type*} [DecidableEq I] [DecidableEq C]
    (i0 : I) (c0 : C) (g' : {i : I // i ≠ i0} ≃ {c : C // c ≠ c0}) :
    extendEquiv i0 c0 g' i0 = c0 := by
  dsimp [extendEquiv]; simp

lemma extendEquiv_of_ne {I C : Type*} [DecidableEq I] [DecidableEq C]
    (i0 : I) (c0 : C) (g' : {i : I // i ≠ i0} ≃ {c : C // c ≠ c0}) {i : I} (hi : i ≠ i0) :
    extendEquiv i0 c0 g' i = (g' ⟨i, hi⟩).1 := by
  dsimp [extendEquiv]
  split_ifs with h
  · exact absurd h hi
  · rfl

lemma goodCfg_restrict {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {k : ℕ} {z : V → I} {G : SimpleGraph V} (hcfg : GoodCfg k z G)
    (hq3 : 3 ≤ Fintype.card I) (i0 : I) :
    GoodCfg k (fun x : {v : V // z v ≠ i0} => (⟨z x.1, x.2⟩ : {i : I // i ≠ i0}))
      (SimpleGraph.comap Subtype.val G) := by
  have hcard_cls : ∀ j : {i : I // i ≠ i0},
      (Finset.univ.filter (fun x : {v : V // z v ≠ i0} => (⟨z x.1, x.2⟩ : {i : I // i ≠ i0}) = j)).card =
      (Finset.univ.filter (fun v : V => z v = j.1)).card := by
    intro j
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact congrArg Subtype.val hx
    · intro x1 _ x2 _ h; exact Subtype.ext h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨⟨v, hv.symm ▸ j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hv⟩, rfl⟩
  have hI'_card : Fintype.card {i : I // i ≠ i0} = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  refine ⟨hcfg.hk, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v hadj heq
    exact hcfg.adj_ne u.1 v.1 hadj (congrArg Subtype.val heq)
  · intro j
    rw [hcard_cls j]
    exact hcfg.size_ge j.1
  · have hle : (Finset.univ.filter (fun j : {i : I // i ≠ i0} =>
        k < (Finset.univ.filter (fun x : {v : V // z v ≠ i0} => (⟨z x.1, x.2⟩ : {i : I // i ≠ i0}) = j)).card)).card ≤
        (Finset.univ.filter (fun i : I => k < (Finset.univ.filter (fun v : V => z v = i)).card)).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rwa [← hcard_cls j]
      · intro j1 _ j2 _ h; exact Subtype.ext h
    exact le_trans hle hcfg.at_most_two_big
  · intro i j hij hle u v hzu hzv
    rw [hcard_cls i, hcard_cls j] at hle
    exact hcfg.complete_if_small i.1 j.1 (fun h => hij (Subtype.ext h)) hle u.1 v.1
      (congrArg Subtype.val hzu) (congrArg Subtype.val hzv)
  · intro i j hij hi hj hle
    rw [hcard_cls i] at hi hle
    rw [hcard_cls j] at hj hle
    rcases hcfg.circ_if_both_big i.1 j.1 (fun h => hij (Subtype.ext h)) hi hj hle with ⟨eA, eB, he⟩
    let eqA : {x : {v : V // z v ≠ i0} // (⟨z x.1, x.2⟩ : {i : I // i ≠ i0}) = i} ≃ {v : V // z v = i.1} :=
      { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
        invFun := fun v => ⟨⟨v.1, v.2.symm ▸ i.2⟩, Subtype.ext v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eqB : {x : {v : V // z v ≠ i0} // (⟨z x.1, x.2⟩ : {i : I // i ≠ i0}) = j} ≃ {v : V // z v = j.1} :=
      { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
        invFun := fun v => ⟨⟨v.1, v.2.symm ▸ j.2⟩, Subtype.ext v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨(eqA.trans eA).trans (finCongr (hcard_cls i).symm),
            (eqB.trans eB).trans (finCongr (hcard_cls j).symm), ?_⟩
    intro u v
    have hvalA : (((eqA.trans eA).trans (finCongr (hcard_cls i).symm)) u).val = (eA (eqA u)).val := rfl
    have hvalB : (((eqB.trans eB).trans (finCongr (hcard_cls j).symm)) v).val = (eB (eqB v)).val := rfl
    rw [hvalA, hvalB, hcard_cls j]
    exact he (eqA u) (eqB v)

lemma good_cfg_main_aux :
    ∀ (q : ℕ), 2 ≤ q →
    ∀ {V I C : Type*} [Fintype V] [Fintype I] [Fintype C] [DecidableEq V] [DecidableEq I] [DecidableEq C]
      {k : ℕ} {z : V → I} {G : SimpleGraph V},
      GoodCfg k z G → Fintype.card I = q → Fintype.card C = q →
      ∀ (w : V → C),
        (¬ (∃ g : I ≃ C, ∀ v : V, w v = g (z v)) → k ≤ halfCost G w Finset.univ) ∧
        (3 ≤ k → halfCost G w Finset.univ = k →
          ∃ (g : I ≃ C) (v : V), w v ≠ g (z v) ∧ ∀ u : V, u ≠ v → w u = g (z u)) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq2 V I C _ _ _ _ _ _ k z G hcfg hIq hCq w
    by_cases hq3 : 3 ≤ q
    · have hk2 := hcfg.hk
      let S := Finset.univ.filter (fun i : I => (Finset.univ.filter (fun v => z v = i)).card = k)
      let B := Finset.univ.filter (fun i : I => k < (Finset.univ.filter (fun v => z v = i)).card)
      have hSdisj : Disjoint S B := by
        rw [Finset.disjoint_left]; intro i hS hB
        simp only [S, B, Finset.mem_filter, Finset.mem_univ, true_and] at hS hB; omega
      have hSunion : S ∪ B = Finset.univ := by
        ext i; simp only [S, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := hcfg.size_ge i; omega
      by_cases hmono_S : ∃ i0 ∈ S, ∃ c0 : C, ∀ v : V, z v = i0 → w v = c0
      · rcases hmono_S with ⟨i0, hi0S, c0, hmono⟩
        have hi0 : (Finset.univ.filter (fun v => z v = i0)).card = k := (Finset.mem_filter.mp hi0S).2
        let Vi0 := Finset.univ.filter (fun v => z v = i0)
        let Vni0 := Finset.univ.filter (fun v => z v ≠ i0)
        let Vc0 := Vni0.filter (fun v => w v = c0)
        have hdisj : Disjoint Vi0 Vni0 := by
          rw [Finset.disjoint_left]; intro v h1 h2
          simp only [Vi0, Vni0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact h2 h1
        have hunion : Vi0 ∪ Vni0 = Finset.univ := by
          ext v; simp only [Vi0, Vni0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Classical.em _
        have hpair_eq : pairCost G w Vi0 Vni0 = k * Vc0.card := by
          have hsub_eq : (Vi0 ×ˢ Vni0).filter (fun uv => G.Adj uv.1 uv.2 ∧ w uv.1 = w uv.2) = Vi0 ×ˢ Vc0 := by
            ext uv
            simp only [Finset.mem_filter, Finset.mem_product, Vi0, Vni0, Vc0, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨hu1, hv1⟩, _, heq⟩
              exact ⟨hu1, hv1, heq.symm.trans (hmono uv.1 hu1)⟩
            · rintro ⟨hu1, hv1, hwc⟩
              refine ⟨⟨hu1, hv1⟩, ?_, (hmono uv.1 hu1).trans hwc.symm⟩
              exact hcfg.complete_if_small i0 (z uv.2) (Ne.symm hv1) (fun h => by omega) _ _ hu1 rfl
          rw [pairCost, hsub_eq, Finset.card_product]
          exact congrArg (· * Vc0.card) hi0
        have hcost_eq : halfCost G w Finset.univ = k * Vc0.card + halfCost G w Vni0 := by
          calc halfCost G w Finset.univ
              = halfCost G w (Vi0 ∪ Vni0) := by rw [hunion]
            _ = halfCost G w Vi0 + pairCost G w Vi0 Vni0 + halfCost G w Vni0 := halfCost_union G w hdisj
            _ = k * Vc0.card + halfCost G w Vni0 := by rw [halfCost_class_eq_zero hcfg w i0, zero_add, hpair_eq]
        let V' := {v : V // z v ≠ i0}
        let I' := {i : I // i ≠ i0}
        let C' := {c : C // c ≠ c0}
        let z' : V' → I' := fun x => ⟨z x.1, x.2⟩
        let G' : SimpleGraph V' := SimpleGraph.comap Subtype.val G
        have hI'_card : Fintype.card I' = q - 1 := by
          change Fintype.card {i : I // i ≠ i0} = q - 1
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hIq]
        have hC'_card : Fintype.card C' = q - 1 := by
          change Fintype.card {c : C // c ≠ c0} = q - 1
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hCq]
        have hcfg' := goodCfg_restrict hcfg (hIq ▸ hq3) i0
        by_cases hVc0_2 : 2 ≤ Vc0.card
        · have hge_k1 : k + 1 ≤ halfCost G w Finset.univ := by nlinarith only [hk2, hVc0_2, hcost_eq]
          exact ⟨fun _ => by omega, fun _ h => by omega⟩
        · by_cases hVc0_1 : Vc0.card = 1
          · have hcost1 : halfCost G w Finset.univ = k + halfCost G w Vni0 := by
              rw [hVc0_1, mul_one] at hcost_eq
              exact hcost_eq
            refine ⟨fun _ => by omega, fun hk3 hk_eq => ?_⟩
            have hrem_zero : halfCost G w Vni0 = 0 := by omega
            rcases Finset.card_eq_one.mp hVc0_1 with ⟨v0, hv0_eq⟩
            have hv0_mem : v0 ∈ Vc0 := hv0_eq ▸ Finset.mem_singleton_self v0
            have hv0_ne : z v0 ≠ i0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv0_mem).1).2
            have hwv0 : w v0 = c0 := (Finset.mem_filter.mp hv0_mem).2
            have hv0_uniq : ∀ u : V, z u ≠ i0 → w u = c0 → u = v0 := by
              intro u hzu hwu
              have hum : u ∈ Vc0 := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu⟩, hwu⟩
              rw [hv0_eq, Finset.mem_singleton] at hum
              exact hum
            have hC'_pos : 0 < (Finset.univ.erase c0).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, hCq]; omega
            rcases Finset.card_pos.mp hC'_pos with ⟨c1, hc1⟩
            have hc1_ne : c1 ≠ c0 := (Finset.mem_erase.mp hc1).1
            let w' : V' → C' := fun x => if h : w x.1 = c0 then ⟨c1, hc1_ne⟩ else ⟨w x.1, h⟩
            let v0' : V' := ⟨v0, hv0_ne⟩
            have hw'_eq : ∀ x : V', x ≠ v0' → (w' x).1 = w x.1 := by
              intro x hx
              have hne_c0 : w x.1 ≠ c0 := fun heq => hx (Subtype.ext (hv0_uniq x.1 x.2 heq))
              dsimp only [w']; split_ifs with h
              · exact absurd h hne_c0
              · rfl
            have hzero' : halfCost G' w' (Finset.univ.erase v0') = 0 := by
              have h2 := two_mul_halfCost G' w' (Finset.univ.erase v0')
              have hpair0 : pairCost G' w' (Finset.univ.erase v0') (Finset.univ.erase v0') = 0 := by
                have hle : pairCost G' w' (Finset.univ.erase v0') (Finset.univ.erase v0') ≤
                    pairCost G w Vni0 Vni0 := by
                  dsimp only [pairCost]
                  refine Finset.card_le_card_of_injOn (fun xy => (xy.1.1, xy.2.1)) ?_ ?_
                  · intro xy hxy
                    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
                      Finset.mem_univ, and_true] at hxy
                    have h1 := hw'_eq xy.1 hxy.1.1
                    have h2 := hw'_eq xy.2 hxy.1.2
                    have hw_eq : w xy.1.1 = w xy.2.1 := by rw [← h1, ← h2, hxy.2.2]
                    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Vni0, Finset.mem_univ, true_and]
                    exact ⟨⟨xy.1.2, xy.2.2⟩, hxy.2.1, hw_eq⟩
                  · intro xy1 _ xy2 _ h
                    ext <;> first | exact congrArg Prod.fst h | exact congrArg Prod.snd h
                have hzero2 := two_mul_halfCost G w Vni0
                rw [hrem_zero, mul_zero] at hzero2
                omega
              omega
            rcases good_proper_del_one hk3 (hI'_card.trans hC'_card.symm) (by omega)
                hcfg'.adj_ne hcfg'.size_ge hcfg'.at_most_two_big
                hcfg'.complete_if_small hcfg'.circ_if_both_big w' v0' hzero'
                with ⟨g', hg'⟩
            let g := extendEquiv i0 c0 g'
            refine ⟨g, v0, ?_, ?_⟩
            · intro heq
              rw [hwv0, extendEquiv_of_ne i0 c0 g' hv0_ne] at heq
              exact (g' ⟨z v0, hv0_ne⟩).2 heq.symm
            · intro u hu
              by_cases hzu : z u = i0
              · rw [hzu, extendEquiv_self, hmono u hzu]
              · have hu' : (⟨u, hzu⟩ : V') ≠ v0' := fun h => hu (congrArg Subtype.val h)
                have h1 := congrArg Subtype.val (hg' ⟨u, hzu⟩ hu')
                rw [hw'_eq ⟨u, hzu⟩ hu'] at h1
                rw [extendEquiv_of_ne i0 c0 g' hzu]
                exact h1
          · have hVc0_0 : Vc0.card = 0 := by omega
            have hVc0_empty : ∀ v : V, z v ≠ i0 → w v ≠ c0 := by
              intro v hzv hwc
              have hv_mem : v ∈ Vc0 := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv⟩, hwc⟩
              rw [Finset.card_eq_zero.mp hVc0_0] at hv_mem
              exact Finset.notMem_empty _ hv_mem
            let w' : V' → C' := fun x => ⟨w x.1, hVc0_empty x.1 x.2⟩
            have hhalf_eq : halfCost G' w' Finset.univ = halfCost G w Finset.univ := by
              have hpair_bi : pairCost G' w' Finset.univ Finset.univ = pairCost G w Vni0 Vni0 := by
                dsimp only [pairCost]
                refine Finset.card_bij (fun xy _ => (xy.1.1, xy.2.1)) ?_ ?_ ?_
                · intro xy hxy
                  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hxy
                  simp only [Finset.mem_filter, Finset.mem_product, Vni0, Finset.mem_univ, true_and]
                  exact ⟨⟨xy.1.2, xy.2.2⟩, hxy.1, congrArg Subtype.val hxy.2⟩
                · intro xy1 _ xy2 _ h
                  ext <;> first | exact congrArg Prod.fst h | exact congrArg Prod.snd h
                · intro uv huv
                  simp only [Finset.mem_filter, Finset.mem_product, Vni0, Finset.mem_univ, true_and] at huv
                  exact ⟨(⟨uv.1, huv.1.1⟩, ⟨uv.2, huv.1.2⟩),
                    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                      huv.2.1, Subtype.ext huv.2.2⟩, rfl⟩
              have h1 := two_mul_halfCost G' w' Finset.univ
              have h2 := two_mul_halfCost G w Vni0
              rw [hpair_bi] at h1
              rw [hVc0_0, mul_zero, zero_add] at hcost_eq
              omega
            rcases ih (q - 1) (by omega) (by omega) hcfg' hI'_card hC'_card w' with ⟨ih1, ih2⟩
            constructor
            · intro hnot
              rw [← hhalf_eq]
              apply ih1
              rintro ⟨g', hg'⟩
              apply hnot
              refine ⟨extendEquiv i0 c0 g', fun v => ?_⟩
              by_cases hzv : z v = i0
              · rw [hzv, extendEquiv_self, hmono v hzv]
              · have := congrArg Subtype.val (hg' ⟨v, hzv⟩)
                rw [extendEquiv_of_ne i0 c0 g' hzv]
                exact this
            · intro hk3 hk_eq
              rw [← hhalf_eq] at hk_eq
              rcases ih2 hk3 hk_eq with ⟨g', v', hv'ne, hu'eq⟩
              refine ⟨extendEquiv i0 c0 g', v'.1, ?_, ?_⟩
              · intro heq
                apply hv'ne
                apply Subtype.ext
                rw [extendEquiv_of_ne i0 c0 g' v'.2] at heq
                exact heq
              · intro u hu
                by_cases hzu : z u = i0
                · rw [hzu, extendEquiv_self, hmono u hzu]
                · have hu' : (⟨u, hzu⟩ : V') ≠ v' := fun h => hu (congrArg Subtype.val h)
                  have := congrArg Subtype.val (hu'eq ⟨u, hzu⟩ hu')
                  rw [extendEquiv_of_ne i0 c0 g' hzu]
                  exact this
      · push Not at hmono_S
        have hS_pos : S.card + B.card = Fintype.card I := by
          rw [← Finset.card_union_of_disjoint hSdisj, hSunion, Finset.card_univ]
        have hB_le2 := hcfg.at_most_two_big
        have hS_ge1 : 1 ≤ S.card := by change B.card ≤ 2 at hB_le2; omega
        by_cases hS1 : S.card = 1
        · rcases Finset.card_eq_one.mp hS1 with ⟨i0, hi0_eq⟩
          have hi0S : i0 ∈ S := hi0_eq ▸ Finset.mem_singleton_self i0
          have hi0_sz : (Finset.univ.filter (fun v => z v = i0)).card = k := (Finset.mem_filter.mp hi0S).2
          have hgt := good_S1_split hcfg (hIq.trans hCq.symm) (hIq ▸ hq3) w i0 hi0_sz (hmono_S i0 hi0S) hS1
          exact ⟨fun _ => by omega, fun _ h => by omega⟩
        · have hS2 : 2 ≤ S.card := by omega
          rcases good_S_split_ge2 hcfg (hIq.trans hCq.symm) (hIq ▸ hq3) w hS2
              (fun i hi => hmono_S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)) with ⟨hge, hne⟩
          exact ⟨fun _ => hge, fun hk3 heq => absurd heq (hne hk3)⟩
    · have hIq2 : Fintype.card I = 2 := by omega
      have hCq2 : Fintype.card C = 2 := by omega
      exact good_q2 hcfg hIq2 (hIq2.trans hCq2.symm) w

lemma good_cfg_main {V I C : Type*} [Fintype V] [Fintype I] [Fintype C]
    [DecidableEq V] [DecidableEq I] [DecidableEq C]
    {k : ℕ} {z : V → I} {G : SimpleGraph V}
    (hcfg : GoodCfg k z G) (hcard_eq : Fintype.card I = Fintype.card C) (w : V → C) :
    (¬ (∃ g : I ≃ C, ∀ v : V, w v = g (z v)) → k ≤ halfCost G w Finset.univ) ∧
    (3 ≤ k → halfCost G w Finset.univ = k →
      ∃ (g : I ≃ C) (v : V), w v ≠ g (z v) ∧ ∀ u : V, u ≠ v → w u = g (z u)) :=
  good_cfg_main_aux (Fintype.card I) hcfg.hq hcfg rfl hcard_eq.symm w

end GoodConfig

section Construction

open Classical

def finRevEquiv (r : ℕ) : Equiv.Perm (Fin r) where
  toFun x := ⟨r - 1 - x.val, by omega⟩
  invFun x := ⟨r - 1 - x.val, by omega⟩
  left_inv x := Fin.ext (by dsimp only; omega)
  right_inv x := Fin.ext (by dsimp only; omega)

def clsCard {n q : ℕ} (z : Fin n → Fin q) (i : Fin q) : ℕ :=
  (Finset.univ.filter (fun v : Fin n => z v = i)).card

def clsPos {n q : ℕ} (z : Fin n → Fin q) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun u : Fin n => z u = z v ∧ u < v)).card

lemma clsPos_lt {n q : ℕ} (z : Fin n → Fin q) (v : Fin n) :
    clsPos z v < clsCard z (z v) := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.1
  · intro heq
    have hv : v ∈ Finset.univ.filter (fun u : Fin n => z u = z v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [← heq] at hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact lt_irrefl v hv

lemma clsPos_lt_of_lt {n q : ℕ} (z : Fin n → Fin q) {u v : Fin n}
    (hz : z u = z v) (huv : u < v) : clsPos z u < clsPos z v := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1.trans hz, lt_trans hx.2 huv⟩
  · intro heq
    have hu : u ∈ Finset.univ.filter (fun x : Fin n => z x = z v ∧ x < v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, huv⟩
    rw [← heq] at hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact lt_irrefl u hu

noncomputable def clsEquiv {n q : ℕ} (z : Fin n → Fin q) (i : Fin q) :
    {v : Fin n // z v = i} ≃ Fin (clsCard z i) :=
  Equiv.ofBijective
    (fun v => ⟨clsPos z v.1, Nat.lt_of_lt_of_eq (clsPos_lt z v.1) (congrArg (clsCard z) v.2)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨
      fun u v heq => by
        have hval : clsPos z u.1 = clsPos z v.1 := congrArg Fin.val heq
        have hz : z u.1 = z v.1 := u.2.trans v.2.symm
        rcases lt_trichotomy u.1 v.1 with hlt | he | hgt
        · exact absurd hval (ne_of_lt (clsPos_lt_of_lt z hz hlt))
        · exact Subtype.ext he
        · exact absurd hval.symm (ne_of_lt (clsPos_lt_of_lt z hz.symm hgt)),
      by rw [Fintype.card_fin, Fintype.card_subtype]; rfl⟩)

def buildAdj {n q : ℕ} (k : ℕ) (z : Fin n → Fin q) (u v : Fin n) : Prop :=
  z u ≠ z v ∧
  if k < clsCard z (z u) ∧ k < clsCard z (z v) then
    if clsCard z (z v) < clsCard z (z u) ∨
        (clsCard z (z v) = clsCard z (z u) ∧ z v < z u) then
      circAdj (clsCard z (z v)) k (clsPos z u) (clsPos z v)
    else
      circAdj (clsCard z (z u)) k (clsPos z v) (clsPos z u)
  else True

lemma buildAdj_symm {n q : ℕ} (k : ℕ) (z : Fin n → Fin q) {u v : Fin n}
    (h : buildAdj k z u v) : buildAdj k z v u := by
  refine ⟨h.1.symm, ?_⟩
  have h2 := h.2
  by_cases hbig : k < clsCard z (z u) ∧ k < clsCard z (z v)
  · have hbig' : k < clsCard z (z v) ∧ k < clsCard z (z u) := ⟨hbig.2, hbig.1⟩
    by_cases hord : clsCard z (z v) < clsCard z (z u) ∨
        (clsCard z (z v) = clsCard z (z u) ∧ z v < z u)
    · have hord' : ¬ (clsCard z (z u) < clsCard z (z v) ∨
          (clsCard z (z u) = clsCard z (z v) ∧ z u < z v)) := by
        rintro (hlt | ⟨heq, hlt⟩)
        · rcases hord with h1 | ⟨h1, _⟩ <;> omega
        · rcases hord with h1 | ⟨_, h2'⟩
          · omega
          · exact lt_asymm h2' hlt
      split_ifs at h2 ⊢
      exact h2
    · have hord' : clsCard z (z u) < clsCard z (z v) ∨
          (clsCard z (z u) = clsCard z (z v) ∧ z u < z v) := by
        rcases lt_trichotomy (clsCard z (z u)) (clsCard z (z v)) with h1 | h1 | h1
        · exact Or.inl h1
        · rcases lt_trichotomy (z u) (z v) with h2' | h2' | h2'
          · exact Or.inr ⟨h1, h2'⟩
          · exact absurd h2' h.1
          · exact absurd (Or.inr ⟨h1.symm, h2'⟩) hord
        · exact absurd (Or.inl h1) hord
      split_ifs at h2 ⊢
      exact h2
  · have hbig' : ¬ (k < clsCard z (z v) ∧ k < clsCard z (z u)) := fun ⟨a, b⟩ => hbig ⟨b, a⟩
    split_ifs at h2 ⊢

def buildGraph {n q : ℕ} (k : ℕ) (z : Fin n → Fin q) : SimpleGraph (Fin n) where
  Adj := buildAdj k z
  symm := ⟨fun _ _ h => buildAdj_symm k z h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma buildGraph_goodCfg {n q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (z : Fin n → Fin q)
    (ha : ∀ i : Fin q, k ≤ clsCard z i)
    (hbig2 : (Finset.univ.filter (fun i : Fin q => k < clsCard z i)).card ≤ 2) :
    GoodCfg k z (buildGraph k z) := by
  refine ⟨hk, by rw [Fintype.card_fin]; exact hq, ?_, ha, hbig2, ?_, ?_⟩
  · intro u v hadj; exact hadj.1
  · intro i j hij hnot u v hzu hzv
    refine ⟨hzu ▸ hzv ▸ hij, ?_⟩
    rw [hzu, hzv]
    split_ifs with h
    · exact absurd h hnot
    · trivial
  · intro i j hij hi hj hle
    have hk_ij : k < clsCard z i ∧ k < clsCard z j := ⟨hi, hj⟩
    by_cases hord : clsCard z j < clsCard z i ∨ (clsCard z j = clsCard z i ∧ j < i)
    · refine ⟨clsEquiv z i, clsEquiv z j, ?_⟩
      intro u v
      have hu := u.2; have hv := v.2
      change buildAdj k z u.1 v.1 ↔ circAdj (clsCard z j) k (clsEquiv z i u).val (clsEquiv z j v).val
      dsimp only [buildAdj]
      rw [hu, hv]
      split_ifs
      exact ⟨fun h => h.2, fun h => ⟨hij, h⟩⟩
    · have heq_ij : clsCard z j = clsCard z i := by
        by_contra hne
        exact hord (Or.inl (lt_of_le_of_ne hle hne))
      have hki : k ≤ clsCard z i := by omega
      refine ⟨(clsEquiv z i).trans (finRevEquiv (clsCard z i)),
              (clsEquiv z j).trans (finRevEquiv (clsCard z j)), ?_⟩
      intro u v
      have hu := u.2; have hv := v.2
      change buildAdj k z u.1 v.1 ↔
        circAdj (clsCard z j) k
          ((finRevEquiv (clsCard z i) (clsEquiv z i u)).val)
          ((finRevEquiv (clsCard z j) (clsEquiv z j v)).val)
      dsimp only [buildAdj]
      rw [hu, hv]
      have h1 : (finRevEquiv (clsCard z i) (clsEquiv z i u)).val = clsCard z j - 1 - clsPos z u.1 := by
        dsimp only [finRevEquiv, Equiv.coe_fn_mk, clsEquiv, Equiv.ofBijective_apply]
        rw [heq_ij]
      have h2 : (finRevEquiv (clsCard z j) (clsEquiv z j v)).val = clsCard z j - 1 - clsPos z v.1 := rfl
      rw [h1, h2]
      have hlt_u : clsPos z u.1 < clsCard z j :=
        Nat.lt_of_lt_of_eq (clsPos_lt z u.1) ((congrArg (clsCard z) hu).trans heq_ij.symm)
      have hlt_v : clsPos z v.1 < clsCard z j :=
        Nat.lt_of_lt_of_eq (clsPos_lt z v.1) (congrArg (clsCard z) hv)
      have hkj : k ≤ clsCard z j := by omega
      have hcirc_rev := circAdj_rev (r := clsCard z j) (k := k) hkj hlt_v hlt_u
      split_ifs
      rw [← heq_ij]
      exact ⟨fun h => hcirc_rev.mp h.2, fun h => ⟨hij, hcirc_rev.mpr h⟩⟩

lemma block_edge_card_ordered {n q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (z : Fin n → Fin q)
    (ha : ∀ i : Fin q, k ≤ clsCard z i)
    (hbig2 : (Finset.univ.filter (fun i : Fin q => k < clsCard z i)).card ≤ 2)
    {i j : Fin q} (hij : i ≠ j) (hle : clsCard z j ≤ clsCard z i) :
    (((Finset.univ.filter (fun v => z v = i)) ×ˢ (Finset.univ.filter (fun v => z v = j))).filter
      (fun uv => (buildGraph k z).Adj uv.1 uv.2)).card = k * max (clsCard z i) (clsCard z j) := by
  have hcfg := buildGraph_goodCfg hq hk z ha hbig2
  let Vi := Finset.univ.filter (fun v => z v = i)
  let Vj := Finset.univ.filter (fun v => z v = j)
  by_cases hj_big : k < clsCard z j
  · have hi_big : k < clsCard z i := lt_of_lt_of_le hj_big hle
    rcases hcfg.circ_if_both_big i j hij hi_big hj_big hle with ⟨eA, eB, he⟩
    change ∀ (u : {v // z v = i}) (v : {v // z v = j}),
      (buildGraph k z).Adj u.1 v.1 ↔ circAdj (clsCard z j) k (eA u).val (eB v).val at he
    have hbij : ((Vi ×ˢ Vj).filter (fun uv => (buildGraph k z).Adj uv.1 uv.2)).card =
        ((Finset.univ : Finset (Fin (clsCard z i) × Fin (clsCard z j))).filter
          (fun xy => circAdj (clsCard z j) k xy.1.val xy.2.val)).card := by
      refine Finset.card_bij
        (fun uv huv =>
          (eA ⟨uv.1, (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1).2⟩,
           eB ⟨uv.2, (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).2).2⟩))
        ?_ ?_ ?_
      · intro uv huv
        simp only [Finset.mem_filter, Finset.mem_product, Vi, Vj, Finset.mem_univ, true_and] at huv ⊢
        exact (he ⟨uv.1, huv.1.1⟩ ⟨uv.2, huv.1.2⟩).mp huv.2
      · intro uv1 _ uv2 _ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        exact Prod.ext (congrArg Subtype.val (eA.injective h1)) (congrArg Subtype.val (eB.injective h2))
      · intro xy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
        refine ⟨((eA.symm xy.1).1, (eB.symm xy.2).1), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Vi, Vj, Finset.mem_univ, true_and]
          refine ⟨⟨(eA.symm xy.1).2, (eB.symm xy.2).2⟩, (he _ _).mpr ?_⟩
          have h1 : (eA (eA.symm xy.1)).val = xy.1.val := congrArg Fin.val (eA.apply_symm_apply xy.1)
          have h2 : (eB (eB.symm xy.2)).val = xy.2.val := congrArg Fin.val (eB.apply_symm_apply xy.2)
          rw [h1, h2]
          exact hxy
        · exact Prod.ext (eA.apply_symm_apply xy.1) (eB.apply_symm_apply xy.2)
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
    have hsum : (Finset.univ : Finset (Fin (clsCard z i))).sum
        (fun x => (Finset.univ : Finset (Fin (clsCard z j))).sum
          (fun y => if circAdj (clsCard z j) k x.val y.val then 1 else 0)) = clsCard z i * k := by
      calc _ = (Finset.univ : Finset (Fin (clsCard z i))).sum
                (fun x => ((Finset.univ : Finset (Fin (clsCard z j))).filter
                  (fun y => circAdj (clsCard z j) k x.val y.val)).card) := by
                refine Finset.sum_congr rfl (fun x _ => ?_)
                exact (Finset.card_filter _ _).symm
        _ = (Finset.univ : Finset (Fin (clsCard z i))).sum (fun _ => k) := by
                refine Finset.sum_congr rfl (fun x _ => ?_)
                exact circNbrs_card (by omega) (by omega) x.val
        _ = clsCard z i * k := by simp [Finset.card_univ]
    rw [hsum, max_eq_left hle, mul_comm]
  · have hj_eq : clsCard z j = k := by have := ha j; omega
    have hnot : ¬ (k < clsCard z i ∧ k < clsCard z j) := fun ⟨_, h⟩ => hj_big h
    have hall : (Vi ×ˢ Vj).filter (fun uv => (buildGraph k z).Adj uv.1 uv.2) = Vi ×ˢ Vj := by
      ext uv
      simp only [Finset.mem_filter, Finset.mem_product, Vi, Vj, Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, hcfg.complete_if_small i j hij hnot uv.1 uv.2 h.1 h.2⟩⟩
    rw [hall, Finset.card_product]
    change clsCard z i * clsCard z j = k * max (clsCard z i) (clsCard z j)
    rw [max_eq_left hle, hj_eq, mul_comm]

lemma block_edge_card {n q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (z : Fin n → Fin q)
    (ha : ∀ i : Fin q, k ≤ clsCard z i)
    (hbig2 : (Finset.univ.filter (fun i : Fin q => k < clsCard z i)).card ≤ 2)
    (i j : Fin q) :
    (((Finset.univ.filter (fun v => z v = i)) ×ˢ (Finset.univ.filter (fun v => z v = j))).filter
      (fun uv => (buildGraph k z).Adj uv.1 uv.2)).card =
    if i = j then 0 else k * max (clsCard z i) (clsCard z j) := by
  split_ifs with hij
  · subst hij
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro uv huv hadj
    rw [Finset.mem_product] at huv
    exact hadj.1 ((Finset.mem_filter.mp huv.1).2.trans (Finset.mem_filter.mp huv.2).2.symm)
  · by_cases hle : clsCard z j ≤ clsCard z i
    · exact block_edge_card_ordered hq hk z ha hbig2 hij hle
    · have hle' : clsCard z i ≤ clsCard z j := by omega
      have hswap :
          (((Finset.univ.filter (fun v => z v = i)) ×ˢ (Finset.univ.filter (fun v => z v = j))).filter
            (fun uv => (buildGraph k z).Adj uv.1 uv.2)).card =
          (((Finset.univ.filter (fun v => z v = j)) ×ˢ (Finset.univ.filter (fun v => z v = i))).filter
            (fun uv => (buildGraph k z).Adj uv.1 uv.2)).card := by
        refine Finset.card_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_
        · intro uv huv
          simp only [Finset.mem_filter, Finset.mem_product] at huv ⊢
          exact ⟨⟨huv.1.2, huv.1.1⟩, huv.2.symm⟩
        · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro uv huv
          rw [Finset.mem_filter, Finset.mem_product] at huv
          exact ⟨(uv.2, uv.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huv.1.2, huv.1.1⟩, huv.2.symm⟩, rfl⟩
      rw [hswap, block_edge_card_ordered hq hk z ha hbig2 (Ne.symm hij) hle', max_comm]

lemma buildGraph_edgeFinset_card {n q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (z : Fin n → Fin q)
    (ha : ∀ i : Fin q, k ≤ clsCard z i)
    (hbig2 : (Finset.univ.filter (fun i : Fin q => k < clsCard z i)).card ≤ 2) :
    (buildGraph k z).edgeFinset.card =
    k * (Finset.univ : Finset (Fin q × Fin q)).sum (fun ij =>
      if ij.1 < ij.2 then max (clsCard z ij.1) (clsCard z ij.2) else 0) := by
  have h2G := two_mul_edgeFinset_card (buildGraph k z)
  have hpart : (Finset.univ.filter (fun uv : Fin n × Fin n => (buildGraph k z).Adj uv.1 uv.2)).card =
      (Finset.univ : Finset (Fin q × Fin q)).sum (fun ij =>
        (((Finset.univ.filter (fun v => z v = ij.1)) ×ˢ (Finset.univ.filter (fun v => z v = ij.2))).filter
          (fun uv => (buildGraph k z).Adj uv.1 uv.2)).card) := by
    rw [← Finset.card_biUnion]
    · congr 1; ext uv
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · intro hadj; exact ⟨(z uv.1, z uv.2), ⟨rfl, rfl⟩, hadj⟩
      · rintro ⟨_, _, hadj⟩; exact hadj
    · intro p _ r _ hpr
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro uv h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
      exact hpr (Prod.ext (h1.1.1.symm.trans h2.1.1) (h1.1.2.symm.trans h2.1.2))
  have hblocks : (Finset.univ : Finset (Fin q × Fin q)).sum (fun ij =>
      (((Finset.univ.filter (fun v => z v = ij.1)) ×ˢ (Finset.univ.filter (fun v => z v = ij.2))).filter
        (fun uv => (buildGraph k z).Adj uv.1 uv.2)).card) =
      k * (Finset.univ : Finset (Fin q × Fin q)).sum (fun ij =>
        if ij.1 = ij.2 then 0 else max (clsCard z ij.1) (clsCard z ij.2)) := by
    calc _ = (Finset.univ : Finset (Fin q × Fin q)).sum (fun ij =>
              k * (if ij.1 = ij.2 then 0 else max (clsCard z ij.1) (clsCard z ij.2))) := by
            refine Finset.sum_congr rfl (fun ij _ => ?_)
            rw [block_edge_card hq hk z ha hbig2 ij.1 ij.2]
            split_ifs <;> simp
      _ = _ := (Finset.mul_sum _ _ _).symm
  have h2sum := two_mul_ordered_sum (fun i j : Fin q => max (clsCard z i) (clsCard z j))
    (fun i j => max_comm _ _)
  have hif : (Finset.univ : Finset (Fin q × Fin q)).sum (fun ij =>
        if ij.1 = ij.2 then 0 else max (clsCard z ij.1) (clsCard z ij.2)) =
      (Finset.univ : Finset (Fin q × Fin q)).sum (fun ij =>
        if ij.1 ≠ ij.2 then max (clsCard z ij.1) (clsCard z ij.2) else 0) :=
    Finset.sum_congr rfl (fun ij _ => by split_ifs <;> simp_all)
  rw [hpart, hblocks, hif, ← h2sum, ← mul_assoc, mul_comm k 2, mul_assoc] at h2G
  omega

lemma buildGraph_exists_cost_k {n q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (z : Fin n → Fin q)
    (ha : ∀ i : Fin q, k ≤ clsCard z i)
    (hbig2 : (Finset.univ.filter (fun i : Fin q => k < clsCard z i)).card ≤ 2) :
    ∃ (w : Fin n → Fin q),
      (¬ ∃ g : Equiv.Perm (Fin q), ∀ v, w v = g (z v)) ∧
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun uv =>
        uv.1 < uv.2 ∧ (buildGraph k z).Adj uv.1 uv.2 ∧ w uv.1 = w uv.2)).card = k := by
  have hcfg := buildGraph_goodCfg hq hk z ha hbig2
  let B := Finset.univ.filter (fun i : Fin q => k < clsCard z i)
  have hex : ∃ i0 j0 : Fin q, i0 ≠ j0 ∧
      (∀ v : Fin n, z v = i0 →
        ((Finset.univ.filter (fun u => z u = j0 ∧ (buildGraph k z).Adj v u)).card = k)) := by
    by_cases hB2 : B.card = 2
    · rcases Finset.card_eq_two.mp hB2 with ⟨b1, b2, hbne, hBeq⟩
      have hb1m : b1 ∈ B := by rw [hBeq]; exact Finset.mem_insert_self _ _
      have hb2m : b2 ∈ B := by rw [hBeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hb1 : k < clsCard z b1 := (Finset.mem_filter.mp hb1m).2
      have hb2 : k < clsCard z b2 := (Finset.mem_filter.mp hb2m).2
      have hdeg_ord : ∀ a b : Fin q, a ≠ b → k < clsCard z a → k < clsCard z b → clsCard z b ≤ clsCard z a →
          ∀ v : Fin n, z v = a →
            (Finset.univ.filter (fun u => z u = b ∧ (buildGraph k z).Adj v u)).card = k := by
        intro a b hab hka hkb hle v hzv
        rcases hcfg.circ_if_both_big a b hab hka hkb hle with ⟨eA, eB, he⟩
        change ∀ (u : {v // z v = a}) (v : {v // z v = b}),
          (buildGraph k z).Adj u.1 v.1 ↔ circAdj (clsCard z b) k (eA u).val (eB v).val at he
        have hbij : (Finset.univ.filter (fun u => z u = b ∧ (buildGraph k z).Adj v u)).card =
            ((Finset.univ : Finset (Fin (clsCard z b))).filter
              (fun y => circAdj (clsCard z b) k (eA ⟨v, hzv⟩).val y.val)).card := by
          refine Finset.card_bij (fun u hu => eB ⟨u, (Finset.mem_filter.mp hu).2.1⟩) ?_ ?_ ?_
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he ⟨v, hzv⟩ ⟨u, hu.1⟩).mp hu.2⟩
          · intro u1 _ u2 _ heq; exact congrArg Subtype.val (eB.injective heq)
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine ⟨(eB.symm y).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eB.symm y).2, ?_⟩,
              eB.apply_symm_apply y⟩
            exact (he ⟨v, hzv⟩ (eB.symm y)).mpr (by
              have hby : (eB (eB.symm y)).val = y.val := congrArg Fin.val (eB.apply_symm_apply y)
              rw [hby]; exact hy)
        rw [hbij]
        exact circNbrs_card (by omega) (by omega) _
      by_cases hle : clsCard z b2 ≤ clsCard z b1
      · exact ⟨b1, b2, hbne, hdeg_ord b1 b2 hbne hb1 hb2 hle⟩
      · exact ⟨b2, b1, hbne.symm, hdeg_ord b2 b1 hbne.symm hb2 hb1 (by omega)⟩
    · have hB_lt : B.card < (Finset.univ : Finset (Fin q)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        have : B.card ≤ 2 := hbig2
        omega
      have hsdiff_ne : (Finset.univ \ B).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ]
        omega
      rcases hsdiff_ne with ⟨j0, hj0⟩
      rw [Finset.mem_sdiff] at hj0
      have hj0_eq : (Finset.univ.filter (fun u => z u = j0)).card = k := by
        have hnot := hj0.2
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        have haj0 := ha j0
        change k ≤ (Finset.univ.filter (fun u => z u = j0)).card at haj0
        change ¬ k < (Finset.univ.filter (fun u => z u = j0)).card at hnot
        omega
      have herase_ne : (Finset.univ.erase j0).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
        omega
      rcases herase_ne with ⟨i0, hi0⟩
      have hij : i0 ≠ j0 := (Finset.mem_erase.mp hi0).1
      refine ⟨i0, j0, hij, fun v hzv => ?_⟩
      have hall : Finset.univ.filter (fun u => z u = j0 ∧ (buildGraph k z).Adj v u) =
          Finset.univ.filter (fun u => z u = j0) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.1, fun hzu => ⟨hzu, hcfg.complete_if_small i0 j0 hij (fun h => by omega) v u hzv hzu⟩⟩
      rw [hall]
      exact hj0_eq
  rcases hex with ⟨i0, j0, hij, hdeg_i0⟩
  have hVi0_ge2 : 2 ≤ (Finset.univ.filter (fun v : Fin n => z v = i0)).card := by
    have hai0 := ha i0
    change k ≤ (Finset.univ.filter (fun v : Fin n => z v = i0)).card at hai0
    omega
  rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun v : Fin n => z v = i0)).card)
    with ⟨v0, hv0⟩
  have hzv0 : z v0 = i0 := (Finset.mem_filter.mp hv0).2
  have hv0_deg := hdeg_i0 v0 hzv0
  let w : Fin n → Fin q := fun u => if u = v0 then j0 else z u
  refine ⟨w, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have herase_pos : 0 < ((Finset.univ.filter (fun v : Fin n => z v = i0)).erase v0).card := by
      rw [Finset.card_erase_of_mem hv0]; omega
    rcases Finset.card_pos.mp herase_pos with ⟨u1, hu1⟩
    rw [Finset.mem_erase, Finset.mem_filter] at hu1
    have h1 := hg u1
    have h2 := hg v0
    dsimp only [w] at h1 h2
    split_ifs at h1 with heq1
    · exact absurd heq1 hu1.1
    · split_ifs at h2 with heq2
      · rw [hu1.2.2] at h1
        rw [hzv0, ← h1] at h2
        exact hij h2.symm
      · exact absurd rfl heq2
  · rw [← halfCost_fin_eq_cost]
    have h2 := two_mul_halfCost (buildGraph k z) w Finset.univ
    have hpair_eq : pairCost (buildGraph k z) w Finset.univ Finset.univ =
        2 * (Finset.univ.filter (fun u => z u = j0 ∧ (buildGraph k z).Adj v0 u)).card := by
      have hdisj : Disjoint ({v0} : Finset (Fin n)) (Finset.univ.erase v0) := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)
      have hunion : ({v0} : Finset (Fin n)) ∪ Finset.univ.erase v0 = Finset.univ := Finset.insert_erase (Finset.mem_univ v0)
      have hcalc : pairCost (buildGraph k z) w Finset.univ Finset.univ =
          pairCost (buildGraph k z) w {v0} (Finset.univ.erase v0) +
          pairCost (buildGraph k z) w (Finset.univ.erase v0) {v0} := by
        calc pairCost (buildGraph k z) w Finset.univ Finset.univ
            = pairCost (buildGraph k z) w ({v0} ∪ Finset.univ.erase v0) ({v0} ∪ Finset.univ.erase v0) := by rw [hunion]
          _ = pairCost (buildGraph k z) w {v0} {v0} + pairCost (buildGraph k z) w {v0} (Finset.univ.erase v0) +
              (pairCost (buildGraph k z) w (Finset.univ.erase v0) {v0} +
               pairCost (buildGraph k z) w (Finset.univ.erase v0) (Finset.univ.erase v0)) := by
              rw [pairCost_union_left _ _ hdisj, pairCost_union_right _ _ hdisj, pairCost_union_right _ _ hdisj]
          _ = pairCost (buildGraph k z) w {v0} (Finset.univ.erase v0) +
              pairCost (buildGraph k z) w (Finset.univ.erase v0) {v0} := by
              have h0a : pairCost (buildGraph k z) w {v0} {v0} = 0 := by
                rw [pairCost, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro uv huv hcond
                rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_singleton] at huv
                rw [huv.1, huv.2] at hcond
                exact (buildGraph k z).loopless.irrefl v0 hcond.1
              have h0b : pairCost (buildGraph k z) w (Finset.univ.erase v0) (Finset.univ.erase v0) = 0 := by
                rw [pairCost, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro uv huv hcond
                rw [Finset.mem_product, Finset.mem_erase, Finset.mem_erase] at huv
                have hneq : z uv.1 ≠ z uv.2 := hcond.1.1
                have hw_eq := hcond.2
                dsimp only [w] at hw_eq
                split_ifs at hw_eq with h1 h2 h2
                · exact huv.1.1 h1
                · exact huv.1.1 h1
                · exact huv.2.1 h2
                · exact hneq hw_eq
              omega
      have hcomm : pairCost (buildGraph k z) w (Finset.univ.erase v0) {v0} =
          pairCost (buildGraph k z) w {v0} (Finset.univ.erase v0) := pairCost_comm _ _ _ _
      have hside : pairCost (buildGraph k z) w {v0} (Finset.univ.erase v0) =
          (Finset.univ.filter (fun u => z u = j0 ∧ (buildGraph k z).Adj v0 u)).card := by
        rw [pairCost]
        refine Finset.card_bij (fun uv _ => uv.2) ?_ ?_ ?_
        · intro uv huv
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, true_and, and_true] at huv ⊢
          rcases huv with ⟨⟨rfl, hne⟩, hadj, heq⟩
          have hw1 : w uv.1 = j0 := by dsimp only [w]; simp
          have hw2 : w uv.2 = z uv.2 := by dsimp only [w]; simp [hne]
          rw [hw1, hw2] at heq
          exact ⟨heq.symm, hadj⟩
        · intro uv1 huv1 uv2 huv2 heq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at huv1 huv2
          exact Prod.ext (huv1.1.1.trans huv2.1.1.symm) heq
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hne : u ≠ v0 := fun h => (buildGraph k z).loopless.irrefl v0 (h ▸ hu.2)
          refine ⟨(v0, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self v0, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩⟩, hu.2, ?_⟩, rfl⟩
          have hw1 : w v0 = j0 := by dsimp only [w]; simp
          have hw2 : w u = z u := by dsimp only [w]; simp [hne]
          rw [hw1, hw2, hu.1]
      omega
    omega

lemma card_filter_eq {α : Type*} {s : Finset α} {p q : α → Prop}
    (dp : DecidablePred p) (dq : DecidablePred q) (hpq : ∀ x ∈ s, p x ↔ q x) :
    (@Finset.filter α p dp s).card = (@Finset.filter α q dq s).card := by
  congr 1; ext x; simp only [Finset.mem_filter]; exact and_congr_right (hpq x)

lemma edgeFinset_card_eq {V : Type*} (G : SimpleGraph V)
    (f1 f2 : Fintype G.edgeSet) :
    (@SimpleGraph.edgeFinset V G f1).card = (@SimpleGraph.edgeFinset V G f2).card := by
  congr 1; ext e; simp only [SimpleGraph.mem_edgeFinset]

end Construction

end PEqualNP.Outside.L_lib_3331

theorem PEqualNP.Outside.L_lib_3331 : (
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ (n q k : Nat), 2 ≤ q → 2 ≤ k →
  ∀ (z : Fin n → Fin q),
    let a := fun i : Fin q => (Finset.univ.filter (fun v : Fin n => z v = i)).card
    (∀ i, k ≤ a i) → (Finset.univ.filter (fun i : Fin q => k < a i)).card ≤ 2 →
    let price := k * (Finset.univ : Finset (Fin q × Fin q)).sum (fun ij =>
      if ij.1 < ij.2 then max (a ij.1) (a ij.2) else 0)
    let V := Fin n
    let C := Fin q
    let cost := fun (G : SimpleGraph V) (w : V → C) =>
      ((Finset.univ : Finset (V × V)).filter (fun uv =>
        uv.1 < uv.2 ∧ G.Adj uv.1 uv.2 ∧ w uv.1 = w uv.2)).card
    let planted := fun (w : V → C) => ∃ g : Equiv.Perm C, ∀ v, w v = g (z v)
    let stable := fun (G : SimpleGraph V) =>
      (∀ u v, G.Adj u v → z u ≠ z v) ∧ (∀ w, ¬ planted w → k ≤ cost G w)
    (∀ H : SimpleGraph V, stable H → price ≤ H.edgeFinset.card) ∧
    ∃ G : SimpleGraph V, stable G ∧ G.edgeFinset.card = price ∧
      (∃ w, ¬ planted w ∧ cost G w = k) ∧
      (3 ≤ k → ∀ w, cost G w = k → ∃ (g : Equiv.Perm C) (v : V),
        w v ≠ g (z v) ∧ ∀ u : V, u ≠ v → w u = g (z u))
  ) := by
  intro n q k hq hk z a ha hbig2 price V C cost planted stable
  have hcls_eq : ∀ i : Fin q, PEqualNP.Outside.L_lib_3331.clsCard z i = a i := fun i =>
    PEqualNP.Outside.L_lib_3331.card_filter_eq _ _ (fun _ _ => Iff.rfl)
  have ha' : ∀ i : Fin q, k ≤ PEqualNP.Outside.L_lib_3331.clsCard z i := by
    intro i; rw [hcls_eq i]; exact ha i
  have hbig2' : (Finset.univ.filter (fun i : Fin q => k < PEqualNP.Outside.L_lib_3331.clsCard z i)).card ≤ 2 := by
    refine le_trans (le_of_eq (PEqualNP.Outside.L_lib_3331.card_filter_eq _ _ (fun i _ => ?_))) hbig2
    rw [hcls_eq i]
  have hcfg := PEqualNP.Outside.L_lib_3331.buildGraph_goodCfg hq hk z ha' hbig2'
  refine ⟨?_, ?_⟩
  · intro H hH
    rcases hH with ⟨hH_prop, hH_stab⟩
    let _ : DecidableRel H.Adj := Classical.decRel H.Adj
    have ha_lb : ∀ i : Fin q, k ≤ (Finset.univ.filter (fun v : Fin n => z v = i)).card := fun i =>
      le_trans (ha i) (le_of_eq (PEqualNP.Outside.L_lib_3331.card_filter_eq _ _ (fun _ _ => Iff.rfl)))
    have hstab_lb : ∀ (w : Fin n → Fin q),
        ¬ (∃ g : Equiv.Perm (Fin q), ∀ v, w v = g (z v)) →
        k ≤ ((Finset.univ : Finset (Fin n × Fin n)).filter
          (fun uv => uv.1 < uv.2 ∧ H.Adj uv.1 uv.2 ∧ w uv.1 = w uv.2)).card := fun w hnot =>
      le_trans (hH_stab w hnot) (le_of_eq (PEqualNP.Outside.L_lib_3331.card_filter_eq _ _ (fun _ _ => Iff.rfl)))
    have hlb := PEqualNP.Outside.L_lib_3331.lower_bound n q k hk z ha_lb H hH_prop hstab_lb
    have hprice_eq : price = k * (Finset.univ : Finset (Fin q × Fin q)).sum (fun ij =>
        if ij.1 < ij.2 then max (Finset.univ.filter (fun v : Fin n => z v = ij.1)).card
          (Finset.univ.filter (fun v : Fin n => z v = ij.2)).card else 0) := by
      dsimp only [price, a]
      refine congrArg (k * ·) (Finset.sum_congr rfl (fun ij _ => ?_))
      split_ifs
      · congr 1 <;> exact PEqualNP.Outside.L_lib_3331.card_filter_eq _ _ (fun _ _ => Iff.rfl)
      · rfl
    rw [hprice_eq]
    exact le_trans hlb (le_of_eq (PEqualNP.Outside.L_lib_3331.edgeFinset_card_eq H _ _))
  · refine ⟨PEqualNP.Outside.L_lib_3331.buildGraph k z, ?_, ?_, ?_, ?_⟩
    · refine ⟨hcfg.adj_ne, fun w hnot => ?_⟩
      have hcost := PEqualNP.Outside.L_lib_3331.halfCost_fin_eq_cost (PEqualNP.Outside.L_lib_3331.buildGraph k z) w
      have hm := (PEqualNP.Outside.L_lib_3331.good_cfg_main hcfg rfl w).1 hnot
      refine le_trans hm (le_of_eq ?_)
      rw [hcost]
      exact PEqualNP.Outside.L_lib_3331.card_filter_eq _ _ (fun _ _ => Iff.rfl)
    · have hed := PEqualNP.Outside.L_lib_3331.buildGraph_edgeFinset_card hq hk z ha' hbig2'
      refine Eq.trans (PEqualNP.Outside.L_lib_3331.edgeFinset_card_eq _ _ _) (Eq.trans hed ?_)
      dsimp only [price]
      refine congrArg (k * ·) (Finset.sum_congr rfl (fun ij _ => ?_))
      split_ifs
      · rw [hcls_eq ij.1, hcls_eq ij.2]
      · rfl
    · rcases PEqualNP.Outside.L_lib_3331.buildGraph_exists_cost_k hq hk z ha' hbig2' with ⟨w, hnot, hcw⟩
      refine ⟨w, hnot, ?_⟩
      exact Eq.trans (PEqualNP.Outside.L_lib_3331.card_filter_eq _ _ (fun _ _ => Iff.rfl)) hcw
    · intro hk3 w hcw
      have hcost := PEqualNP.Outside.L_lib_3331.halfCost_fin_eq_cost (PEqualNP.Outside.L_lib_3331.buildGraph k z) w
      have hhalf : PEqualNP.Outside.L_lib_3331.halfCost (PEqualNP.Outside.L_lib_3331.buildGraph k z) w Finset.univ = k := by
        rw [hcost]
        exact Eq.trans (PEqualNP.Outside.L_lib_3331.card_filter_eq _ _ (fun _ _ => Iff.rfl)) hcw
      exact (PEqualNP.Outside.L_lib_3331.good_cfg_main hcfg rfl w).2 hk3 hhalf
