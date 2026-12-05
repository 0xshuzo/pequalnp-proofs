import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_24463_aux

open Finset

/-! ### Forward direction -/

def L3 (a : ZMod 3) : ℤ := (a.val : ℤ)

def H3 (a b : ZMod 3) : ℤ :=
  if a.val = 2 ∧ b.val = 0 then 1 else if a.val = 0 ∧ b.val = 2 then -1 else 0

lemma H3_anti : ∀ a b : ZMod 3, H3 b a = - H3 a b := by
  decide

lemma H3_step : ∀ a b : ZMod 3, a ≠ b →
    (L3 b - L3 a + 3 * H3 a b = 1 ∨ L3 b - L3 a + 3 * H3 a b = -1) := by
  decide

lemma telescope : ∀ (k : ℕ) (g : Fin (k + 1) → ℤ),
    ∑ i : Fin k, (g i.succ - g i.castSucc) = g (Fin.last k) - g 0 := by
  intro k
  induction k with
  | zero => intro g; simp
  | succ k ih =>
    intro g
    rw [Fin.sum_univ_castSucc]
    have := ih (fun j => g j.castSucc)
    simp only [Fin.castSucc_zero] at this
    simp only [Fin.succ_castSucc]
    rw [this, Fin.succ_last]
    ring

lemma pm1 : ∀ (k : ℕ) (f : Fin k → ℤ), (∀ i, f i = 1 ∨ f i = -1) →
    |∑ i, f i| ≤ k ∧ (2 : ℤ) ∣ k - ∑ i, f i := by
  intro k
  induction k with
  | zero => intro f _; simp
  | succ k ih =>
    intro f hf
    rw [Fin.sum_univ_succ]
    obtain ⟨h1, h2⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    generalize ∑ i : Fin k, f i.succ = S at h1 h2 ⊢
    rw [abs_le] at h1 ⊢
    push_cast
    rcases hf 0 with h0 | h0 <;> rw [h0] <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega

theorem fwd (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3)
    (hc : ∀ u v, adj u v = true → c u ≠ c v) :
    ∃ h : Fin n → Fin n → ℤ, (∀ u v, h v u = - h u v) ∧
      ∀ (k : ℕ) (p : Fin (k + 1) → Fin n), (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) →
        p 0 = p (Fin.last k) →
        (2 : ℤ) ∣ (k : ℤ) - ∑ i : Fin k, h (p i.castSucc) (p i.succ) ∧
        |3 * ∑ i : Fin k, h (p i.castSucc) (p i.succ)| ≤ (k : ℤ) := by
  refine ⟨fun u v => H3 (c u) (c v), fun u v => H3_anti _ _, ?_⟩
  intro k p hadj hcl
  have key : ∑ i : Fin k, (L3 (c (p i.succ)) - L3 (c (p i.castSucc))
      + 3 * H3 (c (p i.castSucc)) (c (p i.succ)))
      = 3 * ∑ i : Fin k, H3 (c (p i.castSucc)) (c (p i.succ)) := by
    rw [Finset.sum_add_distrib, telescope k (fun j => L3 (c (p j))), hcl, ← Finset.mul_sum]
    ring
  obtain ⟨h1, h2⟩ := pm1 k _ (fun i => H3_step _ _ (hc _ _ (hadj i)))
  rw [key] at h1 h2
  refine ⟨?_, h1⟩
  generalize ∑ i : Fin k, H3 (c (p i.castSucc)) (c (p i.succ)) = S at h1 h2 ⊢
  omega

/-! ### Backward direction -/

section back

variable {n : ℕ} (G : SimpleGraph (Fin n)) (h : Fin n → Fin n → ℤ)

def hs : ∀ {u v : Fin n}, G.Walk u v → ℤ
  | _, _, .nil => 0
  | _, _, .cons (u := a) (v := b) _ p => h a b + hs p

@[simp] lemma hs_nil {u : Fin n} : hs G h (SimpleGraph.Walk.nil : G.Walk u u) = 0 := rfl

@[simp] lemma hs_cons {u v w : Fin n} (ha : G.Adj u v) (p : G.Walk v w) :
    hs G h (SimpleGraph.Walk.cons ha p) = h u v + hs G h p := rfl

lemma hs_append {u v w : Fin n} (p : G.Walk u v) (q : G.Walk v w) :
    hs G h (p.append q) = hs G h p + hs G h q := by
  induction p with
  | nil => simp
  | cons ha p ih => simp [ih, add_assoc]

lemma hs_reverse (hanti : ∀ u v, h v u = - h u v) {u v : Fin n} (p : G.Walk u v) :
    hs G h p.reverse = - hs G h p := by
  induction p with
  | nil => simp
  | cons ha p ih =>
    rw [SimpleGraph.Walk.reverse_cons, hs_append, ih]
    simp only [hs_cons, hs_nil]
    rw [hanti]
    ring

lemma hs_eq_sum {u v : Fin n} (W : G.Walk u v) :
    hs G h W = ∑ i ∈ range W.length, h (W.getVert i) (W.getVert (i + 1)) := by
  induction W with
  | nil => simp
  | @cons a b c ha p ih =>
    rw [SimpleGraph.Walk.length_cons, Finset.sum_range_succ', hs_cons, ih]
    have e0 : ∀ i, (SimpleGraph.Walk.cons ha p).getVert (i + 1) = p.getVert i := fun i => rfl
    have e2 : (SimpleGraph.Walk.cons ha p).getVert 0 = a := rfl
    simp only [e0, e2, SimpleGraph.Walk.getVert_zero]
    ring

def wt {u v : Fin n} (W : G.Walk u v) : ℤ := (W.length : ℤ) - 3 * hs G h W

lemma wt_cons {u v w : Fin n} (ha : G.Adj u v) (p : G.Walk v w) :
    wt G h (SimpleGraph.Walk.cons ha p) = (1 - 3 * h u v) + wt G h p := by
  simp [wt]; ring

lemma wt_append {u v w : Fin n} (p : G.Walk u v) (q : G.Walk v w) :
    wt G h (p.append q) = wt G h p + wt G h q := by
  simp [wt, hs_append]; ring

lemma wt_reverse (hanti : ∀ u v, h v u = - h u v) {u v : Fin n} (p : G.Walk u v) :
    wt G h p.reverse = 2 * (p.length : ℤ) - wt G h p := by
  simp [wt, hs_reverse G h hanti]; ring

lemma closed_props (adj : Fin n → Fin n → Bool) (hG : ∀ u v, G.Adj u v → adj u v = true)
    (H : ∀ (k : ℕ) (p : Fin (k + 1) → Fin n), (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) →
        p 0 = p (Fin.last k) →
        (2 : ℤ) ∣ (k : ℤ) - ∑ i : Fin k, h (p i.castSucc) (p i.succ) ∧
        |3 * ∑ i : Fin k, h (p i.castSucc) (p i.succ)| ≤ (k : ℤ))
    {r : Fin n} (W : G.Walk r r) : 0 ≤ wt G h W ∧ (2 : ℤ) ∣ wt G h W := by
  have HH := H W.length (fun j => W.getVert j.val)
    (fun i => hG _ _ (by simpa using W.adj_getVert_succ i.isLt)) (by simp)
  have e : ∑ i : Fin W.length, h ((fun j : Fin (W.length + 1) => W.getVert j.val) i.castSucc)
      ((fun j : Fin (W.length + 1) => W.getVert j.val) i.succ) = hs G h W := by
    rw [hs_eq_sum, Finset.sum_range]
    simp
  rw [e] at HH
  obtain ⟨h1, h2⟩ := HH
  rw [abs_le] at h2
  unfold wt
  generalize hs G h W = S at h1 h2 ⊢
  constructor <;> omega

lemma bypass_le (hcl : ∀ (r : Fin n) (W : G.Walk r r), 0 ≤ wt G h W)
    {u v : Fin n} (W : G.Walk u v) : wt G h W.bypass ≤ wt G h W := by
  classical
  induction W with
  | nil => simp [SimpleGraph.Walk.bypass]
  | @cons a b c ha p ih =>
    have step : wt G h (SimpleGraph.Walk.cons ha p.bypass) ≤ wt G h (SimpleGraph.Walk.cons ha p) := by
      rw [wt_cons, wt_cons]; linarith
    rw [SimpleGraph.Walk.bypass]
    split_ifs with hsupp
    · have hsplit := SimpleGraph.Walk.take_spec p.bypass hsupp
      have h0 := hcl a (SimpleGraph.Walk.cons ha (p.bypass.takeUntil a hsupp))
      have e : wt G h (SimpleGraph.Walk.cons ha p.bypass)
          = wt G h (SimpleGraph.Walk.cons ha (p.bypass.takeUntil a hsupp))
            + wt G h (p.bypass.dropUntil a hsupp) := by
        conv_lhs => rw [← hsplit]
        rw [wt_cons, wt_cons, wt_append]; ring
      linarith
    · exact step

lemma hs_le {u v : Fin n} (W : G.Walk u v) :
    hs G h W ≤ (∑ a, ∑ b, |h a b|) * W.length := by
  induction W with
  | nil => simp
  | @cons a b c ha p ih =>
    have hb : h a b ≤ ∑ a, ∑ b, |h a b| := by
      calc h a b ≤ |h a b| := le_abs_self _
        _ ≤ ∑ b, |h a b| :=
          Finset.single_le_sum (f := fun b => |h a b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
        _ ≤ ∑ a, ∑ b, |h a b| :=
          Finset.single_le_sum (f := fun a => ∑ b, |h a b|)
            (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ a)
    simp only [hs_cons, SimpleGraph.Walk.length_cons]
    push_cast
    linarith

lemma key_edge (hanti : ∀ u v, h v u = - h u v)
    (hcl : ∀ (r : Fin n) (W : G.Walk r r), 0 ≤ wt G h W ∧ (2 : ℤ) ∣ wt G h W)
    {r u v : Fin n} (hadj : G.Adj u v) (pu pv : ℤ) (Wu : G.Walk r u) (Wv : G.Walk r v)
    (hWu : wt G h Wu = pu) (hWv : wt G h Wv = pv)
    (minu : ∀ W : G.Walk r u, pu ≤ wt G h W) (minv : ∀ W : G.Walk r v, pv ≤ wt G h W) :
    (pu : ZMod 3) ≠ (pv : ZMod 3) := by
  have i1 := minv (Wu.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil))
  have i2 := minu (Wv.append (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil))
  have i3 := (hcl r (Wu.append (SimpleGraph.Walk.cons hadj Wv.reverse))).2
  rw [wt_append, wt_cons] at i1 i2 i3
  rw [wt_reverse G h hanti] at i3
  rw [hWu] at i1
  rw [hWu] at i3
  rw [hWv] at i2
  rw [hWv] at i3
  simp only [wt, hs_nil, SimpleGraph.Walk.length_nil] at i1 i2
  rw [hanti u v] at i2
  intro heq
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub pu pv 3).mp heq
  push_cast at hd i1 i2
  omega

theorem bwd (n : ℕ) (adj : Fin n → Fin n → Bool) (hsym : ∀ u v, adj u v = adj v u)
    (h : Fin n → Fin n → ℤ) (hanti : ∀ u v, h v u = - h u v)
    (H : ∀ (k : ℕ) (p : Fin (k + 1) → Fin n), (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) →
        p 0 = p (Fin.last k) →
        (2 : ℤ) ∣ (k : ℤ) - ∑ i : Fin k, h (p i.castSucc) (p i.succ) ∧
        |3 * ∑ i : Fin k, h (p i.castSucc) (p i.succ)| ≤ (k : ℤ)) :
    ∃ c : Fin n → ZMod 3, ∀ u v, adj u v = true → c u ≠ c v := by
  classical
  let G : SimpleGraph (Fin n) := SimpleGraph.fromRel (fun u v => adj u v = true)
  have hG : ∀ u v, G.Adj u v → adj u v = true := by
    intro u v huv
    rw [SimpleGraph.fromRel_adj] at huv
    rcases huv.2 with h1 | h1
    · exact h1
    · rw [hsym]; exact h1
  have hcl : ∀ (r : Fin n) (W : G.Walk r r), 0 ≤ wt G h W ∧ (2 : ℤ) ∣ wt G h W :=
    fun r W => closed_props G h adj hG H W
  obtain ⟨r, hr1, hr2⟩ : ∃ r : Fin n → Fin n, (∀ v, G.Reachable (r v) v) ∧
      (∀ u v, G.Adj u v → r u = r v) := by
    refine ⟨fun v => Quot.out (G.connectedComponentMk v), fun v => ?_, fun u v huv => ?_⟩
    · apply SimpleGraph.ConnectedComponent.exact
      exact Quot.out_eq _
    · simp only [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv]
  have hbdd : ∀ v, ∃ b : ℤ, ∀ z : ℤ, (∃ W : G.Walk (r v) v, wt G h W = z) → b ≤ z := by
    intro v
    refine ⟨-(3 * (∑ a, ∑ b, |h a b|) * n), ?_⟩
    rintro z ⟨W, rfl⟩
    have e1 := bypass_le G h (fun r W => (hcl r W).1) W
    have e2 := hs_le G h W.bypass
    have e3 : W.bypass.length < n := by
      have := (SimpleGraph.Walk.bypass_isPath W).length_lt
      simpa using this
    have hB : 0 ≤ ∑ a, ∑ b, |h a b| :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    have e4 : (∑ a, ∑ b, |h a b|) * (W.bypass.length : ℤ) ≤ (∑ a, ∑ b, |h a b|) * n :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast e3.le) hB
    unfold wt at e1 ⊢
    have : (0 : ℤ) ≤ W.bypass.length := by positivity
    linarith
  have hex : ∀ v, ∃ phi : ℤ, (∃ W : G.Walk (r v) v, wt G h W = phi) ∧
      ∀ z, (∃ W : G.Walk (r v) v, wt G h W = z) → phi ≤ z := by
    intro v
    obtain ⟨W⟩ := hr1 v
    exact Int.exists_least_of_bdd (hbdd v) ⟨_, W, rfl⟩
  choose phi hphi using hex
  refine ⟨fun v => (phi v : ZMod 3), ?_⟩
  intro u v huv
  by_cases he : u = v
  · subst he
    exfalso
    have := (H 1 (fun _ => u) (fun _ => huv) rfl).1
    have h0 : h u u = 0 := by have := hanti u u; omega
    simp [h0] at this
  · have hGa : G.Adj u v := by
      rw [SimpleGraph.fromRel_adj]
      exact ⟨he, Or.inl huv⟩
    have hruv := hr2 u v hGa
    have hu := hphi u
    rw [hruv] at hu
    obtain ⟨⟨Wu, hWu⟩, minu⟩ := hu
    obtain ⟨⟨Wv, hWv⟩, minv⟩ := hphi v
    exact key_edge G h hanti hcl hGa (phi u) (phi v) Wu Wv hWu hWv
      (fun W => minu _ ⟨W, rfl⟩) (fun W => minv _ ⟨W, rfl⟩)

end back

end PEqualNP.Outside.L_lib_24463_aux

theorem PEqualNP.Outside.L_lib_24463 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool), (∀ u v, adj u v = adj v u) →
    ((∃ c : Fin n → ZMod 3, ∀ u v, adj u v = true → c u ≠ c v) ↔
    ∃ h : Fin n → Fin n → ℤ, (∀ u v, h v u = - h u v) ∧
      ∀ (k : ℕ) (p : Fin (k + 1) → Fin n), (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) →
        p 0 = p (Fin.last k) →
        (2 : ℤ) ∣ (k : ℤ) - ∑ i : Fin k, h (p i.castSucc) (p i.succ) ∧
        |3 * ∑ i : Fin k, h (p i.castSucc) (p i.succ)| ≤ (k : ℤ)) := by
  intro n adj hsym
  constructor
  · rintro ⟨c, hc⟩
    exact PEqualNP.Outside.L_lib_24463_aux.fwd n adj c hc
  · rintro ⟨h, hanti, H⟩
    exact PEqualNP.Outside.L_lib_24463_aux.bwd n adj hsym h hanti H
