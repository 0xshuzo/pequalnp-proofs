import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1780
open PEqualNP.CircuitLowerBounds
open Classical

theorem split_log (N k : ℝ) (hk : 0 < k) (hkN : k < N) :
    Real.log N = Real.binEntropy (k / N) + (k / N) * Real.log k + ((N - k) / N) * Real.log (N - k) := by
  have hN : 0 < N := by linarith
  have h1 : 1 - k / N = (N - k) / N := by field_simp
  unfold Real.binEntropy
  rw [h1, Real.log_inv, Real.log_inv, Real.log_div hk.ne' hN.ne', Real.log_div (by linarith : N - k ≠ 0) hN.ne']
  field_simp
  ring

theorem conc (k N w1 w0 : ℝ) (hk : 0 < k) (hkN : k < N) (h1 : 0 ≤ w1) (h1' : w1 ≤ k)
    (h0 : 0 ≤ w0) (h0' : w0 ≤ N - k) :
    (k / N) * Real.binEntropy (w1 / k) + ((N - k) / N) * Real.binEntropy (w0 / (N - k))
      ≤ Real.binEntropy ((w1 + w0) / N) := by
  have hN : 0 < N := by linarith
  have hNk : 0 < N - k := by linarith
  have hc := Real.strictConcave_binEntropy.concaveOn.2
    (show w1 / k ∈ Set.Icc (0:ℝ) 1 from ⟨div_nonneg h1 hk.le, (div_le_one hk).2 h1'⟩)
    (show w0 / (N - k) ∈ Set.Icc (0:ℝ) 1 from ⟨div_nonneg h0 hNk.le, (div_le_one hNk).2 h0'⟩)
    (div_nonneg hk.le hN.le) (div_nonneg hNk.le hN.le) (by field_simp; ring)
  simp only [smul_eq_mul] at hc
  have : k / N * (w1 / k) + (N - k) / N * (w0 / (N - k)) = (w1 + w0) / N := by
    field_simp
  rw [this] at hc
  exact hc

theorem ent {α : Type} (A : Finset α) : ∀ F : Finset (α → Bool), F.Nonempty →
    (∀ f ∈ F, ∀ g ∈ F, (∀ x ∈ A, f x = g x) → f = g) →
    Real.log F.card ≤ ∑ x ∈ A, Real.binEntropy ((F.filter (fun f => f x = true)).card / F.card) := by
  induction A using Finset.induction_on with
  | empty =>
    intro F hF hd
    have : F.card = 1 := by
      obtain ⟨f, hf⟩ := hF
      rw [Finset.card_eq_one]; exact ⟨f, Finset.eq_singleton_iff_unique_mem.2 ⟨hf, fun g hg => hd g hg f hf (by simp)⟩⟩
    simp [this]
  | insert a A ha ih =>
    intro F hF hd
    rw [Finset.sum_insert ha]
    set F1 := F.filter (fun f => f a = true)
    set F0 := F.filter (fun f => ¬ f a = true)
    have hcard : F1.card + F0.card = F.card := Finset.card_filter_add_card_filter_not _
    have hw : ∀ x, (F1.filter (fun f => f x = true)).card + (F0.filter (fun f => f x = true)).card
        = (F.filter (fun f => f x = true)).card := by
      intro x
      rw [Finset.filter_filter, Finset.filter_filter, ← Finset.card_filter_add_card_filter_not
        (s := F.filter (fun f => f x = true)) (fun f => f a = true), Finset.filter_filter,
        Finset.filter_filter]
      congr 2 <;> ext f <;> simp [and_comm]
    have hd' : ∀ G ⊆ F, (∀ f ∈ G, ∀ g ∈ G, f a = g a) → ∀ f ∈ G, ∀ g ∈ G, (∀ x ∈ A, f x = g x) → f = g := by
      intro G hG hGa f hf g hg hx
      exact hd f (hG hf) g (hG hg) (by
        intro x hx'; rcases Finset.mem_insert.1 hx' with rfl | hx'
        · exact hGa f hf g hg
        · exact hx x hx')
    have hd1 := hd' F1 (Finset.filter_subset _ _) (by intro f hf g hg; simp [F1] at hf hg; rw [hf.2, hg.2])
    have hd0 := hd' F0 (Finset.filter_subset _ _) (by intro f hf g hg; simp [F0] at hf hg; rw [hf.2, hg.2])
    have hNpos : (0:ℝ) < F.card := by exact_mod_cast hF.card_pos
    rcases F1.eq_empty_or_nonempty with h1e | h1n
    · have : F0 = F := by
        apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        rw [h1e, Finset.card_empty] at hcard; simp only [F0] at hcard ⊢; omega
      rw [h1e, Finset.card_empty]
      simp only [Nat.cast_zero, zero_div, Real.binEntropy_zero, zero_add]
      exact ih F hF (this ▸ hd0)
    rcases F0.eq_empty_or_nonempty with h0e | h0n
    · have : F1 = F := by
        apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        rw [h0e, Finset.card_empty] at hcard; simp only [F1] at hcard ⊢; omega
      have hF1c : (F1.card : ℝ) / F.card = 1 := by rw [this]; field_simp
      rw [hF1c, Real.binEntropy_one, zero_add]
      exact ih F hF (this ▸ hd1)
    have i1 := ih F1 h1n hd1
    have i0 := ih F0 h0n hd0
    have hk : (0:ℝ) < F1.card := by exact_mod_cast h1n.card_pos
    have hk0 : (0:ℝ) < F0.card := by exact_mod_cast h0n.card_pos
    have hcR : (F1.card : ℝ) + F0.card = F.card := by exact_mod_cast hcard
    have hkN : (F1.card : ℝ) < F.card := by linarith
    rw [split_log F.card F1.card hk hkN]
    have hF0 : (F.card : ℝ) - F1.card = F0.card := by linarith
    rw [hF0]
    have step : ∀ x ∈ A, (F1.card / F.card : ℝ) * Real.binEntropy ((F1.filter (fun f => f x = true)).card / F1.card)
        + (F0.card / F.card : ℝ) * Real.binEntropy ((F0.filter (fun f => f x = true)).card / F0.card)
        ≤ Real.binEntropy ((F.filter (fun f => f x = true)).card / F.card) := by
      intro x _
      have := conc F1.card F.card (F1.filter (fun f => f x = true)).card
        (F0.filter (fun f => f x = true)).card hk hkN (by positivity)
        (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
        (by rw [hF0]; exact_mod_cast Finset.card_filter_le _ _)
      rw [hF0] at this
      rw [← hw x]; push_cast; exact this
    have := Finset.sum_le_sum step
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
    have e1 := mul_le_mul_of_nonneg_left i1 (div_nonneg hk.le hNpos.le)
    have e0 := mul_le_mul_of_nonneg_left i0 (div_nonneg hk0.le hNpos.le)
    linarith

inductive Fm where
  | v (k : ℕ)
  | a (p q : Fm)
  | o (p q : Fm)

def Fm.ev (ρ : ℕ → Bool) : Fm → Bool
  | v k => ρ k
  | a p q => p.ev ρ && q.ev ρ
  | o p q => p.ev ρ || q.ev ρ

def Fm.vb (m : ℕ) : Fm → Prop
  | v k => k < m
  | a p q => p.vb m ∧ q.vb m
  | o p q => p.vb m ∧ q.vb m

def Fm.sz : Fm → ℕ
  | v _ => 0
  | a p q => p.sz + q.sz + 1
  | o p q => p.sz + q.sz + 1

def comp : Fm → ℕ → List Gate × ℕ
  | Fm.v k, _ => ([], k)
  | Fm.a p q, m =>
    let r1 := comp p m
    let r2 := comp q (m + r1.1.length)
    (r1.1 ++ r2.1 ++ [⟨GateOp.and, [r1.2, r2.2]⟩], m + r1.1.length + r2.1.length)
  | Fm.o p q, m =>
    let r1 := comp p m
    let r2 := comp q (m + r1.1.length)
    (r1.1 ++ r2.1 ++ [⟨GateOp.or, [r1.2, r2.2]⟩], m + r1.1.length + r2.1.length)

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

def RB (m : ℕ) (gs : List Gate) : Prop :=
  ∀ j (h : j < gs.length), ∀ i ∈ (gs[j]).inputs, i < m + j

def MG (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem run_append (g1 g2 : List Gate) (w : List Bool) : run (g1 ++ g2) w = run g2 (run g1 w) := by
  simp [run, List.foldl_append]

theorem run_prefix (gs : List Gate) : ∀ w, ∃ t, run gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [run]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨[g.op.eval (g.inputs.map fun i => w.getD i false)] ++ t, ?_, ?_⟩
    · simp only [run, List.foldl_cons] at ht ⊢; rw [ht, List.append_assoc]
    · simp [hl]

theorem run_length (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := run_prefix gs w; rw [ht]; simp [hl]

theorem run_getD (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k < w.length) :
    (run gs w).getD k false = w.getD k false := by
  obtain ⟨t, ht, _⟩ := run_prefix gs w; rw [ht, List.getD_append _ _ _ _ hk]

theorem run_single (g : Gate) (w : List Bool) :
    run [g] w = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl

theorem RB_append (m : ℕ) (g1 g2 : List Gate) (h1 : RB m g1) (h2 : RB (m + g1.length) g2) :
    RB m (g1 ++ g2) := by
  intro j hj i hi
  by_cases hj1 : j < g1.length
  · rw [List.getElem_append_left hj1] at hi; exact h1 j hj1 i hi
  · rw [List.getElem_append_right (by omega)] at hi
    have := h2 (j - g1.length) (by simp at hj; omega) i hi; omega

theorem MG_append (g1 g2 : List Gate) (h1 : MG g1) (h2 : MG g2) : MG (g1 ++ g2) := by
  intro g hg; rcases List.mem_append.1 hg with h | h; exacts [h1 g h, h2 g h]

theorem ev_congr (φ : Fm) (m : ℕ) (hv : φ.vb m) (ρ ρ' : ℕ → Bool) (h : ∀ k < m, ρ k = ρ' k) :
    φ.ev ρ = φ.ev ρ' := by
  induction φ with
  | v k => exact h k hv
  | a p q ihp ihq => simp only [Fm.ev]; rw [ihp hv.1, ihq hv.2]
  | o p q ihp ihq => simp only [Fm.ev]; rw [ihp hv.1, ihq hv.2]

theorem vb_mono (φ : Fm) (m m' : ℕ) (hm : m ≤ m') (hv : φ.vb m) : φ.vb m' := by
  induction φ with
  | v k => exact lt_of_lt_of_le hv hm
  | a p q ihp ihq => exact ⟨ihp hv.1, ihq hv.2⟩
  | o p q ihp ihq => exact ⟨ihp hv.1, ihq hv.2⟩

theorem comp_ok (φ : Fm) : ∀ m, φ.vb m →
    (comp φ m).1.length = φ.sz ∧ (comp φ m).2 < m + (comp φ m).1.length ∧
    RB m (comp φ m).1 ∧ MG (comp φ m).1 ∧
    ∀ w : List Bool, w.length = m →
      (run (comp φ m).1 w).getD (comp φ m).2 false = φ.ev (fun k => w.getD k false) := by
  induction φ with
  | v k =>
    intro m hv
    refine ⟨rfl, by show k < m + 0; simp only [Fm.vb] at hv; omega, fun j h => by simp [comp] at h, fun g h => by simp [comp] at h, ?_⟩
    intro w _; simp [comp, run, Fm.ev]
  | a p q ihp ihq =>
    intro m hv
    obtain ⟨l1, i1, r1, g1, e1⟩ := ihp m hv.1
    obtain ⟨l2, i2, r2, g2, e2⟩ := ihq (m + (comp p m).1.length) (vb_mono _ _ _ (by omega) hv.2)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [comp, List.length_append, List.length_cons, List.length_nil, Fm.sz]; omega
    · simp only [comp, List.length_append, List.length_cons, List.length_nil]; omega
    · simp only [comp]
      refine RB_append _ _ _ (RB_append _ _ _ r1 r2) ?_
      intro j hj i hi
      simp at hj; subst hj; simp only [List.length_append] at hi ⊢; simp at hi; omega
    · simp only [comp]
      refine MG_append _ _ (MG_append _ _ g1 g2) ?_
      intro g hg; simp at hg; subst hg; simp
    · intro w hw
      simp only [comp]
      rw [run_append, run_append, run_single]
      have hl1 := run_length (comp p m).1 w
      have hl2 := run_length (comp q (m + (comp p m).1.length)).1 (run (comp p m).1 w)
      rw [List.getD_append_right _ _ _ _ (by simp [hl2, hl1, hw])]
      simp only [hl2, hl1, hw, Nat.sub_self]
      simp only [List.getD_cons_zero, List.map_cons, List.map_nil, GateOp.eval, List.all_cons,
        List.all_nil, id, Bool.and_true, Fm.ev]
      rw [e2 _ (by rw [hl1, hw]), run_getD _ _ _ (by rw [hl1, hw]; omega), e1 w hw]
      congr 1
      apply ev_congr q _ hv.2
      intro k hk; rw [run_getD _ _ _ (by omega)]
  | o p q ihp ihq =>
    intro m hv
    obtain ⟨l1, i1, r1, g1, e1⟩ := ihp m hv.1
    obtain ⟨l2, i2, r2, g2, e2⟩ := ihq (m + (comp p m).1.length) (vb_mono _ _ _ (by omega) hv.2)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [comp, List.length_append, List.length_cons, List.length_nil, Fm.sz]; omega
    · simp only [comp, List.length_append, List.length_cons, List.length_nil]; omega
    · simp only [comp]
      refine RB_append _ _ _ (RB_append _ _ _ r1 r2) ?_
      intro j hj i hi
      simp at hj; subst hj; simp only [List.length_append] at hi ⊢; simp at hi; omega
    · simp only [comp]
      refine MG_append _ _ (MG_append _ _ g1 g2) ?_
      intro g hg; simp at hg; subst hg; simp
    · intro w hw
      simp only [comp]
      rw [run_append, run_append, run_single]
      have hl1 := run_length (comp p m).1 w
      have hl2 := run_length (comp q (m + (comp p m).1.length)).1 (run (comp p m).1 w)
      rw [List.getD_append_right _ _ _ _ (by simp [hl2, hl1, hw])]
      simp only [hl2, hl1, hw, Nat.sub_self]
      simp only [List.getD_cons_zero, List.map_cons, List.map_nil, GateOp.eval, List.any_cons,
        List.any_nil, id, Bool.or_false, Fm.ev]
      rw [e2 _ (by rw [hl1, hw]), run_getD _ _ _ (by rw [hl1, hw]; omega), e1 w hw]
      congr 1
      apply ev_congr q _ hv.2
      intro k hk; rw [run_getD _ _ _ (by omega)]

def compL : List Fm → ℕ → List Gate
  | [], _ => []
  | φ :: l, m => (comp φ m).1 ++ compL l (m + (comp φ m).1.length)

theorem compL_ok (l : List Fm) : ∀ m, (∀ φ ∈ l, φ.vb m) →
    (compL l m).length = (l.map Fm.sz).sum ∧ RB m (compL l m) ∧ MG (compL l m) ∧
    ∀ φ ∈ l, ∃ j < m + (compL l m).length, ∀ w : List Bool, w.length = m →
      (run (compL l m) w).getD j false = φ.ev (fun k => w.getD k false) := by
  induction l with
  | nil => intro m _; exact ⟨rfl, fun j h => by simp [compL] at h, fun g h => by simp [compL] at h, by simp⟩
  | cons φ l ih =>
    intro m hv
    obtain ⟨l1, i1, r1, g1, e1⟩ := comp_ok φ m (hv φ (by simp))
    obtain ⟨l2, r2, g2, e2⟩ := ih (m + (comp φ m).1.length)
      (fun ψ hψ => vb_mono _ _ _ (by omega) (hv ψ (by simp [hψ])))
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [compL, List.length_append, List.map_cons, List.sum_cons]; omega
    · exact RB_append _ _ _ r1 r2
    · exact MG_append _ _ g1 g2
    · intro ψ hψ
      rcases List.mem_cons.1 hψ with rfl | hψ
      · refine ⟨(comp ψ m).2, by simp [compL]; omega, ?_⟩
        intro w hw
        simp only [compL]; rw [run_append, run_getD _ _ _ (by rw [run_length, hw]; omega), e1 w hw]
      · obtain ⟨j, hj, hj'⟩ := e2 ψ hψ
        refine ⟨j, by simp [compL]; omega, ?_⟩
        intro w hw
        simp only [compL]; rw [run_append, hj' _ (by rw [run_length, hw])]
        apply ev_congr ψ m (hv ψ (by simp [hψ]))
        intro k hk; rw [run_getD _ _ _ (by omega)]

theorem build {β : Type} (L : List (β → Bool)) (A : Finset β) (need : Finset (β → Bool)) (l : List Fm)
    (hv : ∀ φ ∈ l, φ.vb L.length) (hL : 0 < L.length)
    (hn : ∀ f ∈ need, ∃ φ ∈ l, ∀ x ∈ A, φ.ev (fun k => (L.map (fun g => g x)).getD k false) = f x) :
    ∃ C : Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length + C.size ∧ C.size = (l.map Fm.sz).sum ∧ ∀ f ∈ need, ∃ j < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x := by
  obtain ⟨hl, hr, hg, he⟩ := compL_ok l L.length hv
  refine ⟨⟨compL l L.length, 0⟩, hg, ?_, by simp [Circuit.size]; omega, hl, ?_⟩
  · intro j hj i hi
    have := hr j hj i (by simpa [PEqualNP.MetaComplexity.NestedCover.gateAt, List.getElem?_eq_getElem hj] using hi)
    exact this
  · intro f hf
    obtain ⟨φ, hφ, hx⟩ := hn f hf
    obtain ⟨j, hj, hj'⟩ := he φ hφ
    refine ⟨j, hj, fun x hxA => ?_⟩
    have := hj' (L.map (fun g => g x)) (by simp)
    rw [← hx x hxA, ← this]; rfl

theorem idx {β : Type} (L : List (β → Bool)) (g : β → Bool) (hg : g ∈ L) :
    ∃ k < L.length, ∀ x, (L.map (fun g => g x)).getD k false = g x := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hg
  exact ⟨k, hk, fun x => by rw [List.getD_eq_getElem _ _ (by simpa using hk)]; simp⟩

theorem ev_ofold {α : Type} (ρ : ℕ → Bool) (f g : α → ℕ) (k : ℕ) (l : List α) :
    (l.foldr (fun j acc => Fm.o (Fm.a (Fm.v (f j)) (Fm.v (g j))) acc) (Fm.v k)).ev ρ = true ↔
      (ρ k = true ∨ ∃ j ∈ l, ρ (f j) = true ∧ ρ (g j) = true) := by
  induction l with
  | nil => simp [Fm.ev]
  | cons j l ih =>
    simp only [List.foldr_cons, Fm.ev, Bool.or_eq_true, Bool.and_eq_true] at ih ⊢
    rw [ih]; simp only [List.mem_cons]
    constructor
    · rintro (h | h | ⟨j', hj', h'⟩)
      · exact Or.inr ⟨j, Or.inl rfl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j', Or.inr hj', h'⟩
    · rintro (h | ⟨j', rfl | hj', h'⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h'
      · exact Or.inr (Or.inr ⟨j', hj', h'⟩)

theorem ev_afold {α : Type} (ρ : ℕ → Bool) (f g : α → ℕ) (k : ℕ) (l : List α) :
    (l.foldr (fun j acc => Fm.a (Fm.o (Fm.v (f j)) (Fm.v (g j))) acc) (Fm.v k)).ev ρ = true ↔
      (ρ k = true ∧ ∀ j ∈ l, ρ (f j) = true ∨ ρ (g j) = true) := by
  induction l with
  | nil => simp [Fm.ev]
  | cons j l ih =>
    simp only [List.foldr_cons, Fm.ev, Bool.or_eq_true, Bool.and_eq_true] at ih ⊢
    rw [ih]; simp only [List.mem_cons, forall_eq_or_imp]
    tauto

theorem vb_ofold {α : Type} (m : ℕ) (f g : α → ℕ) (k : ℕ) (l : List α) (hk : k < m)
    (h : ∀ j ∈ l, f j < m ∧ g j < m) :
    (l.foldr (fun j acc => Fm.o (Fm.a (Fm.v (f j)) (Fm.v (g j))) acc) (Fm.v k)).vb m := by
  induction l with
  | nil => exact hk
  | cons j l ih =>
    have := h j (by simp)
    exact ⟨⟨this.1, this.2⟩, ih (fun j' hj' => h j' (by simp [hj']))⟩

theorem vb_afold {α : Type} (m : ℕ) (f g : α → ℕ) (k : ℕ) (l : List α) (hk : k < m)
    (h : ∀ j ∈ l, f j < m ∧ g j < m) :
    (l.foldr (fun j acc => Fm.a (Fm.o (Fm.v (f j)) (Fm.v (g j))) acc) (Fm.v k)).vb m := by
  induction l with
  | nil => exact hk
  | cons j l ih =>
    have := h j (by simp)
    exact ⟨⟨this.1, this.2⟩, ih (fun j' hj' => h j' (by simp [hj']))⟩

theorem two_choose (n : ℕ) : 2 * n.choose 2 = n * n - n := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  cases n with
  | zero => rfl
  | succ m => simp [Nat.add_mul, Nat.mul_add]

theorem quarter (k m : ℕ) : k * m ≤ (k + m) * (k + m) / 4 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  nlinarith [sq_nonneg ((k:ℤ) - m)]

end PEqualNP.Outside.L_lib_1780

theorem PEqualNP.Outside.L_lib_1780 :
∀ (n d : Nat), 2 ≤ n →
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
  ∀ A : Finset W, keeps A → A.card ≤ 2+d →
  let N : ℝ := 2*(n.choose 2 : Nat)
  let β : ℝ := ((n*n/4 : Nat) : ℝ)/N
  Real.log N < d*Real.binEntropy β := by
  intro n d hn E color W bit neg same raw need keeps A hk hA N β

  let Good : List (W → Bool) → ℕ → Prop := fun L p =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x
  have i01 : ∀ L : List (W → Bool), (∀ g ∈ raw, g ∈ L) →
      (∃ k < L.length, ∀ x, (L.map (fun g => g x)).getD k false = false) ∧
      (∃ k < L.length, ∀ x, (L.map (fun g => g x)).getD k false = true) ∧
      (∀ i, ∃ k < L.length, ∀ x, (L.map (fun g => g x)).getD k false = bit i x) ∧
      (∀ i j, i ≠ j → ∃ k < L.length, ∀ x, (L.map (fun g => g x)).getD k false = same (i, j) x) ∧
      (∀ i j, i ≠ j → ∃ k < L.length, ∀ x, (L.map (fun g => g x)).getD k false = !same (i, j) x) := by
    intro L hL
    refine ⟨PEqualNP.Outside.L_lib_1780.idx L _ (hL _ (by simp [raw])), PEqualNP.Outside.L_lib_1780.idx L _ (hL _ (by simp [raw])),
      fun i => PEqualNP.Outside.L_lib_1780.idx L _ (hL _ (by simp [raw])), ?_, ?_⟩
    · intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact PEqualNP.Outside.L_lib_1780.idx L (same (i, j)) (hL _ (by
          simp only [raw, Finset.mem_union, Finset.mem_image]
          exact Or.inl (Or.inr ⟨(i, j), by simp [E, h], rfl⟩)))
      · obtain ⟨k, hk, hk'⟩ := PEqualNP.Outside.L_lib_1780.idx L (same (j, i)) (hL _ (by
          simp only [raw, Finset.mem_union, Finset.mem_image]
          exact Or.inl (Or.inr ⟨(j, i), by simp [E, h], rfl⟩)))
        exact ⟨k, hk, fun x => by rw [hk']; simp only [same]; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]; constructor <;> intro h <;> first | exact h.symm | exact Ne.symm h⟩
    · intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact PEqualNP.Outside.L_lib_1780.idx L (fun x => !same (i, j) x) (hL _ (by
          simp only [raw, Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨(i, j), by simp [E, h], rfl⟩))
      · obtain ⟨k, hk, hk'⟩ := PEqualNP.Outside.L_lib_1780.idx L (fun x => !same (j, i) x) (hL _ (by
          simp only [raw, Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨(j, i), by simp [E, h], rfl⟩))
        exact ⟨k, hk, fun x => by rw [hk']; simp only [same]; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]; constructor <;> intro h <;> first | exact h.symm | exact Ne.symm h⟩
  have needc : ∀ f ∈ need, (∃ i, f = neg i) ∨ (∃ e ∈ E, f = fun x => neg e.1 x && neg e.2 x) ∨
      (∃ e ∈ E, f = fun x => bit e.1 x && neg e.2 x) ∨ (∃ e ∈ E, f = fun x => neg e.1 x && bit e.2 x) := by
    intro f hf
    simp only [need, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with ((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨e, he, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e, he, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨e, he, rfl⟩))
  have hAU : (∅ : Finset (Fin n)) ∈ A ∧ (Finset.univ : Finset (Fin n)) ∈ A := by
    obtain ⟨L, hLm, hLk⟩ : ∃ L : List (W → Bool), (∀ g ∈ raw, g ∈ L) ∧ ∀ p, (Good L p ↔
        ((∀ j : Fin 1, ∃ i ∈ (∅ : W), color i = j) ∧ n + 3*E.card - (∅ : W).card ≤ p)) := by
      refine ⟨_, ?_, hk ∅⟩
      intro g hg; simp [hg]
    by_contra hne
    obtain ⟨⟨i0, hi0, hi0'⟩, ⟨i1, hi1, hi1'⟩, hib, hsa, hdf⟩ := i01 L hLm
    choose ib hib hib' using hib
    choose! isa hisa hisa' using hsa
    choose! idf hidf hidf' using hdf
    let b : Bool := decide ((∅ : Finset (Fin n)) ∉ A)
    let negF : Fin n → PEqualNP.Outside.L_lib_1780.Fm := fun i => if b then
        ((Finset.univ.erase i).toList).foldr (fun j acc => PEqualNP.Outside.L_lib_1780.Fm.o (PEqualNP.Outside.L_lib_1780.Fm.a (PEqualNP.Outside.L_lib_1780.Fm.v (idf i j)) (PEqualNP.Outside.L_lib_1780.Fm.v (ib j))) acc) (PEqualNP.Outside.L_lib_1780.Fm.v i0)
      else ((Finset.univ.erase i).toList).foldr (fun j acc => PEqualNP.Outside.L_lib_1780.Fm.a (PEqualNP.Outside.L_lib_1780.Fm.o (PEqualNP.Outside.L_lib_1780.Fm.v (isa i j)) (PEqualNP.Outside.L_lib_1780.Fm.v (ib j))) acc) (PEqualNP.Outside.L_lib_1780.Fm.v i1)
    have negF_vb : ∀ i, (negF i).vb L.length := by
      intro i
      simp only [negF]
      split
      · apply PEqualNP.Outside.L_lib_1780.vb_ofold _ _ _ _ _ hi0
        intro j hj; simp at hj; exact ⟨hidf i j (Ne.symm hj), hib j⟩
      · apply PEqualNP.Outside.L_lib_1780.vb_afold _ _ _ _ _ hi1
        intro j hj; simp at hj; exact ⟨hisa i j (Ne.symm hj), hib j⟩
    have negF_ev : ∀ i, ∀ x ∈ A, (negF i).ev (fun k => (L.map (fun g => g x)).getD k false) = neg i x := by
      intro i x hx
      rw [Bool.eq_iff_iff]
      simp only [negF]
      split
      · rename_i hb
        have hx0 : x ≠ ∅ := by
          intro h; subst h; simp [b] at hb; exact hb hx
        rw [PEqualNP.Outside.L_lib_1780.ev_ofold, hi0']
        simp only [Finset.mem_toList, Finset.mem_erase, Finset.mem_univ, and_true]
        simp only [neg, bit, Bool.false_eq_true, false_or, Bool.not_eq_true', decide_eq_false_iff_not]
        constructor
        · rintro ⟨j, hj, h1, h2⟩
          rw [hidf' i j (Ne.symm hj)] at h1; rw [hib'] at h2
          simp only [bit] at h1 h2
          intro hi; simp [same, bit, hi, h2] at h1
        · intro hi
          obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hx0
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          refine ⟨j, hji, ?_, ?_⟩
          · rw [hidf' i j (Ne.symm hji)]; simp [same, bit, hi, hj]
          · rw [hib']; simp [bit, hj]
      · rename_i hb
        have hx1 : x ≠ Finset.univ := by
          intro h; subst h; simp [b] at hb; exact hne ⟨hb, hx⟩
        rw [PEqualNP.Outside.L_lib_1780.ev_afold, hi1']
        simp only [Finset.mem_toList, Finset.mem_erase, Finset.mem_univ, and_true]
        simp only [neg, bit, true_and, Bool.not_eq_true', decide_eq_false_iff_not]
        constructor
        · intro h hi
          obtain ⟨j, hj⟩ : ∃ j, j ∉ x := by
            by_contra hc; push_neg at hc; exact hx1 (Finset.eq_univ_iff_forall.2 hc)
          have hji : j ≠ i := fun h => hj (h ▸ hi)
          rcases h j hji with h1 | h1
          · rw [hisa' i j (Ne.symm hji)] at h1; simp [same, bit, hi, hj] at h1
          · rw [hib'] at h1; simp [bit, hj] at h1
        · intro hi j hj
          by_cases hjx : j ∈ x
          · right; rw [hib']; simp [bit, hjx]
          · left; rw [hisa' i j (Ne.symm hj)]; simp [same, bit, hi, hjx]
    let l : List PEqualNP.Outside.L_lib_1780.Fm := (Finset.univ.toList.map negF) ++
      (E.toList.map (fun e => PEqualNP.Outside.L_lib_1780.Fm.a (negF e.1) (negF e.2))) ++
      (E.toList.map (fun e => PEqualNP.Outside.L_lib_1780.Fm.a (PEqualNP.Outside.L_lib_1780.Fm.v (ib e.1)) (negF e.2))) ++
      (E.toList.map (fun e => PEqualNP.Outside.L_lib_1780.Fm.a (negF e.1) (PEqualNP.Outside.L_lib_1780.Fm.v (ib e.2))))
    have hv : ∀ φ ∈ l, φ.vb L.length := by
      intro φ hφ
      simp only [l, List.mem_append, List.mem_map] at hφ
      rcases hφ with ((⟨i, _, rfl⟩ | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩
      · exact negF_vb i
      · exact ⟨negF_vb _, negF_vb _⟩
      · exact ⟨hib _, negF_vb _⟩
      · exact ⟨negF_vb _, hib _⟩
    have hn' : ∀ f ∈ need, ∃ φ ∈ l, ∀ x ∈ A,
        φ.ev (fun k => (L.map (fun g => g x)).getD k false) = f x := by
      intro f hf
      rcases needc f hf with ⟨i, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact ⟨negF i, by simp [l], fun x hx => negF_ev i x hx⟩
      · exact ⟨PEqualNP.Outside.L_lib_1780.Fm.a (negF e.1) (negF e.2), List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
          (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨e, Finset.mem_toList.2 he, rfl⟩)))))),
          fun x hx => by simp only [PEqualNP.Outside.L_lib_1780.Fm.ev]; rw [negF_ev _ x hx, negF_ev _ x hx]⟩
      · exact ⟨PEqualNP.Outside.L_lib_1780.Fm.a (PEqualNP.Outside.L_lib_1780.Fm.v (ib e.1)) (negF e.2), List.mem_append.2 (Or.inl (List.mem_append.2
          (Or.inr (List.mem_map.2 ⟨e, Finset.mem_toList.2 he, rfl⟩)))),
          fun x hx => by simp only [PEqualNP.Outside.L_lib_1780.Fm.ev]; rw [hib', negF_ev _ x hx]⟩
      · exact ⟨PEqualNP.Outside.L_lib_1780.Fm.a (negF e.1) (PEqualNP.Outside.L_lib_1780.Fm.v (ib e.2)), List.mem_append.2
          (Or.inr (List.mem_map.2 ⟨e, Finset.mem_toList.2 he, rfl⟩)),
          fun x hx => by simp only [PEqualNP.Outside.L_lib_1780.Fm.ev]; rw [hib', negF_ev _ x hx]⟩
    obtain ⟨C, h1, h2, h3, h4, h5⟩ := PEqualNP.Outside.L_lib_1780.build L A need l hv (by omega) hn'
    have := ((hLk C.size).1 ⟨C, h1, h2, h3, le_refl _, h5⟩).1 0
    rcases this with ⟨i, hi, -⟩; exact (Finset.notMem_empty i) hi
  have hE01 : ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)) ∈ E := by simp [E]
  have hEc : 1 ≤ E.card := Finset.card_pos.2 ⟨_, hE01⟩
  let I := E ×ˢ (Finset.univ : Finset (Fin 3))
  let Fe : (Fin n × Fin n) × Fin 3 → W → Bool := fun q x =>
    if q.2.val = 0 then (neg q.1.1 x && neg q.1.2 x) else if q.2.val = 1 then (bit q.1.1 x && neg q.1.2 x)
    else (neg q.1.1 x && bit q.1.2 x)
  let Mk : (W → Bool) → W → Bool := fun f x => if x ∈ A then f x else false
  let z0 : W → Bool := fun _ => false
  have key : Set.InjOn (fun q => Mk (Fe q)) I ∧ ∀ q ∈ I, Mk (Fe q) ≠ Mk z0 := by
    obtain ⟨L, hLm, hLn, hLk⟩ : ∃ L : List (W → Bool), (∀ g ∈ raw, g ∈ L) ∧ (∀ i, neg i ∈ L) ∧
        ∀ p, (Good L p ↔ ((∀ j : Fin 1, ∃ i ∈ (Finset.univ : W), color i = j) ∧
          n + 3*E.card - (Finset.univ : W).card ≤ p)) := by
      refine ⟨_, ?_, ?_, hk Finset.univ⟩
      · intro g hg; simp [hg]
      · intro i; simp
    by_contra hc
    obtain ⟨⟨i0, hi0, hi0'⟩, -, hib, -, -⟩ := i01 L hLm
    choose ib hib hib' using hib
    have hinn : ∀ i, ∃ k < L.length, ∀ x, (L.map (fun g => g x)).getD k false = neg i x :=
      fun i => PEqualNP.Outside.L_lib_1780.idx L _ (hLn i)
    choose inn hinn hinn' using hinn
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hr : ∀ t ∈ I.image (fun q => Mk (Fe q)), ∃ q ∈ I, Mk (Fe q) = t := by
      intro t ht; obtain ⟨q, hq, h⟩ := Finset.mem_image.1 ht; exact ⟨q, hq, h⟩
    choose! r hrI hrt using hr
    let Ts := (I.image (fun q => Mk (Fe q))).erase (Mk z0)
    let fq : (Fin n × Fin n) × Fin 3 → PEqualNP.Outside.L_lib_1780.Fm := fun q =>
      PEqualNP.Outside.L_lib_1780.Fm.a (PEqualNP.Outside.L_lib_1780.Fm.v (if q.2.val = 1 then ib q.1.1 else inn q.1.1))
        (PEqualNP.Outside.L_lib_1780.Fm.v (if q.2.val = 2 then ib q.1.2 else inn q.1.2))
    have fq_ev : ∀ q x, (fq q).ev (fun k => (L.map (fun g => g x)).getD k false) = Fe q x := by
      intro q x
      rcases q with ⟨e, c⟩
      fin_cases c <;> simp only [fq, Fe, PEqualNP.Outside.L_lib_1780.Fm.ev, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceFinMk, Nat.reduceEqDiff, hib', hinn']
    let l : List PEqualNP.Outside.L_lib_1780.Fm := (Ts.toList.map (fun t => fq (r t))) ++
      ((Finset.univ : Finset (Fin n)).toList.map (fun i => PEqualNP.Outside.L_lib_1780.Fm.v (inn i))) ++ [PEqualNP.Outside.L_lib_1780.Fm.v i0]
    have hv : ∀ φ ∈ l, φ.vb L.length := by
      intro φ hφ
      simp only [l, List.mem_append, List.mem_map, List.mem_singleton] at hφ
      rcases hφ with ((⟨t, _, rfl⟩ | ⟨i, _, rfl⟩) | rfl)
      · simp only [fq]; constructor
        · split
          · exact hib _
          · exact hinn _
        · split
          · exact hib _
          · exact hinn _
      · exact hinn i
      · exact hi0
    have hsz : (l.map PEqualNP.Outside.L_lib_1780.Fm.sz).sum = Ts.card := by
      simp [l, fq, PEqualNP.Outside.L_lib_1780.Fm.sz, Function.comp_def]
    have hcov : ∀ q ∈ I, ∃ φ ∈ l, ∀ x ∈ A,
        φ.ev (fun k => (L.map (fun g => g x)).getD k false) = Fe q x := by
      intro q hq
      by_cases hz : Mk (Fe q) = Mk z0
      · refine ⟨PEqualNP.Outside.L_lib_1780.Fm.v i0, by simp [l], fun x hx => ?_⟩
        have := congrFun hz x; simp only [Mk, z0, hx, ite_true] at this
        simp only [PEqualNP.Outside.L_lib_1780.Fm.ev]; rw [hi0', this]
      · have ht : Mk (Fe q) ∈ Ts := Finset.mem_erase.2 ⟨hz, Finset.mem_image.2 ⟨q, hq, rfl⟩⟩
        refine ⟨fq (r (Mk (Fe q))), List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
          (List.mem_map.2 ⟨_, Finset.mem_toList.2 ht, rfl⟩)))), fun x hx => ?_⟩
        rw [fq_ev]
        have := congrFun (hrt (Mk (Fe q)) (Finset.mem_image.2 ⟨q, hq, rfl⟩)) x
        simp only [Mk, hx, ite_true] at this
        exact this
    have hn' : ∀ f ∈ need, ∃ φ ∈ l, ∀ x ∈ A,
        φ.ev (fun k => (L.map (fun g => g x)).getD k false) = f x := by
      intro f hf
      rcases needc f hf with ⟨i, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact ⟨PEqualNP.Outside.L_lib_1780.Fm.v (inn i), List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
          (List.mem_map.2 ⟨i, by simp, rfl⟩)))), fun x _ => by simp only [PEqualNP.Outside.L_lib_1780.Fm.ev]; rw [hinn']⟩
      · obtain ⟨φ, hφ, h⟩ := hcov (e, 0) (Finset.mem_product.2 ⟨he, Finset.mem_univ _⟩)
        exact ⟨φ, hφ, fun x hx => by rw [h x hx]; simp [Fe]⟩
      · obtain ⟨φ, hφ, h⟩ := hcov (e, 1) (Finset.mem_product.2 ⟨he, Finset.mem_univ _⟩)
        exact ⟨φ, hφ, fun x hx => by rw [h x hx]; simp [Fe]⟩
      · obtain ⟨φ, hφ, h⟩ := hcov (e, 2) (Finset.mem_product.2 ⟨he, Finset.mem_univ _⟩)
        exact ⟨φ, hφ, fun x hx => by rw [h x hx]; simp [Fe]⟩
    have hIc : I.card = 3 * E.card := by
      simp only [I, Finset.card_product, Finset.card_univ, Fintype.card_fin]; ring
    have hTs : Ts.card ≤ 3 * E.card - 1 := by
      rw [← hIc]
      have himg : (I.image (fun q => Mk (Fe q))).card ≤ I.card := Finset.card_image_le
      rcases not_and_or.1 hc with hni | hnz
      · have : (I.image (fun q => Mk (Fe q))).card ≠ I.card := fun h => hni (Finset.card_image_iff.1 h)
        have : Ts.card ≤ (I.image (fun q => Mk (Fe q))).card := Finset.card_erase_le
        omega
      · push_neg at hnz
        obtain ⟨q, hq, hqz⟩ := hnz
        have hm : Mk z0 ∈ I.image (fun q => Mk (Fe q)) := Finset.mem_image.2 ⟨q, hq, hqz⟩
        have := Finset.card_erase_of_mem hm
        simp only [Ts]; omega
    obtain ⟨C, h1, h2, h3, h4, h5⟩ := PEqualNP.Outside.L_lib_1780.build L A need l hv (by omega) hn'
    have := ((hLk (3 * E.card - 1)).1 ⟨C, h1, h2, h3, by omega, h5⟩).2
    simp only [W, Finset.card_univ, Fintype.card_fin] at this
    omega
  let qi : Fin n × Fin n → (Fin n × Fin n) × Fin 3 := fun q =>
    if q.1 < q.2 then ((q.1, q.2), 1) else ((q.2, q.1), 2)
  have qiI : ∀ q ∈ (Finset.univ : Finset (Fin n)).offDiag, qi q ∈ I := by
    intro q hq
    simp only [Finset.mem_offDiag] at hq
    simp only [qi]; split
    · simp [I, E, *]
    · simp [I, E]; exact lt_of_le_of_ne (not_lt.1 ‹_›) (Ne.symm hq.2.2)
  have qiF : ∀ q ∈ (Finset.univ : Finset (Fin n)).offDiag, ∀ x, Fe (qi q) x = (bit q.1 x && neg q.2 x) := by
    intro q _ x
    simp only [qi]; split
    · simp [Fe]
    · simp [Fe, Bool.and_comm]
  have hB : ∀ q ∈ (Finset.univ : Finset (Fin n)).offDiag, ∀ q' ∈ (Finset.univ : Finset (Fin n)).offDiag,
      (∀ x ∈ A, (bit q.1 x && neg q.2 x) = (bit q'.1 x && neg q'.2 x)) → q = q' := by
    intro q hq q' hq' h
    have hM : Mk (Fe (qi q)) = Mk (Fe (qi q')) := by
      funext x; simp only [Mk]; split
      · rw [qiF q hq, qiF q' hq']; exact h x ‹_›
      · rfl
    have heq := key.1 (qiI q hq) (qiI q' hq') hM
    simp only [Finset.mem_offDiag] at hq hq'
    simp only [qi] at heq
    split at heq <;> split at heq <;> simp only [Prod.mk.injEq] at heq
    · exact Prod.ext heq.1.1 heq.1.2
    · exact absurd heq.2 (by decide)
    · exact absurd heq.2 (by decide)
    · exact Prod.ext heq.1.2 heq.1.1
  have hB0 : ∀ q ∈ (Finset.univ : Finset (Fin n)).offDiag, ∃ x ∈ A, (bit q.1 x && neg q.2 x) = true := by
    intro q hq
    by_contra hc
    push_neg at hc
    apply key.2 _ (qiI q hq)
    funext x; simp only [Mk, z0]; split
    · rw [qiF q hq]; simpa using hc x ‹_›
    · rfl

  classical
  let P := (Finset.univ : Finset (Fin n)).offDiag
  let vq : Fin n × Fin n → W → Bool := fun q x => if x ∈ A then (bit q.1 x && neg q.2 x) else false
  let z : W → Bool := fun _ => false
  let G := insert z (P.image vq)
  have hzG : z ∉ P.image vq := by
    intro h; obtain ⟨q, hq, hqz⟩ := Finset.mem_image.1 h
    obtain ⟨x, hx, hx1⟩ := hB0 q hq
    have := congrFun hqz x; simp only [vq, z, hx, ite_true] at this; rw [this] at hx1; exact Bool.false_ne_true hx1
  have hinj : Set.InjOn vq P := by
    intro q hq q' hq' h
    apply hB q hq q' hq'
    intro x hx; have := congrFun h x; simpa [vq, hx] using this
  have hGc : G.card = n * n - n + 1 := by
    rw [Finset.card_insert_of_notMem hzG, Finset.card_image_of_injOn hinj, Finset.offDiag_card,
      Finset.card_univ, Fintype.card_fin]
  have hdist : ∀ f ∈ G, ∀ g ∈ G, (∀ x ∈ A, f x = g x) → f = g := by
    have hz : ∀ f ∈ G, ∀ x, x ∉ A → f x = false := by
      intro f hf x hx
      rcases Finset.mem_insert.1 hf with rfl | hf
      · rfl
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hf; simp [vq, hx]
    intro f hf g hg h; funext x
    by_cases hx : x ∈ A
    · exact h x hx
    · rw [hz f hf x hx, hz g hg x hx]
  have hent := PEqualNP.Outside.L_lib_1780.ent A G ⟨z, Finset.mem_insert_self _ _⟩ hdist

  have hw : ∀ x ∈ A, (G.filter (fun f => f x = true)).card ≤ x.card * (n - x.card) := by
    intro x hx
    have hsub : G.filter (fun f => f x = true) ⊆ (x ×ˢ xᶜ).image vq := by
      intro f hf
      rw [Finset.mem_filter] at hf
      rcases Finset.mem_insert.1 hf.1 with h | h
      · rw [h] at hf; simp [z] at hf
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 h
        have h2 := hf.2
        simp only [vq, hx, ite_true, Bool.and_eq_true, bit, neg, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not] at h2
        exact Finset.mem_image.2 ⟨q, by rw [Finset.mem_product, Finset.mem_compl]; exact h2, rfl⟩
    calc _ ≤ ((x ×ˢ xᶜ).image vq).card := Finset.card_le_card hsub
      _ ≤ (x ×ˢ xᶜ).card := Finset.card_image_le
      _ = x.card * (n - x.card) := by rw [Finset.card_product, Finset.card_compl, Fintype.card_fin]
  have h2n : 2 * n ≤ n * n := by nlinarith
  set M := n * n - n with hMdef
  have hM2 : 2 ≤ M := by omega
  have hNM : N = (M : ℝ) := by
    simp only [N]; rw [show (2:ℝ) * ((n.choose 2 : ℕ) : ℝ) = ((2 * n.choose 2 : ℕ) : ℝ) by push_cast; ring,
      PEqualNP.Outside.L_lib_1780.two_choose]
  have hMpos : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hq2 : 2 * (n * n / 4) ≤ M := by omega
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ 2⁻¹ := by
    simp only [β]; rw [hNM, div_le_iff₀ hMpos]
    have : ((2 * (n * n / 4) : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hq2
    push_cast at this; linarith
  have hHβ : 0 ≤ Real.binEntropy β := Real.binEntropy_nonneg hβ0 (by linarith)
  have hterm : ∀ x ∈ A, Real.binEntropy (((G.filter (fun f => f x = true)).card : ℝ) / G.card)
      ≤ Real.binEntropy β := by
    intro x hx
    have hw1 := hw x hx
    have hq : x.card * (n - x.card) ≤ n * n / 4 := by
      have := PEqualNP.Outside.L_lib_1780.quarter x.card (n - x.card)
      have hxc : x.card ≤ n := by simpa using Finset.card_le_univ x
      rwa [Nat.add_sub_cancel' hxc] at this
    have hGpos : (0:ℝ) < G.card := by rw [hGc]; positivity
    have hle : ((G.filter (fun f => f x = true)).card : ℝ) / G.card ≤ β := by
      simp only [β]; rw [hNM, hGc]
      have hw2 : ((G.filter (fun f => f x = true)).card : ℝ) ≤ ((n * n / 4 : ℕ) : ℝ) := by
        exact_mod_cast le_trans hw1 hq
      push_cast
      calc ((G.filter (fun f => f x = true)).card : ℝ) / ((M : ℝ) + 1)
          ≤ ((n * n / 4 : ℕ) : ℝ) / ((M : ℝ) + 1) := by gcongr
        _ ≤ ((n * n / 4 : ℕ) : ℝ) / (M : ℝ) := by gcongr; linarith
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), le_trans hle hβ1⟩ ⟨hβ0, hβ1⟩ hle
  have hzero : ∀ x ∈ A, x = ∅ ∨ x = Finset.univ →
      Real.binEntropy (((G.filter (fun f => f x = true)).card : ℝ) / G.card) = 0 := by
    intro x hx hxe
    have hw1 := hw x hx
    have : x.card * (n - x.card) = 0 := by
      rcases hxe with rfl | rfl
      · simp
      · simp
    rw [this, Nat.le_zero] at hw1
    rw [hw1]; simp
  have hne : (Finset.univ : Finset (Fin n)) ≠ ∅ := by
    intro h; have := congrArg Finset.card h; simp at this; omega
  have hu' : (Finset.univ : Finset (Fin n)) ∈ A.erase ∅ := Finset.mem_erase.2 ⟨hne, hAU.2⟩
  rw [← Finset.add_sum_erase A _ hAU.1, ← Finset.add_sum_erase _ _ hu',
    hzero _ hAU.1 (Or.inl rfl), hzero _ hAU.2 (Or.inr rfl), zero_add, zero_add] at hent
  have hsum := Finset.sum_le_card_nsmul ((A.erase ∅).erase Finset.univ) _ (Real.binEntropy β)
    (fun x hx => hterm x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
  rw [Finset.card_erase_of_mem hu', Finset.card_erase_of_mem hAU.1, nsmul_eq_mul] at hsum
  have hcd : ((A.card - 1 - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : A.card - 1 - 1 ≤ d)
  have hlog : Real.log N < Real.log G.card := by
    rw [hNM, hGc]; push_cast
    exact Real.log_lt_log hMpos (by linarith)
  calc Real.log N < Real.log G.card := hlog
    _ ≤ _ := hent
    _ ≤ _ := hsum
    _ ≤ d * Real.binEntropy β := mul_le_mul_of_nonneg_right hcd hHβ
