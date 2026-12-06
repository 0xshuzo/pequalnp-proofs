import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_812

open PEqualNP.CircuitLowerBounds

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def andChain : ℕ → List ℕ → ℕ → List Gate
  | _, [], _ => []
  | s, b :: bs, base => ⟨GateOp.and, [s, b]⟩ :: andChain base bs (base + 1)

def chainOut : ℕ → List ℕ → ℕ → ℕ
  | s, [], _ => s
  | _, _ :: bs, base => chainOut base bs (base + 1)

lemma getD_append_lt (w v : List Bool) (i : ℕ) (h : i < w.length) :
    (w ++ v).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_append_len (w : List Bool) (a : Bool) :
    (w ++ [a]).getD w.length false = a := by
  simp [List.getD_eq_getElem?_getD]

lemma chain_sem : ∀ (bs : List ℕ) (s base : ℕ) (w : List Bool), w.length = base → s < base →
    (∀ b ∈ bs, b < base) →
    ((andChain s bs base).foldl stp w).length = base + bs.length ∧
    (∀ i < base, ((andChain s bs base).foldl stp w).getD i false = w.getD i false) ∧
    ((andChain s bs base).foldl stp w).getD (chainOut s bs base) false =
      (w.getD s false && bs.all (fun b => w.getD b false)) := by
  intro bs
  induction bs with
  | nil => intro s base w hw hs _; simp [andChain, chainOut, hw]
  | cons b bs ih =>
    intro s base w hw hs hb
    have hb0 : b < base := hb b (by simp)
    set w1 := stp w ⟨GateOp.and, [s, b]⟩ with hw1
    have hl1 : w1.length = base + 1 := by simp [hw1, stp, hw]
    have hpres : ∀ i < base, w1.getD i false = w.getD i false := by
      intro i hi; rw [hw1, stp]; exact getD_append_lt _ _ _ (by omega)
    have hnew : w1.getD base false = (w.getD s false && w.getD b false) := by
      rw [hw1, stp, ← hw, getD_append_len]; simp [GateOp.eval]
    obtain ⟨h1, h2, h3⟩ := ih base (base + 1) w1 hl1 (by omega)
      (fun b' hb' => by have := hb b' (by simp [hb']); omega)
    simp only [andChain, chainOut, List.foldl_cons]
    refine ⟨by rw [h1]; simp; omega, fun i hi => by rw [h2 i (by omega), hpres i hi], ?_⟩
    rw [h3, hnew]
    have : bs.all (fun b => w1.getD b false) = bs.all (fun b => w.getD b false) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact forall₂_congr (fun b' hb' => by rw [hpres b' (hb b' (by simp [hb']))])
    rw [this]; simp [Bool.and_assoc]

def build : Option ℕ → ℕ → List (List ℕ) → List Gate
  | _, _, [] => []
  | acc, base, es :: Ls =>
      andChain (es.headD 0) es.tail base ++
        [⟨GateOp.or, chainOut (es.headD 0) es.tail base :: acc.toList⟩] ++
        build (some (base + es.tail.length)) (base + es.tail.length + 1) Ls

def buildOut : Option ℕ → ℕ → List (List ℕ) → ℕ
  | none, base, [] => base
  | some a, _, [] => a
  | _, base, es :: Ls => buildOut (some (base + es.tail.length)) (base + es.tail.length + 1) Ls

def accVal (w : List Bool) : Option ℕ → Bool
  | none => false
  | some a => w.getD a false

lemma accVal_some (w : List Bool) (a : ℕ) : accVal w (some a) = w.getD a false := rfl

lemma chainOut_lt : ∀ (bs : List ℕ) (s base : ℕ), s < base →
    chainOut s bs base < base + bs.length := by
  intro bs; induction bs with
  | nil => intro s base h; simpa [chainOut] using h
  | cons b bs ih => intro s base _; have := ih base (base + 1) (by omega); simp [chainOut]; omega

lemma build_sem : ∀ (Ls : List (List ℕ)) (acc : Option ℕ) (base : ℕ) (w : List Bool),
    w.length = base → (∀ a ∈ acc, a < base) → (∀ es ∈ Ls, es ≠ [] ∧ ∀ b ∈ es, b < base) →
    ((build acc base Ls).foldl stp w).getD (buildOut acc base Ls) false =
      (accVal w acc || Ls.any (fun es => es.all (fun b => w.getD b false))) ∧
    (∀ i < base, ((build acc base Ls).foldl stp w).getD i false = w.getD i false) := by
  intro Ls
  induction Ls with
  | nil =>
    intro acc base w hw hacc _
    cases acc with
    | none => simp [build, buildOut, accVal, List.getD_eq_getElem?_getD, hw]
    | some a => simp [build, buildOut, accVal]
  | cons es Ls ih =>
    intro acc base w hw hacc hLs
    obtain ⟨hne, hes⟩ := hLs es (by simp)
    obtain ⟨s, bs, rfl⟩ : ∃ s bs, es = s :: bs := by
      cases es with
      | nil => exact absurd rfl hne
      | cons s bs => exact ⟨s, bs, rfl⟩
    obtain ⟨c1, c2, c3⟩ := chain_sem bs s base w hw (hes s (by simp))
      (fun b hb => hes b (by simp [hb]))
    set w1 := (andChain s bs base).foldl stp w with hw1
    set g : Gate := ⟨GateOp.or, chainOut s bs base :: acc.toList⟩ with hg
    set w2 := stp w1 g with hw2
    have hl2 : w2.length = base + bs.length + 1 := by simp [hw2, stp, c1]
    have hpres2 : ∀ i < base + bs.length, w2.getD i false = w1.getD i false := by
      intro i hi; rw [hw2, stp]; exact getD_append_lt _ _ _ (by omega)
    have hacc1 : accVal w1 acc = accVal w acc := by
      cases acc with
      | none => rfl
      | some a => simp only [accVal]; exact c2 a (hacc a (by simp))
    have hnew : w2.getD (base + bs.length) false =
        (accVal w acc || (s :: bs).all (fun b => w.getD b false)) := by
      rw [hw2, stp, ← c1, getD_append_len]
      cases acc with
      | none =>
        simp only [hg, GateOp.eval, Option.toList, List.map_cons, List.map_nil, List.any_cons,
          List.any_nil, id_eq, Bool.or_false, accVal, List.all_cons, c3, Bool.false_or]
      | some a =>
        have := c2 a (hacc a (by simp))
        simp only [hg, GateOp.eval, Option.toList, List.map_cons, List.map_nil, List.any_cons,
          List.any_nil, id_eq, Bool.or_false, accVal, List.all_cons, c3, this, Bool.false_or]
        cases w.getD a false <;> simp
    obtain ⟨i1, i2⟩ := ih (some (base + bs.length)) (base + bs.length + 1) w2 hl2
      (by intro a ha; simp at ha; omega)
      (fun es' hes' => by
        obtain ⟨h1, h2⟩ := hLs es' (by simp [hes'])
        exact ⟨h1, fun b hb => by have := h2 b hb; omega⟩)
    have hfold : (build acc base ((s :: bs) :: Ls)).foldl stp w =
        (build (some (base + bs.length)) (base + bs.length + 1) Ls).foldl stp w2 := by
      simp [build, List.foldl_append, hw1, hw2, hg]
    rw [hfold]
    simp only [buildOut, List.tail_cons]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [i1, accVal_some, hnew]
      have : Ls.any (fun es => es.all (fun b => w2.getD b false)) =
          Ls.any (fun es => es.all (fun b => w.getD b false)) := by
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        simp only [List.all_eq_true]
        refine exists_congr (fun es' => and_congr_right (fun hes' => forall₂_congr (fun b hb => ?_)))
        have hbb := (hLs es' (by simp [hes'])).2 b hb
        rw [hpres2 b (by omega), c2 b hbb]
      rw [this, List.any_cons, Bool.or_assoc]
    · rw [i2 i (by omega), hpres2 i (by omega), c2 i hi]

lemma andChain_mono : ∀ (bs : List ℕ) (s base : ℕ),
    ∀ g ∈ andChain s bs base, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  intro bs; induction bs with
  | nil => intro s base g hg; simp [andChain] at hg
  | cons b bs ih =>
    intro s base g hg
    simp only [andChain, List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp
    · exact ih _ _ g hg

lemma andChain_len : ∀ (bs : List ℕ) (s base : ℕ), (andChain s bs base).length = bs.length := by
  intro bs; induction bs with
  | nil => intro s base; rfl
  | cons b bs ih => intro s base; simp [andChain, ih]

lemma build_mono : ∀ (Ls : List (List ℕ)) (acc : Option ℕ) (base : ℕ),
    ∀ g ∈ build acc base Ls, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  intro Ls; induction Ls with
  | nil => intro acc base g hg; simp [build] at hg
  | cons es Ls ih =>
    intro acc base g hg
    simp only [build, List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | rfl) | hg
    · exact andChain_mono _ _ _ g hg
    · refine ⟨by simp, ?_⟩
      cases acc <;> simp
    · exact ih _ _ g hg

lemma build_len : ∀ (Ls : List (List ℕ)) (acc : Option ℕ) (base M : ℕ),
    (∀ es ∈ Ls, es ≠ [] ∧ es.length ≤ M) → (build acc base Ls).length ≤ Ls.length * M := by
  intro Ls; induction Ls with
  | nil => intro acc base M _; simp [build]
  | cons es Ls ih =>
    intro acc base M h
    obtain ⟨hne, hle⟩ := h es (by simp)
    have := ih (some (base + es.tail.length)) (base + es.tail.length + 1) M
      (fun e he => h e (by simp [he]))
    have ht : es.tail.length + 1 = es.length := by
      cases es with
      | nil => exact absurd rfl hne
      | cons a t => simp
    simp only [build, List.length_append, andChain_len, List.length_cons, List.length_nil]
    rw [Nat.succ_mul]; omega

def edges {M : ℕ} (g : Fin M → Bool) : List ℕ :=
  ((List.finRange M).filter (fun e => g e)).map Fin.val

lemma getD_ofFn {M : ℕ} (x : Fin M → Bool) (p : ℕ) :
    (List.ofFn x).getD p false = if h : p < M then x ⟨p, h⟩ else false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> simp

lemma edges_all {M : ℕ} (g x : Fin M → Bool) :
    (edges g).all (fun b => (List.ofFn x).getD b false) = true ↔ ∀ e, g e = true → x e = true := by
  simp only [edges, List.all_map, List.all_eq_true, List.mem_filter, List.mem_finRange, true_and,
    Function.comp, getD_ofFn]
  constructor
  · intro h e he; have := h e he; simpa using this
  · intro h e he; simp [h e he]

end PEqualNP.Outside.L_clb_812

open PEqualNP.Outside.L_clb_812 PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_clb_812 : ∀ (N : ℕ) (L : List (Fin (N * (N - 1) / 2) → Bool)),
  (∀ g ∈ L, ¬ ∃ col : Fin N → Fin 3, ∀ i j : Fin N, (i : ℕ) < (j : ℕ) →
      (List.ofFn g).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → col i ≠ col j) →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ L.length * (N * (N - 1) / 2) ∧
    ∀ x : Fin (N * (N - 1) / 2) → Bool,
      ((∃ col : Fin N → Fin 3, ∀ i j : Fin N, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → col i ≠ col j) →
        C.eval (List.ofFn x) = false) ∧
      ((∃ g ∈ L, ∀ e : Fin (N * (N - 1) / 2), g e = true → x e = true) →
        C.eval (List.ofFn x) = true) := by
  intro N LL hL
  have hne : ∀ g ∈ LL, ∃ e, g e = true := by
    intro g hg
    by_contra hno
    push Not at hno
    apply hL g hg
    refine ⟨fun _ => 0, fun i j _ hij => ?_⟩
    rw [getD_ofFn] at hij
    split at hij
    · simp [hno] at hij
    · exact absurd hij (by simp)
  have hLs : ∀ es ∈ LL.map edges, es ≠ [] ∧ es.length ≤ (N * (N - 1) / 2) ∧ ∀ b ∈ es, b < (N * (N - 1) / 2) := by
    intro es hes
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hes
    obtain ⟨e, he⟩ := hne g hg
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have : e.val ∈ edges g := List.mem_map.2 ⟨e, by simp [he], rfl⟩
      rw [h] at this; simp at this
    · simp only [edges, List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    · intro b hb; simp only [edges, List.mem_map] at hb; obtain ⟨e, _, rfl⟩ := hb; exact e.2
  refine ⟨⟨build none (N * (N - 1) / 2) (LL.map edges), buildOut none (N * (N - 1) / 2) (LL.map edges)⟩, ?_, ?_, ?_⟩
  · intro g hg; exact build_mono _ _ _ g hg
  · have := build_len (LL.map edges) none (N * (N - 1) / 2) (N * (N - 1) / 2) (fun es hes => ⟨(hLs es hes).1, (hLs es hes).2.1⟩)
    simpa [Circuit.size] using this
  · intro x
    have hev : Circuit.eval ⟨build none (N * (N - 1) / 2) (LL.map edges), buildOut none (N * (N - 1) / 2) (LL.map edges)⟩ (List.ofFn x)
        = LL.any (fun g => (edges g).all (fun b => (List.ofFn x).getD b false)) := by
      have := (build_sem (LL.map edges) none (N * (N - 1) / 2) (List.ofFn x) (by simp) (by simp)
        (fun es hes => ⟨(hLs es hes).1, (hLs es hes).2.2⟩)).1
      have hw : Circuit.wires ⟨build none (N * (N - 1) / 2) (LL.map edges), buildOut none (N * (N - 1) / 2) (LL.map edges)⟩
          (List.ofFn x) = (build none (N * (N - 1) / 2) (LL.map edges)).foldl stp (List.ofFn x) := rfl
      simp only [Circuit.eval, hw, this, accVal, Bool.false_or, List.any_map]
      rfl
    rw [hev]
    constructor
    · rintro ⟨col, hcol⟩
      rw [List.any_eq_false]
      intro g hg hall
      rw [edges_all] at hall
      apply hL g hg
      refine ⟨col, fun i j hij hp => hcol i j hij ?_⟩
      rw [getD_ofFn] at hp ⊢
      split at hp
      · rename_i h; rw [dite_eq_left_of_eq_true (eq_true h)]; exact hall _ hp
      · exact absurd hp (by simp)
    · rintro ⟨g, hg, hsub⟩
      rw [List.any_eq_true]
      exact ⟨g, hg, (edges_all g x).2 hsub⟩
