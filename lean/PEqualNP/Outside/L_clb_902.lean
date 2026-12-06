import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_902_aux

open PEqualNP.CircuitLowerBounds

/- Wire-list, gate-builder and threshold helpers adapted from L-clb-487 (Apache-2.0). -/
def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem W_concat (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_concat]; simp [ih]; omega

theorem W_old (gs : List Gate) (g : Gate) (x : List Bool) (i : ℕ) (hi : i < x.length + gs.length) :
    (W (gs ++ [g]) x).getD i false = (W gs x).getD i false := by
  rw [W_concat, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [W_length]; exact hi)]

theorem W_new (gs : List Gate) (g : Gate) (x : List Bool) :
    (W (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (W gs x).getD i false) := by
  rw [W_concat, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [W_length]), W_length]
  simp

section build

variable {ι : Type} (N : ℕ) (inp : ι → List Bool)

/-- `φ` is the value of some existing wire of the gate list `gs`, on every promised input. -/
def Avail (gs : List Gate) (φ : ι → Bool) : Prop :=
  ∃ i, i < N + gs.length ∧ ∀ t, (W gs (inp t)).getD i false = φ t

def Mono (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

/-- Some list of at most `k` AND/OR gates of fan-in two has every function of `P` on a wire. -/
def Built (k : ℕ) (P : (ι → Bool) → Prop) : Prop :=
  ∃ gs, Mono gs ∧ gs.length ≤ k ∧ ∀ φ, P φ → Avail N inp gs φ

variable (hN : ∀ t, (inp t).length = N)
include hN

theorem avail_mono {gs : List Gate} {φ : ι → Bool} (g : Gate) (h : Avail N inp gs φ) :
    Avail N inp (gs ++ [g]) φ := by
  obtain ⟨i, hi, h⟩ := h
  refine ⟨i, by simp only [List.length_append, List.length_singleton]; omega, fun t => ?_⟩
  rw [W_old _ _ _ _ (by rw [hN]; exact hi)]; exact h t

theorem built_gate (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) {k : ℕ}
    {P : (ι → Bool) → Prop} {a b : ι → Bool} (h : Built N inp k P) (ha : P a) (hb : P b) :
    Built N inp (k + 1) (fun φ => P φ ∨ φ = fun t => op.eval [a t, b t]) := by
  obtain ⟨gs, hm, hl, hP⟩ := h
  obtain ⟨i, hi, hia⟩ := hP a ha
  obtain ⟨j, hj, hjb⟩ := hP b hb
  refine ⟨gs ++ [⟨op, [i, j]⟩], ?_, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hm g hg
    · rw [List.mem_singleton] at hg; subst hg
      refine ⟨?_, by simp⟩
      rcases hop with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
  · rintro φ (hφ | rfl)
    · exact avail_mono N inp hN _ (hP φ hφ)
    · refine ⟨N + gs.length, by simp, fun t => ?_⟩
      have := W_new gs ⟨op, [i, j]⟩ (inp t)
      rw [hN] at this
      rw [this]
      simp only [List.map_cons, List.map_nil]
      rw [hia t, hjb t]

omit hN in
theorem built_weaken {k k' : ℕ} {P Q : (ι → Bool) → Prop} (h : Built N inp k P)
    (hQ : ∀ φ, Q φ → P φ) (hk : k ≤ k') : Built N inp k' Q := by
  obtain ⟨gs, hm, hl, hP⟩ := h
  exact ⟨gs, hm, le_trans hl hk, fun φ hφ => hP φ (hQ φ hφ)⟩

theorem built_or {k : ℕ} {P : (ι → Bool) → Prop} {a b : ι → Bool} (h : Built N inp k P)
    (ha : P a) (hb : P b) : Built N inp (k + 1) (fun φ => P φ ∨ φ = fun t => a t || b t) := by
  refine built_weaken N inp (built_gate N inp hN GateOp.or (Or.inr rfl) h ha hb) ?_ le_rfl
  rintro φ (h | rfl)
  · exact Or.inl h
  · refine Or.inr (funext fun t => ?_)
    simp [GateOp.eval]

theorem built_and {k : ℕ} {P : (ι → Bool) → Prop} {a b : ι → Bool} (h : Built N inp k P)
    (ha : P a) (hb : P b) : Built N inp (k + 1) (fun φ => P φ ∨ φ = fun t => a t && b t) := by
  refine built_weaken N inp (built_gate N inp hN GateOp.and (Or.inl rfl) h ha hb) ?_ le_rfl
  rintro φ (h | rfl)
  · exact Or.inl h
  · refine Or.inr (funext fun t => ?_)
    simp [GateOp.eval]

theorem built_const (c : Bool) {k : ℕ} {P : (ι → Bool) → Prop} (h : Built N inp k P) :
    Built N inp (k + 1) (fun φ => P φ ∨ φ = fun _ => c) := by
  obtain ⟨gs, hm, hl, hP⟩ := h
  refine ⟨gs ++ [⟨if c = true then GateOp.and else GateOp.or, []⟩], ?_,
    by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hm g hg
    · rw [List.mem_singleton] at hg; subst hg
      refine ⟨?_, by simp⟩
      cases c
      · exact Set.mem_insert_of_mem _ rfl
      · exact Set.mem_insert _ _
  · rintro φ (hφ | rfl)
    · exact avail_mono N inp hN _ (hP φ hφ)
    · refine ⟨N + gs.length, by simp, fun t => ?_⟩
      have := W_new gs ⟨if c = true then GateOp.and else GateOp.or, []⟩ (inp t)
      rw [hN] at this
      rw [this]
      cases c <;> simp [GateOp.eval]

end build

/-- The number of true inputs among the first `i`. -/
def cnt (n i : ℕ) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun q : Fin n => q.val < i ∧ x q = true)).card

/-- At least `j` of the first `i` inputs are true. -/
def thr (n i j : ℕ) (x : Fin n → Bool) : Bool := decide (j ≤ cnt n i x)

theorem cnt_zero (n : ℕ) (x : Fin n → Bool) : cnt n 0 x = 0 := by simp [cnt]

theorem cnt_full (n : ℕ) (x : Fin n → Bool) :
    cnt n n x = (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro q _
  exact ⟨fun h => h.2, fun h => ⟨q.isLt, h⟩⟩

theorem cnt_succ (n i : ℕ) (hi : i < n) (x : Fin n → Bool) :
    cnt n (i + 1) x = cnt n i x + (if x ⟨i, hi⟩ = true then 1 else 0) := by
  unfold cnt
  by_cases hx : x ⟨i, hi⟩ = true
  · simp only [hx, ite_true]
    have e : (Finset.univ.filter (fun q : Fin n => q.val < i + 1 ∧ x q = true)) =
        insert ⟨i, hi⟩ (Finset.univ.filter (fun q : Fin n => q.val < i ∧ x q = true)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hq : q.val < i
        · exact Or.inr ⟨hq, h2⟩
        · exact Or.inl (Fin.ext (by show q.val = i; omega))
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨by show i < i + 1; omega, hx⟩
        · exact ⟨by omega, h2⟩
    rw [e, Finset.card_insert_of_notMem]
    simp
  · have hx' : x ⟨i, hi⟩ = false := by simpa using hx
    simp only [hx', Bool.false_eq_true, ite_false, Nat.add_zero]
    congr 1
    apply Finset.filter_congr
    intro q _
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hq
      have : q = ⟨i, hi⟩ := Fin.ext (by show q.val = i; omega)
      exact hx (this ▸ h2)
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩

theorem thr_succ (n i j : ℕ) (hi : i < n) (x : Fin n → Bool) :
    thr n (i + 1) (j + 1) x = (thr n i (j + 1) x || (thr n i j x && x ⟨i, hi⟩)) := by
  unfold thr
  rw [cnt_succ n i hi, Bool.eq_iff_iff]
  by_cases hx : x ⟨i, hi⟩ = true
  · simp only [hx, ite_true, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
    omega
  · have hx' : x ⟨i, hi⟩ = false := by simpa using hx
    simp [hx']

theorem built_step2 {ι : Type} (N : ℕ) (inp : ι → List Bool) (hN : ∀ t, (inp t).length = N) {k : ℕ}
    {P : (ι → Bool) → Prop} {a b c : ι → Bool} (h : Built N inp k P) (ha : P a) (hb : P b) (hc : P c) :
    Built N inp (k + 2) (fun φ => P φ ∨ φ = fun t => c t || (a t && b t)) := by
  have s1 := built_and N inp hN h ha hb
  have s2 := built_or N inp hN s1 (Or.inl hc) (Or.inr rfl)
  refine built_weaken N inp s2 ?_ le_rfl
  rintro φ (h | rfl)
  · exact Or.inl (Or.inl h)
  · exact Or.inr rfl

end PEqualNP.Outside.L_clb_902_aux

namespace PEqualNP.Outside.L_clb_902_aux

/-! A one-sided test for a hidden clique using the number of good seeds. -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Graph edges are represented by unordered two-element vertex sets. -/
abbrev Edges (V : Type*) := Finset (Finset V)

/-- The complete set of possible edges on the given vertices. -/
def pairs (S : Finset V) : Edges V := S.powersetCard 2

/-- All the edges required by a clique are present in the graph. -/
def IsClique (G : Edges V) (S : Finset V) : Prop := pairs S ⊆ G

/-- Outside vertices adjacent to every vertex of a seed. -/
def common (G : Edges V) (S : Finset V) : Finset V :=
  Finset.univ.filter fun v => v ∉ S ∧ ∀ u ∈ S, ({u, v} : Finset V) ∈ G

/-- A common neighbor is outside the seed and adjacent to all seed vertices. -/
theorem mem_common {G : Edges V} {S : Finset V} {v : V} :
    v ∈ common G S ↔ v ∉ S ∧ ∀ u ∈ S, ({u, v} : Finset V) ∈ G := by
  simp [common]

/-- Seeds with enough common-neighborhood edges to potentially extend to a clique. -/
def goodSeeds (G : Edges V) (k r : ℕ) : Finset (Finset V) :=
  (Finset.univ.powersetCard r).filter fun S =>
    pairs S ⊆ G ∧ (k - r).choose 2 ≤ (pairs (common G S) ∩ G).card

/-- The semantic output of the one-sided test. -/
def Accepts (G : Edges V) (k r : ℕ) : Prop := k.choose r ≤ (goodSeeds G k r).card

/-- The hypotheses on the relative sizes used throughout the separator. -/
structure SeedSizes (k r : ℕ) : Prop where
  room : 2 ≤ k - r
  nonempty : 0 < r

omit [Fintype V] in
private theorem pair_mem {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    ({u, v} : Finset V) ∈ pairs S := by
  apply Finset.mem_powersetCard.mpr
  refine ⟨?_, ?_⟩
  · simp [Finset.insert_subset_iff, hu, hv]
  · simp [hne]

omit [Fintype V] [DecidableEq V] in
private theorem pairs_mono {S T : Finset V} (h : S ⊆ T) : pairs S ⊆ pairs T := by
  intro e he
  obtain ⟨hS, he2⟩ := Finset.mem_powersetCard.mp he
  exact Finset.mem_powersetCard.mpr ⟨hS.trans h, he2⟩

private theorem common_subset {G H : Edges V} {S T : Finset V} (hG : G ⊆ H) (hS : S ⊆ T) :
    common G T ⊆ common H S := by
  intro v hv
  simp only [common, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact ⟨fun h => hv.1 (hS h), fun u hu => hG (hv.2 u (hS hu))⟩

private theorem clique_remainder {G : Edges V} {S K : Finset V}
    (hK : IsClique G K) (hS : S ⊆ K) : K \ S ⊆ common G S := by
  intro v hv
  have h := Finset.mem_sdiff.mp hv
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, h.2, fun u hu => hK (pair_mem (hS hu) h.1 ?_)⟩
  intro he
  exact h.2 (he ▸ hu)

/-- The test accepts every actual clique, including graphs outside the planted model. -/
theorem accepts_clique {G : Edges V} {k r : ℕ} (K : Finset V)
    (hK : IsClique G K) (hk : K.card = k) : Accepts G k r := by
  unfold Accepts
  rw [← hk, ← Finset.card_powersetCard r K]
  apply Finset.card_le_card
  intro S hS
  obtain ⟨hSK, hr⟩ := Finset.mem_powersetCard.mp hS
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hr⟩, ?_, ?_⟩
  · exact (pairs_mono hSK).trans hK
  · have hEdges : pairs (K \ S) ⊆ pairs (common G S) ∩ G := by
      intro e he
      exact Finset.mem_inter.mpr ⟨pairs_mono (clique_remainder hK hSK) he,
        hK (pairs_mono Finset.sdiff_subset he)⟩
    simpa [pairs, Finset.card_sdiff_of_subset hSK, hr] using Finset.card_le_card hEdges

private theorem choose_two_lt {a b : ℕ} (hab : a < b) (hb : 2 ≤ b) :
    a.choose 2 < b.choose 2 := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hac : a ≤ c := by omega
  calc
    a.choose 2 ≤ c.choose 2 := Nat.choose_le_choose 2 hac
    _ < (c + 1).choose 2 := by
      change c.choose 2 < c.succ.choose (Nat.succ 1)
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      change c.choose 2 < c + c.choose 2
      omega

private theorem seed_has_neighbors {G : Edges V} {k r : ℕ} (h : SeedSizes k r)
    {S : Finset V} (hS : S ∈ goodSeeds G k r) : k - r ≤ (common G S).card := by
  have hThresh := (Finset.mem_filter.mp hS).2.2
  by_contra! hsmall
  have hle : (pairs (common G S) ∩ G).card ≤ ((common G S).card).choose 2 := by
    simpa [pairs] using (Finset.card_le_card (Finset.inter_subset_left :
      pairs (common G S) ∩ G ⊆ pairs (common G S)))
  exact (not_le_of_gt (choose_two_lt hsmall h.room)) (hThresh.trans hle)

/-- A seed inside an incomplete block can pass only using a common neighbor outside it. -/
private theorem seed_needs_outside {G : Edges V} {k r : ℕ} (sizes : SeedSizes k r)
    {S B : Finset V} (hS : S ∈ goodSeeds G k r) (hSB : S ⊆ B)
    (hBk : B.card = k) (hincomplete : ¬ IsClique G B) : ∃ v ∈ common G S, v ∉ B := by
  classical
  by_contra! hall
  obtain ⟨hseed, hCliqueS, hThreshold⟩ := Finset.mem_filter.mp hS
  have hr := (Finset.mem_powersetCard.mp hseed).2
  have hSub : common G S ⊆ B \ S := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨hall v hv, (Finset.mem_filter.mp hv).2.1⟩
  have hcard : (B \ S).card = k - r := by rw [Finset.card_sdiff_of_subset hSB, hBk, hr]
  have heq : common G S = B \ S := Finset.eq_of_subset_of_card_le hSub
    (hcard ▸ seed_has_neighbors sizes hS)
  have hcover : pairs (common G S) ∩ G = pairs (common G S) := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    simpa [pairs, heq, hcard] using hThreshold
  have hCliqueR : IsClique G (common G S) := by
    intro e he
    rw [← hcover] at he
    exact (Finset.mem_inter.mp he).2
  apply hincomplete
  intro e he
  obtain ⟨heB, he2⟩ := Finset.mem_powersetCard.mp he
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
  have hu : u ∈ B := heB (by simp)
  have hv : v ∈ B := heB (by simp)
  by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
  · exact hCliqueS (pair_mem huS hvS huv)
  · have hvC : v ∈ common G S := heq ▸ Finset.mem_sdiff.mpr ⟨hv, hvS⟩
    exact (Finset.mem_filter.mp hvC).2.2 u huS
  · have huC : u ∈ common G S := heq ▸ Finset.mem_sdiff.mpr ⟨hu, huS⟩
    simpa [Finset.pair_comm] using (Finset.mem_filter.mp huC).2.2 v hvS
  · have huC : u ∈ common G S := heq ▸ Finset.mem_sdiff.mpr ⟨hu, huS⟩
    have hvC : v ∈ common G S := heq ▸ Finset.mem_sdiff.mpr ⟨hv, hvS⟩
    exact hCliqueR (pair_mem huC hvC huv)

/-- Neighbors of a vertex inside a given block. -/
def blockNeighbors (G : Edges V) (B : Finset V) (v : V) : Finset V :=
  B.filter fun u => ({u, v} : Finset V) ∈ G

/-- Count all passing seeds by assigning them to a block and an outside common neighbor. -/
theorem rejects_incomplete_blocks {G : Edges V} {k r d : ℕ} (sizes : SeedSizes k r)
    (B : Fin 3 → Finset V) (hcard : ∀ i, (B i).card = k)
    (hincomplete : ∀ i, ¬ IsClique G (B i))
    (hmixed : ∀ S : Finset V, S.card = r → (∀ i, ¬ S ⊆ B i) →
      (common G S).card < k - r)
    (hdegree : ∀ i v, v ∉ B i → (blockNeighbors G (B i) v).card ≤ d)
    (hbudget : (3 * Fintype.card V) * d.choose r < k.choose r) : ¬ Accepts G k r := by
  classical
  let suspects (p : Fin 3 × V) : Finset (Finset V) :=
    if p.2 ∈ B p.1 then ∅ else (blockNeighbors G (B p.1) p.2).powersetCard r
  have hCover : goodSeeds G k r ⊆ Finset.univ.biUnion suspects := by
    intro S hS
    have hSize := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hblock : ∃ i, S ⊆ B i := by
      by_contra! hAll
      exact (not_lt_of_ge (seed_has_neighbors sizes hS)) (hmixed S hSize hAll)
    obtain ⟨i, hi⟩ := hblock
    obtain ⟨v, hv, hvout⟩ := seed_needs_outside sizes hS hi (hcard i) (hincomplete i)
    apply Finset.mem_biUnion.mpr
    refine ⟨(i, v), Finset.mem_univ _, ?_⟩
    simp only [suspects, hvout, ite_false, Finset.mem_powersetCard]
    exact ⟨fun u hu => Finset.mem_filter.mpr ⟨hi hu, (Finset.mem_filter.mp hv).2.2 u hu⟩,
      hSize⟩
  have hCount : (goodSeeds G k r).card ≤ (3 * Fintype.card V) * d.choose r := calc
    _ ≤ (Finset.univ.biUnion suspects).card := Finset.card_le_card hCover
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin 3 × V)), (suspects p).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin 3 × V)), d.choose r := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : p.2 ∈ B p.1
      · simp [suspects, hp]
      · simpa [suspects, hp] using Nat.choose_le_choose r (hdegree p.1 p.2 hp)
    _ = _ := by simp
  exact not_le_of_gt (hCount.trans_lt hbudget)

/-- The union of the planted blocks. -/
def plantedVertices (B : Fin 3 → Finset V) : Finset V := Finset.univ.biUnion B

/-- The finite background conditions shared by all choices of internal deletions. -/
structure BackgroundBounds (G : Edges V) (B : Fin 3 → Finset V)
    (h t d : ℕ) : Prop where
  degree : ∀ i v, v ∉ B i → (blockNeighbors G (B i) v).card ≤ d
  intoBlock : ∀ i R, R.card = h → Disjoint R (B i) →
    (common G R ∩ B i).card ≤ t
  exterior : ∀ R, R.card = h → (common G R \ plantedVertices B).card ≤ t

private theorem degree_controls_common {G : Edges V} {B S : Finset V} {u : V}
    (hu : u ∈ S) : common G S ∩ B ⊆ blockNeighbors G B u := by
  intro v hv
  obtain ⟨hvC, hvB⟩ := Finset.mem_inter.mp hv
  exact Finset.mem_filter.mpr ⟨hvB,
    by simpa [Finset.pair_comm] using (Finset.mem_filter.mp hvC).2.2 u hu⟩

private theorem many_outside_at_most_t {G : Edges V} {B : Fin 3 → Finset V} {h t d : ℕ}
    (bounds : BackgroundBounds G B h t d) (i : Fin 3) (S : Finset V)
    (hout : h ≤ (S \ B i).card) : (common G S ∩ B i).card ≤ t := by
  obtain ⟨R, hR, hRh⟩ := Finset.exists_subset_card_eq hout
  have hRS : R ⊆ S := hR.trans Finset.sdiff_subset
  have hDis : Disjoint R (B i) := Finset.disjoint_left.mpr fun _ hv =>
    (Finset.mem_sdiff.mp (hR hv)).2
  have hle : common G S ∩ B i ⊆ common G R ∩ B i :=
    Finset.inter_subset_inter (common_subset (G := G) (H := G) (by rfl) hRS) (by rfl)
  exact (Finset.card_le_card hle).trans (bounds.intoBlock i R hRh hDis)

omit [Fintype V] in
/-- Two disjoint blocks cannot each contain more than half of a seed. -/
private theorem at_most_one_heavy {B : Fin 3 → Finset V} {S : Finset V} {h : ℕ}
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hSize : 2 * h ≤ S.card)
    {i j : Fin 3} (hi : (S \ B i).card < h) (hj : (S \ B j).card < h) : i = j := by
  by_contra hne
  have hInt : Disjoint (S ∩ B i) (S ∩ B j) := Finset.disjoint_left.mpr fun _ hiMem hjMem =>
    (Finset.disjoint_left.mp (hdis i j hne) (Finset.mem_inter.mp hiMem).2)
      (Finset.mem_inter.mp hjMem).2
  have hUnion : (S ∩ B i) ∪ (S ∩ B j) ⊆ S :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hle := Finset.card_le_card hUnion
  rw [Finset.card_union_of_disjoint hInt] at hle
  have hci := Finset.card_inter_add_card_sdiff S (B i)
  have hcj := Finset.card_inter_add_card_sdiff S (B j)
  omega

/-- Fixed background degree and common-neighbor bounds rule out every mixed seed. -/
theorem mixed_common_card {G : Edges V} {B : Fin 3 → Finset V} {h t d : ℕ}
    (bounds : BackgroundBounds G B h t d) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (htd : t ≤ d) (S : Finset V) (hSize : 2 * h ≤ S.card) (hmix : ∀ i, ¬ S ⊆ B i) :
    (common G S).card ≤ d + 3 * t := by
  classical
  let C := common G S
  let inside := Finset.univ.biUnion fun i : Fin 3 => C ∩ B i
  let outside := C \ plantedVertices B
  have hExt : outside.card ≤ t := by
    obtain ⟨R, hR, hRh⟩ := Finset.exists_subset_card_eq (show h ≤ S.card by omega)
    have hle : outside ⊆ common G R \ plantedVertices B := by
      intro v hv
      obtain ⟨hvc, hvb⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_sdiff.mpr ⟨common_subset (G := G) (H := G) (by rfl) hR hvc, hvb⟩
    exact (Finset.card_le_card hle).trans (bounds.exterior R hRh)
  have hCover : C ⊆ inside ∪ outside := by
    intro v hv
    by_cases hIn : v ∈ plantedVertices B
    · obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hIn
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_inter.mpr ⟨hv, hvi⟩⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hv, hIn⟩))
  have hSum : (∑ i : Fin 3, (C ∩ B i).card) ≤ d + 2 * t := by
    by_cases hex : ∃ i, (S \ B i).card < h
    · obtain ⟨i, hi⟩ := hex
      have hI : (C ∩ B i).card ≤ d := by
        obtain ⟨u, huS, huout⟩ : ∃ u ∈ S, u ∉ B i := by
          by_contra! hAll
          exact hmix i hAll
        exact (Finset.card_le_card (degree_controls_common (G := G) huS)).trans
          (bounds.degree i u huout)
      have hJ (j : Fin 3) (hj : j ≠ i) : (C ∩ B j).card ≤ t := by
        apply many_outside_at_most_t bounds
        by_contra! hc
        exact hj (at_most_one_heavy hdis hSize hc hi)
      fin_cases i <;> simp only [Fin.sum_univ_three] <;> have h₀ := hJ <;> clear hJ
      · change (C ∩ B 0).card ≤ d at hI
        have h₁ := h₀ 1 (by decide)
        have h₂ := h₀ 2 (by decide)
        omega
      · change (C ∩ B 1).card ≤ d at hI
        have h₁ := h₀ 0 (by decide)
        have h₂ := h₀ 2 (by decide)
        omega
      · change (C ∩ B 2).card ≤ d at hI
        have h₁ := h₀ 0 (by decide)
        have h₂ := h₀ 1 (by decide)
        omega
    · simp only [not_exists, not_lt] at hex
      have h₀ := many_outside_at_most_t bounds 0 S (hex 0)
      have h₁ := many_outside_at_most_t bounds 1 S (hex 1)
      have h₂ := many_outside_at_most_t bounds 2 S (hex 2)
      simp only [Fin.sum_univ_three, C]
      omega
  have hInt : inside.card ≤ d + 2 * t := Finset.card_biUnion_le.trans hSum
  calc
    C.card ≤ (inside ∪ outside).card := Finset.card_le_card hCover
    _ ≤ inside.card + outside.card := Finset.card_union_le _ _
    _ ≤ d + 3 * t := by omega

/-- The same finite hypotheses suffice after any internal deletion preserving the background bounds. -/
theorem rejects_from_background_bounds {G : Edges V} {k r h t d : ℕ} (sizes : SeedSizes k r)
    (B : Fin 3 → Finset V) (hcard : ∀ i, (B i).card = k)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hincomplete : ∀ i, ¬ IsClique G (B i)) (bounds : BackgroundBounds G B h t d)
    (hSeed : 2 * h ≤ r) (htd : t ≤ d) (hSmall : d + 3 * t < k - r)
    (hbudget : (3 * Fintype.card V) * d.choose r < k.choose r) : ¬ Accepts G k r := by
  apply rejects_incomplete_blocks sizes B hcard hincomplete _ bounds.degree hbudget
  intro S hS hM
  exact (mixed_common_card bounds hdis htd S (hS ▸ hSeed) hM).trans_lt hSmall

/-- These bounds carry over simultaneously to any choices of edges within the blocks. -/
theorem preserve_background_bounds {W G : Edges V} {B : Fin 3 → Finset V} {h t d : ℕ}
    (bounds : BackgroundBounds W B h t d)
    (hCross : ∀ u v, (∀ i, u ∉ B i ∨ v ∉ B i) → ({u, v} : Finset V) ∈ G →
      ({u, v} : Finset V) ∈ W)
    (hDis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) : BackgroundBounds G B h t d := by
  refine ⟨?_, ?_, ?_⟩
  · intro i v hv
    apply le_trans (Finset.card_le_card ?_) (bounds.degree i v hv)
    intro u hu
    obtain ⟨huB, huv⟩ := Finset.mem_filter.mp hu
    apply Finset.mem_filter.mpr
    refine ⟨huB, hCross u v (fun j => ?_) huv⟩
    by_cases hji : j = i
    · exact Or.inr (hji ▸ hv)
    · exact Or.inl (Finset.disjoint_left.mp (hDis i j (Ne.symm hji)) huB)
  · intro i R hR hd
    apply le_trans (Finset.card_le_card ?_) (bounds.intoBlock i R hR hd)
    intro v hv
    obtain ⟨hvC, hvB⟩ := Finset.mem_inter.mp hv
    obtain ⟨_, hvR, hvAll⟩ := Finset.mem_filter.mp hvC
    apply Finset.mem_inter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR, fun u hu => ?_⟩, hvB⟩
    apply hCross u v _ (hvAll u hu)
    intro j
    by_cases hji : j = i
    · exact Or.inl (hji ▸ Finset.disjoint_left.mp hd hu)
    · exact Or.inr (Finset.disjoint_left.mp (hDis i j (Ne.symm hji)) hvB)
  · intro R hR
    apply le_trans (Finset.card_le_card ?_) (bounds.exterior R hR)
    intro v hv
    obtain ⟨hvC, hvO⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨_, hvR, hvAll⟩ := Finset.mem_filter.mp hvC
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR, fun u hu => ?_⟩, hvO⟩
    apply hCross u v _ (hvAll u hu)
    intro j
    exact Or.inr (fun hvj => hvO (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hvj⟩))

end PEqualNP.Outside.L_clb_902_aux

namespace PEqualNP.Outside.L_clb_902_aux

/-! Compile the seed counter into fan-in-two AND/OR circuits. -/

open PEqualNP.CircuitLowerBounds

section Builder

variable {ι : Type} {n : ℕ} {inp : ι → List Bool} (hN : ∀ x, (inp x).length = n)

include hN in
/-- Conjoin a list of existing wires while keeping the old wires available. -/
private theorem build_conjunction {k : ℕ} {P : (ι → Bool) → Prop}
    (prev : Built n inp k P) (hTrue : P (fun _ => true))
    (signals : List (ι → Bool)) (hPresent : ∀ z ∈ signals, P z) :
    Built n inp (k + signals.length) (fun f => P f ∨ f = fun x => signals.all (· x)) := by
  induction signals with
  | nil =>
    apply built_weaken n inp prev _ (by simp)
    rintro f (hf | rfl)
    · exact hf
    · exact hTrue
  | cons z zs ih =>
    have base := ih (fun z hz => hPresent z (by simp [hz]))
    have step := built_and n inp hN base (Or.inl (hPresent z (by simp))) (Or.inr rfl)
    apply built_weaken n inp step _ (by simp [Nat.add_assoc])
    rintro f (hf | rfl)
    · exact Or.inl (Or.inl hf)
    · exact Or.inr rfl

/-- Add a bounded-cost wire for every member of an enumerated family. -/
private theorem build_signals {J : Type} (Base : (ι → Bool) → Prop)
    (f : J → ι → Bool) (budget : ℕ)
    (extend : ∀ j k (P : (ι → Bool) → Prop), Built n inp k P →
      (∀ g, Base g → P g) → Built n inp (k + budget) (fun g => P g ∨ g = f j))
    (k : ℕ) (prev : Built n inp k Base) (js : List J) :
    Built n inp (k + js.length * budget) (fun g => Base g ∨ ∃ j ∈ js, g = f j) := by
  induction js with
  | nil =>
    apply built_weaken n inp prev _ (by simp)
    intro g hg
    simpa using hg
  | cons j js ih =>
    have step := extend j _ _ ih (fun g hg => Or.inl hg)
    apply built_weaken n inp step _ (by simp [Nat.succ_mul, Nat.add_assoc])
    rintro g (hg | ⟨j', hj', rfl⟩)
    · exact Or.inl (Or.inl hg)
    · rcases List.mem_cons.mp hj' with rfl | hj'
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨j', hj', rfl⟩)

include hN in
/-- A rectangular dynamic program for thresholds of arbitrary available wires. -/
private theorem build_thresholds {k m K : ℕ} {P : (ι → Bool) → Prop}
    (prev : Built n inp k P) (hFalse : P (fun _ => false)) (hTrue : P (fun _ => true))
    (z : Fin m → ι → Bool) (hZ : ∀ i, P (z i)) : ∀ l, l ≤ m →
    Built n inp (k + 2 * l * K)
      (fun f => P f ∨ ∃ j, j ≤ K ∧ f = fun x => thr m l j (fun i => z i x)) := by
  intro l
  induction l with
  | zero =>
    intro _
    apply built_weaken n inp prev _ (by simp)
    rintro f (hf | ⟨j, _, rfl⟩)
    · exact hf
    · cases j with
      | zero => simpa [thr] using hTrue
      | succ j => simpa [thr, cnt_zero] using hFalse
  | succ l ih =>
    intro hl
    have hlm : l < m := by omega
    have old := ih (by omega)
    have inner : ∀ j, j ≤ K → Built n inp (k + 2 * l * K + 2 * j)
        (fun f => (P f ∨ ∃ b, b ≤ K ∧ f = fun x => thr m l b (fun i => z i x)) ∨
          ∃ b, 0 < b ∧ b ≤ j ∧ f = fun x => thr m (l + 1) b (fun i => z i x)) := by
      intro j
      induction j with
      | zero =>
        intro _
        apply built_weaken n inp old _ (by simp)
        rintro f (hf | ⟨b, hb, hj, _⟩)
        · exact hf
        · omega
      | succ j ihj =>
        intro hj
        have partialRow := ihj (by omega)
        have next := built_step2 n inp hN partialRow
          (a := fun x => thr m l j (fun i => z i x)) (b := z ⟨l, hlm⟩)
          (c := fun x => thr m l (j + 1) (fun i => z i x))
          (Or.inl (Or.inr ⟨j, by omega, rfl⟩)) (Or.inl (Or.inl (hZ _)))
          (Or.inl (Or.inr ⟨j + 1, hj, rfl⟩))
        apply built_weaken n inp next _ (by omega)
        rintro f (hf | ⟨b, hb, hbj, rfl⟩)
        · exact Or.inl (Or.inl hf)
        · by_cases hBefore : b ≤ j
          · exact Or.inl (Or.inr ⟨b, hb, hBefore, rfl⟩)
          · have he : b = j + 1 := by omega
            subst b
            exact Or.inr (funext fun x => thr_succ m l j hlm (fun i => z i x))
    have hCost : 2 * (l + 1) * K = 2 * l * K + 2 * K := by ring
    apply built_weaken n inp (inner K le_rfl) _ (by omega)
    rintro f (hf | ⟨j, hj, rfl⟩)
    · exact Or.inl (Or.inl hf)
    · cases j with
      | zero => exact Or.inl (Or.inl (by simpa [thr] using hTrue))
      | succ j => exact Or.inr ⟨j + 1, by omega, hj, rfl⟩

end Builder

/-- The possible edges have a finite, duplicate-free enumeration. -/
abbrev edgeSet (n : ℕ) := pairs (Finset.univ : Finset (Fin n))

/-- A legal unordered edge on the vertex set. -/
abbrev Edge (n : ℕ) := {e // e ∈ edgeSet n}

private abbrev Seed (n r : ℕ) := {S // S ∈ (Finset.univ : Finset (Fin n)).powersetCard r}

/-- The number of input edge bits. -/
abbrev edgeCount (n : ℕ) := (edgeSet n).card

/-- The number of distinct seeds of the given width. -/
abbrev seedCount (n r : ℕ) := ((Finset.univ : Finset (Fin n)).powersetCard r).card

/-- Encode a graph in the chosen edge order. -/
def encode {n : ℕ} (index : Fin (edgeCount n) ≃ Edge n) (G : Edges (Fin n)) : List Bool :=
  List.ofFn fun i => decide ((index i).val ∈ G)

private def base (n : ℕ) (f : Edges (Fin n) → Bool) : Prop :=
  (∃ e : Edge n, f = fun G => decide (e.val ∈ G)) ∨ f = (fun _ => false) ∨ f = (fun _ => true)

private theorem encoded_length {n : ℕ} (index : Fin (edgeCount n) ≃ Edge n) (G : Edges (Fin n)) :
    (encode index G).length = edgeCount n := by simp [encode]

private theorem build_base {n : ℕ} (index : Fin (edgeCount n) ≃ Edge n) :
    Built (edgeCount n) (encode index) 2 (base n) := by
  have inputs : Built (edgeCount n) (encode index) 0
      (fun f => ∃ e : Edge n, f = fun G => decide (e.val ∈ G)) := by
    refine ⟨[], by simp [Mono], le_rfl, ?_⟩
    rintro f ⟨e, rfl⟩
    refine ⟨(index.symm e).val, by simp, fun G => ?_⟩
    simp [encode, W]
  have withZero := built_const (edgeCount n) (encode index) (encoded_length index) false inputs
  have withBoth := built_const (edgeCount n) (encode index) (encoded_length index) true withZero
  apply built_weaken (edgeCount n) (encode index) withBoth _ (by decide)
  rintro f (h | h | h)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

private theorem build_edge_conjunction {n budget : ℕ} (index : Fin (edgeCount n) ≃ Edge n)
    {P : (Edges (Fin n) → Bool) → Prop}
    (prev : Built (edgeCount n) (encode index) budget P) (hBase : ∀ f, base n f → P f)
    (req : Edges (Fin n)) (hReq : req ⊆ edgeSet n) :
    Built (edgeCount n) (encode index) (budget + req.card)
      (fun f => P f ∨ f = fun G => decide (req ⊆ G)) := by
  let signals := req.toList.map fun e => fun G : Edges (Fin n) => decide (e ∈ G)
  have hPresent : ∀ z ∈ signals, P z := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
    exact hBase _ (Or.inl ⟨⟨e, hReq (Finset.mem_toList.mp he)⟩, rfl⟩)
  have built := build_conjunction (encoded_length index) prev
    (hBase _ (Or.inr (Or.inr rfl))) signals hPresent
  apply built_weaken (edgeCount n) (encode index) built _ (by simp [signals])
  rintro f (hf | rfl)
  · exact Or.inl hf
  · apply Or.inr
    funext G
    apply Bool.eq_iff_iff.mpr
    simp [signals, List.all_eq_true, Finset.subset_iff]

private def required {n : ℕ} (S e : Finset (Fin n)) : Edges (Fin n) :=
  insert e (S.biUnion fun u => e.image fun v => ({u, v} : Finset (Fin n)))

private theorem required_in_universe {n : ℕ} (S : Finset (Fin n)) (e : Edge n)
    (h : Disjoint S e.val) : required S e.val ⊆ edgeSet n := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact e.property
  · obtain ⟨u, hu, ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    have hne : u ≠ v := fun he => Finset.disjoint_left.mp h (he ▸ hu) hv
    simp [hne]

private theorem common_edge_iff {n : ℕ} (S : Finset (Fin n)) (e : Edge n) (G : Edges (Fin n)) :
    e.val ∈ pairs (common G S) ∩ G ↔ Disjoint S e.val ∧ required S e.val ⊆ G := by
  have he2 := (Finset.mem_powersetCard.mp e.property).2
  constructor
  · intro hm
    obtain ⟨hCommon, hG⟩ := Finset.mem_inter.mp hm
    have hSub := (Finset.mem_powersetCard.mp hCommon).1
    refine ⟨Finset.disjoint_left.mpr (fun v hvS hvE =>
      (mem_common.mp (hSub hvE)).1 hvS), ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hG
    · obtain ⟨u, hu, ha⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      exact (mem_common.mp (hSub hv)).2 u hu
  · rintro ⟨hd, hReq⟩
    apply Finset.mem_inter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨?_, he2⟩, hReq (Finset.mem_insert_self _ _)⟩
    intro v hv
    apply mem_common.mpr
    refine ⟨fun hvS => Finset.disjoint_left.mp hd hvS hv, fun u hu => ?_⟩
    apply hReq (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩

private def commonEdge {n : ℕ} (S : Finset (Fin n)) (e : Edge n) (G : Edges (Fin n)) : Bool :=
  decide (e.val ∈ pairs (common G S) ∩ G)

private theorem build_common_edge {n budget : ℕ} (index : Fin (edgeCount n) ≃ Edge n)
    {P : (Edges (Fin n) → Bool) → Prop}
    (prev : Built (edgeCount n) (encode index) budget P) (hBase : ∀ f, base n f → P f)
    (S : Finset (Fin n)) (e : Edge n) :
    Built (edgeCount n) (encode index) (budget + edgeCount n) (fun f => P f ∨ f = commonEdge S e) := by
  classical
  by_cases hd : Disjoint S e.val
  · have hReq := required_in_universe S e hd
    have b := build_edge_conjunction index prev hBase _ hReq
    apply built_weaken (edgeCount n) (encode index) b _ (Nat.add_le_add_left (Finset.card_le_card hReq) _)
    rintro f (hf | rfl)
    · exact Or.inl hf
    · apply Or.inr
      funext G
      apply Bool.eq_iff_iff.mpr
      simp only [commonEdge, decide_eq_true_eq, common_edge_iff, hd, true_and]
  · apply built_weaken (edgeCount n) (encode index) prev _ (by omega)
    rintro f (hf | rfl)
    · exact hf
    · have hZero : commonEdge S e = fun _ => false :=
        funext fun G => by
          apply Bool.eq_iff_iff.mpr
          simp only [commonEdge, decide_eq_true_eq, common_edge_iff, hd, false_and,
            Bool.false_eq_true]
      rw [hZero]
      exact hBase _ (Or.inr (Or.inl rfl))

private theorem filter_card_index {n m : ℕ} (F : Finset (Finset (Fin n)))
    (idx : Fin m ≃ {s // s ∈ F}) (T : Finset (Finset (Fin n))) (hSub : T ⊆ F) :
    (Finset.univ.filter fun i => (idx i).val ∈ T).card = T.card := by
  apply Finset.card_bij (fun i _ => (idx i).val)
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro i _ j _ heq
    exact idx.injective (Subtype.ext heq)
  · intro x hx
    let i := idx.symm ⟨x, hSub hx⟩
    exact ⟨i, by simp [i, hx], by simp [i]⟩

private def passing {n r : ℕ} (k : ℕ) (S : Seed n r) (G : Edges (Fin n)) : Bool :=
  decide (S.val ∈ goodSeeds G k r)

/-- The uniform gate budget for evaluating one seed. -/
abbrev seedCost (n : ℕ) := edgeCount n * edgeCount n + 2 * edgeCount n * edgeCount n + edgeCount n + 1

private theorem build_seed {n k r budget : ℕ} (hk : k ≤ n) (index : Fin (edgeCount n) ≃ Edge n)
    {P : (Edges (Fin n) → Bool) → Prop}
    (prev : Built (edgeCount n) (encode index) budget P) (hBase : ∀ f, base n f → P f)
    (S : Seed n r) :
    Built (edgeCount n) (encode index) (budget + seedCost n) (fun f => P f ∨ f = passing k S) := by
  classical
  let es : List (Edge n) := (Finset.univ : Finset (Edge n)).toList
  have hLen : es.length = edgeCount n := by simp [es, edgeCount]
  have edgeBank := build_signals P (commonEdge S.val) (edgeCount n)
    (fun e _ P' hPrev hIncl => build_common_edge index hPrev (fun f hf => hIncl _ (hBase _ hf)) S.val e)
    budget prev es
  rw [hLen] at edgeBank
  let z (i : Fin (edgeCount n)) := commonEdge S.val (index i)
  let θ (G : Edges (Fin n)) := thr (edgeCount n) (edgeCount n) ((k - r).choose 2) (fun i => z i G)
  have hθ : (k - r).choose 2 ≤ edgeCount n := by
    simpa [edgeCount, edgeSet, pairs] using Nat.choose_le_choose 2 (show k - r ≤ n by omega)
  have positive := build_thresholds (K := edgeCount n) (encoded_length index) edgeBank
    (Or.inl (hBase _ (Or.inr (Or.inl rfl)))) (Or.inl (hBase _ (Or.inr (Or.inr rfl))))
    z (fun i => Or.inr ⟨index i, by simp [es], rfl⟩) (edgeCount n) le_rfl
  have seedSubset : pairs S.val ⊆ edgeSet n := by
    intro e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp he).2⟩
  have combined := build_edge_conjunction index positive
    (fun f hf => Or.inl (Or.inl (hBase _ hf))) _ seedSubset
  have result := built_and (edgeCount n) (encode index) (encoded_length index) combined
    (a := fun G => decide (pairs S.val ⊆ G)) (b := θ)
    (Or.inr rfl) (Or.inl (Or.inr ⟨(k-r).choose 2, hθ, rfl⟩))
  apply built_weaken (edgeCount n) (encode index) result _ ?_
  · rintro f (hf | rfl)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hf)))
    · apply Or.inr
      funext G
      have hSub : pairs (common G S.val) ∩ G ⊆ edgeSet n := by
        intro e he
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (Finset.mem_powersetCard.mp (Finset.mem_inter.mp he).1).2⟩
      have hCount : cnt (edgeCount n) (edgeCount n) (fun i => z i G) = (pairs (common G S.val) ∩ G).card := by
        rw [cnt_full]
        simpa [z, commonEdge] using filter_card_index (edgeSet n) index _ hSub
      simp [θ, thr, hCount, passing, goodSeeds, S.property]
  · have hCard := Finset.card_le_card seedSubset
    unfold seedCost edgeCount
    omega

/-- The local seed separator has a finite fan-in-two monotone circuit with the advertised gate count. -/
theorem exists_separator_circuit (n k r : ℕ) (hk : k ≤ n)
    (index : Fin (edgeCount n) ≃ Edge n) : ∃ C : Circuit,
    Mono C.gates ∧ C.size ≤ 2 + seedCount n r * seedCost n + 2 * seedCount n r * seedCount n r ∧
      ∀ G, C.eval (encode index G) = true ↔ Accepts G k r := by
  classical
  let seeds : List (Seed n r) := (Finset.univ : Finset (Seed n r)).toList
  have hLen : seeds.length = seedCount n r := by simp [seeds, seedCount]
  let idx : Fin (seedCount n r) ≃ Seed n r :=
    Fintype.equivOfCardEq (by simp [seedCount])
  have allSeeds := build_signals (base n) (passing k) (seedCost n)
    (fun S _ _ hPrev hIncl => build_seed hk index hPrev hIncl S) 2 (build_base index) seeds
  rw [hLen] at allSeeds
  let z (i : Fin (seedCount n r)) := passing k (idx i)
  have built := build_thresholds (K := seedCount n r) (encoded_length index) allSeeds
    (Or.inl (Or.inr (Or.inl rfl))) (Or.inl (Or.inr (Or.inr rfl)))
    z (fun i => Or.inr ⟨idx i, by simp [seeds], rfl⟩) (seedCount n r) le_rfl
  have hTarget : k.choose r ≤ seedCount n r := by simpa [seedCount] using Nat.choose_le_choose r hk
  obtain ⟨gs, hMono, hSize, hAvail⟩ := built
  obtain ⟨out, _, hEval⟩ := hAvail _ (Or.inr ⟨k.choose r, hTarget, rfl⟩)
  refine ⟨⟨gs, out⟩, hMono, hSize, ?_⟩
  intro G
  change (W gs (encode index G)).getD out false = true ↔ Accepts G k r
  rw [hEval G]
  have hSubset : goodSeeds G k r ⊆ (Finset.univ : Finset (Fin n)).powersetCard r :=
    fun _ h => (Finset.mem_filter.mp h).1
  have hCount : cnt (seedCount n r) (seedCount n r) (fun i => z i G) = (goodSeeds G k r).card := by
    rw [cnt_full]
    simpa only [z, passing, decide_eq_true_eq] using
      filter_card_index _ idx (goodSeeds G k r) hSubset
  change (decide (k.choose r ≤ cnt (seedCount n r) (seedCount n r) (fun i => z i G)) = true ↔
    Accepts G k r)
  simp only [hCount, decide_eq_true_eq, Accepts]

end PEqualNP.Outside.L_clb_902_aux

namespace PEqualNP.Outside.L_clb_902_aux

/-! Finite bounds for uniform fixed-size backgrounds. -/

open scoped BigOperators

/-- Compare the two binomial coefficients by bounding inclusion without replacement. -/
theorem choose_ratio_bound {a b : ℕ} (hab : a ≤ b) (h : ℕ) :
    (a.choose h : ℚ) ≤ (b.choose h : ℚ) * ((a : ℚ) / b) ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    by_cases ha : h + 1 ≤ a
    · have hha : h ≤ a := by omega
      have hhb : h ≤ b := by omega
      have hb : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
      have hp : (0 : ℚ) ≤ (a : ℚ) / b := by positivity
      have hfactor : (a - h : ℕ) ≤ ((a : ℚ) / b) * (b - h : ℕ) := by
        rw [Nat.cast_sub hha, Nat.cast_sub hhb, div_mul_eq_mul_div]
        apply (le_div_iff₀ hb).2
        have hAB : (a : ℚ) ≤ b := by exact_mod_cast hab
        nlinarith [mul_nonneg (show (0 : ℚ) ≤ h by positivity) (sub_nonneg.mpr hAB)]
      have hEqA : (a.choose (h + 1) : ℚ) * ((h : ℚ) + 1) =
          (a.choose h : ℚ) * (a - h : ℕ) := by exact_mod_cast Nat.choose_succ_right_eq a h
      have hEqB : (b.choose (h + 1) : ℚ) * ((h : ℚ) + 1) =
          (b.choose h : ℚ) * (b - h : ℕ) := by exact_mod_cast Nat.choose_succ_right_eq b h
      apply (mul_le_mul_iff_right₀ (show (0 : ℚ) < h + 1 by positivity)).mp
      calc
        _ = (a.choose h : ℚ) * (a - h : ℕ) := by rw [mul_comm, hEqA]
        _ ≤ ((b.choose h : ℚ) * ((a : ℚ) / b) ^ h) * (((a : ℚ) / b) * (b - h : ℕ)) :=
          mul_le_mul ih hfactor (by positivity) (by positivity)
        _ = ((b.choose h : ℚ) * (b - h : ℕ)) *
            (((a : ℚ) / b) ^ h * ((a : ℚ) / b)) := by ring
        _ = ((b.choose (h + 1) : ℚ) * ((h : ℚ) + 1)) *
            (((a : ℚ) / b) ^ h * ((a : ℚ) / b)) := by rw [hEqB]
        _ = ((h : ℚ) + 1) * ((b.choose (h + 1) : ℚ) * ((a : ℚ) / b) ^ (h + 1)) := by
          rw [pow_succ]
          ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : a < h + 1), Nat.cast_zero]
      positivity

/-- A fixed set of eligible edges is contained in at most a density power of the samples. -/
theorem fixed_size_contains {α : Type*} [DecidableEq α] (U W : Finset α) (s : ℕ)
    (hWU : W ⊆ U) (hs : s ≤ U.card) :
    (((U.powersetCard s).filter fun F => W ⊆ F).card : ℚ) ≤
      ((U.powersetCard s).card : ℚ) * ((s : ℚ) / U.card) ^ W.card := by
  by_cases hw : W.card ≤ s
  · rw [Finset.card_filter_powersetCard_subset W U s hWU hw, Finset.card_powersetCard]
    have hp : (0 : ℚ) < U.card.choose W.card := by
      exact_mod_cast Nat.choose_pos (hw.trans hs)
    have hId : (U.card.choose W.card : ℚ) * ((U.card - W.card).choose (s - W.card) : ℚ) =
        (U.card.choose s : ℚ) * (s.choose W.card : ℚ) := by
      exact_mod_cast (Nat.choose_mul (n := U.card) hw).symm
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      _ = (U.card.choose s : ℚ) * (s.choose W.card : ℚ) := hId
      _ ≤ (U.card.choose s : ℚ) *
          ((U.card.choose W.card : ℚ) * ((s : ℚ) / U.card) ^ W.card) :=
        mul_le_mul_of_nonneg_left (choose_ratio_bound hs W.card) (by positivity)
      _ = _ := by ring
  · have hEmpty : ((U.powersetCard s).filter fun F => W ⊆ F) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro F hF
      obtain ⟨hSize, hSub⟩ := Finset.mem_filter.mp hF
      exact hw ((Finset.card_le_card hSub).trans_eq (Finset.mem_powersetCard.mp hSize).2)
    rw [hEmpty, Finset.card_empty, Nat.cast_zero]
    positivity

variable {V : Type*} [DecidableEq V]

/-- All pairs crossing two disjoint vertex sets. -/
def crossingEdges (S T : Finset V) : Edges V :=
  (S ×ˢ T).image fun pair => ({pair.1, pair.2} : Finset V)

/-- Distinct cross pairs have distinct unordered edge encodings. -/
theorem card_crossing_edges {S T : Finset V} (hST : Disjoint S T) :
    (crossingEdges S T).card = S.card * T.card := by
  rw [crossingEdges, Finset.card_image_of_injOn, Finset.card_product]
  intro x hx y hy he
  obtain ⟨hxS, hxT⟩ := Finset.mem_product.mp hx
  obtain ⟨hyS, hyT⟩ := Finset.mem_product.mp hy
  change ({x.1, x.2} : Finset V) = {y.1, y.2} at he
  have hFirst : x.1 = y.1 := by
    have h : x.1 ∈ ({y.1, y.2} : Finset V) := by rw [← he]; simp
    rcases (by simpa using h : x.1 = y.1 ∨ x.1 = y.2) with hf | hf
    · exact hf
    · exact False.elim (Finset.disjoint_left.mp hST hxS (hf ▸ hyT))
  have hSecond : x.2 = y.2 := by
    have h : x.2 ∈ ({y.1, y.2} : Finset V) := by rw [← he]; simp
    rcases (by simpa using h : x.2 = y.1 ∨ x.2 = y.2) with hf | hf
    · exact False.elim (Finset.disjoint_left.mp hST hyS (hf ▸ hxT))
    · exact hf
  exact Prod.ext hFirst hSecond

/-- Double-count the prescribed witnesses to bound a set of bad samples. -/
theorem fixed_size_witness_bound {α J : Type*} [DecidableEq α] (U : Finset α) (s : ℕ)
    (hs : s ≤ U.card) (bad : Finset (Finset α)) (hBad : bad ⊆ U.powersetCard s)
    (witnesses : Finset J) (req : J → Finset α) (a e : ℕ)
    (hReq : ∀ j ∈ witnesses, req j ⊆ U ∧ (req j).card = e)
    (hMultiplicity : ∀ x ∈ bad, a ≤ (witnesses.filter fun j => req j ⊆ x).card) :
    (a : ℚ) * (bad.card : ℚ) ≤ (witnesses.card : ℚ) *
      ((U.powersetCard s).card : ℚ) * ((s : ℚ) / U.card) ^ e := by
  classical
  let Ω := U.powersetCard s
  let f (x : Finset α) (j : J) : ℚ := if req j ⊆ x then 1 else 0
  calc
    _ = ∑ _x ∈ bad, (a : ℚ) := by simp [mul_comm]
    _ ≤ ∑ x ∈ bad, ∑ j ∈ witnesses, f x j := by
      apply Finset.sum_le_sum
      intro x hx
      simpa [f] using (show (a : ℚ) ≤ ((witnesses.filter fun j => req j ⊆ x).card : ℚ) by
        exact_mod_cast hMultiplicity x hx)
    _ ≤ ∑ x ∈ Ω, ∑ j ∈ witnesses, f x j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hBad
      intro x _ _
      apply Finset.sum_nonneg
      intro j _
      unfold f
      split <;> norm_num
    _ = ∑ j ∈ witnesses, ((Ω.filter fun x => req j ⊆ x).card : ℚ) := by
      rw [Finset.sum_comm]
      simp [f]
    _ ≤ ∑ _j ∈ witnesses, ((U.powersetCard s).card : ℚ) * ((s : ℚ) / U.card) ^ e := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hSub, hCard⟩ := hReq j hj
      simpa [Ω, hCard] using fixed_size_contains U (req j) s hSub hs
    _ = _ := by simp [mul_assoc]

variable [Fintype V]

private theorem singleton_requirement {S : Finset V} {v : V} (hv : v ∉ S) {W : Edges V} :
    crossingEdges S {v} ⊆ W ↔ ∀ u ∈ S, ({u, v} : Finset V) ∈ W := by
  constructor
  · intro hm u hu
    exact hm (Finset.mem_image.mpr ⟨(u,v), Finset.mem_product.mpr ⟨hu, by simp⟩, rfl⟩)
  · intro hm e he
    obtain ⟨⟨u,w⟩, h, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hu, hw⟩ := Finset.mem_product.mp h
    have hwv : w = v := Finset.mem_singleton.mp hw
    simpa [hwv] using hm u hu

/-- High block degree forces many small witnesses, so it admits a binomial moment bound. -/
theorem fixed_size_degree_bound (U : Edges V) (s : ℕ) (hs : s ≤ U.card)
    (B : Finset V) (v : V) (hv : v ∉ B) (h d : ℕ)
    (hEligible : ∀ u ∈ B, ({u,v} : Finset V) ∈ U) :
    ((d + 1).choose h : ℚ) *
        (((U.powersetCard s).filter fun W => d < (blockNeighbors W B v).card).card : ℚ) ≤
      (B.card.choose h : ℚ) * ((U.powersetCard s).card : ℚ) * ((s : ℚ) / U.card) ^ h := by
  classical
  rw [← Finset.card_powersetCard h B]
  apply fixed_size_witness_bound U s hs _ (Finset.filter_subset _ _) (B.powersetCard h)
    (fun R => crossingEdges R {v}) ((d + 1).choose h) h
  · intro R hR
    obtain ⟨hSub, hSize⟩ := Finset.mem_powersetCard.mp hR
    refine ⟨(singleton_requirement (fun hvR => hv (hSub hvR))).mpr
      (fun u hu => hEligible u (hSub hu)), ?_⟩
    have hDis : Disjoint R ({v} : Finset V) := Finset.disjoint_left.mpr fun w hw hwv =>
      hv (Finset.mem_singleton.mp hwv ▸ hSub hw)
    rw [card_crossing_edges hDis, Finset.card_singleton, mul_one, hSize]
  · intro W hW
    have hDeg := (Finset.mem_filter.mp hW).2
    have hAll : (blockNeighbors W B v).powersetCard h ⊆ (B.powersetCard h).filter
        (fun R => crossingEdges R {v} ⊆ W) := by
      intro R hR
      obtain ⟨hSub, hSize⟩ := Finset.mem_powersetCard.mp hR
      have hRB : R ⊆ B := hSub.trans (Finset.filter_subset _ _)
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hRB, hSize⟩,
        (singleton_requirement (fun hvR => hv (hRB hvR))).mpr
          (fun u hu => (Finset.mem_filter.mp (hSub hu)).2)⟩
    have hle := Nat.choose_le_choose h (Nat.succ_le_iff.mpr hDeg)
    exact hle.trans ((Finset.card_powersetCard h _ ▸ Finset.card_le_card hAll))

/-- A large common neighborhood requires a full rectangle of sampled pairs. -/
theorem fixed_size_codegree_bound (U : Edges V) (s : ℕ) (hs : s ≤ U.card) (h t : ℕ) :
    (((U.powersetCard s).filter fun W => ∃ R : Finset V,
        R.card = h ∧ t < (common W R).card).card : ℚ) ≤
      ((Fintype.card V).choose h : ℚ) * ((Fintype.card V).choose (t+1) : ℚ) *
        ((U.powersetCard s).card : ℚ) * ((s : ℚ) / U.card) ^ (h*(t+1)) := by
  classical
  let base := (Finset.univ : Finset V).powersetCard h ×ˢ
    (Finset.univ : Finset V).powersetCard (t+1)
  let witnesses := base.filter fun p => Disjoint p.1 p.2 ∧ crossingEdges p.1 p.2 ⊆ U
  let req := fun p : Finset V × Finset V => crossingEdges p.1 p.2
  have hWitness : ∀ p ∈ witnesses, req p ⊆ U ∧ (req p).card = h * (t+1) := by
    intro p hp
    obtain ⟨hp0, hDis, hSub⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp0
    refine ⟨hSub, ?_⟩
    unfold req
    rw [card_crossing_edges hDis, (Finset.mem_powersetCard.mp h1).2,
      (Finset.mem_powersetCard.mp h2).2]
  have hMult : ∀ W ∈ (U.powersetCard s).filter (fun W => ∃ R : Finset V,
        R.card = h ∧ t < (common W R).card),
      1 ≤ (witnesses.filter fun p => req p ⊆ W).card := by
    intro W hW
    obtain ⟨hSample, R, hR, hBig⟩ := Finset.mem_filter.mp hW
    obtain ⟨T, hTC, hT⟩ := Finset.exists_subset_card_eq (Nat.succ_le_iff.mpr hBig)
    have hDis : Disjoint R T := Finset.disjoint_left.mpr fun v hvR hvT =>
      (mem_common.mp (hTC hvT)).1 hvR
    have hEdges : req (R,T) ⊆ W := by
      intro e he
      obtain ⟨⟨u,v⟩, huv, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      exact (mem_common.mp (hTC hv)).2 u hu
    apply Finset.card_pos.mpr
    refine ⟨(R,T), Finset.mem_filter.mpr ⟨?_, hEdges⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hR⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩⟩,
        hDis, hEdges.trans (Finset.mem_powersetCard.mp hSample).1⟩
  have hb := fixed_size_witness_bound U s hs _ (Finset.filter_subset _ _) witnesses req 1 _
    hWitness hMult
  rw [Nat.cast_one, one_mul] at hb
  refine hb.trans ?_
  gcongr
  have hw : witnesses.card ≤ base.card := Finset.card_filter_le _ _
  exact_mod_cast (show witnesses.card ≤ (Fintype.card V).choose h *
    (Fintype.card V).choose (t + 1) by simpa [base] using hw)

end PEqualNP.Outside.L_clb_902_aux

namespace PEqualNP.Outside.L_clb_902_aux

/-! The finite six-defect theorem, including the circuit and the fixed-size failure bound. -/

open PEqualNP.CircuitLowerBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The uniform background samples use all vertex pairs except edges internal to a block. -/
def backgroundPairs (B : Fin 3 → Finset V) : Edges V :=
  pairs Finset.univ \ Finset.univ.biUnion (fun i => pairs (B i))

private theorem pair_in_background (B : Fin 3 → Finset V) {u v : V} (hne : u ≠ v)
    (hOutside : ∀ i, u ∉ B i ∨ v ∉ B i) : ({u, v} : Finset V) ∈ backgroundPairs B := by
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hne]⟩, ?_⟩
  intro hi
  obtain ⟨i, _, hIn⟩ := Finset.mem_biUnion.mp hi
  have hsub := (Finset.mem_powersetCard.mp hIn).1
  exact (hOutside i).elim (fun hu => hu (hsub (by simp))) (fun hv => hv (hsub (by simp)))

/-- Fraction bound before instantiating the logarithmic seed parameters. -/
def backgroundError (N k s M h t d : ℕ) : ℚ :=
  (3 * (N : ℚ)) * ((k.choose h : ℚ) * ((s : ℚ) / M) ^ h / ((d + 1).choose h : ℚ)) +
  (N.choose h : ℚ) * (N.choose (t+1) : ℚ) * ((s : ℚ) / M) ^ (h * (t+1))

noncomputable def exceptionalBackgrounds (B : Fin 3 → Finset V) (s h t d : ℕ) :
    Finset (Edges V) := by
  classical
  exact ((backgroundPairs B).powersetCard s).filter fun W => ¬ BackgroundBounds W B h t d

/-- There are few exceptional backgrounds, uniformly in the placement of the three blocks. -/
theorem bound_exceptional_backgrounds (B : Fin 3 → Finset V) (k s h t d : ℕ)
    (hCard : ∀ i, (B i).card = k) (hDis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hs : s ≤ (backgroundPairs B).card) (hhd : h ≤ d + 1) :
    ((exceptionalBackgrounds B s h t d).card : ℚ) ≤
      (((backgroundPairs B).powersetCard s).card : ℚ) *
        backgroundError (Fintype.card V) k s (backgroundPairs B).card h t d := by
  classical
  let U := backgroundPairs B
  let Ω := U.powersetCard s
  let p : ℚ := (s : ℚ) / U.card
  let badDegree (i : Fin 3 × V) := Ω.filter fun W =>
    i.2 ∉ B i.1 ∧ d < (blockNeighbors W (B i.1) i.2).card
  let badCommon := Ω.filter fun W => ∃ R : Finset V, R.card = h ∧ t < (common W R).card
  let degBound := ((k.choose h : ℚ) * p ^ h / ((d + 1).choose h : ℚ))
  let comBound := ((Fintype.card V).choose h : ℚ) * ((Fintype.card V).choose (t+1) : ℚ) *
    p ^ (h*(t+1))
  have hCover : exceptionalBackgrounds B s h t d ⊆
      Finset.univ.biUnion badDegree ∪ badCommon := by
    intro W hW
    obtain ⟨hsamp, hFail⟩ := Finset.mem_filter.mp hW
    by_contra hOut
    apply hFail
    have hb : ∀ R : Finset V, R.card = h → (common W R).card ≤ t := by
      intro R hR
      by_contra! hLarge
      exact hOut (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hsamp, R, hR, hLarge⟩)))
    refine ⟨?_, ?_, ?_⟩
    · intro i v hv
      by_contra! hLarge
      exact hOut (Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
        ⟨(i,v), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hsamp, hv, hLarge⟩⟩)))
    · intro i R hR _
      exact (Finset.card_le_card Finset.inter_subset_left).trans (hb R hR)
    · intro R hR
      exact (Finset.card_le_card Finset.sdiff_subset).trans (hb R hR)
  have hDeg (i : Fin 3 × V) : ((badDegree i).card : ℚ) ≤ (Ω.card : ℚ) * degBound := by
    by_cases hOut : i.2 ∉ B i.1
    · have hEligi : ∀ u ∈ B i.1, ({u,i.2} : Finset V) ∈ U := by
        intro u hu
        have hne : u ≠ i.2 := fun he => hOut (by simpa only [he] using hu)
        apply pair_in_background B hne
        intro j
        by_cases hji : j = i.1
        · exact Or.inr (hji ▸ hOut)
        · exact Or.inl (Finset.disjoint_left.mp (hDis i.1 j (Ne.symm hji)) hu)
      have hDegree := fixed_size_degree_bound U s hs (B i.1) i.2 hOut h d hEligi
      have hpos : (0 : ℚ) < (d + 1).choose h := by exact_mod_cast Nat.choose_pos hhd
      rw [hCard i.1] at hDegree
      have hEvent : badDegree i = Ω.filter (fun W => d < (blockNeighbors W (B i.1) i.2).card) := by
        ext W
        simp [badDegree, hOut]
      rw [hEvent]
      unfold degBound
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hpos).mpr
      calc
        _ = ((d + 1).choose h : ℚ) *
            (((U.powersetCard s).filter fun W => d < (blockNeighbors W (B i.1) i.2).card).card : ℚ) := by
          rw [mul_comm]
        _ ≤ (k.choose h : ℚ) * (Ω.card : ℚ) * p ^ h := hDegree
        _ = _ := by ring
    · simp [badDegree, hOut]
      unfold degBound p
      positivity
  have hCom : (badCommon.card : ℚ) ≤ (Ω.card : ℚ) * comBound := calc
    _ ≤ ((Fintype.card V).choose h : ℚ) * ((Fintype.card V).choose (t+1) : ℚ) *
        (Ω.card : ℚ) * p ^ (h*(t+1)) := fixed_size_codegree_bound U s hs h t
    _ = _ := by unfold comBound; ring
  have hBigUnion : ((Finset.univ.biUnion badDegree).card : ℚ) ≤
      (3 * (Fintype.card V : ℚ)) * ((Ω.card : ℚ) * degBound) := calc
    _ ≤ ∑ i : Fin 3 × V, ((badDegree i).card : ℚ) := by
      exact_mod_cast (Finset.card_biUnion_le :
        (Finset.univ.biUnion badDegree).card ≤ ∑ i : Fin 3 × V, (badDegree i).card)
    _ ≤ ∑ _i : Fin 3 × V, (Ω.card : ℚ) * degBound :=
      Finset.sum_le_sum (fun i _ => hDeg i)
    _ = _ := by simp
  calc
    _ ≤ ((Finset.univ.biUnion badDegree ∪ badCommon).card : ℚ) := by
      exact_mod_cast Finset.card_le_card hCover
    _ ≤ ((Finset.univ.biUnion badDegree).card : ℚ) + (badCommon.card : ℚ) := by
      exact_mod_cast Finset.card_union_le _ _
    _ ≤ (3 * (Fintype.card V : ℚ)) * ((Ω.card : ℚ) * degBound) + (Ω.card : ℚ) * comBound :=
      by exact add_le_add hBigUnion hCom
    _ = _ := by unfold backgroundError degBound comBound p Ω U; ring

/-- The circuit is one-sided and works simultaneously for every incomplete block filling. -/
theorem six_defect_separator (n k r h t d : ℕ) (hk : k ≤ n) (sizes : SeedSizes k r)
    (index : Fin (edgeCount n) ≃ Edge n) (hSeed : 2 * h ≤ r) (htd : t ≤ d)
    (hSmall : d + 3 * t < k - r) (hBudget : (3*n) * d.choose r < k.choose r) :
    ∃ C : Circuit,
      Mono C.gates ∧ C.size ≤ 2 + seedCount n r * seedCost n + 2 * seedCount n r * seedCount n r ∧
      (∀ G K, K.card = k → IsClique G K → C.eval (encode index G) = true) ∧
      ∀ (B : Fin 3 → Finset (Fin n)) (s : ℕ),
        (∀ i, (B i).card = k) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
        s ≤ (backgroundPairs B).card → h ≤ d + 1 →
        ∃ bad : Finset (Edges (Fin n)),
          ((bad.card : ℚ) ≤ (((backgroundPairs B).powersetCard s).card : ℚ) *
            backgroundError n k s (backgroundPairs B).card h t d) ∧
          ∀ W ∈ (backgroundPairs B).powersetCard s, W ∉ bad → ∀ G,
            (∀ i, ¬ IsClique G (B i)) →
            (∀ u v, (∀ i, u ∉ B i ∨ v ∉ B i) → ({u,v} : Finset (Fin n)) ∈ G →
              ({u,v} : Finset (Fin n)) ∈ W) → C.eval (encode index G) = false := by
  classical
  obtain ⟨C, hMono, hCsize, hC⟩ := exists_separator_circuit n k r hk index
  refine ⟨C, hMono, hCsize, fun G K hK hClique => (hC G).mpr (accepts_clique K hClique hK), ?_⟩
  intro B s hCard hDis hs hhd
  refine ⟨exceptionalBackgrounds B s h t d, ?_, ?_⟩
  · simpa using bound_exceptional_backgrounds B k s h t d hCard hDis hs hhd
  · intro W hW hGood G hi hCross
    have hb : BackgroundBounds W B h t d := by
      by_contra hb
      exact hGood (Finset.mem_filter.mpr ⟨hW, hb⟩)
    apply Bool.eq_false_iff.mpr
    intro hTrue
    have hAccept := (hC G).mp hTrue
    exact rejects_from_background_bounds sizes B hCard hDis hi
      (preserve_background_bounds hb hCross hDis) hSeed htd hSmall (by simpa using hBudget) hAccept


end PEqualNP.Outside.L_clb_902_aux

theorem PEqualNP.Outside.L_clb_902 :
  ∀ (n k r h t d : ℕ),
    let V := Fin n
    let Graph := Finset (Finset V)
    let allEdges := (Finset.univ : Finset V).powersetCard 2
    let edgeCount := allEdges.card
    let seedCount := ((Finset.univ : Finset V).powersetCard r).card
    let seedCost := edgeCount * edgeCount + 2 * edgeCount * edgeCount + edgeCount + 1
    let background := fun (B : Fin 3 → Finset V) =>
      allEdges \ Finset.univ.biUnion (fun i => (B i).powersetCard 2)
    let failure := fun (s M : ℕ) =>
      (3 * (n : ℚ)) * ((k.choose h : ℚ) * ((s : ℚ) / M) ^ h / ((d + 1).choose h : ℚ)) +
      (n.choose h : ℚ) * (n.choose (t + 1) : ℚ) * ((s : ℚ) / M) ^ (h * (t + 1))
    k ≤ n → (2 ≤ k - r ∧ 0 < r) →
    ∀ (index : Fin edgeCount ≃ {e // e ∈ allEdges}),
      let input := fun (G : Graph) => List.ofFn (fun j => decide ((index j).val ∈ G))
      2 * h ≤ r → t ≤ d → d + 3 * t < k - r → (3 * n) * d.choose r < k.choose r →
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        (∀ g ∈ C.gates,
          g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
            PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
            g.inputs.length ≤ 2) ∧
        C.size ≤ 2 + seedCount * seedCost + 2 * seedCount * seedCount ∧
        (∀ (G : Graph) (K : Finset V), K.card = k → K.powersetCard 2 ⊆ G →
          C.eval (input G) = true) ∧
        ∀ (B : Fin 3 → Finset V) (s : ℕ),
          (∀ i, (B i).card = k) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
          s ≤ (background B).card → h ≤ d + 1 →
          ∃ bad : Finset Graph,
            ((bad.card : ℚ) ≤ (((background B).powersetCard s).card : ℚ) *
              failure s (background B).card) ∧
            ∀ W ∈ (background B).powersetCard s, W ∉ bad → ∀ (G : Graph),
              (∀ i, ¬ ((B i).powersetCard 2 ⊆ G)) →
              (∀ u v, (∀ i, u ∉ B i ∨ v ∉ B i) → ({u, v} : Finset V) ∈ G →
                ({u, v} : Finset V) ∈ W) → C.eval (input G) = false := by
  intro n k r h t d
  dsimp only
  intro hk hSizes index hSeed htd hSmall hBudget
  exact PEqualNP.Outside.L_clb_902_aux.six_defect_separator n k r h t d hk
    ⟨hSizes.1, hSizes.2⟩ index hSeed htd hSmall hBudget
