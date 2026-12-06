import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60503

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

lemma getD_append_singleton {α : Type*} (l : List α) (x d : α) (i : Nat) :
    (l ++ [x]).getD i d = if i < l.length then l.getD i d else if i = l.length then x else d := by
  simp only [List.getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hnone : ([x] : List α)[i - l.length]? = none :=
      List.getElem?_eq_none (by simp; omega)
    rw [hnone]; rfl

lemma getD_big {α : Type*} (l : List α) (d : α) (i : Nat) (h : l.length ≤ i) : l.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none h]

lemma getD_map_eval {α : Type*} (L : List (α → Bool)) (x : α) (m : ℕ) (hm : m < L.length) :
    (L.map fun g => g x).getD m false = L[m] x := by
  simp [List.getD_eq_getElem?_getD, hm]

lemma wires_snoc (C : Circuit) (g : Gate) (o : ℕ) (x : List Bool) :
    (⟨C.gates ++ [g], o⟩ : Circuit).wires x =
      C.wires x ++ [g.op.eval (g.inputs.map fun i => (C.wires x).getD i false)] := by
  simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma wires_length (C : Circuit) (x : List Bool) : (C.wires x).length = x.length + C.size := by
  unfold Circuit.wires Circuit.size
  generalize C.gates = gs
  induction gs generalizing x with
  | nil => simp
  | cons g t ih => simp only [List.foldl_cons]; rw [ih]; simp; omega

lemma wires_prefix (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < x.length) :
    (C.wires x).getD j false = x.getD j false := by
  unfold Circuit.wires
  generalize C.gates = gs
  induction gs generalizing x with
  | nil => rfl
  | cons g t ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by simp; omega), getD_append_singleton]
    simp only [hj, ↓reduceIte]

lemma wires_mono (C : Circuit) (hC : Monotone2 C) :
    ∀ x y : List Bool, x.length = y.length → (∀ j, x.getD j false = true → y.getD j false = true) →
      ∀ j, (C.wires x).getD j false = true → (C.wires y).getD j false = true := by
  have hg : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg; have := (hC g hg).1; simpa using this
  unfold Circuit.wires
  generalize C.gates = gs at hg
  induction gs with
  | nil => intro x y _ h; exact h
  | cons g t ih =>
    intro x y hl h
    simp only [List.foldl_cons]
    apply ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) _ _ (by simp [hl])
    intro j
    rw [getD_append_singleton, getD_append_singleton, hl]
    split_ifs with h1 h2
    · exact h j
    · rcases hg g (by simp) with hop | hop
      · rw [hop]; simp only [GateOp.eval]; intro hv
        rw [List.all_eq_true] at hv ⊢
        intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
        have := hv (x.getD i false) (List.mem_map.2 ⟨i, hi, rfl⟩)
        simpa using h i (by simpa using this)
      · rw [hop]; simp only [GateOp.eval]; intro hv
        rw [List.any_eq_true] at hv ⊢
        obtain ⟨b, hb, hbt⟩ := hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
        exact ⟨y.getD i false, List.mem_map.2 ⟨i, hi, rfl⟩, by simpa using h i (by simpa using hbt)⟩
    · exact id

section has
variable {α : Type*} (L : List (α → Bool)) (A : α → Prop)

def Has (C : Circuit) (f : α → Bool) : Prop :=
  ∃ j < L.length + C.size, ∀ x, A x → (C.wires (L.map fun g => g x)).getD j false = f x

def Good (C : Circuit) : Prop := Monotone2 C ∧ ReadsBack L.length C

lemma good_nil : Good L ⟨[], 0⟩ :=
  ⟨fun g hg => by simp at hg, fun j hj => by simp at hj⟩

lemma has_input (C : Circuit) (g : α → Bool) (hg : g ∈ L) : Has L A C g := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
  refine ⟨k, by omega, fun x _ => ?_⟩
  rw [wires_prefix _ _ _ (by simpa using hk), getD_map_eval L x k hk]

lemma has_gate (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (C : Circuit) (hC : Good L C)
    (f1 f2 : α → Bool) (h1 : Has L A C f1) (h2 : Has L A C f2) :
    ∃ C', Good L C' ∧ (∀ f, Has L A C f → Has L A C' f) ∧
      Has L A C' (fun x => op.eval [f1 x, f2 x]) := by
  obtain ⟨j1, hj1, e1⟩ := h1
  obtain ⟨j2, hj2, e2⟩ := h2
  refine ⟨⟨C.gates ++ [⟨op, [j1, j2]⟩], C.output⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro g hg
    rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hC.1 g hg
    · refine ⟨?_, by simp⟩
      rcases hop with rfl | rfl <;> simp
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    unfold gateAt at hi
    simp only at hi
    rw [getD_append_singleton] at hi
    split_ifs at hi with h3 h4
    · exact hC.2 j h3 i hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      unfold Circuit.size at hj1 hj2
      rcases hi with rfl | rfl <;> omega
    · omega
  · rintro f ⟨j, hj, e⟩
    refine ⟨j, ?_, fun x hx => ?_⟩
    · simp only [Circuit.size, List.length_append, List.length_singleton]
      unfold Circuit.size at hj; omega
    · have hj' : j < (C.wires (L.map fun g => g x)).length := by rw [wires_length]; simpa using hj
      rw [wires_snoc C _ C.output, getD_append_singleton]
      simp only [hj', ↓reduceIte]
      exact e x hx
  · refine ⟨L.length + C.size, by simp [Circuit.size], fun x hx => ?_⟩
    have hl : (C.wires (L.map fun g => g x)).length = L.length + C.size := by rw [wires_length]; simp
    rw [wires_snoc C _ C.output, getD_append_singleton, hl]
    simp only [lt_irrefl, ↓reduceIte, List.map_cons, List.map_nil]
    rw [e1 x hx, e2 x hx]

lemma has_and (T : Finset (α → Bool)) (hT : ∀ g ∈ T, g ∈ L) (htrue : (fun _ => true) ∈ L) :
    ∀ C, Good L C → ∃ C', Good L C' ∧ (∀ f, Has L A C f → Has L A C' f) ∧
      ∃ f, (∀ x, f x = true ↔ ∀ g ∈ T, g x = true) ∧ Has L A C' f := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro C hC
    exact ⟨C, hC, fun f h => h, fun _ => true, by simp, has_input L A C _ htrue⟩
  | @insert g T hg ih =>
    intro C hC
    obtain ⟨C1, hC1, hm1, f1, hf1, hT1⟩ :=
      ih (fun g' hg' => hT g' (Finset.mem_insert_of_mem hg')) C hC
    obtain ⟨C2, hC2, hm2, h2⟩ := has_gate L A GateOp.and (Or.inl rfl) C1 hC1 _ _ hT1
      (has_input L A C1 g (hT g (Finset.mem_insert_self g T)))
    refine ⟨C2, hC2, fun f h => hm2 f (hm1 f h), _, ?_, h2⟩
    intro x
    simp [GateOp.eval, hf1, Finset.forall_mem_insert, and_comm]

lemma has_or {ι : Type*} (S : Finset ι) (T : ι → Finset (α → Bool)) (hT : ∀ s ∈ S, ∀ g ∈ T s, g ∈ L)
    (htrue : (fun _ => true) ∈ L) (hfalse : (fun _ => false) ∈ L) :
    ∀ C, Good L C → ∃ C', Good L C' ∧ (∀ f, Has L A C f → Has L A C' f) ∧
      ∃ f, (∀ x, f x = true ↔ ∃ s ∈ S, ∀ g ∈ T s, g x = true) ∧ Has L A C' f := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro C hC
    exact ⟨C, hC, fun f h => h, fun _ => false, by simp, has_input L A C _ hfalse⟩
  | @insert s S hs ih =>
    intro C hC
    obtain ⟨C1, hC1, hm1, f1, hf1, h1⟩ :=
      ih (fun s' hs' => hT s' (Finset.mem_insert_of_mem hs')) C hC
    obtain ⟨C2, hC2, hm2, f2, hf2, h2⟩ :=
      has_and L A (T s) (hT s (Finset.mem_insert_self s S)) htrue C1 hC1
    obtain ⟨C3, hC3, hm3, h3⟩ := has_gate L A GateOp.or (Or.inr rfl) C2 hC2 _ _ (hm2 _ h1) h2
    refine ⟨C3, hC3, fun f h => hm3 f (hm2 f (hm1 f h)), _, ?_, h3⟩
    intro x
    simp only [GateOp.eval, List.any_cons, List.any_nil, id, Bool.or_false, Bool.or_eq_true, hf1, hf2,
      Finset.exists_mem_insert]
    exact or_comm

end has
section cube
variable {n : ℕ}

def fbit (i : Fin n) (x : Finset (Fin n)) : Bool := decide (i ∈ x)
def fneg (i : Fin n) (x : Finset (Fin n)) : Bool := !(fbit i x)
def fraw : Finset (Finset (Fin n) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image fbit
def fflip (i : Fin n) (x : Finset (Fin n)) : Finset (Fin n) := if i ∈ x then x.erase i else insert i x
def fmargin (v : Finset (Fin n) → ℕ) (i : Fin n) : ℕ :=
  ∑ x ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x), min (v x) (v (fflip i x))
def fprotects (i : Fin n) (k : Nat) (w : Finset (Fin n) → Nat) : Prop :=
    ∀ lost : Finset (Fin n) → Nat, (∑ x, lost x) < k → ∀ (S : Finset (Fin n)) (p : Nat),
      (Finset.univ.erase i) ⊆ S →
      (let L := (fraw ∪ S.image fneg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ target : Fin n, ∃ j < L.length+C.size,
          ∀ x : Finset (Fin n), lost x < w x → (C.wires (L.map (fun g => g x))).getD j false = fneg target x) ↔
        S = Finset.univ)

lemma fflip_of_not_mem (i : Fin n) (x : Finset (Fin n)) (h : i ∉ x) : fflip i x = insert i x := by
  simp [fflip, h]

lemma sum_split (i : Fin n) (g : Finset (Fin n) → ℕ) :
    ∑ x, g x = ∑ x ∈ Finset.univ.filter (fun x => i ∉ x), (g x + g (insert i x)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => i ∉ x)]
  congr 1
  symm
  apply Finset.sum_nbij' (fun x => insert i x) (fun y => y.erase i)
  · intro x hx; simp
  · intro y hy; simp
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.erase_insert hx
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hy
    exact Finset.insert_erase hy
  · intro x hx; rfl

lemma fmargin_eq (v : Finset (Fin n) → ℕ) (i : Fin n) :
    fmargin v i = ∑ x ∈ Finset.univ.filter (fun x => i ∉ x), min (v x) (v (insert i x)) := by
  unfold fmargin
  refine Finset.sum_congr rfl (fun x hx => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rw [fflip_of_not_mem i x hx]

lemma fraw_true : (fun _ => true : Finset (Fin n) → Bool) ∈ (fraw : Finset (Finset (Fin n) → Bool)) := by
  simp [fraw]

lemma fraw_false : (fun _ => false : Finset (Fin n) → Bool) ∈ (fraw : Finset (Finset (Fin n) → Bool)) := by
  simp [fraw]

lemma survivor_edge (i : Fin n) (k : ℕ) (v lost : Finset (Fin n) → ℕ) (hk : k ≤ fmargin v i)
    (hl : ∑ x, lost x < k) :
    ∃ x, i ∉ x ∧ lost x < v x ∧ lost (insert i x) < v (insert i x) := by
  by_contra H
  push Not at H
  have h1 : fmargin v i ≤ ∑ x, lost x := by
    rw [fmargin_eq, sum_split i lost]
    refine Finset.sum_le_sum (fun x hx => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases lt_or_ge (lost x) (v x) with h | h
    · have := H x hx h; have := min_le_right (v x) (v (insert i x)); omega
    · have := min_le_left (v x) (v (insert i x)); omega
  omega

lemma protects_iff (i : Fin n) (k : ℕ) (v : Finset (Fin n) → ℕ) :
    fprotects i k v ↔ k ≤ fmargin v i := by
  constructor
  · intro hp
    by_contra hk
    push Not at hk
    let lost : Finset (Fin n) → ℕ := fun x => if i ∉ x then (if v x ≤ v (insert i x) then v x else 0)
        else (if v (x.erase i) ≤ v x then 0 else v x)
    have hsum : ∑ x, lost x = fmargin v i := by
      rw [fmargin_eq, sum_split i lost]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [lost, Finset.mem_insert_self, not_true_eq_false, hx, not_false_eq_true, ↓reduceIte,
        Finset.erase_insert hx]
      split_ifs with h <;> omega
    have hkill : ∀ x, i ∉ x → lost x < v x → ¬ lost (insert i x) < v (insert i x) := by
      intro x hx h1 h2
      simp only [lost, hx, not_false_eq_true, ↓reduceIte] at h1
      simp only [lost, Finset.mem_insert_self, not_true_eq_false, ↓reduceIte, Finset.erase_insert hx] at h2
      split_ifs at h1 h2 <;> omega
    let S : Finset (Fin n) := Finset.univ.erase i
    let L := (fraw ∪ S.image fneg).toList
    let A : Finset (Fin n) → Prop := fun x => lost x < v x
    have htrue : (fun _ => true) ∈ L := by
      simp only [L, Finset.mem_toList, Finset.mem_union]; exact Or.inl fraw_true
    have hfalse : (fun _ => false) ∈ L := by
      simp only [L, Finset.mem_toList, Finset.mem_union]; exact Or.inl fraw_false
    let S0 := Finset.univ.filter (fun x0 : Finset (Fin n) => lost x0 < v x0 ∧ i ∉ x0)
    let T : Finset (Fin n) → Finset (Finset (Fin n) → Bool) := fun x0 =>
      x0.image fbit ∪ ((Finset.univ.erase i) \ x0).image fneg
    have hT : ∀ s ∈ S0, ∀ g ∈ T s, g ∈ L := by
      intro s _ g hg
      simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff] at hg
      simp only [L, Finset.mem_toList, Finset.mem_union, Finset.mem_image]
      rcases hg with ⟨j, _, rfl⟩ | ⟨j, ⟨hj, _⟩, rfl⟩
      · left; simp [fraw]
      · right; exact ⟨j, hj, rfl⟩
    obtain ⟨C, hC, -, f, hf, hfC⟩ := has_or L A S0 T hT htrue hfalse ⟨[], 0⟩ (good_nil L)
    have hfneg : ∀ x, A x → f x = fneg i x := by
      intro x hx
      by_cases hix : i ∈ x
      · have : fneg i x = false := by simp [fneg, fbit, hix]
        rw [this, Bool.eq_false_iff]
        intro hfx
        obtain ⟨s, hs, hall⟩ := (hf x).1 hfx
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hxs : x = insert i s := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [hix]
          · simp only [Finset.mem_insert, hji, false_or]
            constructor
            · intro hjx; by_contra hjs
              have := hall (fneg j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp [hji, hjs])))
              simp [fneg, fbit, hjx] at this
            · intro hjs
              have := hall (fbit j) (by simp [T]; exact Or.inl ⟨j, hjs, rfl⟩)
              simpa [fbit] using this
        subst hxs
        exact hkill s hs.2 hs.1 hx
      · have : fneg i x = true := by simp [fneg, fbit, hix]
        rw [this]
        refine (hf x).2 ⟨x, by simp [S0]; exact ⟨hx, hix⟩, fun g hg => ?_⟩
        simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff] at hg
        rcases hg with ⟨j, hj, rfl⟩ | ⟨j, ⟨_, hj⟩, rfl⟩
        · simp [fbit, hj]
        · simp [fneg, fbit, hj]
    have hmain := hp lost (by omega) S C.size (subset_refl _)
    simp only at hmain
    have hSne : S ≠ Finset.univ := by
      intro h; have : i ∈ S := by rw [h]; exact Finset.mem_univ i
      simp [S] at this
    apply hSne
    refine hmain.1 ⟨⟨C.gates, 0⟩, hC.1, hC.2, ?_, le_refl _, ?_⟩
    · show 0 < L.length + C.size
      have := List.length_pos_of_mem htrue; omega
    · intro target
      by_cases ht : target = i
      · subst ht
        obtain ⟨j, hj, e⟩ := hfC
        exact ⟨j, hj, fun x hx => (e x hx).trans (hfneg x hx)⟩
      · have hin : fneg target ∈ L := by
          simp only [L, Finset.mem_toList, Finset.mem_union, Finset.mem_image]
          right; exact ⟨target, by simp [S, ht], rfl⟩
        exact has_input L A C _ hin
  · intro hk lost hl S p hS
    simp only
    constructor
    · rintro ⟨C, hmono, -, -, -, htgt⟩
      by_contra hSu
      have hiS : i ∉ S := by
        intro hi; apply hSu
        ext j; simp only [Finset.mem_univ, iff_true]
        by_cases hj : j = i
        · rw [hj]; exact hi
        · exact hS (by simp [hj])
      obtain ⟨x0, hx0, hs0, hs1⟩ := survivor_edge i k v lost hk hl
      obtain ⟨j, -, e⟩ := htgt i
      have e0 := e x0 hs0
      have e1 := e (insert i x0) hs1
      have h0 : fneg i x0 = true := by simp [fneg, fbit, hx0]
      have h1 : fneg i (insert i x0) = false := by simp [fneg, fbit]
      rw [h0] at e0
      rw [h1] at e1
      set L := (fraw ∪ S.image fneg).toList
      have := wires_mono C hmono (L.map fun g => g x0) (L.map fun g => g (insert i x0)) (by simp)
        (fun m hm => ?_) j e0
      · rw [e1] at this; exact Bool.false_ne_true this
      · by_cases hmL : m < L.length
        · rw [getD_map_eval L _ m hmL] at hm ⊢
          have hmem : L[m] ∈ fraw ∪ S.image fneg := Finset.mem_toList.1 (List.getElem_mem hmL)
          generalize L[m] = g at hm hmem ⊢
          simp only [fraw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_univ, true_and] at hmem
          rcases hmem with ((rfl | rfl) | ⟨j', rfl⟩) | ⟨j', hj', rfl⟩
          · exact hm
          · rfl
          · simp only [fbit, decide_eq_true_eq] at hm ⊢; exact Finset.mem_insert_of_mem hm
          · have hji : j' ≠ i := fun h => hiS (h ▸ hj')
            simp only [fneg, fbit, Bool.not_eq_true', decide_eq_false_iff_not] at hm ⊢
            simp [hji, hm]
        · rw [getD_big _ _ _ (by simp; omega)] at hm; exact absurd hm Bool.false_ne_true
    · rintro rfl
      set L := (fraw ∪ (Finset.univ : Finset (Fin n)).image fneg).toList
      have htrue : (fun _ => true) ∈ L := by
        simp only [L, Finset.mem_toList, Finset.mem_union]; exact Or.inl fraw_true
      refine ⟨⟨[], 0⟩, (good_nil L).1, (good_nil L).2, ?_, by simp [Circuit.size], fun target => ?_⟩
      · show 0 < L.length + 0
        have := List.length_pos_of_mem htrue; omega
      · have hin : fneg target ∈ L := by
          simp only [L, Finset.mem_toList, Finset.mem_union, Finset.mem_image]
          right; exact ⟨target, Finset.mem_univ _, rfl⟩
        exact has_input L (fun x => lost x < v x) ⟨[], 0⟩ _ hin

end cube
section comb
variable {n : ℕ}

def fS (i : Fin n) : Finset (Finset (Fin n)) := Finset.univ.filter (fun x => i ∉ x)
def fw (t : ℕ) (z : Finset (Fin n)) (f : Finset (Fin n) → Bool) (x : Finset (Fin n)) : ℕ :=
  if x = z ∨ x = Finset.univ \ z then t else t/2 + (if f x then 1 else 0)
abbrev fZ (z x : Finset (Fin n)) : Prop := x = z ∨ x = Finset.univ \ z
def fR (z : Finset (Fin n)) (i : Fin n) : Finset (Finset (Fin n)) :=
  (fS i).filter (fun x => ¬ (fZ z x ∨ fZ z (insert i x)))
def fT (z : Finset (Fin n)) (i : Fin n) : Finset (Finset (Fin n)) :=
  (fS i).filter (fun x => fZ z x ∨ fZ z (insert i x))

lemma mem_fS {i : Fin n} {x : Finset (Fin n)} : x ∈ fS i ↔ i ∉ x := by simp [fS]

lemma card_fS (i : Fin n) : (fS i).card = 2^(n-1) := by
  have : fS i = ((Finset.univ : Finset (Fin n)).erase i).powerset := by
    ext x; simp only [mem_fS, Finset.mem_powerset]
    constructor
    · intro h y hy; exact Finset.mem_erase.2 ⟨fun e => h (e ▸ hy), Finset.mem_univ _⟩
    · intro h hi; simpa using h hi
  rw [this, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

lemma exists_ne (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, j ≠ i := by
  by_cases h : i.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩

lemma sdiff_sdiff_univ (x : Finset (Fin n)) : Finset.univ \ (Finset.univ \ x) = x := by
  ext j; simp

lemma fZ_compl (z y : Finset (Fin n)) : fZ z (Finset.univ \ y) ↔ fZ z y := by
  unfold fZ
  constructor
  · rintro (h | h)
    · right; rw [← h, sdiff_sdiff_univ]
    · left; have := congrArg (fun s => Finset.univ \ s) h; simpa [sdiff_sdiff_univ] using this
  · rintro (h | h)
    · right; rw [h]
    · left; rw [h, sdiff_sdiff_univ]

lemma not_both (hn : 2 ≤ n) (z : Finset (Fin n)) (i : Fin n) (x : Finset (Fin n)) (hx : i ∉ x) :
    ¬ (fZ z x ∧ fZ z (insert i x)) := by
  obtain ⟨j, hj⟩ := exists_ne hn i
  have hc : insert i x ≠ Finset.univ \ x := by
    intro e
    have := congrArg (fun s => j ∈ s) e
    simp [hj] at this
  have hc' : x ≠ Finset.univ \ insert i x := by
    intro e
    have := congrArg (fun s => j ∈ s) e
    simp [hj] at this
  have hne : x ≠ insert i x := by
    intro e; exact hx (e ▸ Finset.mem_insert_self i x)
  rintro ⟨h1 | h1, h2 | h2⟩
  · exact hne (h1.trans h2.symm)
  · apply hc; rw [h2, h1]
  · apply hc'; rw [h2]; exact h1
  · exact hne (h1.trans h2.symm)

lemma arith (t : ℕ) (ht : t % 2 = 1) (p q : Prop) [Decidable p] [Decidable q] (hpq : ¬ (p ∧ q))
    (a b : Bool) :
    min (if p then t else t/2 + (if a then 1 else 0)) (if q then t else t/2 + (if b then 1 else 0)) +
      min (if q then t else t/2 + (if !b then 1 else 0)) (if p then t else t/2 + (if !a then 1 else 0)) +
      (if ¬ (p ∨ q) ∧ a ≠ b then 1 else 0) = t := by
  by_cases hp : p <;> by_cases hq : q
  · exact absurd ⟨hp, hq⟩ hpq
  all_goals cases a <;> cases b <;> simp [hp, hq] <;> omega

lemma point (hn : 2 ≤ n) (t : ℕ) (ht : t % 2 = 1) (f : Finset (Fin n) → Bool)
    (hf : ∀ x, f (Finset.univ \ x) = !f x) (z : Finset (Fin n)) (i : Fin n) (x : Finset (Fin n))
    (hx : i ∉ x) :
    min (fw t z f x) (fw t z f (insert i x)) +
      min (fw t z f (Finset.univ \ insert i x)) (fw t z f (insert i (Finset.univ \ insert i x))) +
      (if ¬ (fZ z x ∨ fZ z (insert i x)) ∧ f x ≠ f (insert i x) then 1 else 0) = t := by
  have e1 : insert i (Finset.univ \ insert i x) = Finset.univ \ x := by
    ext j; by_cases hj : j = i
    · subst hj; simp [hx]
    · simp [hj]
  rw [e1]
  have c3 := fZ_compl z (insert i x)
  have c4 := fZ_compl z x
  unfold fw
  simp only [fZ] at c3 c4
  simp only [c3, c4, hf]
  exact arith t ht (fZ z x) (fZ z (insert i x)) (not_both hn z i x hx) (f x) (f (insert i x))

lemma sig_mem (i : Fin n) (x : Finset (Fin n)) : i ∉ Finset.univ \ insert i x := by simp

lemma sig_sig (i : Fin n) (x : Finset (Fin n)) (hx : i ∉ x) :
    Finset.univ \ insert i (Finset.univ \ insert i x) = x := by
  ext j; by_cases hj : j = i
  · subst hj; simp [hx]
  · simp [hj]

lemma core (hn : 2 ≤ n) (t : ℕ) (ht : t % 2 = 1) (f : Finset (Fin n) → Bool)
    (hf : ∀ x, f (Finset.univ \ x) = !f x) (z : Finset (Fin n)) (i : Fin n) :
    2 * fmargin (fw t z f) i + ((fR z i).filter (fun x => f x ≠ f (insert i x))).card =
      t * 2^(n-1) := by
  have hm : fmargin (fw t z f) i = ∑ x ∈ fS i, min (fw t z f x) (fw t z f (insert i x)) :=
    fmargin_eq _ _
  have hm2 : ∑ x ∈ fS i, min (fw t z f x) (fw t z f (insert i x)) =
      ∑ x ∈ fS i, min (fw t z f (Finset.univ \ insert i x))
        (fw t z f (insert i (Finset.univ \ insert i x))) := by
    apply Finset.sum_nbij' (fun x => Finset.univ \ insert i x) (fun x => Finset.univ \ insert i x)
    · intro x _; simp only [Finset.mem_coe, mem_fS]; exact sig_mem i x
    · intro x _; simp only [Finset.mem_coe, mem_fS]; exact sig_mem i x
    · intro x hx; simp only [Finset.mem_coe, mem_fS] at hx; exact sig_sig i x hx
    · intro x hx; simp only [Finset.mem_coe, mem_fS] at hx; exact sig_sig i x hx
    · intro x hx; simp only [Finset.mem_coe, mem_fS] at hx; rw [sig_sig i x hx]
  have hc : ((fR z i).filter (fun x => f x ≠ f (insert i x))).card =
      ∑ x ∈ fS i, (if ¬ (fZ z x ∨ fZ z (insert i x)) ∧ f x ≠ f (insert i x) then 1 else 0) := by
    rw [fR, Finset.filter_filter, Finset.card_filter]
  have hsum : ∑ x ∈ fS i, (min (fw t z f x) (fw t z f (insert i x)) +
      min (fw t z f (Finset.univ \ insert i x)) (fw t z f (insert i (Finset.univ \ insert i x))) +
      (if ¬ (fZ z x ∨ fZ z (insert i x)) ∧ f x ≠ f (insert i x) then 1 else 0)) = ∑ x ∈ fS i, t :=
    Finset.sum_congr rfl (fun x hx => point hn t ht f hf z i x (mem_fS.1 hx))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hm2, ← hm, ← hc, Finset.sum_const, card_fS,
    smul_eq_mul] at hsum
  linarith

lemma erase_iff (i : Fin n) (x y : Finset (Fin n)) :
    (i ∉ x ∧ (x = y ∨ insert i x = y)) ↔ x = y.erase i := by
  constructor
  · rintro ⟨hx, rfl | rfl⟩
    · exact (Finset.erase_eq_of_notMem hx).symm
    · exact (Finset.erase_insert hx).symm
  · rintro rfl
    refine ⟨Finset.notMem_erase i y, ?_⟩
    by_cases hy : i ∈ y
    · right; exact Finset.insert_erase hy
    · left; exact Finset.erase_eq_of_notMem hy

lemma fT_eq (z : Finset (Fin n)) (i : Fin n) :
    fT z i = {z.erase i, (Finset.univ \ z).erase i} := by
  ext x
  simp only [fT, Finset.mem_filter, mem_fS, Finset.mem_insert, Finset.mem_singleton, fZ]
  rw [← erase_iff, ← erase_iff]
  tauto

lemma fT_ne (hn : 2 ≤ n) (z : Finset (Fin n)) (i : Fin n) :
    z.erase i ≠ (Finset.univ \ z).erase i := by
  obtain ⟨j, hj⟩ := exists_ne hn i
  intro e
  have := congrArg (fun s => j ∈ s) e
  by_cases hz : j ∈ z <;> simp [hj, hz] at this

lemma card_fT (hn : 2 ≤ n) (z : Finset (Fin n)) (i : Fin n) : (fT z i).card = 2 := by
  rw [fT_eq, Finset.card_pair (fT_ne hn z i)]

lemma fT_filter (hn : 2 ≤ n) (f : Finset (Fin n) → Bool) (hf : ∀ x, f (Finset.univ \ x) = !f x)
    (z : Finset (Fin n)) (i : Fin n) :
    ((fT z i).filter (fun x => f x ≠ f (insert i x))).card =
      2 * (if f z ≠ f (fflip i z) then 1 else 0) := by
  have h1 : (f (z.erase i) ≠ f (insert i (z.erase i))) ↔ f z ≠ f (fflip i z) := by
    unfold fflip
    by_cases hz : i ∈ z
    · rw [Finset.insert_erase hz, if_pos hz]; exact ne_comm
    · rw [Finset.erase_eq_of_notMem hz, if_neg hz]
  have e2 : (Finset.univ \ z).erase i = Finset.univ \ insert i z := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have e3 : insert i (Finset.univ \ insert i z) = Finset.univ \ z.erase i := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have h2 : (f ((Finset.univ \ z).erase i) ≠ f (insert i ((Finset.univ \ z).erase i))) ↔
      f z ≠ f (fflip i z) := by
    have e4 : insert i (z.erase i) = insert i z := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [← h1, e2, e3, hf, hf, e4]
    cases f (insert i z) <;> cases f (z.erase i) <;> simp
  rw [fT_eq, Finset.filter_insert, Finset.filter_singleton]
  by_cases hc : f z ≠ f (fflip i z)
  · rw [if_pos (h1.2 hc), if_pos (h2.2 hc), if_pos hc, Finset.card_pair (fT_ne hn z i)]
  · rw [if_neg (fun h => hc (h1.1 h)), if_neg (fun h => hc (h2.1 h)), if_neg hc]; simp

lemma split_card (z : Finset (Fin n)) (i : Fin n) (p : Finset (Fin n) → Prop) [DecidablePred p] :
    ((fS i).filter p).card = ((fR z i).filter p).card + ((fT z i).filter p).card := by
  rw [← Finset.card_filter_add_card_filter_not (fun x => fZ z x ∨ fZ z (insert i x)),
    fR, fT, Finset.filter_filter, Finset.filter_filter, Finset.filter_filter, Finset.filter_filter]
  rw [add_comm]
  congr 2 <;> ext x <;> simp only [and_comm]

end comb
section abs
variable {β γ : Type*} [DecidableEq β] [DecidableEq γ]

def aimg (B : Finset γ) (hh : γ → β) : Finset β := B.image hh
def adbl (B : Finset γ) (hh : γ → β) : Finset β :=
  (B.image hh).filter (fun h => (B.filter (fun e => hh e = h)).card = 2)
def aval (C : Finset β) (h : β) : ℕ := C.card - if h ∈ C then 1 else 0
def adist (B : Finset γ) (hh : γ → β) (C C' : Finset β) : ℕ :=
  (B.filter (fun e => aval C (hh e) ≠ aval C' (hh e))).card

lemma count_filter (B : Finset γ) (hh : γ → β) (hfib : ∀ h, (B.filter (fun e => hh e = h)).card ≤ 2)
    (p : β → Prop) [DecidablePred p] :
    (B.filter (fun e => p (hh e))).card =
      ((aimg B hh).filter p).card + ((adbl B hh).filter p).card := by
  have hmaps : ((B.filter (fun e => p (hh e)) : Finset γ) : Set γ).MapsTo hh ((aimg B hh).filter p) := by
    intro e he
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at he
    simp only [aimg, Finset.coe_filter, Finset.mem_image, Set.mem_setOf_eq]
    exact ⟨⟨e, he.1, rfl⟩, he.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hcong : ∀ h ∈ (aimg B hh).filter p,
      ((B.filter (fun e => p (hh e))).filter (fun e => hh e = h)).card =
        1 + if (B.filter (fun e => hh e = h)).card = 2 then 1 else 0 := by
    intro h hh'
    simp only [aimg, Finset.mem_filter, Finset.mem_image] at hh'
    obtain ⟨⟨e, he, rfl⟩, hp⟩ := hh'
    have e1 : (B.filter (fun e' => p (hh e'))).filter (fun e' => hh e' = hh e) =
        B.filter (fun e' => hh e' = hh e) := by
      ext e'; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hp⟩, h2⟩
    rw [e1]
    have hpos : 1 ≤ (B.filter (fun e' => hh e' = hh e)).card :=
      Finset.one_le_card.2 ⟨e, Finset.mem_filter.2 ⟨he, rfl⟩⟩
    have := hfib (hh e)
    split_ifs with h2 <;> omega
  rw [Finset.sum_congr rfl hcong, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← Finset.card_filter]
  congr 1
  unfold adbl
  rw [Finset.filter_filter, Finset.filter_filter]
  congr 1; ext h; simp only [Finset.mem_filter, aimg]; tauto

lemma card_B (B : Finset γ) (hh : γ → β) (hfib : ∀ h, (B.filter (fun e => hh e = h)).card ≤ 2) :
    B.card = (aimg B hh).card + (adbl B hh).card := by
  have := count_filter B hh hfib (fun _ => True)
  simpa using this

lemma dbl_sub (B : Finset γ) (hh : γ → β) : adbl B hh ⊆ aimg B hh := Finset.filter_subset _ _

lemma img_sub (B : Finset γ) (hh : γ → β) (H : Finset β) (hB : ∀ e ∈ B, hh e ∈ H) :
    aimg B hh ⊆ H := by
  intro h hh'; simp only [aimg, Finset.mem_image] at hh'
  obtain ⟨e, he, rfl⟩ := hh'; exact hB e he

lemma partA_ord (H : Finset β) (Q : ℕ) (hH : H.card = Q) (hQ : Q % 2 = 0) (B : Finset γ) (hh : γ → β)
    (hfib : ∀ h, (B.filter (fun e => hh e = h)).card ≤ 2)
    (C C' : Finset β) (hC : C ⊆ H) (hC' : C' ⊆ H) (hlt : C'.card = C.card + 1) :
    ((aimg B hh).card - Q/2) + ((adbl B hh).card - Q/2) ≤ adist B hh C C' := by
  have hQ2 : 2 * (Q/2) = Q := by omega
  have hB := card_B B hh hfib
  have hsplit := Finset.card_filter_add_card_filter_not (s := B)
    (fun e => aval C (hh e) ≠ aval C' (hh e))
  have hd : adist B hh C C' = (B.filter (fun e => aval C (hh e) ≠ aval C' (hh e))).card := rfl
  set A := C' \ C with hA
  have hsub : B.filter (fun e => ¬ (aval C (hh e) ≠ aval C' (hh e))) ⊆ B.filter (fun e => hh e ∈ A) := by
    intro e he
    simp only [Finset.mem_filter, not_not] at he ⊢
    refine ⟨he.1, ?_⟩
    have heq := he.2
    unfold aval at heq
    rw [hA, Finset.mem_sdiff]
    by_cases h1 : hh e ∈ C <;> by_cases h2 : hh e ∈ C' <;> simp only [h1, h2, ite_true, ite_false] at heq
    · have := Finset.card_pos.2 ⟨_, h1⟩; omega
    · have := Finset.card_pos.2 ⟨_, h1⟩; omega
    · exact ⟨h2, h1⟩
    · omega
  have hcnt := count_filter B hh hfib (fun h => h ∈ A)
  have hle := Finset.card_le_card hsub

  have hAc : 2 * A.card ≤ Q + 1 := by
    have h1 : (C' \ C).card + (C' ∩ C).card = C'.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter C' C), Finset.sdiff_union_inter]
    have h2 : (C \ C').card + (C ∩ C').card = C.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter C C'), Finset.sdiff_union_inter]
    have h3 : (C' \ C).card + (C \ C').card ≤ H.card := by
      rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_card (Finset.union_subset (fun x hx => hC' (Finset.mem_sdiff.1 hx).1)
          (fun x hx => hC (Finset.mem_sdiff.1 hx).1))
      · exact Finset.disjoint_left.2 (fun x h1 h2 => (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1)
    rw [Finset.inter_comm] at h2
    rw [hA]
    omega
  have hi1 : ((aimg B hh).filter (fun h => h ∈ A)).card ≤ A.card := by
    apply Finset.card_le_card; intro x hx; exact (Finset.mem_filter.1 hx).2
  have hi2 : ((adbl B hh).filter (fun h => h ∈ A)).card ≤ A.card := by
    apply Finset.card_le_card; intro x hx; exact (Finset.mem_filter.1 hx).2
  have hi3 := Finset.card_filter_le (aimg B hh) (fun h => h ∈ A)
  have hi4 := Finset.card_filter_le (adbl B hh) (fun h => h ∈ A)
  omega

lemma partA_big (Q : ℕ) (B : Finset γ) (hh : γ → β)
    (hfib : ∀ h, (B.filter (fun e => hh e = h)).card ≤ 2)
    (C C' : Finset β) (hlt : C.card + 2 ≤ C'.card) :
    ((aimg B hh).card - Q/2) + ((adbl B hh).card - Q/2) ≤ adist B hh C C' := by
  have hB := card_B B hh hfib
  have : B.filter (fun e => aval C (hh e) ≠ aval C' (hh e)) = B := by
    apply Finset.filter_true_of_mem
    intro e _
    unfold aval
    split_ifs <;> omega
  unfold adist; rw [this]; omega

lemma adist_comm (B : Finset γ) (hh : γ → β) (C C' : Finset β) : adist B hh C C' = adist B hh C' C := by
  unfold adist; congr 1; ext e; simp only [Finset.mem_filter, ne_comm]

lemma partA (H : Finset β) (Q : ℕ) (hH : H.card = Q) (hQ : Q % 2 = 0) (B : Finset γ) (hh : γ → β)
    (hfib : ∀ h, (B.filter (fun e => hh e = h)).card ≤ 2)
    (C C' : Finset β) (hC : C ⊆ H) (hC' : C' ⊆ H) (hne : C.card ≠ C'.card) :
    ((aimg B hh).card - Q/2) + ((adbl B hh).card - Q/2) ≤ adist B hh C C' := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · by_cases h1 : C'.card = C.card + 1
    · exact partA_ord H Q hH hQ B hh hfib C C' hC hC' h1
    · exact partA_big Q B hh hfib C C' (by omega)
  · rw [adist_comm]
    by_cases h1 : C.card = C'.card + 1
    · exact partA_ord H Q hH hQ B hh hfib C' C hC' hC h1
    · exact partA_big Q B hh hfib C' C (by omega)

lemma pickA (H : Finset β) (Q : ℕ) (hH : H.card = Q) (I U : Finset β) (hIU : I ⊆ U) (hUH : U ⊆ H) :
    ∃ A ⊆ H, A.card = Q/2 ∧ min U.card (Q/2) ≤ (U.filter (fun h => h ∈ A)).card ∧
      min I.card (Q/2) ≤ (I.filter (fun h => h ∈ A)).card := by
  obtain ⟨A1, hA1, hA1c⟩ := Finset.exists_subset_card_eq (s := I) (n := min I.card (Q/2)) (min_le_left _ _)
  have hUc : I.card ≤ U.card := Finset.card_le_card hIU
  have hUH' : U.card ≤ Q := hH ▸ Finset.card_le_card hUH
  have hA1U : A1 ⊆ U := hA1.trans hIU
  have hc2 : min U.card (Q/2) - A1.card ≤ (U \ A1).card := by
    rw [Finset.card_sdiff_of_subset hA1U]; omega
  obtain ⟨A2, hA2, hA2c⟩ := Finset.exists_subset_card_eq hc2
  have hA12 : Disjoint A1 A2 := Finset.disjoint_left.2 (fun x h1 h2 => (Finset.mem_sdiff.1 (hA2 h2)).2 h1)
  have h12c : (A1 ∪ A2).card = min U.card (Q/2) := by
    rw [Finset.card_union_of_disjoint hA12]; omega
  have h12U : A1 ∪ A2 ⊆ U := Finset.union_subset hA1U (fun x hx => (Finset.mem_sdiff.1 (hA2 hx)).1)
  have hc3 : Q/2 - min U.card (Q/2) ≤ (H \ (A1 ∪ A2)).card := by
    rw [Finset.card_sdiff_of_subset (h12U.trans hUH)]; omega
  obtain ⟨A3, hA3, hA3c⟩ := Finset.exists_subset_card_eq hc3
  have hd3 : Disjoint (A1 ∪ A2) A3 :=
    Finset.disjoint_left.2 (fun x h1 h2 => (Finset.mem_sdiff.1 (hA3 h2)).2 h1)
  refine ⟨A1 ∪ A2 ∪ A3, Finset.union_subset (h12U.trans hUH) (fun x hx => (Finset.mem_sdiff.1 (hA3 hx)).1),
    ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hd3]; omega
  · rw [← h12c]; apply Finset.card_le_card
    intro x hx; exact Finset.mem_filter.2 ⟨h12U hx, Finset.mem_union_left _ hx⟩
  · rw [← hA1c]; apply Finset.card_le_card
    intro x hx; exact Finset.mem_filter.2 ⟨hA1 hx, Finset.mem_union_left _ (Finset.mem_union_left _ hx)⟩

lemma partB (H : Finset β) (Q : ℕ) (hH : H.card = Q) (hQ : 2 ≤ Q) (B : Finset γ) (hh : γ → β)
    (hB : ∀ e ∈ B, hh e ∈ H) (hfib : ∀ h, (B.filter (fun e => hh e = h)).card ≤ 2) :
    ∃ C ⊆ H, ∃ C' ⊆ H, C.card ≠ C'.card ∧
      adist B hh C C' ≤ ((aimg B hh).card - Q/2) + ((adbl B hh).card - Q/2) := by
  obtain ⟨A, hAH, hAc, hU, hI⟩ := pickA H Q hH (adbl B hh) (aimg B hh) (dbl_sub B hh) (img_sub B hh H hB)
  have hc : Q/2 - 1 ≤ (H \ A).card := by rw [Finset.card_sdiff_of_subset hAH]; omega
  obtain ⟨C, hCs, hCc⟩ := Finset.exists_subset_card_eq hc
  refine ⟨C, hCs.trans Finset.sdiff_subset, A, hAH, by omega, ?_⟩
  have hsub : B.filter (fun e => aval C (hh e) ≠ aval A (hh e)) ⊆ B.filter (fun e => ¬ (hh e ∈ A)) := by
    intro e he
    simp only [Finset.mem_filter] at he ⊢
    refine ⟨he.1, fun hA => he.2 ?_⟩
    have hnC : hh e ∉ C := fun h => (Finset.mem_sdiff.1 (hCs h)).2 hA
    unfold aval; rw [if_neg hnC, if_pos hA]; omega
  have hle := Finset.card_le_card hsub
  have hsplit := Finset.card_filter_add_card_filter_not (s := B) (fun e => hh e ∈ A)
  have hcnt := count_filter B hh hfib (fun h => h ∈ A)
  have hB' := card_B B hh hfib
  unfold adist
  omega

lemma section_of (B : Finset γ) (hh : γ → β) (G : Finset β) (hG : G ⊆ aimg B hh) :
    ∃ C ⊆ B, C.image hh = G ∧ C.card = G.card := by
  induction G using Finset.induction_on with
  | empty => exact ⟨∅, Finset.empty_subset _, rfl, rfl⟩
  | insert h G hnot ih =>
    obtain ⟨C, hCB, hCi, hCc⟩ := ih ((Finset.subset_insert _ _).trans hG)
    have hhm : h ∈ aimg B hh := hG (Finset.mem_insert_self _ _)
    simp only [aimg, Finset.mem_image] at hhm
    obtain ⟨e, he, rfl⟩ := hhm
    have heC : e ∉ C := fun h' => hnot (hCi ▸ Finset.mem_image_of_mem hh h')
    refine ⟨insert e C, Finset.insert_subset he hCB, ?_, ?_⟩
    · rw [Finset.image_insert, hCi]
    · rw [Finset.card_insert_of_notMem heC, Finset.card_insert_of_notMem hnot, hCc]

end abs
section cube2
variable {n : ℕ}

def frep (a : Fin n) (x : Finset (Fin n)) : Finset (Fin n) := if a ∈ x then Finset.univ \ x else x
def fstep (a : Fin n) (x : Finset (Fin n)) (i : Fin n) : Finset (Fin n) := frep a (fflip i x)
def fsplit (a : Fin n) (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) : Bool :=
  xor (decide (frep a x ∈ P)) (decide (a ∈ x))
def fV (a : Fin n) : Finset (Finset (Fin n)) := ((Finset.univ : Finset (Fin n)).erase a).powerset
def fb (t : ℕ) (f : Finset (Fin n) → Bool) (x : Finset (Fin n)) : ℕ := t/2 + if f x then 1 else 0
abbrev fc (a : Fin n) (P : Finset (Finset (Fin n))) (i : Fin n) (x : Finset (Fin n)) : Prop :=
  fsplit a P x ≠ fsplit a P (fflip i x)
def fH (a j : Fin n) : Finset (Finset (Fin n)) := (fV a).filter (fun x => j ∉ x)
def fhh (a i j : Fin n) (x : Finset (Fin n)) : Finset (Fin n) := if j ∈ x then fstep a x i else x
def fCP (a i j : Fin n) (P : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (fH a j).filter (fc a P i)

lemma pow_split (hn : 2 ≤ n) : 2^(n-1) = 2 * 2^(n-2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp [pow_succ]; ring

lemma mem_fV {a : Fin n} {x : Finset (Fin n)} : x ∈ fV a ↔ a ∉ x := by
  simp only [fV, Finset.mem_powerset]
  constructor
  · intro h ha; simpa using h ha
  · intro h y hy; exact Finset.mem_erase.2 ⟨fun e => h (e ▸ hy), Finset.mem_univ _⟩

lemma card_fV (a : Fin n) : (fV a).card = 2^(n-1) := by
  rw [fV, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

lemma frep_of_not (a : Fin n) (x : Finset (Fin n)) (h : a ∉ x) : frep a x = x := by simp [frep, h]

lemma frep_compl (a : Fin n) (y : Finset (Fin n)) : frep a (Finset.univ \ y) = frep a y := by
  unfold frep; by_cases h : a ∈ y
  · have h' : a ∉ Finset.univ \ y := by simp [h]
    rw [if_neg h', if_pos h]
  · have h' : a ∈ Finset.univ \ y := by simp [h]
    rw [if_pos h', if_neg h, sdiff_sdiff_univ]

lemma not_mem_frep (a : Fin n) (y : Finset (Fin n)) : a ∉ frep a y := by
  unfold frep; split_ifs with h
  · simp [h]
  · exact h

lemma fflip_compl (i : Fin n) (y : Finset (Fin n)) :
    fflip i (Finset.univ \ y) = Finset.univ \ fflip i y := by
  ext j; unfold fflip
  by_cases hi : i ∈ y <;> by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [hi, hj]
  · subst hj; simp [hi]
  · simp [hi, hj]

lemma fflip_fflip (i : Fin n) (x : Finset (Fin n)) : fflip i (fflip i x) = x := by
  unfold fflip; by_cases h : i ∈ x <;> simp [h]

lemma fsplit_compl (a : Fin n) (P : Finset (Finset (Fin n))) (y : Finset (Fin n)) :
    fsplit a P (Finset.univ \ y) = !fsplit a P y := by
  unfold fsplit; rw [frep_compl]; by_cases h : a ∈ y <;> simp [h]

lemma fc_compl (a : Fin n) (P : Finset (Finset (Fin n))) (i : Fin n) (y : Finset (Fin n)) :
    fc a P i (Finset.univ \ y) ↔ fc a P i y := by
  unfold fc; rw [fflip_compl, fsplit_compl, fsplit_compl]
  cases fsplit a P y <;> cases fsplit a P (fflip i y) <;> simp

lemma fc_rep (a : Fin n) (P : Finset (Finset (Fin n))) (i : Fin n) (y : Finset (Fin n)) :
    fc a P i (frep a y) ↔ fc a P i y := by
  unfold frep; split_ifs
  · exact fc_compl a P i y
  · exact Iff.rfl

lemma fc_flip (a : Fin n) (P : Finset (Finset (Fin n))) (i : Fin n) (y : Finset (Fin n)) :
    fc a P i (fflip i y) ↔ fc a P i y := by
  unfold fc; rw [fflip_fflip]; exact ne_comm

lemma fc_step (a : Fin n) (P : Finset (Finset (Fin n))) (i : Fin n) (x : Finset (Fin n)) :
    fc a P i (fstep a x i) ↔ fc a P i x :=
  (fc_rep a P i _).trans (fc_flip a P i x)

lemma frep_flip_rep (a i : Fin n) (y : Finset (Fin n)) :
    frep a (fflip i (frep a y)) = frep a (fflip i y) := by
  by_cases h : a ∈ y
  · rw [show frep a y = Finset.univ \ y from if_pos h, fflip_compl, frep_compl]
  · rw [frep_of_not a y h]

lemma step_mem (a i : Fin n) (x : Finset (Fin n)) : fstep a x i ∈ fV a :=
  mem_fV.2 (not_mem_frep a _)

lemma step_step (a i : Fin n) (x : Finset (Fin n)) (hx : x ∈ fV a) : fstep a (fstep a x i) i = x := by
  unfold fstep; rw [frep_flip_rep, fflip_fflip, frep_of_not _ _ (mem_fV.1 hx)]

lemma exists_j (hn : 2 ≤ n) (a i : Fin n) :
    ∃ j : Fin n, j ≠ a ∧ ∀ x ∈ fV a, (j ∈ fstep a x i ↔ j ∉ x) := by
  by_cases hia : i = a
  · subst hia
    obtain ⟨j, hj⟩ := exists_ne hn i
    refine ⟨j, hj, fun x hx => ?_⟩
    have hx' := mem_fV.1 hx
    unfold fstep fflip frep
    simp [hx', hj]
  · refine ⟨i, hia, fun x hx => ?_⟩
    have hx' := mem_fV.1 hx
    have ha : a ∉ fflip i x := by
      unfold fflip; split_ifs
      · simp [hx']
      · simp [hx', Ne.symm hia]
    unfold fstep; rw [frep_of_not _ _ ha]
    unfold fflip; by_cases h : i ∈ x <;> simp [h]

lemma core0 (t : ℕ) (ht : t % 2 = 1) (f : Finset (Fin n) → Bool)
    (hf : ∀ x, f (Finset.univ \ x) = !f x) (i : Fin n) :
    2 * fmargin (fb t f) i + ((fS i).filter (fun x => f x ≠ f (insert i x))).card = t * 2^(n-1) := by
  have hm : fmargin (fb t f) i = ∑ x ∈ fS i, min (fb t f x) (fb t f (insert i x)) := fmargin_eq _ _
  have hm2 : ∑ x ∈ fS i, min (fb t f x) (fb t f (insert i x)) =
      ∑ x ∈ fS i, min (fb t f (Finset.univ \ insert i x))
        (fb t f (insert i (Finset.univ \ insert i x))) := by
    apply Finset.sum_nbij' (fun x => Finset.univ \ insert i x) (fun x => Finset.univ \ insert i x)
    · intro x _; simp only [Finset.mem_coe, mem_fS]; exact sig_mem i x
    · intro x _; simp only [Finset.mem_coe, mem_fS]; exact sig_mem i x
    · intro x hx; simp only [Finset.mem_coe, mem_fS] at hx; exact sig_sig i x hx
    · intro x hx; simp only [Finset.mem_coe, mem_fS] at hx; exact sig_sig i x hx
    · intro x hx; simp only [Finset.mem_coe, mem_fS] at hx; rw [sig_sig i x hx]
  have hc : ((fS i).filter (fun x => f x ≠ f (insert i x))).card =
      ∑ x ∈ fS i, (if f x ≠ f (insert i x) then 1 else 0) := by
    rw [Finset.card_filter]
  have hpt : ∀ x ∈ fS i, min (fb t f x) (fb t f (insert i x)) +
      min (fb t f (Finset.univ \ insert i x)) (fb t f (insert i (Finset.univ \ insert i x))) +
      (if f x ≠ f (insert i x) then 1 else 0) = t := by
    intro x hx
    have hx' := mem_fS.1 hx
    have e1 : insert i (Finset.univ \ insert i x) = Finset.univ \ x := by
      ext j; by_cases hj : j = i
      · subst hj; simp [hx']
      · simp [hj]
    rw [e1]; unfold fb; rw [hf, hf]
    cases f x <;> cases f (insert i x) <;> simp <;> omega
  have hsum := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hm2, ← hm, ← hc, Finset.sum_const, card_fS,
    smul_eq_mul] at hsum
  linarith

lemma core_w (hn : 2 ≤ n) (t : ℕ) (ht : t % 2 = 1) (f : Finset (Fin n) → Bool)
    (hf : ∀ x, f (Finset.univ \ x) = !f x) (z : Finset (Fin n)) (i : Fin n) :
    2 * fmargin (fw t z f) i + ((fS i).filter (fun x => f x ≠ f (insert i x))).card =
      t * 2^(n-1) + 2 * (if f z ≠ f (fflip i z) then 1 else 0) := by
  have h1 := core hn t ht f hf z i
  have h2 := split_card z i (fun x => f x ≠ f (insert i x))
  have h3 := fT_filter hn f hf z i
  omega

lemma countS (a : Fin n) (P : Finset (Finset (Fin n))) (i : Fin n) :
    ((fS i).filter (fun x => fsplit a P x ≠ fsplit a P (insert i x))).card =
      ((fV a).filter (fc a P i)).card := by
  have hfc : ∀ y, i ∉ y → (fc a P i y ↔ fsplit a P y ≠ fsplit a P (insert i y)) := by
    intro y hy; unfold fc; rw [fflip_of_not_mem i y hy]
  have hg : ∀ x, fc a P i (if i ∈ x then Finset.univ \ x else x) ↔ fc a P i x := by
    intro x; split_ifs
    · exact fc_compl a P i x
    · exact Iff.rfl
  have hgi : ∀ x : Finset (Fin n), i ∉ (if i ∈ x then Finset.univ \ x else x) := by
    intro x; split_ifs with h
    · simp [h]
    · exact h
  apply Finset.card_nbij' (frep a) (fun x => if i ∈ x then Finset.univ \ x else x)
  · intro y hy
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_fS] at hy ⊢
    exact ⟨mem_fV.2 (not_mem_frep a y), (fc_rep a P i y).2 ((hfc y hy.1).2 hy.2)⟩
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_fS] at hx ⊢
    exact ⟨hgi x, (hfc _ (hgi x)).1 ((hg x).2 hx.2)⟩
  · intro y hy
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_fS] at hy
    unfold frep
    by_cases ha : a ∈ y
    · have : i ∈ Finset.univ \ y := by simp [hy.1]
      simp only [ha, if_true, this, sdiff_sdiff_univ]
    · simp only [ha, if_false, hy.1]
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx
    have hx' := mem_fV.1 hx.1
    by_cases hi : i ∈ x
    · simp only [hi, if_true, frep_compl, frep_of_not a x hx']
    · simp only [hi, if_false, frep_of_not a x hx']

lemma countV (a i j : Fin n) (hj : ∀ x ∈ fV a, (j ∈ fstep a x i ↔ j ∉ x))
    (p : Finset (Fin n) → Prop) [DecidablePred p] (hp : ∀ x, p (fstep a x i) ↔ p x) :
    ((fV a).filter p).card = 2 * ((fH a j).filter p).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := (fV a).filter p) (fun x => j ∉ x)]
  have e1 : ((fV a).filter p).filter (fun x => j ∉ x) = (fH a j).filter p := by
    ext x; simp only [fH, Finset.mem_filter]; tauto
  have e2 : (((fV a).filter p).filter (fun x => ¬ j ∉ x)).card = ((fH a j).filter p).card := by
    apply Finset.card_nbij' (fun x => fstep a x i) (fun x => fstep a x i)
    · intro x hx
      simp only [fH, Finset.mem_coe, Finset.mem_filter, not_not] at hx ⊢
      refine ⟨⟨step_mem a i x, ?_⟩, (hp x).2 hx.1.2⟩
      intro h; exact ((hj x hx.1.1).1 h) hx.2
    · intro x hx
      simp only [fH, Finset.mem_coe, Finset.mem_filter, not_not] at hx ⊢
      exact ⟨⟨step_mem a i x, (hp x).2 hx.2⟩, (hj x hx.1.1).2 hx.1.2⟩
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter] at hx
      exact step_step a i x hx.1.1
    · intro x hx
      simp only [fH, Finset.mem_coe, Finset.mem_filter] at hx
      exact step_step a i x hx.1.1
  rw [e1, e2]; ring

lemma card_fH (hn : 2 ≤ n) (a i j : Fin n) (hj : ∀ x ∈ fV a, (j ∈ fstep a x i ↔ j ∉ x)) :
    (fH a j).card = 2^(n-2) := by
  have h := countV a i j hj (fun _ => True) (fun _ => Iff.rfl)
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial)] at h
  rw [card_fV, pow_split hn] at h
  omega

lemma hh_mem (a i j : Fin n) (hj : ∀ x ∈ fV a, (j ∈ fstep a x i ↔ j ∉ x)) (x : Finset (Fin n))
    (hx : x ∈ fV a) : fhh a i j x ∈ fH a j := by
  unfold fhh fH; split_ifs with h
  · exact Finset.mem_filter.2 ⟨step_mem a i x, fun h' => ((hj x hx).1 h') h⟩
  · exact Finset.mem_filter.2 ⟨hx, h⟩

lemma fc_hh (a i j : Fin n) (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    fc a P i (fhh a i j x) ↔ fc a P i x := by
  unfold fhh; split_ifs
  · exact fc_step a P i x
  · exact Iff.rfl

lemma orig_eq (hn : 2 ≤ n) (t : ℕ) (ht : t % 2 = 1) (a i j : Fin n)
    (hj : ∀ x ∈ fV a, (j ∈ fstep a x i ↔ j ∉ x)) (P : Finset (Finset (Fin n))) :
    fmargin (fb t (fsplit a P)) i + (fCP a i j P).card = t * 2^(n-2) := by
  have h1 := core0 t ht (fsplit a P) (fsplit_compl a P) i
  rw [countS, countV a i j hj (fc a P i) (fc_step a P i), pow_split hn] at h1
  have : t * (2 * 2^(n-2)) = 2 * (t * 2^(n-2)) := by ring
  rw [this] at h1
  unfold fCP; omega

lemma loss_eq (hn : 2 ≤ n) (t : ℕ) (ht : t % 2 = 1) (a i j : Fin n)
    (hj : ∀ x ∈ fV a, (j ∈ fstep a x i ↔ j ∉ x)) (P : Finset (Finset (Fin n)))
    (z : Finset (Fin n)) (hz : z ∈ fV a) :
    t * 2^(n-2) - fmargin (fw t z (fsplit a P)) i =
      (fCP a i j P).card - (if fhh a i j z ∈ fCP a i j P then 1 else 0) := by
  have h1 := core_w hn t ht (fsplit a P) (fsplit_compl a P) z i
  rw [countS, countV a i j hj (fc a P i) (fc_step a P i), pow_split hn] at h1
  have : t * (2 * 2^(n-2)) = 2 * (t * 2^(n-2)) := by ring
  rw [this] at h1
  have hmem : fhh a i j z ∈ fCP a i j P ↔ fsplit a P z ≠ fsplit a P (fflip i z) := by
    unfold fCP
    rw [Finset.mem_filter, fc_hh]
    exact ⟨fun h => h.2, fun h => ⟨hh_mem a i j hj z hz, h⟩⟩
  have hpos : (if fhh a i j z ∈ fCP a i j P then 1 else 0) ≤ (fCP a i j P).card := by
    split_ifs with h
    · exact Finset.card_pos.2 ⟨_, h⟩
    · exact Nat.zero_le _
  have hif : (if fsplit a P z ≠ fsplit a P (fflip i z) then 1 else 0) =
      (if fhh a i j z ∈ fCP a i j P then 1 else 0) := by
    by_cases h : fsplit a P z ≠ fsplit a P (fflip i z)
    · rw [if_pos h, if_pos (hmem.2 h)]
    · rw [if_neg h, if_neg (fun h' => h (hmem.1 h'))]
  rw [hif] at h1
  unfold fCP at h1 hpos ⊢
  omega

lemma fsplit_V (a : Fin n) (P : Finset (Finset (Fin n))) (h : Finset (Fin n)) (hh : h ∈ fV a) :
    fsplit a P h = decide (h ∈ P) := by
  have := mem_fV.1 hh
  unfold fsplit; rw [frep_of_not a h this]; simp [this]

lemma fsplit_flipV (a : Fin n) (P : Finset (Finset (Fin n))) (i : Fin n) (h : Finset (Fin n))
    (hh : h ∈ fV a) : fsplit a P (fflip i h) = xor (decide (fstep a h i ∈ P)) (decide (i = a)) := by
  have hx := mem_fV.1 hh
  have ha : a ∈ fflip i h ↔ i = a := by
    unfold fflip; split_ifs with hi
    · simp only [Finset.mem_erase]
      constructor
      · rintro ⟨_, h2⟩; exact absurd h2 hx
      · rintro rfl; exact absurd hi hx
    · simp only [Finset.mem_insert]
      constructor
      · rintro (h1 | h1)
        · exact h1.symm
        · exact absurd h1 hx
      · rintro rfl; exact Or.inl rfl
  unfold fsplit fstep
  congr 1
  exact decide_eq_decide.2 ha

lemma realize (a i j : Fin n) (hj : ∀ x ∈ fV a, (j ∈ fstep a x i ↔ j ∉ x))
    (C : Finset (Finset (Fin n))) (hC : C ⊆ fH a j) :
    ∃ P ⊆ fV a, fCP a i j P = C := by
  refine ⟨(fV a).filter (fun x => j ∈ x ∧ (fstep a x i ∈ C ↔ i ≠ a)), Finset.filter_subset _ _, ?_⟩
  set P := (fV a).filter (fun x => j ∈ x ∧ (fstep a x i ∈ C ↔ i ≠ a)) with hP
  have key : ∀ h ∈ fH a j, (fc a P i h ↔ h ∈ C) := by
    intro h hhH
    simp only [fH, Finset.mem_filter] at hhH
    obtain ⟨hV, hjh⟩ := hhH
    have hnP : h ∉ P := fun hm => hjh (Finset.mem_filter.1 hm).2.1
    have hsP : fstep a h i ∈ P ↔ (h ∈ C ↔ i ≠ a) := by
      rw [hP, Finset.mem_filter, step_step a i h hV]
      constructor
      · rintro ⟨_, _, h3⟩; exact h3
      · intro h3; exact ⟨step_mem a i h, (hj h hV).2 hjh, h3⟩
    unfold fc
    rw [fsplit_V a P h hV, fsplit_flipV a P i h hV]
    by_cases hia : i = a <;> by_cases hc : h ∈ C <;> simp_all
  ext h
  unfold fCP
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact (key h h1).1 h2
  · intro h1; exact ⟨hC h1, (key h (hC h1)).2 h1⟩

end cube2
section bridge
variable {n : ℕ}

lemma edge_eq (a i j : Fin n) (x : Finset (Fin n)) (hx : x ∈ fV a) :
    ({x, fstep a x i} : Finset (Finset (Fin n))) = {fhh a i j x, fstep a (fhh a i j x) i} := by
  unfold fhh; split_ifs
  · rw [step_step a i x hx, Finset.pair_comm]
  · rfl

lemma E_inj (a i j : Fin n) (hj : ∀ x ∈ fV a, (j ∈ fstep a x i ↔ j ∉ x)) :
    Set.InjOn (fun h => ({h, fstep a h i} : Finset (Finset (Fin n)))) (fH a j) := by
  intro h hh h' hh' heq
  simp only [Finset.mem_coe, fH, Finset.mem_filter] at hh hh'
  have hm : h ∈ ({h', fstep a h' i} : Finset (Finset (Fin n))) := by
    have := Finset.mem_insert_self h {fstep a h i}
    simpa only [heq] using this
  rcases Finset.mem_insert.1 hm with e | e
  · exact e
  · rw [Finset.mem_singleton] at e
    exact absurd ((hj h' hh'.1).2 hh'.2) (e ▸ hh.2)

lemma fib_le (a i j : Fin n) (B : Finset (Finset (Fin n) × Fin n))
    (hB : ∀ e ∈ B, e.1 ∈ fV a ∧ e.2 = i) (h : Finset (Fin n)) :
    (B.filter (fun e => fhh a i j e.1 = h)).card ≤ 2 := by
  have hsub : B.filter (fun e => fhh a i j e.1 = h) ⊆ {(h, i), (fstep a h i, i)} := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨he1, he2⟩ := he
    obtain ⟨hV, hi⟩ := hB e he1
    have hee : e = (e.1, i) := by rw [← hi]
    unfold fhh at he2
    split_ifs at he2
    · have : e.1 = fstep a h i := by rw [← he2, step_step a i _ hV]
      rw [hee, this]; simp
    · rw [hee, he2]; simp
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma image_edge (a i j : Fin n) (B : Finset (Finset (Fin n) × Fin n))
    (hB : ∀ e ∈ B, e.1 ∈ fV a ∧ e.2 = i) :
    B.image (fun e => ({e.1, fstep a e.1 e.2} : Finset (Finset (Fin n)))) =
      (aimg B (fun e => fhh a i j e.1)).image (fun h => ({h, fstep a h i} : Finset (Finset (Fin n)))) := by
  rw [aimg, Finset.image_image]
  apply Finset.image_congr
  intro e he
  obtain ⟨h1, h2⟩ := hB e he
  simp only [Function.comp]
  rw [h2]; exact edge_eq a i j e.1 h1

lemma covered_card (a i j : Fin n) (hj : ∀ x ∈ fV a, (j ∈ fstep a x i ↔ j ∉ x))
    (B : Finset (Finset (Fin n) × Fin n)) (hB : ∀ e ∈ B, e.1 ∈ fV a ∧ e.2 = i) :
    (B.image (fun e => ({e.1, fstep a e.1 e.2} : Finset (Finset (Fin n))))).card =
      (aimg B (fun e => fhh a i j e.1)).card := by
  rw [image_edge a i j B hB, Finset.card_image_of_injOn]
  exact (E_inj a i j hj).mono (img_sub B _ _ (fun e he => hh_mem a i j hj e.1 (hB e he).1))

lemma doubled_card (a i j : Fin n) (hj : ∀ x ∈ fV a, (j ∈ fstep a x i ↔ j ∉ x))
    (B : Finset (Finset (Fin n) × Fin n)) (hB : ∀ e ∈ B, e.1 ∈ fV a ∧ e.2 = i) :
    ((B.image (fun e => ({e.1, fstep a e.1 e.2} : Finset (Finset (Fin n))))).filter
      (fun g => (B.filter (fun e => ({e.1, fstep a e.1 e.2} : Finset (Finset (Fin n))) = g)).card = 2)).card =
      (adbl B (fun e => fhh a i j e.1)).card := by
  have hsubH : aimg B (fun e => fhh a i j e.1) ⊆ fH a j :=
    img_sub B _ _ (fun e he => hh_mem a i j hj e.1 (hB e he).1)
  rw [image_edge a i j B hB, Finset.filter_image, Finset.card_image_of_injOn]
  · unfold adbl
    congr 1
    apply Finset.filter_congr
    intro h hh
    have hhH : h ∈ fH a j := hsubH hh
    have hf : B.filter (fun e => ({e.1, fstep a e.1 e.2} : Finset (Finset (Fin n))) =
        {h, fstep a h i}) = B.filter (fun e => fhh a i j e.1 = h) := by
      apply Finset.filter_congr
      intro e he
      obtain ⟨h1, h2⟩ := hB e he
      rw [h2, edge_eq a i j e.1 h1]
      constructor
      · intro hq; exact E_inj a i j hj (hh_mem a i j hj e.1 h1) hhH hq
      · intro hq; rw [hq]
    rw [hf]
  · exact (E_inj a i j hj).mono (fun x hx => hsubH (Finset.mem_filter.1 hx).1)

end bridge
section recov
variable {α κ ι : Type*} [DecidableEq α] [DecidableEq κ]

lemma recovers_iff (B : Finset (α × κ)) (Ps : ι → Prop) (L : ι → α → κ → ℕ) (O : ι → ℕ) (u b : ℕ) :
    (∀ E ⊆ B, E.card ≤ u → ∀ ans : α → κ → ℕ, ∀ P, Ps P → ∀ R, Ps R →
      ((B \ E).filter (fun e => ans e.1 e.2 ≠ L P e.1 e.2)).card ≤ b →
      ((B \ E).filter (fun e => ans e.1 e.2 ≠ L R e.1 e.2)).card ≤ b → O P = O R) ↔
    (∀ P, Ps P → ∀ R, Ps R → O P ≠ O R →
      u + 2*b < (B.filter (fun e => L P e.1 e.2 ≠ L R e.1 e.2)).card) := by
  constructor
  · intro H P hP R hR hO
    by_contra hle
    push Not at hle
    set D := B.filter (fun e => L P e.1 e.2 ≠ L R e.1 e.2) with hD
    obtain ⟨E, hED, hEc⟩ := Finset.exists_subset_card_eq (s := D) (n := min u D.card) (min_le_right _ _)
    have hDE : (D \ E).card ≤ 2 * b := by rw [Finset.card_sdiff_of_subset hED]; omega
    obtain ⟨X, hXs, hXc⟩ := Finset.exists_subset_card_eq (s := D \ E) (n := min b (D \ E).card)
      (min_le_right _ _)
    let ans : α → κ → ℕ := fun x k => if (x, k) ∈ X then L R x k else L P x k
    apply hO
    refine H E (hED.trans (Finset.filter_subset _ _)) (by omega) ans P hP R hR ?_ ?_
    · have : (B \ E).filter (fun e => ans e.1 e.2 ≠ L P e.1 e.2) ⊆ X := by
        intro e he
        rw [Finset.mem_filter] at he
        by_contra hx
        apply he.2
        simp only [ans, Prod.mk.eta, if_neg hx]
      have := Finset.card_le_card this; omega
    · have : (B \ E).filter (fun e => ans e.1 e.2 ≠ L R e.1 e.2) ⊆ (D \ E) \ X := by
        intro e he
        rw [Finset.mem_filter, Finset.mem_sdiff] at he
        have hx : e ∉ X := by
          intro hx; apply he.2; simp only [ans, Prod.mk.eta, if_pos hx]
        have hne : L P e.1 e.2 ≠ L R e.1 e.2 := by
          intro heq; apply he.2; simp only [ans, Prod.mk.eta, if_neg hx]; exact heq
        rw [Finset.mem_sdiff, Finset.mem_sdiff, hD, Finset.mem_filter]
        exact ⟨⟨⟨he.1.1, hne⟩, he.1.2⟩, hx⟩
      have h1 := Finset.card_le_card this
      rw [Finset.card_sdiff_of_subset hXs] at h1
      omega
  · intro H E hE hEu ans P hP R hR h1 h2
    by_contra hO
    have h3 := H P hP R hR hO
    have hsub : B.filter (fun e => L P e.1 e.2 ≠ L R e.1 e.2) ⊆
        E ∪ ((B \ E).filter (fun e => ans e.1 e.2 ≠ L P e.1 e.2) ∪
          (B \ E).filter (fun e => ans e.1 e.2 ≠ L R e.1 e.2)) := by
      intro e he
      rw [Finset.mem_filter] at he
      by_cases heE : e ∈ E
      · exact Finset.mem_union_left _ heE
      · apply Finset.mem_union_right
        by_cases hp : ans e.1 e.2 = L P e.1 e.2
        · apply Finset.mem_union_right
          rw [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨⟨he.1, heE⟩, fun hr => he.2 (hp.symm.trans hr)⟩
        · apply Finset.mem_union_left
          rw [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨⟨he.1, heE⟩, hp⟩
    have := Finset.card_le_card hsub
    have h4 := Finset.card_union_le E ((B \ E).filter (fun e => ans e.1 e.2 ≠ L P e.1 e.2) ∪
          (B \ E).filter (fun e => ans e.1 e.2 ≠ L R e.1 e.2))
    have h5 := Finset.card_union_le ((B \ E).filter (fun e => ans e.1 e.2 ≠ L P e.1 e.2))
          ((B \ E).filter (fun e => ans e.1 e.2 ≠ L R e.1 e.2))
    omega

end recov
theorem main : (
∀ n : Nat, 3 ≤ n →
  let W := Finset (Fin n)
  let compl := fun x : W => Finset.univ \ x
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
  let protects := fun (i : Fin n) (k : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < k → ∀ (S : W) (p : Nat),
      (Finset.univ.erase i) ⊆ S →
      (let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ target : Fin n, ∃ j < L.length+C.size,
          ∀ x : W, lost x < w x → (C.wires (L.map (fun g => g x))).getD j false = neg target x) ↔
        S = Finset.univ)
  let flip := fun (i : Fin n) (x : W) => if i ∈ x then x.erase i else insert i x
  let Q := 2^(n-2)
  let w := fun (t : Nat) (z : W) (f : W → Bool) (x : W) =>
    if x = z ∨ x = compl z then t else t/2 + (if f x then 1 else 0)
  let margin := fun (v : W → Nat) (i : Fin n) =>
    ∑ x ∈ (Finset.univ : Finset W).filter (fun x => i ∉ x), min (v x) (v (flip i x))
  ∀ (a : Fin n) (t : Nat), t % 2 = 1 →
    let V := ((Finset.univ : W).erase a).powerset
    let rep := fun x : W => if a ∈ x then compl x else x
    let step := fun (x : W) (i : Fin n) => rep (flip i x)
    let split := fun (P : Finset W) (x : W) => xor (decide (rep x ∈ P)) (decide (a ∈ x))
    let bank := fun (P : Finset W) (x : W) => t/2 + (if split P x then 1 else 0)
    let original := fun (P : Finset W) (i : Fin n) => margin (bank P) i
    let loss := fun (P : Finset W) (z : W) (i : Fin n) => t*Q - margin (w t z (split P)) i
    let cells := V ×ˢ (Finset.univ : Finset (Fin n))
    let axis := fun (i : Fin n) => cells.filter (fun e => e.2 = i)
    let edge := fun (e : W × Fin n) => ({e.1, step e.1 e.2} : Finset W)
    let covered := fun (B : Finset (W × Fin n)) => B.image edge
    let doubled := fun (B : Finset (W × Fin n)) =>
      (covered B).filter (fun g => (B.filter (fun e => edge e = g)).card = 2)
    let cost := fun (p : W × Fin n → Nat) (B : Finset (W × Fin n)) => ∑ e ∈ B, p e
    let errors := fun (B E : Finset (W × Fin n)) (P : Finset W) (answers : W → Fin n → Nat) =>
      ((B \ E).filter (fun e => answers e.1 e.2 ≠ loss P e.1 e.2)).card
    let recovers := fun (i : Fin n) (B : Finset (W × Fin n)) (u b : Nat) =>
      ∀ E ⊆ B, E.card ≤ u → ∀ ans : W → Fin n → Nat, ∀ P ⊆ V, ∀ R ⊆ V,
        errors B E P ans ≤ b → errors B E R ans ≤ b → original P i = original R i
    (∀ P ⊆ V, ∀ (i : Fin n) (k : Nat), (protects i k (bank P) ↔ k ≤ original P i) ∧
      (∀ z ∈ V, protects i k (w t z (split P)) ↔ k ≤ margin (w t z (split P)) i)) ∧
    (∀ i : Fin n, ∀ B ⊆ axis i, ∀ u b : Nat, recovers i B u b ↔
      u + 2*b < ((covered B).card - Q/2) + ((doubled B).card - Q/2)) ∧
    (∀ i : Fin n, ∀ M ⊆ axis i, ∀ (p : W × Fin n → Nat) (cap u b : Nat),
      let r := u + 2*b + 1
      (∃ B ⊆ M, cost p B ≤ cap ∧ recovers i B u b) ↔
        (∃ C ⊆ M, C.card = Q/2+r ∧ (covered C).card = C.card ∧ cost p C ≤ cap) ∨
        (∃ C ⊆ M, C.card = Q+r ∧ cost p C ≤ cap))
) := by
  intro n hn W compl bit neg raw protects flip Q w margin a t ht V rep step split bank original loss cells
    axis edge covered doubled cost errors recovers
  have hn2 : 2 ≤ n := by omega
  have hQ2 : 2 ≤ Q := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^(n-2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQe : Q % 2 = 0 := by
    have : 2^(n-2) = 2 * 2^(n-3) := by rw [← pow_succ']; congr 1; omega
    show 2^(n-2) % 2 = 0
    rw [this]; simp
  have haxis : ∀ i (B : Finset (W × Fin n)), B ⊆ axis i → ∀ e ∈ B, e.1 ∈ fV a ∧ e.2 = i := by
    intro i B hB e he
    have := hB he
    simp only [axis, cells, V, Finset.mem_filter, Finset.mem_product] at this
    exact ⟨this.1.1, this.2⟩
  have key : ∀ i : Fin n, ∃ j : Fin n, (∀ x ∈ fV a, (j ∈ fstep a x i ↔ j ∉ x)) ∧
      ∀ B ⊆ axis i, ∀ u b : ℕ, recovers i B u b ↔
        u + 2*b < ((aimg B (fun e : W × Fin n => fhh a i j e.1)).card - Q/2) +
          ((adbl B (fun e : W × Fin n => fhh a i j e.1)).card - Q/2) := by
    intro i
    obtain ⟨j, _, hj⟩ := exists_j hn2 a i
    refine ⟨j, hj, ?_⟩
    intro B hB u b
    have hB' := haxis i B hB
    have hloss : ∀ P, ∀ e ∈ B, loss P e.1 e.2 = aval (fCP a i j P) (fhh a i j e.1) := by
      intro P e he
      obtain ⟨h1, h2⟩ := hB' e he
      rw [h2]
      exact loss_eq hn2 t ht a i j hj P e.1 h1
    have horig : ∀ P, original P i + (fCP a i j P).card = t*Q := fun P => orig_eq hn2 t ht a i j hj P
    have hCH : ∀ P, fCP a i j P ⊆ fH a j := fun P => Finset.filter_subset _ _
    have hHc : (fH a j).card = Q := card_fH hn2 a i j hj
    have hfib := fib_le a i j B hB'
    have hrec := recovers_iff B (fun P => P ⊆ V) loss (fun P => original P i) u b
    refine hrec.trans ?_
    have hdist : ∀ P R, (B.filter (fun e => loss P e.1 e.2 ≠ loss R e.1 e.2)).card =
        adist B (fun e : W × Fin n => fhh a i j e.1) (fCP a i j P) (fCP a i j R) := by
      intro P R
      unfold adist; congr 1
      apply Finset.filter_congr
      intro e he
      rw [hloss P e he, hloss R e he]
    have hO : ∀ P R, original P i ≠ original R i ↔ (fCP a i j P).card ≠ (fCP a i j R).card := by
      intro P R
      have h1 := horig P
      have h2 := horig R
      constructor
      · intro h h'; apply h; omega
      · intro h h'; apply h; omega
    constructor
    · intro H
      obtain ⟨C, hC, C', hC', hne, hle⟩ := partB (fH a j) Q hHc hQ2 B (fun e : W × Fin n => fhh a i j e.1)
        (fun e he => hh_mem a i j hj e.1 (hB' e he).1) hfib
      obtain ⟨P, hP, rfl⟩ := realize a i j hj C hC
      obtain ⟨R, hR, rfl⟩ := realize a i j hj C' hC'
      have := H P hP R hR ((hO P R).2 hne)
      rw [hdist] at this
      omega
    · intro hm P _ R _ hne
      rw [hdist]
      have := partA (fH a j) Q hHc hQe B (fun e : W × Fin n => fhh a i j e.1) hfib _ _ (hCH P) (hCH R)
        ((hO P R).1 hne)
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro P _ i k
    exact ⟨protects_iff i k _, fun z _ => protects_iff i k _⟩
  · intro i B hB u b
    obtain ⟨j, hj, hk⟩ := key i
    have hB' := haxis i B hB
    rw [hk B hB u b]
    have hc : (covered B).card = (aimg B (fun e : W × Fin n => fhh a i j e.1)).card :=
      covered_card a i j hj B hB'
    have hd : (doubled B).card = (adbl B (fun e : W × Fin n => fhh a i j e.1)).card :=
      doubled_card a i j hj B hB'
    rw [hc, hd]
  · intro i M hM p cap u b r
    have hr : r = u + 2*b + 1 := rfl
    obtain ⟨j, hj, hk⟩ := key i
    have hMB : ∀ B ⊆ M, ∀ e ∈ B, e.1 ∈ fV a ∧ e.2 = i := fun B hB => haxis i B (hB.trans hM)
    have hHc : (fH a j).card = Q := card_fH hn2 a i j hj
    clear_value Q
    constructor
    · rintro ⟨B, hBM, hcost, hrecB⟩
      have hm := (hk B (hBM.trans hM) u b).1 hrecB
      have hcB := card_B B (fun e : W × Fin n => fhh a i j e.1) (fib_le a i j B (hMB B hBM))
      by_cases hd : (adbl B (fun e : W × Fin n => fhh a i j e.1)).card ≤ Q/2
      · left
        obtain ⟨G, hG, hGc⟩ := Finset.exists_subset_card_eq
          (s := aimg B (fun e : W × Fin n => fhh a i j e.1)) (n := Q/2 + r) (by omega)
        obtain ⟨C, hCB, hCi, hCc⟩ := section_of B (fun e : W × Fin n => fhh a i j e.1) G hG
        refine ⟨C, hCB.trans hBM, by omega, ?_, ?_⟩
        · have hc : (covered C).card = (aimg C (fun e : W × Fin n => fhh a i j e.1)).card :=
            covered_card a i j hj C (hMB C (hCB.trans hBM))
          rw [hc]; unfold aimg; rw [hCi]; omega
        · exact le_trans (Finset.sum_le_sum_of_subset hCB) hcost
      · right
        have hdi := Finset.card_le_card (dbl_sub B (fun e : W × Fin n => fhh a i j e.1))
        have hle : Q + r ≤ B.card := by
          generalize (adbl B (fun e : W × Fin n => fhh a i j e.1)).card = D at hm hcB hd hdi
          generalize (aimg B (fun e : W × Fin n => fhh a i j e.1)).card = K at hm hcB hd hdi
          rw [hr]; omega
        obtain ⟨C, hCB, hCc⟩ := Finset.exists_subset_card_eq (s := B) (n := Q + r) hle
        exact ⟨C, hCB.trans hBM, hCc, le_trans (Finset.sum_le_sum_of_subset hCB) hcost⟩
    · rintro (⟨C, hCM, hCc, hcov, hcost⟩ | ⟨C, hCM, hCc, hcost⟩)
      · refine ⟨C, hCM, hcost, (hk C (hCM.trans hM) u b).2 ?_⟩
        have hc : (covered C).card = (aimg C (fun e : W × Fin n => fhh a i j e.1)).card :=
          covered_card a i j hj C (hMB C hCM)
        have hcB := card_B C (fun e : W × Fin n => fhh a i j e.1) (fib_le a i j C (hMB C hCM))
        omega
      · refine ⟨C, hCM, hcost, (hk C (hCM.trans hM) u b).2 ?_⟩
        have hcB := card_B C (fun e : W × Fin n => fhh a i j e.1) (fib_le a i j C (hMB C hCM))
        have himg := Finset.card_le_card (img_sub C (fun e : W × Fin n => fhh a i j e.1) (fH a j)
          (fun e he => hh_mem a i j hj e.1 (hMB C hCM e he).1))
        have hdi := Finset.card_le_card (dbl_sub C (fun e : W × Fin n => fhh a i j e.1))
        omega

end PEqualNP.Outside.L_meta_60503

theorem PEqualNP.Outside.L_meta_60503 : (
∀ n : Nat, 3 ≤ n →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let W := Finset (Fin n)
  let compl := fun x : W => Finset.univ \ x
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
  let protects := fun (i : Fin n) (k : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < k → ∀ (S : W) (p : Nat),
      (Finset.univ.erase i) ⊆ S →
      (let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ target : Fin n, ∃ j < L.length+C.size,
          ∀ x : W, lost x < w x → (C.wires (L.map (fun g => g x))).getD j false = neg target x) ↔
        S = Finset.univ)
  let flip := fun (i : Fin n) (x : W) => if i ∈ x then x.erase i else insert i x
  let Q := 2^(n-2)
  let w := fun (t : Nat) (z : W) (f : W → Bool) (x : W) =>
    if x = z ∨ x = compl z then t else t/2 + (if f x then 1 else 0)
  let margin := fun (v : W → Nat) (i : Fin n) =>
    ∑ x ∈ (Finset.univ : Finset W).filter (fun x => i ∉ x), min (v x) (v (flip i x))
  ∀ (a : Fin n) (t : Nat), t % 2 = 1 →
    let V := ((Finset.univ : W).erase a).powerset
    let rep := fun x : W => if a ∈ x then compl x else x
    let step := fun (x : W) (i : Fin n) => rep (flip i x)
    let split := fun (P : Finset W) (x : W) => xor (decide (rep x ∈ P)) (decide (a ∈ x))
    let bank := fun (P : Finset W) (x : W) => t/2 + (if split P x then 1 else 0)
    let original := fun (P : Finset W) (i : Fin n) => margin (bank P) i
    let loss := fun (P : Finset W) (z : W) (i : Fin n) => t*Q - margin (w t z (split P)) i
    let cells := V ×ˢ (Finset.univ : Finset (Fin n))
    let axis := fun (i : Fin n) => cells.filter (fun e => e.2 = i)
    let edge := fun (e : W × Fin n) => ({e.1, step e.1 e.2} : Finset W)
    let covered := fun (B : Finset (W × Fin n)) => B.image edge
    let doubled := fun (B : Finset (W × Fin n)) =>
      (covered B).filter (fun g => (B.filter (fun e => edge e = g)).card = 2)
    let cost := fun (p : W × Fin n → Nat) (B : Finset (W × Fin n)) => ∑ e ∈ B, p e
    let errors := fun (B E : Finset (W × Fin n)) (P : Finset W) (answers : W → Fin n → Nat) =>
      ((B \ E).filter (fun e => answers e.1 e.2 ≠ loss P e.1 e.2)).card
    let recovers := fun (i : Fin n) (B : Finset (W × Fin n)) (u b : Nat) =>
      ∀ E ⊆ B, E.card ≤ u → ∀ ans : W → Fin n → Nat, ∀ P ⊆ V, ∀ R ⊆ V,
        errors B E P ans ≤ b → errors B E R ans ≤ b → original P i = original R i
    (∀ P ⊆ V, ∀ (i : Fin n) (k : Nat), (protects i k (bank P) ↔ k ≤ original P i) ∧
      (∀ z ∈ V, protects i k (w t z (split P)) ↔ k ≤ margin (w t z (split P)) i)) ∧
    (∀ i : Fin n, ∀ B ⊆ axis i, ∀ u b : Nat, recovers i B u b ↔
      u + 2*b < ((covered B).card - Q/2) + ((doubled B).card - Q/2)) ∧
    (∀ i : Fin n, ∀ M ⊆ axis i, ∀ (p : W × Fin n → Nat) (cap u b : Nat),
      let r := u + 2*b + 1
      (∃ B ⊆ M, cost p B ≤ cap ∧ recovers i B u b) ↔
        (∃ C ⊆ M, C.card = Q/2+r ∧ (covered C).card = C.card ∧ cost p C ≤ cap) ∨
        (∃ C ⊆ M, C.card = Q+r ∧ cost p C ≤ cap))
) := by
  intro n hn
  have h := PEqualNP.Outside.L_meta_60503.main n hn
  dsimp only at h ⊢
  convert h
