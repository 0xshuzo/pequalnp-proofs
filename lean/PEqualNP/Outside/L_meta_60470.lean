import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60470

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
section lift
variable {n : ℕ} (J A : Finset (Fin n)) (a : Fin n)

def fK : Finset (Fin n) := Finset.univ \ J
def frep (x : Finset (Fin n)) : Finset (Fin n) := if a ∈ x then fK J \ x else x ∩ fK J
def fphase (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) : Bool :=
  xor (decide (frep J a x ∈ P)) (decide (a ∈ x ∧ A.card % 2 = 0))
def flift (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) : Bool :=
  xor (fphase J A a P x) (decide ((x ∩ A).card % 2 = 1))

variable {J A a}

lemma mem_fK {j : Fin n} : j ∈ fK J ↔ j ∉ J := by simp [fK]

lemma phase_inter (ha : a ∉ J) (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    fphase J A a P x = fphase J A a P (x ∩ fK J) := by
  have haK : a ∈ fK J := mem_fK.2 ha
  have h1 : (a ∈ x ∩ fK J) ↔ a ∈ x := by simp [haK]
  have h2 : frep J a (x ∩ fK J) = frep J a x := by
    unfold frep
    by_cases hx : a ∈ x
    · rw [if_pos (h1.2 hx), if_pos hx]; ext j; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    · rw [if_neg (fun h => hx (h1.1 h)), if_neg hx]; ext j; simp only [Finset.mem_inter]; tauto
  unfold fphase; rw [h2]; simp only [h1]

lemma phase_compl (ha : a ∉ J) (P : Finset (Finset (Fin n))) (s : Finset (Fin n)) (hs : s ⊆ fK J) :
    fphase J A a P (fK J \ s) = xor (fphase J A a P s) (decide (A.card % 2 = 0)) := by
  have haK : a ∈ fK J := mem_fK.2 ha
  unfold fphase frep
  by_cases has : a ∈ s
  · have h1 : a ∉ fK J \ s := by simp [has]
    have h2 : (fK J \ s) ∩ fK J = fK J \ s := by ext j; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [if_neg h1, if_pos has, h2]
    cases decide (fK J \ s ∈ P) <;> cases hA : decide (A.card % 2 = 0) <;> simp_all
  · have h1 : a ∈ fK J \ s := by simp [has, haK]
    have h2 : fK J \ (fK J \ s) = s ∩ fK J := by
      ext j; simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨by tauto, h⟩
      · rintro ⟨h, h'⟩; exact ⟨h', fun h'' => h''.2 h⟩
    rw [if_pos h1, if_neg has, h2]
    cases decide (s ∩ fK J ∈ P) <;> cases hA : decide (A.card % 2 = 0) <;> simp_all

lemma lift_compl (hA : A ⊆ J) (ha : a ∉ J) (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    flift J A a P (Finset.univ \ x) = !flift J A a P x := by
  have haA : a ∉ A := fun h => ha (hA h)
  have hrep : frep J a (Finset.univ \ x) = frep J a x := by
    unfold frep
    by_cases hx : a ∈ x
    · have : a ∉ Finset.univ \ x := by simp [hx]
      rw [if_neg this, if_pos hx]; ext j; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    · have : a ∈ Finset.univ \ x := by simp [hx]
      rw [if_pos this, if_neg hx]; ext j; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  have hcard : ((Finset.univ \ x) ∩ A).card + (x ∩ A).card = A.card := by
    have e : (Finset.univ \ x) ∩ A = A \ x := by ext j; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    rw [e, Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter A x
  unfold flift fphase
  rw [hrep]
  have hax : (a ∈ Finset.univ \ x) ↔ ¬ a ∈ x := by simp
  simp only [hax]
  by_cases hx : a ∈ x <;> by_cases h1 : A.card % 2 = 0 <;> by_cases h2 : (x ∩ A).card % 2 = 1 <;>
    by_cases h3 : ((Finset.univ \ x) ∩ A).card % 2 = 1 <;>
    cases decide (frep J a x ∈ P) <;> simp [hx, h1, h2, h3] <;> omega

lemma inter_insert_K (i : Fin n) (hi : i ∈ J) (x : Finset (Fin n)) :
    insert i x ∩ fK J = x ∩ fK J := by
  ext j; simp only [Finset.mem_inter, Finset.mem_insert, mem_fK]
  constructor
  · rintro ⟨rfl | h, h'⟩
    · exact absurd hi h'
    · exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨Or.inr h, h'⟩

lemma lift_J_edge (ha : a ∉ J) (P : Finset (Finset (Fin n))) (i : Fin n) (hi : i ∈ J)
    (x : Finset (Fin n)) (hx : i ∉ x) :
    flift J A a P (insert i x) = xor (flift J A a P x) (decide (i ∈ A)) := by
  have hph : fphase J A a P (insert i x) = fphase J A a P x := by
    rw [phase_inter ha, inter_insert_K i hi, ← phase_inter ha]
  have hc : (insert i x ∩ A).card = (x ∩ A).card + (if i ∈ A then 1 else 0) := by
    by_cases hiA : i ∈ A
    · rw [Finset.insert_inter_of_mem hiA, Finset.card_insert_of_notMem (by simp [hx]), if_pos hiA]
    · rw [Finset.insert_inter_of_notMem hiA, if_neg hiA]; simp
  unfold flift; rw [hph, hc]
  by_cases hiA : i ∈ A <;> by_cases h2 : (x ∩ A).card % 2 = 1 <;>
    cases fphase J A a P x <;> simp [hiA, h2] <;> omega

lemma lift_K_iff (hA : A ⊆ J) (P : Finset (Finset (Fin n))) (i : Fin n) (hi : i ∈ fK J)
    (x y : Finset (Fin n)) (hxy : y = insert i x ∨ y = fflip i x) :
    (flift J A a P x ≠ flift J A a P y) ↔ (fphase J A a P x ≠ fphase J A a P y) := by
  have hiA : i ∉ A := fun h => (mem_fK.1 hi) (hA h)
  have e : y ∩ A = x ∩ A := by
    rcases hxy with rfl | rfl
    · exact Finset.insert_inter_of_notMem hiA
    · unfold fflip; split_ifs
      · ext j; simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
        · rintro ⟨h, h'⟩; exact ⟨⟨fun e => hiA (e ▸ h'), h⟩, h'⟩
      · exact Finset.insert_inter_of_notMem hiA
  unfold flift; rw [e]
  cases fphase J A a P x <;> cases fphase J A a P y <;> simp

end lift
section count
variable {n : ℕ}

lemma sub_erase_iff {K s : Finset (Fin n)} {a : Fin n} : s ⊆ K.erase a ↔ s ⊆ K ∧ a ∉ s := by
  constructor
  · intro h; exact ⟨h.trans (Finset.erase_subset _ _), fun ha => by simpa using h ha⟩
  · rintro ⟨h1, h2⟩ j hj; exact Finset.mem_erase.2 ⟨fun e => h2 (e ▸ hj), h1 hj⟩

lemma count_half (g : Finset (Fin n) → Bool) (i : Fin n) :
    (Finset.univ.filter (fun x => g x ≠ g (fflip i x))).card =
      2 * ((fS i).filter (fun x => g x ≠ g (insert i x))).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun x => g x ≠ g (fflip i x)))
    (fun x => i ∉ x), Finset.filter_filter, Finset.filter_filter]
  have h1 : Finset.univ.filter (fun x => g x ≠ g (fflip i x) ∧ i ∉ x) =
      (fS i).filter (fun x => g x ≠ g (insert i x)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fS]
    constructor
    · rintro ⟨h, hx⟩; exact ⟨hx, by rwa [fflip_of_not_mem i x hx] at h⟩
    · rintro ⟨hx, h⟩; exact ⟨by rwa [fflip_of_not_mem i x hx], hx⟩
  have h2 : (Finset.univ.filter (fun x => g x ≠ g (fflip i x) ∧ ¬ i ∉ x)).card =
      ((fS i).filter (fun x => g x ≠ g (insert i x))).card := by
    apply Finset.card_nbij' (fun x => x.erase i) (fun x => insert i x)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, not_not] at hx ⊢
      simp only [Finset.mem_filter, mem_fS]
      refine ⟨Finset.notMem_erase i x, ?_⟩
      rw [Finset.insert_erase hx.2]
      have : fflip i x = x.erase i := by simp [fflip, hx.2]
      rw [this] at hx; exact fun e => hx.1 e.symm
    · intro x hx
      simp only [Finset.coe_filter, mem_fS, Set.mem_setOf_eq] at hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, not_not]
      refine ⟨?_, Finset.mem_insert_self i x⟩
      have : fflip i (insert i x) = x := by simp [fflip, Finset.erase_insert hx.1]
      rw [this]; exact fun e => hx.2 e.symm
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, not_not] at hx
      exact Finset.insert_erase hx.2
    · intro x hx
      simp only [Finset.coe_filter, mem_fS, Set.mem_setOf_eq] at hx
      exact Finset.erase_insert hx.1
  rw [h1, h2]; ring

lemma flip_inter (K : Finset (Fin n)) (i : Fin n) (hi : i ∈ K) (x : Finset (Fin n)) :
    fflip i x ∩ K = fflip i (x ∩ K) := by
  unfold fflip
  by_cases hx : i ∈ x
  · rw [if_pos hx, if_pos (Finset.mem_inter.2 ⟨hx, hi⟩)]
    ext j; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
  · rw [if_neg hx, if_neg (fun h => hx (Finset.mem_inter.1 h).1)]
    ext j; simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | h, h'⟩
      · left; rfl
      · right; exact ⟨h, h'⟩
    · rintro (rfl | ⟨h, h'⟩)
      · exact ⟨Or.inl rfl, hi⟩
      · exact ⟨Or.inr h, h'⟩

lemma count_fiber (J : Finset (Fin n)) (g : Finset (Fin n) → Bool) (i : Fin n) (hi : i ∈ fK J)
    (hg : ∀ x, g x = g (x ∩ fK J)) :
    (Finset.univ.filter (fun x => g x ≠ g (fflip i x))).card =
      2^J.card * ((fK J).powerset.filter (fun s => g s ≠ g (fflip i s))).card := by
  rw [← Finset.card_powerset J, ← Finset.card_product]
  apply Finset.card_nbij' (fun x => (x ∩ J, x ∩ fK J)) (fun p => p.1 ∪ p.2)
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powerset, Finset.mem_filter]
    refine ⟨Finset.inter_subset_right, Finset.inter_subset_right, ?_⟩
    rw [← flip_inter _ i hi, ← hg, ← hg]; exact hx
  · rintro ⟨T, s⟩ h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powerset,
      Finset.mem_filter] at h
    obtain ⟨hT, hs, hch⟩ := h
    have e : (T ∪ s) ∩ fK J = s := by
      ext j; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd (hT h) (mem_fK.1 h')
        · exact h
      · intro h; exact ⟨Or.inr h, hs h⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    rw [hg, e, hg (fflip i _), flip_inter _ i hi, e]; exact hch
  · intro x _
    ext j; simp only [Finset.mem_union, Finset.mem_inter, mem_fK]; tauto
  · rintro ⟨T, s⟩ h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powerset,
      Finset.mem_filter] at h
    obtain ⟨hT, hs, -⟩ := h
    simp only [Prod.mk.injEq]
    constructor
    · ext j; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h' (mem_fK.1 (hs h))
      · intro h; exact ⟨Or.inl h, hT h⟩
    · ext j; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd (hT h) (mem_fK.1 h')
        · exact h
      · intro h; exact ⟨Or.inr h, hs h⟩

lemma count_V (K : Finset (Fin n)) (a i : Fin n) (ha : a ∈ K) (hi : i ∈ K) (g : Finset (Fin n) → Bool)
    (e : Bool) (hg : ∀ s ⊆ K, g (K \ s) = xor (g s) e) :
    (K.powerset.filter (fun s => g s ≠ g (fflip i s))).card =
      2 * ((K.erase a).powerset.filter (fun s => g s ≠ g (fflip i s))).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := K.powerset.filter (fun s => g s ≠ g (fflip i s)))
    (fun s => a ∉ s), Finset.filter_filter, Finset.filter_filter]
  have h1 : K.powerset.filter (fun s => g s ≠ g (fflip i s) ∧ a ∉ s) =
      (K.erase a).powerset.filter (fun s => g s ≠ g (fflip i s)) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_powerset, sub_erase_iff]; tauto
  have hfl : ∀ s ⊆ K, fflip i s ⊆ K := by
    intro s hs; unfold fflip; split_ifs
    · exact (Finset.erase_subset _ _).trans hs
    · exact Finset.insert_subset hi hs
  have hflc : ∀ s ⊆ K, fflip i (K \ s) = K \ fflip i s := by
    intro s hs; unfold fflip
    by_cases h : i ∈ s
    · have : i ∉ K \ s := by simp [h]
      rw [if_neg this, if_pos h]; ext j; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj]
    · have : i ∈ K \ s := by simp [h, hi]
      rw [if_pos this, if_neg h]; ext j; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
  have hsd : ∀ s ⊆ K, K \ (K \ s) = s := fun s hs => Finset.sdiff_sdiff_eq_self hs
  have h2 : (K.powerset.filter (fun s => g s ≠ g (fflip i s) ∧ ¬ a ∉ s)).card =
      ((K.erase a).powerset.filter (fun s => g s ≠ g (fflip i s))).card := by
    apply Finset.card_nbij' (fun s => K \ s) (fun s => K \ s)
    · intro s hs
      simp only [Finset.coe_filter, Finset.mem_powerset, not_not, Set.mem_setOf_eq] at hs
      simp only [Finset.coe_filter, Finset.mem_powerset, sub_erase_iff, Set.mem_setOf_eq]
      refine ⟨⟨Finset.sdiff_subset, by simp [hs.2.2]⟩, ?_⟩
      rw [hflc s hs.1, hg s hs.1, hg _ (hfl s hs.1)]
      intro h'; exact hs.2.1 (by cases e <;> simpa using h')
    · intro s hs
      simp only [Finset.coe_filter, Finset.mem_powerset, sub_erase_iff,
        Set.mem_setOf_eq] at hs
      simp only [Finset.coe_filter, Finset.mem_powerset, not_not, Set.mem_setOf_eq]
      refine ⟨Finset.sdiff_subset, ?_, by simp [ha, hs.1.2]⟩
      rw [hflc s hs.1.1, hg s hs.1.1, hg _ (hfl s hs.1.1)]
      intro h'; exact hs.2 (by cases e <;> simpa using h')
    · intro s hs
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hs
      exact hsd s hs.1
    · intro s hs
      simp only [Finset.coe_filter, Finset.mem_powerset, sub_erase_iff,
        Set.mem_setOf_eq] at hs
      exact hsd s hs.1.1
  rw [h1, h2]; ring

end count
section fixedsec
variable {n : ℕ}

def fG (A : Finset (Fin n)) (f : Finset (Fin n) → Bool) (x : Finset (Fin n)) : Bool :=
  xor (f x) (decide ((x ∩ A).card % 2 = 1))

def Edges (J A : Finset (Fin n)) (f : Finset (Fin n) → Bool) : Prop :=
  ∀ i ∈ J, ∀ x : Finset (Fin n), i ∉ x → x ≠ ∅ → insert i x ≠ Finset.univ →
    (f x ≠ f (insert i x) ↔ i ∈ A)

lemma mem_fR_empty (i : Fin n) (x : Finset (Fin n)) :
    x ∈ fR ∅ i ↔ i ∉ x ∧ x ≠ ∅ ∧ insert i x ≠ Finset.univ := by
  simp only [fR, Finset.mem_filter, mem_fS, fZ, Finset.sdiff_empty]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, fun e => h (Or.inl (Or.inl e)), fun e => h (Or.inr (Or.inr e))⟩
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, ?_⟩
    rintro ((e | e) | (e | e))
    · exact h1 e
    · exact hx (e ▸ Finset.mem_univ i)
    · exact Finset.insert_ne_empty i x e
    · exact h2 e

lemma card_fR (hn : 2 ≤ n) (z : Finset (Fin n)) (i : Fin n) : (fR z i).card + 2 = 2^(n-1) := by
  have h := Finset.card_filter_add_card_filter_not (s := fS i) (fun x => fZ z x ∨ fZ z (insert i x))
  rw [card_fS] at h
  have h2 := card_fT hn z i
  unfold fT at h2; unfold fR; omega

lemma pow_split (hn : 2 ≤ n) : 2^(n-1) = 2 * 2^(n-2) := by
  have : n - 1 = (n-2) + 1 := by omega
  rw [this, pow_succ]; ring

lemma fixed_iff (hn : 2 ≤ n) (t : ℕ) (ht : t % 2 = 1) (f : Finset (Fin n) → Bool)
    (hf : ∀ x, f (Finset.univ \ x) = !f x) (A : Finset (Fin n)) (i : Fin n) :
    (t * 2^(n-2) - fmargin (fw t ∅ f) i = if i ∈ A then 2^(n-2) - 1 else 0) ↔
      ∀ x ∈ fR ∅ i, (f x ≠ f (insert i x) ↔ i ∈ A) := by
  have hc := core hn t ht f hf ∅ i
  have hr := card_fR hn ∅ i
  have hle : ((fR ∅ i).filter (fun x => f x ≠ f (insert i x))).card ≤ (fR ∅ i).card :=
    Finset.card_filter_le _ _
  rw [pow_split hn] at hc hr
  have hQ : 1 ≤ 2^(n-2) := Nat.one_le_two_pow
  have hM : t * (2 * 2^(n-2)) = 2 * (t * 2^(n-2)) := by ring
  rw [hM] at hc
  generalize t * 2^(n-2) = M at hc ⊢
  generalize 2^(n-2) = Q at hc hr hQ ⊢
  by_cases hiA : i ∈ A
  · simp only [hiA, if_true, iff_true]
    constructor
    · intro h
      have hcard : ((fR ∅ i).filter (fun x => f x ≠ f (insert i x))).card = (fR ∅ i).card := by
        omega
      have := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard.symm)
      intro x hx
      rw [← this] at hx
      exact (Finset.mem_filter.1 hx).2
    · intro h
      have : (fR ∅ i).filter (fun x => f x ≠ f (insert i x)) = fR ∅ i := Finset.filter_true_of_mem h
      rw [this] at hc
      omega
  · simp only [hiA, if_false, iff_false]
    constructor
    · intro h
      have h0 : ((fR ∅ i).filter (fun x => f x ≠ f (insert i x))).card = 0 := by omega
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0
    · intro h
      have h0 : (fR ∅ i).filter (fun x => f x ≠ f (insert i x)) = ∅ := Finset.filter_eq_empty_iff.2 h
      rw [h0] at hc
      simp at hc
      omega

variable {J A : Finset (Fin n)} {a : Fin n}

lemma chain (ha : a ∉ J) (f : Finset (Fin n) → Bool) (hE : Edges J A f) (x : Finset (Fin n))
    (hx : x ≠ ∅) (hax : a ∉ x) : ∀ T ⊆ J, fG A f (x ∪ T) = fG A f x := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; simp
  | @insert j T hj ih =>
    intro hT
    have hjJ : j ∈ J := hT (Finset.mem_insert_self j T)
    have ih' := ih ((Finset.subset_insert j T).trans hT)
    have e : x ∪ insert j T = insert j (x ∪ T) := by
      ext k; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [e]
    by_cases hjy : j ∈ x ∪ T
    · rw [Finset.insert_eq_of_mem hjy, ih']
    · rw [← ih']
      have hy : x ∪ T ≠ ∅ := by
        intro h; apply hx; rw [← Finset.subset_empty, ← h]; exact Finset.subset_union_left
      have hu : insert j (x ∪ T) ≠ Finset.univ := by
        intro h
        have : a ∈ insert j (x ∪ T) := h ▸ Finset.mem_univ a
        simp only [Finset.mem_insert, Finset.mem_union] at this
        rcases this with rfl | h | h
        · exact ha hjJ
        · exact hax h
        · exact ha (hT (Finset.mem_insert_of_mem h))
      have hed := hE j hjJ (x ∪ T) hjy hy hu
      have hcard : (insert j (x ∪ T) ∩ A).card = ((x ∪ T) ∩ A).card + (if j ∈ A then 1 else 0) := by
        by_cases hjA : j ∈ A
        · rw [Finset.insert_inter_of_mem hjA, Finset.card_insert_of_notMem (by simp [hjy]), if_pos hjA]
        · rw [Finset.insert_inter_of_notMem hjA, if_neg hjA]; simp
      unfold fG; rw [hcard]
      by_cases hjA : j ∈ A
      · have hne := hed.2 hjA
        rw [if_pos hjA]
        by_cases h2 : ((x ∪ T) ∩ A).card % 2 = 1 <;>
          cases h3 : f (x ∪ T) <;> cases h4 : f (insert j (x ∪ T)) <;> simp_all <;> omega
      · have heq : f (x ∪ T) = f (insert j (x ∪ T)) := by
          by_contra hne; exact hjA (hed.1 hne)
        rw [if_neg hjA, heq]; simp

lemma lift_eq_of_not_mem (ha : a ∉ J) (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) (hax : a ∉ x) :
    flift J A a P x = xor (decide (x ∩ fK J ∈ P)) (decide ((x ∩ A).card % 2 = 1)) := by
  unfold flift fphase frep
  simp [hax]

lemma agree_of_edges (hA : A ⊆ J) (ha : a ∉ J) (f : Finset (Fin n) → Bool)
    (hf : ∀ x, f (Finset.univ \ x) = !f x) (hE : Edges J A f) :
    ∀ x, x ≠ ∅ → x ≠ Finset.univ →
      f x = flift J A a (((fK J).erase a).powerset.filter (fun y => fG A f (y ∪ J) = true)) x := by
  have key : ∀ x, x ≠ ∅ → a ∉ x →
      f x = flift J A a (((fK J).erase a).powerset.filter (fun y => fG A f (y ∪ J) = true)) x := by
    intro x hx hax
    rw [lift_eq_of_not_mem ha _ x hax]
    have hmem : x ∩ fK J ∈ ((fK J).erase a).powerset := by
      rw [Finset.mem_powerset, sub_erase_iff]
      exact ⟨Finset.inter_subset_right, fun h => hax (Finset.mem_inter.1 h).1⟩
    have e : x ∩ fK J ∪ J = x ∪ J := by
      ext j; simp only [Finset.mem_union, Finset.mem_inter, mem_fK]; tauto
    have hG := chain ha f hE x hx hax J (subset_refl _)
    simp only [Finset.mem_filter, hmem, true_and, e, hG]
    unfold fG
    cases f x <;> simp <;> omega
  intro x hx hxu
  by_cases hax : a ∈ x
  · have h1 : Finset.univ \ x ≠ ∅ := by
      intro h; apply hxu; ext j; simp only [Finset.mem_univ, iff_true]
      by_contra hj
      have : j ∈ Finset.univ \ x := by simp [hj]
      rw [h] at this; simp at this
    have h2 : a ∉ Finset.univ \ x := by simp [hax]
    have := key _ h1 h2
    rw [hf, lift_compl hA ha] at this
    simpa using this
  · exact key x hx hax

lemma uniq (hJ : J.Nonempty) (ha : a ∉ J) (P P' : Finset (Finset (Fin n)))
    (hP : P ⊆ ((fK J).erase a).powerset) (hP' : P' ⊆ ((fK J).erase a).powerset)
    (h : ∀ x, x ≠ ∅ → x ≠ Finset.univ → flift J A a P x = flift J A a P' x) : P = P' := by
  have main : ∀ y ∈ ((fK J).erase a).powerset, (y ∈ P ↔ y ∈ P') := by
    intro y hy
    rw [Finset.mem_powerset, sub_erase_iff] at hy
    have hax : a ∉ y ∪ J := by simp [hy.2, ha]
    have hne : y ∪ J ≠ ∅ := by
      obtain ⟨j, hj⟩ := hJ
      intro e; have : j ∈ y ∪ J := Finset.mem_union_right _ hj
      rw [e] at this; simp at this
    have hnu : y ∪ J ≠ Finset.univ := fun e => hax (e ▸ Finset.mem_univ a)
    have e : (y ∪ J) ∩ fK J = y := by
      ext j; simp only [Finset.mem_inter, Finset.mem_union, mem_fK]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h h'
      · intro h'; exact ⟨Or.inl h', mem_fK.1 (hy.1 h')⟩
    have := h _ hne hnu
    rw [lift_eq_of_not_mem ha _ _ hax, lift_eq_of_not_mem ha _ _ hax, e] at this
    by_cases h1 : y ∈ P <;> by_cases h2 : y ∈ P' <;> simp_all
  ext y
  by_cases hy : y ∈ ((fK J).erase a).powerset
  · exact main y hy
  · exact ⟨fun h => absurd (hP h) hy, fun h => absurd (hP' h) hy⟩

lemma edges_of_agree (ha : a ∉ J) (f : Finset (Fin n) → Bool) (P : Finset (Finset (Fin n)))
    (h : ∀ x, x ≠ ∅ → x ≠ Finset.univ → f x = flift J A a P x) : Edges J A f := by
  intro i hi x hx hx0 hxu
  have h1 : x ≠ Finset.univ := fun e => hx (e ▸ Finset.mem_univ i)
  have h2 : insert i x ≠ ∅ := Finset.insert_ne_empty i x
  rw [h x hx0 h1, h _ h2 hxu, lift_J_edge ha P i hi x hx]
  cases flift J A a P x <;> by_cases hiA : i ∈ A <;> simp [hiA]

end fixedsec
theorem main :
∀ n : Nat, 2 ≤ n →
  let W := Finset (Fin n)
  let compl := fun x : W => Finset.univ \ x
  let F := Finset.univ.filter (fun f : W → Bool => ∀ x, f (compl x) = !(f x))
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
  ∀ (J A : W) (a : Fin n), J.Nonempty → A ⊆ J → a ∉ J →
    let K := (Finset.univ : W) \ J
    let V := (K.erase a).powerset
    let rep := fun x : W => if a ∈ x then K \ x else x ∩ K
    let phase := fun (P : Finset W) (x : W) =>
      xor (decide (rep x ∈ P)) (decide (a ∈ x ∧ A.card % 2 = 0))
    let lift := fun (P : Finset W) (x : W) => xor (phase P x) (decide ((x ∩ A).card % 2 = 1))
    ∀ t : Nat, t % 2 = 1 →
      let loss := fun (z : W) (f : W → Bool) (i : Fin n) => t*Q - margin (w t z f) i
      let fixed := fun (f : W → Bool) => ∀ i ∈ J, loss ∅ f i = if i ∈ A then Q-1 else 0
      let change := fun (P : Finset W) (x : W) (i : Fin n) => phase P x ≠ phase P (flip i x)
      (∀ f ∈ F, ∀ (z : W) (i : Fin n) (k : Nat), protects i k (w t z f) ↔ k ≤ margin (w t z f) i) ∧
      (∀ f ∈ F, fixed f ↔ ∃! P : Finset W, P ⊆ V ∧
        ∀ x : W, x ≠ ∅ → x ≠ Finset.univ → f x = lift P x) ∧
      (∀ P ⊆ V, lift P ∈ F ∧ fixed (lift P) ∧ ∀ (z : W) (i : Fin n), i ∈ K →
        loss z (lift P) i + (if change P z i then 1 else 0) =
          2^(J.card-1) * (V.filter (fun y => change P y i)).card) := by
  intro n hn W compl F bit neg raw protects flip Q w margin J A a hJ hAJ haJ K V rep phase lift t ht loss
    fixed change
  have haK : a ∈ fK J := mem_fK.2 haJ
  have hfix : ∀ f : Finset (Fin n) → Bool, (∀ x, f (Finset.univ \ x) = !f x) →
      (fixed f ↔ Edges J A f) := by
    intro f hfa
    constructor
    · intro h i hi x hx hx0 hxu
      have := (fixed_iff hn t ht f hfa A i).1 (h i hi)
      exact this x ((mem_fR_empty i x).2 ⟨hx, hx0, hxu⟩)
    · intro h i hi
      refine (fixed_iff hn t ht f hfa A i).2 ?_
      intro x hx
      obtain ⟨h1, h2, h3⟩ := (mem_fR_empty i x).1 hx
      exact h i hi x h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · intro f _ z i k
    exact protects_iff i k _
  · intro f hf
    have hfa : ∀ x, f (Finset.univ \ x) = !f x := (Finset.mem_filter.1 hf).2
    rw [hfix f hfa]
    constructor
    · intro hE
      refine ⟨((fK J).erase a).powerset.filter (fun y => fG A f (y ∪ J) = true),
        ⟨Finset.filter_subset _ _, agree_of_edges hAJ haJ f hfa hE⟩, ?_⟩
      rintro P' ⟨hP', hag⟩
      apply uniq (A := A) hJ haJ P' _ hP' (Finset.filter_subset _ _)
      intro x hx0 hxu
      exact (hag x hx0 hxu).symm.trans (agree_of_edges hAJ haJ f hfa hE x hx0 hxu)
    · rintro ⟨P, ⟨_, hag⟩, _⟩
      exact edges_of_agree haJ f P hag
  · intro P hP
    have hla : ∀ x, flift J A a P (Finset.univ \ x) = !flift J A a P x := lift_compl hAJ haJ P
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hla⟩, ?_, ?_⟩
    · exact (hfix _ hla).2 (edges_of_agree haJ _ P (fun _ _ _ => rfl))
    · intro z i hi
      have hc := core hn t ht (flift J A a P) hla z i
      have hsplit := split_card z i (fun x => flift J A a P x ≠ flift J A a P (insert i x))
      have hT := fT_filter hn (flift J A a P) hla z i
      have hcong : (fS i).filter (fun x => flift J A a P x ≠ flift J A a P (insert i x)) =
          (fS i).filter (fun x => fphase J A a P x ≠ fphase J A a P (insert i x)) :=
        Finset.filter_congr (fun x _ => lift_K_iff hAJ P i hi x _ (Or.inl rfl))
      have h1 := count_half (fphase J A a P) i
      have h2 := count_fiber J (fphase J A a P) i hi (phase_inter haJ P)
      have h3 := count_V (fK J) a i haK hi (fphase J A a P) (decide (A.card % 2 = 0))
        (fun s hs => phase_compl haJ P s hs)
      have hz : (flift J A a P z ≠ flift J A a P (fflip i z)) ↔
          (fphase J A a P z ≠ fphase J A a P (fflip i z)) := lift_K_iff hAJ P i hi z _ (Or.inr rfl)
      have hpow : 2^J.card = 2 * 2^(J.card - 1) := by
        obtain ⟨j, hj⟩ := hJ
        have : J.card = (J.card - 1) + 1 := by
          have := Finset.card_pos.2 ⟨j, hj⟩; omega
        rw [this, pow_succ]; simp; ring
      have hQ := pow_split hn
      show t * 2^(n-2) - fmargin (fw t z (flift J A a P)) i +
          (if fphase J A a P z ≠ fphase J A a P (fflip i z) then 1 else 0) =
        2^(J.card-1) * (((fK J).erase a).powerset.filter
          (fun y => fphase J A a P y ≠ fphase J A a P (fflip i y))).card
      rw [hcong] at hsplit
      rw [hsplit, h2, h3] at h1
      rw [hQ] at hc
      have hM : t * (2 * 2^(n-2)) = 2 * (t * 2^(n-2)) := by ring
      rw [hM] at hc
      rw [hpow] at h1
      have hif : (if flift J A a P z ≠ flift J A a P (fflip i z) then 1 else 0) =
          (if fphase J A a P z ≠ fphase J A a P (fflip i z) then 1 else 0) := by
        by_cases hh : fphase J A a P z ≠ fphase J A a P (fflip i z)
        · rw [if_pos hh, if_pos (hz.2 hh)]
        · rw [if_neg hh, if_neg (fun h' => hh (hz.1 h'))]
      rw [hif] at hT
      generalize (((fK J).erase a).powerset.filter
          (fun y => fphase J A a P y ≠ fphase J A a P (fflip i y))).card = X at h1 ⊢
      generalize 2^(J.card - 1) = Y at h1 ⊢
      generalize t * 2^(n-2) = M at hc ⊢
      generalize (if fphase J A a P z ≠ fphase J A a P (fflip i z) then 1 else 0) = c at hT ⊢
      generalize ((fR z i).filter (fun x => flift J A a P x ≠ flift J A a P (insert i x))).card = R
        at hc h1
      generalize ((fT z i).filter (fun x => flift J A a P x ≠ flift J A a P (insert i x))).card = T
        at hT h1
      have h1' : R + T = 2 * (Y * X) := by linarith
      generalize Y * X = YX at h1' ⊢
      omega

end PEqualNP.Outside.L_meta_60470


theorem PEqualNP.Outside.L_meta_60470 :
∀ n : Nat, 2 ≤ n →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let W := Finset (Fin n)
  let compl := fun x : W => Finset.univ \ x
  let F := Finset.univ.filter (fun f : W → Bool => ∀ x, f (compl x) = !(f x))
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
  ∀ (J A : W) (a : Fin n), J.Nonempty → A ⊆ J → a ∉ J →
    let K := (Finset.univ : W) \ J
    let V := (K.erase a).powerset
    let rep := fun x : W => if a ∈ x then K \ x else x ∩ K
    let phase := fun (P : Finset W) (x : W) =>
      xor (decide (rep x ∈ P)) (decide (a ∈ x ∧ A.card % 2 = 0))
    let lift := fun (P : Finset W) (x : W) => xor (phase P x) (decide ((x ∩ A).card % 2 = 1))
    ∀ t : Nat, t % 2 = 1 →
      let loss := fun (z : W) (f : W → Bool) (i : Fin n) => t*Q - margin (w t z f) i
      let fixed := fun (f : W → Bool) => ∀ i ∈ J, loss ∅ f i = if i ∈ A then Q-1 else 0
      let change := fun (P : Finset W) (x : W) (i : Fin n) => phase P x ≠ phase P (flip i x)
      (∀ f ∈ F, ∀ (z : W) (i : Fin n) (k : Nat), protects i k (w t z f) ↔ k ≤ margin (w t z f) i) ∧
      (∀ f ∈ F, fixed f ↔ ∃! P : Finset W, P ⊆ V ∧
        ∀ x : W, x ≠ ∅ → x ≠ Finset.univ → f x = lift P x) ∧
      (∀ P ⊆ V, lift P ∈ F ∧ fixed (lift P) ∧ ∀ (z : W) (i : Fin n), i ∈ K →
        loss z (lift P) i + (if change P z i then 1 else 0) =
          2^(J.card-1) * (V.filter (fun y => change P y i)).card) := by
  intro n hn
  have h := PEqualNP.Outside.L_meta_60470.main n hn
  dsimp only at h ⊢
  convert h
