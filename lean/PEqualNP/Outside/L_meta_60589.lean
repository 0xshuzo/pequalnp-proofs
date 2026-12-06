import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60589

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

section mine
variable {n : ℕ}

lemma ff2 (i : Fin n) (x : Finset (Fin n)) : fflip i (fflip i x) = x := by
  unfold fflip; by_cases h : i ∈ x <;> simp [h]

lemma mem_fflip (i j : Fin n) (x : Finset (Fin n)) : j ∈ fflip i x ↔ (j ∈ x ↔ j ≠ i) := by
  unfold fflip
  split_ifs with h' <;> by_cases h : j = i <;> subst_vars <;> simp_all

lemma mem_fflip_ne {i j : Fin n} (h : j ≠ i) (x : Finset (Fin n)) : j ∈ fflip i x ↔ j ∈ x := by
  rw [mem_fflip]; tauto

lemma mem_fflip_self (i : Fin n) (x : Finset (Fin n)) : i ∈ fflip i x ↔ i ∉ x := by
  rw [mem_fflip]; simp

lemma fflip_compl (i : Fin n) (x : Finset (Fin n)) :
    fflip i (Finset.univ \ x) = Finset.univ \ fflip i x := by
  ext j; simp only [mem_fflip, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto

lemma fflip_ne_self (i : Fin n) (x : Finset (Fin n)) : fflip i x ≠ x := by
  intro h
  have h2 : i ∈ fflip i x ↔ i ∈ x := by rw [h]
  rw [mem_fflip_self] at h2; tauto

lemma exists_other (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, j ≠ i := by
  by_cases h : i.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

lemma fflip_ne_compl (hn : 2 ≤ n) (i : Fin n) (x : Finset (Fin n)) : fflip i x ≠ Finset.univ \ x := by
  obtain ⟨j, hj⟩ := exists_other hn i
  intro h
  have h2 : j ∈ fflip i x ↔ j ∈ Finset.univ \ x := by rw [h]
  rw [mem_fflip_ne hj] at h2; simp at h2 <;> tauto

lemma compl_ne_self (hn : 1 ≤ n) (x : Finset (Fin n)) : Finset.univ \ x ≠ x := by
  intro h
  have h2 : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ \ x ↔ (⟨0, by omega⟩ : Fin n) ∈ x := by rw [h]
  simp at h2 <;> tauto

lemma compl2 (x : Finset (Fin n)) : Finset.univ \ (Finset.univ \ x) = x := by
  ext j; simp

def FF (i : Fin n) : Finset (Finset (Fin n)) := Finset.univ.filter (fun x => i ∉ x)

def rp (i : Fin n) (y : Finset (Fin n)) : Finset (Fin n) := if i ∈ y then fflip i y else y

lemma rp_mem (i : Fin n) (y : Finset (Fin n)) : rp i y ∈ FF i := by
  unfold rp FF; split_ifs with h <;> simp [mem_fflip_self, h]

lemma rp_cases (i : Fin n) (y : Finset (Fin n)) : rp i y = y ∨ rp i y = fflip i y := by
  unfold rp; split_ifs <;> simp

lemma term_rp (v : Finset (Fin n) → ℕ) (i : Fin n) (y : Finset (Fin n)) :
    min (v (rp i y)) (v (fflip i (rp i y))) = min (v y) (v (fflip i y)) := by
  unfold rp; split_ifs
  · rw [ff2, min_comm]
  · rfl

lemma rp_of (i : Fin n) (x y : Finset (Fin n)) (hx : i ∉ x) (h : x = y ∨ fflip i x = y) : rp i y = x := by
  rcases h with rfl | rfl
  · simp [rp, hx]
  · have : i ∈ fflip i x := (mem_fflip_self i x).2 hx
    simp [rp, this, ff2]

lemma rp_ne (hn : 2 ≤ n) (i : Fin n) (z : Finset (Fin n)) : rp i z ≠ rp i (Finset.univ \ z) := by
  intro h
  have c1 := compl_ne_self (by omega) z
  have c2 := fflip_ne_compl hn i z
  rcases rp_cases i z with h1 | h1 <;> rcases rp_cases i (Finset.univ \ z) with h2 | h2 <;>
    rw [h1, h2] at h
  · exact c1 h.symm
  · rw [fflip_compl] at h
    apply c2; conv_rhs => rw [h]
    rw [compl2]
  · exact c2 h
  · have := congrArg (fflip i) h
    rw [ff2, ff2] at this; exact c1 this.symm

lemma margin_two (hn : 2 ≤ n) (v v' : Finset (Fin n) → ℕ) (z : Finset (Fin n)) (i : Fin n)
    (h : ∀ x, x ≠ z → x ≠ Finset.univ \ z → v x = v' x) :
    fmargin v i + (min (v' z) (v' (fflip i z)) +
        min (v' (Finset.univ \ z)) (v' (fflip i (Finset.univ \ z)))) =
      fmargin v' i + (min (v z) (v (fflip i z)) +
        min (v (Finset.univ \ z)) (v (fflip i (Finset.univ \ z)))) := by
  have hne := rp_ne hn i z
  have key : ∀ u : Finset (Fin n) → ℕ, fmargin u i = min (u z) (u (fflip i z)) +
      (min (u (Finset.univ \ z)) (u (fflip i (Finset.univ \ z))) +
        ∑ x ∈ ((FF i).erase (rp i z)).erase (rp i (Finset.univ \ z)), min (u x) (u (fflip i x))) := by
    intro u
    unfold fmargin
    change ∑ x ∈ FF i, _ = _
    rw [← Finset.add_sum_erase _ _ (rp_mem i z),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, rp_mem i (Finset.univ \ z)⟩),
      term_rp, term_rp]
  have hrest : ∑ x ∈ ((FF i).erase (rp i z)).erase (rp i (Finset.univ \ z)), min (v x) (v (fflip i x)) =
      ∑ x ∈ ((FF i).erase (rp i z)).erase (rp i (Finset.univ \ z)), min (v' x) (v' (fflip i x)) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_erase] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    have hxF : i ∉ x := by simpa [FF] using h3
    rw [h x (fun e => h2 (rp_of i x z hxF (Or.inl e)).symm)
      (fun e => h1 (rp_of i x _ hxF (Or.inl e)).symm),
      h (fflip i x) (fun e => h2 (rp_of i x z hxF (Or.inr e)).symm)
      (fun e => h1 (rp_of i x _ hxF (Or.inr e)).symm)]
  rw [key v, key v', hrest]; omega

def bk (t : ℕ) (f : Finset (Fin n) → Bool) (x : Finset (Fin n)) : ℕ := t/2 + (if f x then 1 else 0)
def ww (t : ℕ) (z : Finset (Fin n)) (f : Finset (Fin n) → Bool) (x : Finset (Fin n)) : ℕ :=
  if x = z ∨ x = Finset.univ \ z then t else t/2 + (if f x then 1 else 0)
def cutn (f : Finset (Fin n) → Bool) (z : Finset (Fin n)) (i : Fin n) : ℕ :=
  if f z = f (fflip i z) then 0 else 1
def Anti (f : Finset (Fin n) → Bool) : Prop := ∀ x, f (Finset.univ \ x) = !f x

lemma cutn_le (f : Finset (Fin n) → Bool) (z : Finset (Fin n)) (i : Fin n) : cutn f z i ≤ 1 := by
  unfold cutn; split_ifs <;> omega

lemma cutn_compl (f : Finset (Fin n) → Bool) (hf : Anti f) (z : Finset (Fin n)) (i : Fin n) :
    cutn f (Finset.univ \ z) i = cutn f z i := by
  unfold cutn; rw [fflip_compl, hf, hf]; cases f z <;> cases f (fflip i z) <;> rfl

lemma cutn_rp (f : Finset (Fin n) → Bool) (z : Finset (Fin n)) (i : Fin n) :
    cutn f (rp i z) i = cutn f z i := by
  unfold rp; split_ifs
  · unfold cutn; rw [ff2]; by_cases e : f z = f (fflip i z)
    · rw [if_pos e.symm, if_pos e]
    · rw [if_neg (Ne.symm e), if_neg e]
  · rfl

lemma margin_ww (hn : 2 ≤ n) (t : ℕ) (ht : 1 ≤ t) (f : Finset (Fin n) → Bool) (hf : Anti f)
    (z : Finset (Fin n)) (i : Fin n) :
    fmargin (ww t z f) i = fmargin (bk t f) i + cutn f z i := by
  have key := margin_two hn (bk t f) (ww t z f) z i (fun x h1 h2 => by
    unfold ww bk; rw [ite_eq_right_iff.2 (fun h => absurd h (not_or.2 ⟨h1, h2⟩))])
  have e1 : fflip i z ≠ z := fflip_ne_self i z
  have e2 : fflip i z ≠ Finset.univ \ z := fflip_ne_compl hn i z
  have e3 : fflip i (Finset.univ \ z) ≠ Finset.univ \ z := fflip_ne_self _ _
  have e4 : fflip i (Finset.univ \ z) ≠ z := by
    rw [fflip_compl]; intro h; apply e2; conv_rhs => rw [← h]
    rw [compl2]
  simp only [ww, bk, e1, e2, e3, e4, true_or, or_true, if_true, or_self, if_false] at key
  rw [fflip_compl, hf, hf] at key
  unfold cutn
  generalize f z = p at key ⊢
  generalize f (fflip i z) = q at key ⊢
  cases p <;> cases q <;> simp at key ⊢ <;> omega

lemma margin_toggle (hn : 2 ≤ n) (t : ℕ) (f g : Finset (Fin n) → Bool) (hf : Anti f)
    (y : Finset (Fin n)) (hgy : g y = !f y) (hgyc : g (Finset.univ \ y) = !f (Finset.univ \ y))
    (hg : ∀ x, x ≠ y → x ≠ Finset.univ \ y → g x = f x) (i : Fin n) :
    fmargin (bk t g) i + (1 - cutn f y i) = fmargin (bk t f) i + cutn f y i := by
  have key := margin_two hn (bk t f) (bk t g) y i (fun x h1 h2 => by unfold bk; rw [hg x h1 h2])
  have e1 : fflip i y ≠ y := fflip_ne_self i y
  have e2 : fflip i y ≠ Finset.univ \ y := fflip_ne_compl hn i y
  have e3 : fflip i (Finset.univ \ y) ≠ Finset.univ \ y := fflip_ne_self _ _
  have e4 : fflip i (Finset.univ \ y) ≠ y := by
    rw [fflip_compl]; intro h; apply e2; conv_rhs => rw [← h]
    rw [compl2]
  simp only [bk, hgy, hgyc, hg _ e1 e2, hg _ e4 e3] at key
  rw [fflip_compl, hf, hf] at key
  unfold cutn
  generalize f y = p at key ⊢
  generalize f (fflip i y) = q at key ⊢
  cases p <;> cases q <;> simp at key ⊢ <;> omega

lemma half_sum {α : Type*} (S : Finset α) (τ : α → α) (hτ : ∀ x ∈ S, τ x ∈ S)
    (hττ : ∀ x ∈ S, τ (τ x) = x) (c : α → ℕ) (hc : ∀ x ∈ S, c x + c (τ x) = 1) :
    2 * ∑ x ∈ S, c x = S.card := by
  have h1 : ∑ x ∈ S, c (τ x) = ∑ x ∈ S, c x :=
    Finset.sum_nbij' τ τ hτ hτ hττ hττ (fun x _ => rfl)
  have h2 : ∑ x ∈ S, (c x + c (τ x)) = S.card := by
    rw [Finset.sum_congr rfl hc]; simp
  rw [Finset.sum_add_distrib, h1] at h2; omega

lemma card_FF (i : Fin n) : 2 * (FF i).card = 2^n := by
  have := sum_split i (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin] at this
  rw [this]; unfold FF; ring

lemma half_anti (f : Finset (Fin n) → Bool) (hf : Anti f) :
    2 * ∑ x : Finset (Fin n), (if f x then 1 else 0) = 2^n := by
  have := half_sum (Finset.univ : Finset (Finset (Fin n))) (fun x => Finset.univ \ x)
    (fun x _ => Finset.mem_univ _) (fun x _ => compl2 x) (fun x => if f x then 1 else 0)
    (fun x _ => by
      show (if f x then 1 else 0) + (if f (Finset.univ \ x) then 1 else 0) = 1
      rw [hf]; cases f x <;> rfl)
  rw [this]; simp

def Kc (f : Finset (Fin n) → Bool) (i : Fin n) : ℕ := ∑ x ∈ FF i, cutn f x i

lemma two_margin (hn : 1 ≤ n) (t : ℕ) (ht : t % 2 = 1) (f : Finset (Fin n) → Bool) (hf : Anti f)
    (i : Fin n) : 2 * fmargin (bk t f) i + Kc f i = 2^(n-1) * t := by
  have hpt : ∀ x, 2 * min (bk t f x) (bk t f (fflip i x)) + cutn f x i =
      2 * (t/2) + ((if f x then 1 else 0) + (if f (fflip i x) then 1 else 0)) := by
    intro x; unfold bk cutn; cases f x <;> cases f (fflip i x) <;> simp <;> omega
  have hs : 2 * fmargin (bk t f) i + Kc f i =
      ∑ x ∈ FF i, (2 * (t/2) + ((if f x then 1 else 0) + (if f (fflip i x) then 1 else 0))) := by
    show 2 * ∑ x ∈ FF i, min (bk t f x) (bk t f (fflip i x)) + ∑ x ∈ FF i, cutn f x i = _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => hpt x)
  have hsplit := sum_split i (fun x => if f x then 1 else 0)
  have hs2 : ∑ x ∈ FF i, ((if f x then 1 else 0) + (if f (fflip i x) then 1 else 0)) =
      ∑ x : Finset (Fin n), (if f x then 1 else 0) := by
    rw [hsplit]; apply Finset.sum_congr rfl; intro x hx
    simp only [FF, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [fflip_of_not_mem i x hx]
  rw [hs, Finset.sum_add_distrib, hs2]
  have h1 := half_anti f hf
  have h2 := card_FF i
  have hp : 2^n = 2 * 2^(n-1) := by rw [← pow_succ']; congr 1; omega
  simp only [Finset.sum_const, smul_eq_mul]
  have ht' : t = 2 * (t/2) + 1 := by omega
  have e : (FF i).card = 2^(n-1) := by omega
  have e2 : ∑ x : Finset (Fin n), (if f x then 1 else 0) = 2^(n-1) := by omega
  rw [e, e2]
  conv_rhs => rw [ht']
  ring

lemma Kc_pos (f : Finset (Fin n) → Bool) (z : Finset (Fin n)) (i : Fin n) :
    cutn f z i ≤ Kc f i := by
  unfold Kc
  rw [← cutn_rp f z i]
  exact Finset.single_le_sum (f := fun x => cutn f x i) (fun _ _ => Nat.zero_le _) (rp_mem i z)

end mine

section mine2
variable {n : ℕ}

def rep (a : Fin n) (x : Finset (Fin n)) : Finset (Fin n) := if a ∈ x then Finset.univ \ x else x
def spl (a : Fin n) (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) : Bool :=
  xor (decide (rep a x ∈ P)) (decide (a ∈ x))

lemma rep_compl (a : Fin n) (x : Finset (Fin n)) : rep a (Finset.univ \ x) = rep a x := by
  unfold rep; by_cases h : a ∈ x <;> simp [h, compl2]

lemma rep_cases (a : Fin n) (x : Finset (Fin n)) : rep a x = x ∨ rep a x = Finset.univ \ x := by
  unfold rep; split_ifs <;> simp

lemma not_mem_rep (a : Fin n) (x : Finset (Fin n)) : a ∉ rep a x := by
  unfold rep; split_ifs with h <;> simp [h]

lemma rep_eq_iff (a : Fin n) (y : Finset (Fin n)) (hy : a ∉ y) (x : Finset (Fin n)) :
    rep a x = y ↔ (x = y ∨ x = Finset.univ \ y) := by
  unfold rep
  constructor
  · split_ifs with h
    · intro e; right; rw [← e, compl2]
    · intro e; left; exact e
  · rintro (rfl | rfl)
    · simp [hy]
    · have : a ∈ Finset.univ \ y := by simp [hy]
      simp [this, compl2]

lemma spl_anti (a : Fin n) (P : Finset (Finset (Fin n))) : Anti (spl a P) := by
  intro x
  unfold spl
  rw [rep_compl]
  have : a ∈ Finset.univ \ x ↔ ¬ a ∈ x := by simp
  by_cases h : a ∈ x <;> by_cases h2 : rep a x ∈ P <;> simp [h, h2]

def tog (P : Finset (Finset (Fin n))) (y : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  if y ∈ P then P.erase y else insert y P

lemma mem_tog (P : Finset (Finset (Fin n))) (y z : Finset (Fin n)) : z ∈ tog P y ↔ (z ∈ P ↔ z ≠ y) := by
  unfold tog
  split_ifs with h
  · by_cases e : z = y
    · subst e; simp [h]
    · simp [e]
  · by_cases e : z = y
    · subst e; simp [h]
    · simp [e]

lemma spl_tog (a : Fin n) (P : Finset (Finset (Fin n))) (y : Finset (Fin n)) (hy : a ∉ y)
    (x : Finset (Fin n)) :
    spl a (tog P y) x = if x = y ∨ x = Finset.univ \ y then !spl a P x else spl a P x := by
  unfold spl
  simp only [mem_tog]
  have e := rep_eq_iff a y hy x
  split_ifs with h
  · have : rep a x = y := e.2 h
    rw [this]; by_cases h2 : y ∈ P <;> by_cases h3 : a ∈ x <;> simp [h2, h3]
  · have : rep a x ≠ y := fun h' => h (e.1 h')
    by_cases h2 : rep a x ∈ P <;> by_cases h3 : a ∈ x <;> simp [h2, h3, this]

lemma tog_sub (V P : Finset (Finset (Fin n))) (y : Finset (Fin n)) (hP : P ⊆ V) (hy : y ∈ V) :
    tog P y ⊆ V := by
  intro z hz
  rw [mem_tog] at hz
  by_cases e : z = y
  · rw [e]; exact hy
  · exact hP (hz.2 e)

lemma margin_tog (hn : 2 ≤ n) (t : ℕ) (a : Fin n) (P : Finset (Finset (Fin n))) (y : Finset (Fin n))
    (hy : a ∉ y) (i : Fin n) :
    fmargin (bk t (spl a (tog P y))) i + (1 - cutn (spl a P) y i) =
      fmargin (bk t (spl a P)) i + cutn (spl a P) y i := by
  apply margin_toggle hn t _ _ (spl_anti a P) y
  · rw [spl_tog a P y hy]; simp
  · rw [spl_tog a P y hy]; simp
  · intro x h1 h2; rw [spl_tog a P y hy, if_neg (not_or.2 ⟨h1, h2⟩)]

lemma pow_facts (hn : 3 ≤ n) : 2^(n-1) = 4 * 2^(n-3) ∧ 2^(n-2) = 2 * 2^(n-3) := by
  constructor
  · rw [show n - 1 = (n-3) + 2 by omega, pow_add]; ring
  · rw [show n - 2 = (n-3) + 1 by omega, pow_add]; ring

lemma margin_parity (hn : 3 ≤ n) (a : Fin n) (t : ℕ) (ht : t % 2 = 1) (P : Finset (Finset (Fin n)))
    (hP : ∀ y ∈ P, a ∉ y) (i : Fin n) : fmargin (bk t (spl a P)) i % 2 = P.card % 2 := by
  induction P using Finset.induction_on with
  | empty =>
    have h := two_margin (by omega) t ht (spl a ∅) (spl_anti a ∅) i
    have hs : spl a (∅ : Finset (Finset (Fin n))) = fun x => decide (a ∈ x) := by
      funext x; simp [spl]
    obtain ⟨p1, -⟩ := pow_facts hn
    rw [p1] at h
    have hm : 2^(n-3) * 4 * t = 4 * (2^(n-3) * t) := by ring
    simp only [Finset.card_empty, Nat.zero_mod]
    by_cases hia : i = a
    · subst hia
      have hK : Kc (spl i ∅) i = 2^(n-1) := by
        have := card_FF i
        have e : (FF i).card = 2^(n-1) := by
          have hp : 2^n = 2 * 2^(n-1) := by rw [← pow_succ']; congr 1; omega
          omega
        rw [← e]; unfold Kc; rw [Finset.card_eq_sum_ones]
        apply Finset.sum_congr rfl; intro x _
        rw [hs]; unfold cutn; rw [if_neg]
        simp [mem_fflip_self]
      rw [hK, p1] at h
      rw [mul_comm 4 (2^(n-3)), hm] at h
      omega
    · have hK : Kc (spl a ∅) i = 0 := by
        unfold Kc; apply Finset.sum_eq_zero; intro x _
        rw [hs]; unfold cutn; rw [if_pos]; simp [mem_fflip_ne (Ne.symm hia)]
      rw [hK, mul_comm 4 (2^(n-3)), hm] at h
      omega
  | insert y S hyS ih =>
    have hya : a ∉ y := hP y (Finset.mem_insert_self _ _)
    have ih' := ih (fun z hz => hP z (Finset.mem_insert_of_mem hz))
    have e : tog S y = insert y S := by unfold tog; rw [if_neg hyS]
    have h := margin_tog (by omega) t a S y hya i
    rw [e] at h
    have hc := cutn_le (spl a S) y i
    rw [Finset.card_insert_of_notMem hyS]
    omega

def EE (order : Equiv.Perm (Fin n)) (m : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun j : Fin n => j.val < m)).image order

def yy (start : Finset (Fin n)) (order : Equiv.Perm (Fin n)) (m : ℕ) : Finset (Fin n) :=
  (start \ EE order m) ∪ (EE order m \ start)

lemma mem_EE (order : Equiv.Perm (Fin n)) (m : ℕ) (j : Fin n) : order j ∈ EE order m ↔ j.val < m := by
  unfold EE; simp

lemma mem_yy (start : Finset (Fin n)) (order : Equiv.Perm (Fin n)) (m : ℕ) (j : Fin n) :
    order j ∈ yy start order m ↔ (order j ∈ start ↔ ¬ j.val < m) := by
  unfold yy; rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, mem_EE]; tauto

lemma yy_ext {start : Finset (Fin n)} {order : Equiv.Perm (Fin n)} {A B : Finset (Fin n)}
    (h : ∀ j, order j ∈ A ↔ order j ∈ B) : A = B := by
  ext c; have := h (order.symm c); simpa using this

lemma yy_succ (start : Finset (Fin n)) (order : Equiv.Perm (Fin n)) (k : Fin n) :
    yy start order (k.val + 1) = fflip (order k) (yy start order k.val) := by
  apply yy_ext (start := start) (order := order)
  intro j
  rw [mem_yy, mem_fflip, mem_yy]
  have : order j ≠ order k ↔ j ≠ k := order.injective.ne_iff
  rw [this]
  have : j ≠ k ↔ j.val ≠ k.val := Fin.val_ne_iff.symm
  rw [this]
  constructor <;> intro h <;> by_cases h1 : order j ∈ start <;> simp only [h1, true_iff, false_iff] at h ⊢ <;> omega

lemma yy_zero (start : Finset (Fin n)) (order : Equiv.Perm (Fin n)) : yy start order 0 = start := by
  apply yy_ext (start := start) (order := order); intro j; rw [mem_yy]; simp

lemma yy_top (start : Finset (Fin n)) (order : Equiv.Perm (Fin n)) :
    yy start order n = Finset.univ \ start := by
  apply yy_ext (start := start) (order := order); intro j; rw [mem_yy]; simp [j.isLt]

lemma odd_walk (f : Finset (Fin n) → Bool) (hf : Anti f) (start : Finset (Fin n))
    (order : Equiv.Perm (Fin n)) :
    (∑ k : Fin n, cutn f (yy start order k.val) (order k)) % 2 = 1 := by
  let g : ℕ → ℕ := fun m => if h : m < n then cutn f (yy start order m) (order ⟨m, h⟩) else 0
  have hg : ∀ m, m ≤ n → (∑ j ∈ Finset.range m, g j) % 2 =
      if f (yy start order m) = f start then 0 else 1 := by
    intro m
    induction m with
    | zero => intro _; simp [yy_zero]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      have ih' := ih (by omega)
      have hgm : g m = cutn f (yy start order m) (order ⟨m, by omega⟩) := by simp [g, show m < n by omega]
      have hy := yy_succ start order ⟨m, by omega⟩
      simp only at hy
      rw [hgm, hy]
      unfold cutn
      generalize f (yy start order m) = p at ih' ⊢
      generalize f (fflip (order ⟨m, by omega⟩) (yy start order m)) = q
      generalize f start = r at ih' ⊢
      cases p <;> cases q <;> cases r <;> simp at ih' ⊢ <;> omega
  have h := hg n le_rfl
  rw [yy_top, hf] at h
  have e : ∑ k : Fin n, cutn f (yy start order k.val) (order k) = ∑ j ∈ Finset.range n, g j := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro k _; simp [g, k.isLt]
  rw [e, h]; cases f start <;> rfl

end mine2

section quad
variable {n : ℕ}

def nx (k : Fin n) : Fin n := ⟨if k.val + 1 < n then k.val + 1 else 0, by have := k.isLt; split_ifs <;> omega⟩
def pv (k : Fin n) : Fin n := ⟨if k.val = 0 then n - 1 else k.val - 1, by have := k.isLt; split_ifs <;> omega⟩

lemma nx_val (k : Fin n) : (nx k).val = if k.val + 1 < n then k.val + 1 else 0 := rfl
lemma pv_val (k : Fin n) : (pv k).val = if k.val = 0 then n - 1 else k.val - 1 := rfl

lemma nx_eq_iff (k m : Fin n) : nx k = m ↔ k = pv m := by
  rw [Fin.ext_iff, Fin.ext_iff, nx_val, pv_val]
  have := k.isLt; have := m.isLt
  split_ifs <;> omega

lemma pv_nx (k : Fin n) : pv (nx k) = k := ((nx_eq_iff k (nx k)).1 rfl).symm
lemma nx_pv (k : Fin n) : nx (pv k) = k := (nx_eq_iff (pv k) k).2 rfl

lemma sum_nx (g : Fin n → ZMod 2) : ∑ k, g (nx k) = ∑ k, g k :=
  Finset.sum_nbij' nx pv (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun k _ => pv_nx k) (fun k _ => nx_pv k) (fun _ _ => rfl)

lemma nx_ne (hn : 2 ≤ n) (k : Fin n) : nx k ≠ k := by
  intro h; rw [Fin.ext_iff, nx_val] at h; split_ifs at h <;> omega

lemma pv_ne_nx (hn : 3 ≤ n) (k : Fin n) : pv k ≠ nx k := by
  intro h; rw [Fin.ext_iff, nx_val, pv_val] at h; have := k.isLt; split_ifs at h <;> omega

def bb (start : Finset (Fin n)) (order : Equiv.Perm (Fin n)) (k : Fin n) (x : Finset (Fin n)) : ZMod 2 :=
  if (order k ∈ x ↔ order k ∈ start) then 0 else 1

def al (order : Equiv.Perm (Fin n)) (X : Finset (Fin n)) (k : Fin n) : ZMod 2 :=
  (if order k ∈ X then 1 else 0) + (if k.val = 0 ∨ k.val = n - 1 then 1 else 0)

def qq (start : Finset (Fin n)) (order : Equiv.Perm (Fin n)) (X : Finset (Fin n)) (x : Finset (Fin n)) :
    ZMod 2 :=
  ∑ k, bb start order k x * bb start order (nx k) x + ∑ k, al order X k * bb start order k x

def ff (start : Finset (Fin n)) (order : Equiv.Perm (Fin n)) (X : Finset (Fin n)) (x : Finset (Fin n)) :
    Bool := decide (qq start order X x = 1)

lemma bb_flip (start : Finset (Fin n)) (order : Equiv.Perm (Fin n)) (m k : Fin n) (x : Finset (Fin n)) :
    bb start order k (fflip (order m) x) = bb start order k x + if k = m then 1 else 0 := by
  unfold bb
  by_cases h : k = m
  · subst h; simp only [mem_fflip_self, if_true]
    by_cases h1 : order k ∈ x <;> by_cases h2 : order k ∈ start <;> simp [h1, h2] <;> decide
  · have : order k ≠ order m := order.injective.ne h
    simp only [mem_fflip_ne this, if_neg h, add_zero]

lemma qq_flip (hn : 3 ≤ n) (start : Finset (Fin n)) (order : Equiv.Perm (Fin n)) (X : Finset (Fin n))
    (m : Fin n) (x : Finset (Fin n)) :
    qq start order X (fflip (order m) x) = qq start order X x +
      (bb start order (nx m) x + bb start order (pv m) x + al order X m) := by
  unfold qq
  simp only [bb_flip]
  set b := fun k => bb start order k x with hb
  have e1 : ∀ k, (b k + (if k = m then (1 : ZMod 2) else 0)) * (b (nx k) + if nx k = m then 1 else 0) =
      b k * b (nx k) + (if k = m then b (nx k) else 0) + (if k = pv m then b k else 0) +
        (if k = m then (if nx k = m then 1 else 0) else 0) := by
    intro k
    simp only [nx_eq_iff]
    split_ifs <;> ring
  have e2 : ∀ k, al order X k * (b k + if k = m then 1 else 0) =
      al order X k * b k + if k = m then al order X k else 0 := by
    intro k; split_ifs <;> ring
  try simp only [← hb]
  rw [Finset.sum_congr rfl (fun k _ => e1 k), Finset.sum_congr rfl (fun k _ => e2 k)]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have : nx m ≠ m := nx_ne (by omega) m
  simp only [this, if_false]
  ring

lemma bool_key (q c : ZMod 2) :
    (if decide (q = 1) = decide (q + c = 1) then (0 : ℕ) else 1) = if c = 1 then 1 else 0 := by
  revert q c; decide

lemma cutn_ff (hn : 3 ≤ n) (start : Finset (Fin n)) (order : Equiv.Perm (Fin n)) (X : Finset (Fin n))
    (m : Fin n) (x : Finset (Fin n)) :
    cutn (ff start order X) x (order m) =
      if bb start order (nx m) x + bb start order (pv m) x + al order X m = 1 then 1 else 0 := by
  unfold cutn ff
  rw [qq_flip hn]
  exact bool_key _ _

lemma zmod_cast_even (c : ℕ) (h : c % 2 = 0) : (c : ZMod 2) = 0 := by
  rw [← ZMod.natCast_mod, h]; rfl

lemma zmod_cast_odd (c : ℕ) (h : c % 2 = 1) : (c : ZMod 2) = 1 := by
  rw [← ZMod.natCast_mod, h]; rfl

lemma ff_anti (hn : 3 ≤ n) (hodd : n % 2 = 1) (start : Finset (Fin n)) (order : Equiv.Perm (Fin n))
    (X : Finset (Fin n)) (hX : X.card % 2 = 0) : Anti (ff start order X) := by
  intro x
  have hb : ∀ k, bb start order k (Finset.univ \ x) = 1 + bb start order k x := by
    intro k; unfold bb
    by_cases h1 : order k ∈ x <;> by_cases h2 : order k ∈ start <;> simp [h1, h2] <;> decide
  have hX2 : ∑ k, (if order k ∈ X then (1 : ZMod 2) else 0) = 0 := by
    rw [Equiv.sum_comp order (fun i => if i ∈ X then (1 : ZMod 2) else 0)]
    rw [Finset.sum_boole]
    rw [show (Finset.univ.filter (fun i => i ∈ X)) = X by ext; simp]
    exact zmod_cast_even _ hX
  have hE : ∑ k : Fin n, (if k.val = 0 ∨ k.val = n - 1 then (1 : ZMod 2) else 0) = 0 := by
    rw [Finset.sum_boole]
    have : (Finset.univ.filter (fun k : Fin n => k.val = 0 ∨ k.val = n - 1)) =
        {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by
      ext k; simp [Fin.ext_iff]
    rw [this, Finset.card_pair (by simp [Fin.ext_iff]; omega)]
    rfl
  have hA : ∑ k, al order X k = 0 := by
    unfold al; rw [Finset.sum_add_distrib, hX2, hE]; ring
  have hn2 : ((Finset.univ : Finset (Fin n)).card : ZMod 2) = 1 := by
    simp only [Finset.card_univ, Fintype.card_fin]; exact zmod_cast_odd n hodd
  have hq : qq start order X (Finset.univ \ x) = 1 + qq start order X x := by
    unfold qq
    simp only [hb]
    set b := fun k => bb start order k x with hbdef
    try simp only [← hbdef]
    have e1 : ∀ k, (1 + b k) * (1 + b (nx k)) = 1 + b k + b (nx k) + b k * b (nx k) := by
      intro k; ring
    have e2 : ∀ k, al order X k * (1 + b k) = al order X k + al order X k * b k := by
      intro k; ring
    rw [Finset.sum_congr rfl (fun k _ => e1 k), Finset.sum_congr rfl (fun k _ => e2 k)]
    simp only [Finset.sum_add_distrib, hA, sum_nx b]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hn2]
    have h2 : ∀ y : ZMod 2, y + y = 0 := by decide
    have := h2 (∑ k, b k)
    linear_combination this
  unfold ff
  rw [hq]
  generalize qq start order X x = q
  revert q; decide

lemma bb_yy (start : Finset (Fin n)) (order : Equiv.Perm (Fin n)) (m : ℕ) (j : Fin n) :
    bb start order j (yy start order m) = if j.val < m then 1 else 0 := by
  unfold bb; simp only [mem_yy]; by_cases h : j.val < m <;> by_cases h2 : order j ∈ start <;> simp [h, h2]

def Od (order : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ.filter (fun j : Fin n => j.val % 2 = 1)).image order

def vv (start : Finset (Fin n)) (order : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (start \ Od order) ∪ (Od order \ start)

lemma mem_vv (start : Finset (Fin n)) (order : Equiv.Perm (Fin n)) (j : Fin n) :
    order j ∈ vv start order ↔ (order j ∈ start ↔ ¬ j.val % 2 = 1) := by
  unfold vv Od; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]; tauto

lemma bb_vv (start : Finset (Fin n)) (order : Equiv.Perm (Fin n)) (j : Fin n) :
    bb start order j (vv start order) = if j.val % 2 = 1 then 1 else 0 := by
  unfold bb; simp only [mem_vv]; by_cases h : j.val % 2 = 1 <;> by_cases h2 : order j ∈ start <;> simp [h, h2]

lemma cut_walk (hn : 3 ≤ n) (start : Finset (Fin n)) (order : Equiv.Perm (Fin n)) (X : Finset (Fin n))
    (k : Fin n) :
    cutn (ff start order X) (yy start order k.val) (order k) = if order k ∈ X then 0 else 1 := by
  rw [cutn_ff hn, bb_yy, bb_yy, nx_val, pv_val]
  unfold al
  have := k.isLt
  by_cases hX : order k ∈ X <;> simp only [hX, if_true, if_false] <;>
    split_ifs <;> first | omega | (exfalso; revert ‹_›; decide) | skip
  all_goals (first | rfl | (exfalso; omega) | skip)

lemma cut_star (hn : 3 ≤ n) (hodd : n % 2 = 1) (start : Finset (Fin n)) (order : Equiv.Perm (Fin n))
    (X : Finset (Fin n)) (k : Fin n) :
    cutn (ff start order X) (vv start order) (order k) = if order k ∈ X then 1 else 0 := by
  rw [cutn_ff hn, bb_vv, bb_vv, nx_val, pv_val]
  unfold al
  have := k.isLt
  by_cases hX : order k ∈ X <;> simp only [hX, if_true, if_false] <;>
    split_ifs <;> first | omega | (exfalso; revert ‹_›; decide) | skip
  all_goals (first | rfl | (exfalso; omega) | skip)

lemma Kc_ff (hn : 3 ≤ n) (start : Finset (Fin n)) (order : Equiv.Perm (Fin n)) (X : Finset (Fin n))
    (m : Fin n) : 2 * Kc (ff start order X) (order m) = 2^(n-1) := by
  have hF := card_FF (order m)
  have hp : 2^n = 2 * 2^(n-1) := by rw [← pow_succ']; congr 1; omega
  have hne : order (nx m) ≠ order m := order.injective.ne (nx_ne (by omega) m)
  have hne2 : pv m ≠ nx m := pv_ne_nx hn m
  have h := half_sum (FF (order m)) (fflip (order (nx m)))
    (fun x hx => by
      simp only [FF, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [mem_fflip_ne hne.symm]; exact hx)
    (fun x _ => ff2 _ x) (fun x => cutn (ff start order X) x (order m))
    (fun x _ => by
      simp only [cutn_ff hn, bb_flip, if_neg hne2, if_true, add_zero]
      generalize bb start order (nx m) x = p
      generalize bb start order (pv m) x = q
      generalize al order X m = r
      revert p q r; decide)
  unfold Kc; omega

end quad

section mainsec
variable {n : ℕ}

lemma far (hn : 3 ≤ n) (hodd : n % 2 = 1) (start : Finset (Fin n)) (order : Equiv.Perm (Fin n)) (j : ℕ) :
    yy start order j ≠ vv start order ∧ yy start order j ≠ Finset.univ \ vv start order := by
  have m : ∀ (A B : Finset (Fin n)), A = B → ∀ l : Fin n, (order l ∈ A ↔ order l ∈ B) := by
    intro A B h l; rw [h]
  constructor
  · intro h
    have h0 := m _ _ h ⟨0, by omega⟩
    have h1 := m _ _ h ⟨1, by omega⟩
    rw [mem_yy, mem_vv] at h0 h1
    simp only at h0 h1
    by_cases a0 : order ⟨0, by omega⟩ ∈ start <;> by_cases a1 : order ⟨1, by omega⟩ ∈ start <;>
      simp [a0, a1] at h0 h1 <;> omega
  · intro h
    have h0 := m _ _ h ⟨0, by omega⟩
    have h1 := m _ _ h ⟨1, by omega⟩
    have h2 := m _ _ h ⟨n - 1, by omega⟩
    rw [mem_yy, Finset.mem_sdiff, mem_vv] at h0 h1 h2
    simp only [Finset.mem_univ, true_and] at h0 h1 h2
    have hn1 : (n - 1) % 2 = 0 := by omega
    by_cases a0 : order ⟨0, by omega⟩ ∈ start <;> by_cases a1 : order ⟨1, by omega⟩ ∈ start <;>
      by_cases a2 : order ⟨n - 1, by omega⟩ ∈ start <;>
      simp [a0, a1, a2, hn1] at h0 h1 h2 <;> omega

lemma sum_order_mem (order : Equiv.Perm (Fin n)) (X : Finset (Fin n)) :
    ∑ k, (if order k ∈ X then 1 else 0 : ℕ) = X.card := by
  rw [Equiv.sum_comp order (fun i => if i ∈ X then (1 : ℕ) else 0), Finset.sum_boole]
  simp

lemma sum_order_not (order : Equiv.Perm (Fin n)) (X : Finset (Fin n)) :
    ∑ k, (if order k ∈ X then 0 else 1 : ℕ) + X.card = n := by
  rw [← sum_order_mem order X, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun k _ => show (if order k ∈ X then 0 else 1 : ℕ) +
    (if order k ∈ X then 1 else 0) = 1 by split_ifs <;> rfl)]
  simp

lemma cutn_rep (a : Fin n) (f : Finset (Fin n) → Bool) (hf : Anti f) (y : Finset (Fin n)) (i : Fin n) :
    cutn f (rep a y) i = cutn f y i := by
  rcases rep_cases a y with h | h <;> rw [h]
  exact cutn_compl f hf y i

end mainsec

theorem main_stmt :
∀ n : Nat, 3 ≤ n → n % 2 = 1 →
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
    let split := fun (P : Finset W) (x : W) => xor (decide (rep x ∈ P)) (decide (a ∈ x))
    let bank := fun (P : Finset W) (x : W) => t/2 + (if split P x then 1 else 0)
    let original := fun (P : Finset W) (i : Fin n) => margin (bank P) i
    let loss := fun (P : Finset W) (z : W) (i : Fin n) => t*Q - margin (w t z (split P)) i
    let M := Q/2
    ∀ (start : W) (order : Equiv.Perm (Fin n)),
      let earlier := fun (k : Fin n) => (Finset.univ.filter (fun j : Fin n => j.val < k.val)).image order
      let loc := fun (k : Fin n) => rep ((start \ earlier k) ∪ (earlier k \ start))
      let reads := fun (P : Finset W) (X : W) =>
        ∀ k : Fin n, loss P (loc k) (order k) = (if order k ∈ X then M else M-1)
      (∃ v ∈ V, (∀ k : Fin n, v ≠ loc k) ∧
        ∀ X : W, X.card % 2 = 0 → ∃ P ⊆ V, reads P X ∧
          reads (if v ∈ P then P.erase v else insert v P) (compl X)) ∧
      (∀ X : W, ∃ P ⊆ V, reads P X) ∧
      (∀ P ⊆ V, ∀ X : W, reads P X → ∀ i : Fin n,
        let cost := if X.card % 2 = 0 then M else if i ∈ X then M+1 else M-1
        original P i + cost = t*Q ∧
          ∀ k : Nat, protects i k (bank P) ↔ k ≤ t*Q-cost)
  := by
  intro n hn hodd W compl bit neg raw protects flip Q w margin a t ht V rep0 split bank original loss M
    start order earlier loc reads
  have hV : ∀ x : Finset (Fin n), x ∈ V ↔ a ∉ x := by
    intro x
    show x ∈ ((Finset.univ : Finset (Fin n)).erase a).powerset ↔ _
    rw [Finset.mem_powerset]
    constructor
    · intro h ha; exact (Finset.mem_erase.1 (h ha)).1 rfl
    · intro h y hy; exact Finset.mem_erase.2 ⟨fun e => h (e ▸ hy), Finset.mem_univ _⟩
  obtain ⟨p1, p2⟩ := pow_facts hn
  have hQ : Q = 2 * 2^(n-3) := p2
  have hM : M = 2^(n-3) := by show 2^(n-2) / 2 = _; rw [p2]; omega
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.one_le_two_pow
  have hQM : Q = 2 * M := by rw [hQ, hM]
  have hTQ : 2^(n-1) * t = 2 * (t * Q) := by rw [p1, hQ]; ring
  have hTQe : t * Q = 2 * (t * M) := by rw [hQM]; ring
  have ht1 : 1 ≤ t := by omega

  have G : ∀ (P : Finset (Finset (Fin n))) (z : Finset (Fin n)) (i : Fin n),
      fmargin (bk t (spl a P)) i + cutn (spl a P) z i ≤ t * Q ∧
      loss P z i = (t * Q - fmargin (bk t (spl a P)) i) - cutn (spl a P) z i := by
    intro P z i
    have h2 := two_margin (by omega) t ht (spl a P) (spl_anti a P) i
    have hk := Kc_pos (spl a P) z i
    have hc := cutn_le (spl a P) z i
    rw [hTQ] at h2
    refine ⟨by omega, ?_⟩
    show t * Q - fmargin (ww t z (spl a P)) i = _
    rw [margin_ww (by omega) t ht1 (spl a P) (spl_anti a P) z i]
    omega
  have hcutloc : ∀ (P : Finset (Finset (Fin n))) (k : Fin n),
      cutn (spl a P) (loc k) (order k) = cutn (spl a P) (yy start order k.val) (order k) :=
    fun P k => cutn_rep a (spl a P) (spl_anti a P) _ _

  let PX := fun X : Finset (Fin n) => V.filter (fun x => ff start order X x = true)
  let v0 := rep a (vv start order)
  have hv0V : v0 ∈ V := (hV _).2 (not_mem_rep a _)
  have hfar : ∀ j : ℕ, ¬ (yy start order j = v0 ∨ yy start order j = Finset.univ \ v0) := by
    intro j h
    obtain ⟨f1, f2⟩ := far hn hodd start order j
    rcases rep_cases a (vv start order) with e | e <;>
      (change rep a (vv start order) = _ at e) <;> simp only [v0, e, compl2] at h <;> tauto
  have hsplPX : ∀ X : Finset (Fin n), X.card % 2 = 0 → spl a (PX X) = ff start order X := by
    intro X hX
    funext x
    have hA := ff_anti hn hodd start order X hX
    have hmem : rep a x ∈ PX X ↔ ff start order X (rep a x) = true := by
      simp only [PX, Finset.mem_filter, hV, not_mem_rep, not_false_eq_true, true_and]
    have hd : decide (rep a x ∈ PX X) = ff start order X (rep a x) := by
      by_cases h2 : ff start order X (rep a x) = true
      · simp [hmem.2 h2, h2]
      · have : rep a x ∉ PX X := fun h' => h2 (hmem.1 h')
        simp only [this, decide_false]; simpa using h2
    unfold spl
    rw [hd]
    unfold rep
    by_cases h : a ∈ x
    · simp only [h, if_true, hA x]; cases ff start order X x <;> rfl
    · simp only [h, if_false]; cases ff start order X x <;> rfl
  have hbal : ∀ X : Finset (Fin n), X.card % 2 = 0 → ∀ i : Fin n,
      fmargin (bk t (spl a (PX X))) i + M = t * Q := by
    intro X hX i
    have h2 := two_margin (by omega) t ht (spl a (PX X)) (spl_anti a _) i
    have hK := Kc_ff hn start order X (order.symm i)
    rw [Equiv.apply_symm_apply, ← hsplPX X hX] at hK
    rw [hTQ] at h2
    rw [p1] at hK
    rw [hM]
    omega
  have build : ∀ X : Finset (Fin n), X.card % 2 = 0 →
      PX X ⊆ V ∧ reads (PX X) X ∧ reads (tog (PX X) v0) (Finset.univ \ X) := by
    intro X hX
    refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
    · intro k
      obtain ⟨-, hl⟩ := G (PX X) (loc k) (order k)
      have hb := hbal X hX (order k)
      rw [hl, hcutloc, hsplPX X hX, cut_walk hn]
      rw [hsplPX X hX] at hb
      split_ifs <;> omega
    · intro k
      have hy : a ∉ v0 := not_mem_rep a _
      obtain ⟨-, hl⟩ := G (tog (PX X) v0) (loc k) (order k)
      have hb := hbal X hX (order k)
      have htg := margin_tog (by omega) t a (PX X) v0 hy (order k)
      have hc0 : cutn (spl a (PX X)) v0 (order k) = if order k ∈ X then 1 else 0 := by
        rw [cutn_rep a _ (spl_anti a _), hsplPX X hX, cut_star hn hodd]
      have hc1 : cutn (spl a (tog (PX X) v0)) (yy start order k.val) (order k) =
          if order k ∈ X then 0 else 1 := by
        rw [← cut_walk hn start order X k, ← hsplPX X hX]
        unfold cutn
        rw [← yy_succ, spl_tog a _ v0 hy, spl_tog a _ v0 hy, if_neg (hfar _), if_neg (hfar _)]
      have e2 := hcutloc (tog (PX X) v0) k
      rw [hc0] at htg
      rw [hsplPX X hX] at hb htg
      show _ = if order k ∈ Finset.univ \ X then M else M - 1
      by_cases hk : order k ∈ X
      · have h' : order k ∉ Finset.univ \ X := by simp [hk]
        rw [if_neg h', hl, e2, hc1, if_pos hk]
        rw [if_pos hk] at htg
        omega
      · have h' : order k ∈ Finset.univ \ X := by simp [hk]
        rw [if_pos h', hl, e2, hc1, if_neg hk]
        rw [if_neg hk] at htg
        omega
  refine ⟨⟨v0, hv0V, ?_, fun X hX => ⟨PX X, (build X hX).1, (build X hX).2.1, (build X hX).2.2⟩⟩, ?_, ?_⟩
  · intro k e
    have h := hfar k.val
    change v0 = rep a (yy start order k.val) at e
    rcases rep_cases a (yy start order k.val) with e2 | e2 <;> rw [e2] at e
    · exact h (Or.inl e.symm)
    · exact h (Or.inr (by rw [e, compl2]))
  · intro X
    by_cases hX : X.card % 2 = 0
    · exact ⟨PX X, (build X hX).1, (build X hX).2.1⟩
    · have hY : (Finset.univ \ X).card % 2 = 0 := by
        rw [Finset.card_univ_diff, Fintype.card_fin]
        have := Finset.card_le_univ X; simp only [Fintype.card_fin] at this; omega
      obtain ⟨h1, -, h3⟩ := build _ hY
      refine ⟨tog (PX (Finset.univ \ X)) v0, tog_sub V _ v0 h1 hv0V, ?_⟩
      have := h3; rw [compl2] at this; exact this
  · intro P hP X hX i
    have hPa : ∀ y ∈ P, a ∉ y := fun y hy => (hV y).1 (hP hy)
    have hpar : ∀ j, fmargin (bk t (spl a P)) j % 2 = P.card % 2 :=
      fun j => margin_parity hn a t ht P hPa j
    have hodd' := odd_walk (spl a P) (spl_anti a P) start order
    have hk : ∀ k : Fin n, fmargin (bk t (spl a P)) (order k) +
        cutn (spl a P) (yy start order k.val) (order k) ≤ t * Q ∧
        (t * Q - fmargin (bk t (spl a P)) (order k)) - cutn (spl a P) (yy start order k.val) (order k) =
          (if order k ∈ X then M else M - 1) := by
      intro k
      obtain ⟨g1, g2⟩ := G P (loc k) (order k)
      rw [hcutloc] at g1 g2
      exact ⟨g1, g2.symm.trans (hX k)⟩
    have hsumX := sum_order_mem order X
    have hsumN := sum_order_not order X
    have hiX : i = order (order.symm i) := (Equiv.apply_symm_apply order i).symm
    have hcostEq : original P i + (if X.card % 2 = 0 then M else if i ∈ X then M+1 else M-1) = t * Q := by
      show fmargin (bk t (spl a P)) i + _ = _
      by_cases hp : M % 2 = P.card % 2
      · have hc : ∀ k : Fin n, cutn (spl a P) (yy start order k.val) (order k) =
            (if order k ∈ X then 0 else 1) ∧ fmargin (bk t (spl a P)) (order k) + M = t * Q := by
          intro k
          obtain ⟨g1, g2⟩ := hk k
          have hp2 := hpar (order k)
          have hc := cutn_le (spl a P) (yy start order k.val) (order k)
          split_ifs at g2 ⊢ <;> omega
        have hs : ∑ k : Fin n, cutn (spl a P) (yy start order k.val) (order k) =
            ∑ k : Fin n, (if order k ∈ X then 0 else 1) := Finset.sum_congr rfl (fun k _ => (hc k).1)
        rw [hs] at hodd'
        have hXe : X.card % 2 = 0 := by omega
        rw [if_pos hXe, hiX]; exact (hc _).2
      · have hc : ∀ k : Fin n, cutn (spl a P) (yy start order k.val) (order k) =
            (if order k ∈ X then 1 else 0) ∧
            fmargin (bk t (spl a P)) (order k) + (if order k ∈ X then M + 1 else M - 1) = t * Q := by
          intro k
          obtain ⟨g1, g2⟩ := hk k
          have hp2 := hpar (order k)
          have hc := cutn_le (spl a P) (yy start order k.val) (order k)
          split_ifs at g2 ⊢ <;> omega
        have hs : ∑ k : Fin n, cutn (spl a P) (yy start order k.val) (order k) =
            ∑ k : Fin n, (if order k ∈ X then 1 else 0) := Finset.sum_congr rfl (fun k _ => (hc k).1)
        rw [hs, hsumX] at hodd'
        have hXe : ¬ X.card % 2 = 0 := by omega
        rw [if_neg hXe, hiX]; exact (hc _).2
    refine ⟨hcostEq, fun kk => ?_⟩
    have hp := protects_iff i kk (bank P)
    exact hp.trans (by
      show kk ≤ fmargin (bank P) i ↔ _
      have : fmargin (bank P) i = original P i := rfl
      omega)

end PEqualNP.Outside.L_meta_60589

theorem PEqualNP.Outside.L_meta_60589 :
∀ n : Nat, 3 ≤ n → n % 2 = 1 →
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
    let split := fun (P : Finset W) (x : W) => xor (decide (rep x ∈ P)) (decide (a ∈ x))
    let bank := fun (P : Finset W) (x : W) => t/2 + (if split P x then 1 else 0)
    let original := fun (P : Finset W) (i : Fin n) => margin (bank P) i
    let loss := fun (P : Finset W) (z : W) (i : Fin n) => t*Q - margin (w t z (split P)) i
    let M := Q/2
    ∀ (start : W) (order : Equiv.Perm (Fin n)),
      let earlier := fun (k : Fin n) => (Finset.univ.filter (fun j : Fin n => j.val < k.val)).image order
      let loc := fun (k : Fin n) => rep ((start \ earlier k) ∪ (earlier k \ start))
      let reads := fun (P : Finset W) (X : W) =>
        ∀ k : Fin n, loss P (loc k) (order k) = (if order k ∈ X then M else M-1)
      (∃ v ∈ V, (∀ k : Fin n, v ≠ loc k) ∧
        ∀ X : W, X.card % 2 = 0 → ∃ P ⊆ V, reads P X ∧
          reads (if v ∈ P then P.erase v else insert v P) (compl X)) ∧
      (∀ X : W, ∃ P ⊆ V, reads P X) ∧
      (∀ P ⊆ V, ∀ X : W, reads P X → ∀ i : Fin n,
        let cost := if X.card % 2 = 0 then M else if i ∈ X then M+1 else M-1
        original P i + cost = t*Q ∧
          ∀ k : Nat, protects i k (bank P) ↔ k ≤ t*Q-cost) := by
  intro n hn hodd
  have h := PEqualNP.Outside.L_meta_60589.main_stmt n hn hodd
  dsimp only at h ⊢
  convert h
