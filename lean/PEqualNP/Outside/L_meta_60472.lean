import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60472

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

lemma gd_snoc {α : Type*} (l : List α) (x d : α) (i : Nat) :
    (l ++ [x]).getD i d = if i < l.length then l.getD i d else if i = l.length then x else d := by
  simp only [List.getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hnone : ([x] : List α)[i - l.length]? = none :=
      List.getElem?_eq_none (by simp; omega)
    rw [hnone]; rfl

lemma gd_big {α : Type*} (l : List α) (d : α) (i : Nat) (h : l.length ≤ i) : l.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none h]

lemma gd_map {α : Type*} (L : List (α → Bool)) (x : α) (m : ℕ) (hm : m < L.length) :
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
    rw [ih _ (by simp; omega), gd_snoc]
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
    rw [gd_snoc, gd_snoc, hl]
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

section build
variable {α : Type*} (L : List (α → Bool)) (Dom : α → Prop)

def Computes (C : Circuit) (f : α → Bool) : Prop :=
  ∃ j < L.length + C.size, ∀ x, Dom x → (C.wires (L.map fun g => g x)).getD j false = f x

def Ok (C : Circuit) : Prop := Monotone2 C ∧ ReadsBack L.length C

lemma ok_empty : Ok L ⟨[], 0⟩ :=
  ⟨fun g hg => by simp at hg, fun j hj => by simp at hj⟩

lemma computes_input (C : Circuit) (g : α → Bool) (hg : g ∈ L) : Computes L Dom C g := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
  refine ⟨k, by omega, fun x _ => ?_⟩
  rw [wires_prefix _ _ _ (by simpa using hk), gd_map L x k hk]

lemma computes_gate (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (C : Circuit) (hC : Ok L C)
    (f1 f2 : α → Bool) (h1 : Computes L Dom C f1) (h2 : Computes L Dom C f2) :
    ∃ C', Ok L C' ∧ (∀ f, Computes L Dom C f → Computes L Dom C' f) ∧
      Computes L Dom C' (fun x => op.eval [f1 x, f2 x]) := by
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
    rw [gd_snoc] at hi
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
      rw [wires_snoc C _ C.output, gd_snoc]
      simp only [hj', ↓reduceIte]
      exact e x hx
  · refine ⟨L.length + C.size, by simp [Circuit.size], fun x hx => ?_⟩
    have hl : (C.wires (L.map fun g => g x)).length = L.length + C.size := by rw [wires_length]; simp
    rw [wires_snoc C _ C.output, gd_snoc, hl]
    simp only [lt_irrefl, ↓reduceIte, List.map_cons, List.map_nil]
    rw [e1 x hx, e2 x hx]

lemma computes_all (htrue : (fun _ => true) ∈ L) :
    ∀ (gs : List (α → Bool)), (∀ g ∈ gs, g ∈ L) → ∀ C, Ok L C →
      ∃ C', Ok L C' ∧ (∀ f, Computes L Dom C f → Computes L Dom C' f) ∧
        Computes L Dom C' (fun x => gs.all (fun g => g x)) := by
  intro gs
  induction gs with
  | nil =>
    intro _ C hC
    exact ⟨C, hC, fun f h => h, by simpa using computes_input L Dom C _ htrue⟩
  | cons g gs ih =>
    intro hgs C hC
    obtain ⟨C1, hC1, hm1, h1⟩ := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) C hC
    obtain ⟨C2, hC2, hm2, h2⟩ := computes_gate L Dom GateOp.and (Or.inl rfl) C1 hC1 _ _
      (computes_input L Dom C1 g (hgs g (by simp))) h1
    refine ⟨C2, hC2, fun f h => hm2 f (hm1 f h), ?_⟩
    convert h2 using 2 with x
    simp [GateOp.eval]

lemma computes_dnf {ι : Type*} (T : ι → List (α → Bool)) (htrue : (fun _ => true) ∈ L)
    (hfalse : (fun _ => false) ∈ L) :
    ∀ (ss : List ι), (∀ s ∈ ss, ∀ g ∈ T s, g ∈ L) → ∀ C, Ok L C →
      ∃ C', Ok L C' ∧ Computes L Dom C' (fun x => ss.any (fun s => (T s).all (fun g => g x))) := by
  intro ss
  induction ss with
  | nil =>
    intro _ C hC
    exact ⟨C, hC, by simpa using computes_input L Dom C _ hfalse⟩
  | cons s ss ih =>
    intro hT C hC
    obtain ⟨C1, hC1, h1⟩ := ih (fun s' hs' => hT s' (List.mem_cons_of_mem _ hs')) C hC
    obtain ⟨C2, hC2, hm2, h2⟩ := computes_all L Dom htrue (T s) (hT s (by simp)) C1 hC1
    obtain ⟨C3, hC3, -, h3⟩ := computes_gate L Dom GateOp.or (Or.inr rfl) C2 hC2 _ _ h2 (hm2 _ h1)
    refine ⟨C3, hC3, ?_⟩
    convert h3 using 2 with x
    simp [GateOp.eval]

end build
section cube
variable {n : ℕ}

def bitF (i : Fin n) (x : Finset (Fin n)) : Bool := decide (i ∈ x)
def negF (i : Fin n) (x : Finset (Fin n)) : Bool := !(bitF i x)
def rawF : Finset (Finset (Fin n) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bitF
def flipF (i : Fin n) (x : Finset (Fin n)) : Finset (Fin n) := if i ∈ x then x.erase i else insert i x
def marginF (v : Finset (Fin n) → ℕ) (i : Fin n) : ℕ :=
  ∑ x ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x), min (v x) (v (flipF i x))
def protectsF (i : Fin n) (k : Nat) (w : Finset (Fin n) → Nat) : Prop :=
    ∀ lost : Finset (Fin n) → Nat, (∑ x, lost x) < k → ∀ (S : Finset (Fin n)) (p : Nat),
      (Finset.univ.erase i) ⊆ S →
      (let L := (rawF ∪ S.image negF).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ target : Fin n, ∃ j < L.length+C.size,
          ∀ x : Finset (Fin n), lost x < w x → (C.wires (L.map (fun g => g x))).getD j false = negF target x) ↔
        S = Finset.univ)

lemma sum_pairs (i : Fin n) (g : Finset (Fin n) → ℕ) :
    ∑ x, g x = ∑ x ∈ Finset.univ.filter (fun x => i ∉ x), (g x + g (insert i x)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => i ∉ x)]
  congr 1
  symm
  apply Finset.sum_nbij' (fun x => insert i x) (fun y => y.erase i)
  · intro x _; simp
  · intro y _; simp
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.erase_insert hx
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hy
    exact Finset.insert_erase hy
  · intro x _; rfl

lemma marginF_ins (v : Finset (Fin n) → ℕ) (i : Fin n) :
    marginF v i = ∑ x ∈ Finset.univ.filter (fun x => i ∉ x), min (v x) (v (insert i x)) := by
  unfold marginF
  refine Finset.sum_congr rfl (fun x hx => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  simp [flipF, hx]

lemma edge_survives (i : Fin n) (k : ℕ) (v lost : Finset (Fin n) → ℕ) (hk : k ≤ marginF v i)
    (hl : ∑ x, lost x < k) :
    ∃ x, i ∉ x ∧ lost x < v x ∧ lost (insert i x) < v (insert i x) := by
  by_contra H
  push Not at H
  have h1 : marginF v i ≤ ∑ x, lost x := by
    rw [marginF_ins, sum_pairs i lost]
    refine Finset.sum_le_sum (fun x hx => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases lt_or_ge (lost x) (v x) with h | h
    · have := H x hx h; have := min_le_right (v x) (v (insert i x)); omega
    · have := min_le_left (v x) (v (insert i x)); omega
  omega

lemma mem_L_true (S : Finset (Fin n)) :
    (fun _ => true : Finset (Fin n) → Bool) ∈ (rawF ∪ S.image negF).toList := by
  simp [rawF]

lemma mem_L_false (S : Finset (Fin n)) :
    (fun _ => false : Finset (Fin n) → Bool) ∈ (rawF ∪ S.image negF).toList := by
  simp [rawF]

lemma mem_L_bit (S : Finset (Fin n)) (j : Fin n) :
    bitF j ∈ (rawF ∪ S.image negF).toList := by
  simp [rawF]

lemma mem_L_neg (S : Finset (Fin n)) (j : Fin n) (hj : j ∈ S) :
    negF j ∈ (rawF ∪ S.image negF).toList := by
  simp only [Finset.mem_toList, Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨j, hj, rfl⟩

noncomputable def term (i : Fin n) (s : Finset (Fin n)) : List (Finset (Fin n) → Bool) :=
  (Finset.univ : Finset (Fin n)).toList.map
    (fun j => if j ∈ s then bitF j else if j = i then (fun _ => true) else negF j)

lemma term_all (i : Fin n) (s x : Finset (Fin n)) :
    (term i s).all (fun g => g x) = true ↔ ∀ j, (j ∈ s → j ∈ x) ∧ (j ∉ s → j ≠ i → j ∉ x) := by
  simp only [term, List.all_map, List.all_eq_true, Finset.mem_toList, Finset.mem_univ, true_implies,
    Function.comp]
  refine forall_congr' (fun j => ?_)
  by_cases hj : j ∈ s
  · simp [hj, bitF]
  · by_cases hji : j = i
    · subst hji; simp [hj]
    · simp [hj, hji, negF, bitF]

lemma protects_iff (i : Fin n) (k : ℕ) (v : Finset (Fin n) → ℕ) :
    protectsF i k v ↔ k ≤ marginF v i := by
  constructor
  · intro hp
    by_contra hk
    push Not at hk

    let lost : Finset (Fin n) → ℕ := fun x => if i ∉ x then (if v x ≤ v (insert i x) then v x else 0)
        else (if v (x.erase i) ≤ v x then 0 else v x)
    have hsum : ∑ x, lost x = marginF v i := by
      rw [marginF_ins, sum_pairs i lost]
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
    let L := (rawF ∪ S.image negF).toList
    let Dom : Finset (Fin n) → Prop := fun x => lost x < v x
    let ss := (Finset.univ.filter (fun s : Finset (Fin n) => lost s < v s ∧ i ∉ s)).toList
    have hT : ∀ s ∈ ss, ∀ g ∈ term i s, g ∈ L := by
      intro s _ g hg
      simp only [term, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hg
      obtain ⟨j, rfl⟩ := hg
      split_ifs with h1 h2
      · exact mem_L_bit S j
      · exact mem_L_true S
      · exact mem_L_neg S j (by simp [S, h2])
    obtain ⟨C, hC, hfC⟩ := computes_dnf L Dom (term i) (mem_L_true S) (mem_L_false S) ss hT
      ⟨[], 0⟩ (ok_empty L)
    have hval : ∀ x, Dom x → ss.any (fun s => (term i s).all (fun g => g x)) = negF i x := by
      intro x hx
      by_cases hix : i ∈ x
      · have : negF i x = false := by simp [negF, bitF, hix]
        rw [this, Bool.eq_false_iff]
        intro hfx
        simp only [List.any_eq_true, term_all] at hfx
        obtain ⟨s, hs, hall⟩ := hfx
        simp only [ss, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hxs : x = insert i s := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [hix]
          · simp only [Finset.mem_insert, hji, false_or]
            constructor
            · intro hjx; by_contra hjs; exact (hall j).2 hjs hji hjx
            · intro hjs; exact (hall j).1 hjs
        subst hxs
        exact hkill s hs.2 hs.1 hx
      · have : negF i x = true := by simp [negF, bitF, hix]
        rw [this, List.any_eq_true]
        refine ⟨x, by simp [ss]; exact ⟨hx, hix⟩, ?_⟩
        rw [term_all]
        intro j
        exact ⟨id, fun h _ => h⟩
    have hmain := hp lost (by omega) S C.size (subset_refl _)
    simp only at hmain
    have hSne : S ≠ Finset.univ := by
      intro h; have : i ∈ S := by rw [h]; exact Finset.mem_univ i
      simp [S] at this
    apply hSne
    refine hmain.1 ⟨⟨C.gates, 0⟩, hC.1, hC.2, ?_, le_refl _, ?_⟩
    · show 0 < L.length + C.size
      exact Nat.lt_of_lt_of_le (List.length_pos_of_mem (mem_L_true S)) (Nat.le_add_right _ _)
    · intro target
      by_cases ht : target = i
      · subst ht
        obtain ⟨j, hj, e⟩ := hfC
        exact ⟨j, hj, fun x hx => (e x hx).trans (hval x hx)⟩
      · exact computes_input L Dom ⟨C.gates, 0⟩ _ (mem_L_neg S target (by simp [S, ht]))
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
      obtain ⟨x0, hx0, hs0, hs1⟩ := edge_survives i k v lost hk hl
      obtain ⟨j, -, e⟩ := htgt i
      have e0 := e x0 hs0
      have e1 := e (insert i x0) hs1
      have h0 : negF i x0 = true := by simp [negF, bitF, hx0]
      have h1 : negF i (insert i x0) = false := by simp [negF, bitF]
      rw [h0] at e0
      rw [h1] at e1
      set L := (rawF ∪ S.image negF).toList
      have := wires_mono C hmono (L.map fun g => g x0) (L.map fun g => g (insert i x0)) (by simp)
        (fun m hm => ?_) j e0
      · rw [e1] at this; exact Bool.false_ne_true this
      · by_cases hmL : m < L.length
        · rw [gd_map L _ m hmL] at hm ⊢
          have hmem : L[m] ∈ rawF ∪ S.image negF := Finset.mem_toList.1 (List.getElem_mem hmL)
          generalize L[m] = g at hm hmem ⊢
          simp only [rawF, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_univ, true_and] at hmem
          rcases hmem with ((rfl | rfl) | ⟨j', rfl⟩) | ⟨j', hj', rfl⟩
          · exact hm
          · rfl
          · simp only [bitF, decide_eq_true_eq] at hm ⊢; exact Finset.mem_insert_of_mem hm
          · have hji : j' ≠ i := fun h => hiS (h ▸ hj')
            simp only [negF, bitF, Bool.not_eq_true', decide_eq_false_iff_not] at hm ⊢
            simp [hji, hm]
        · rw [gd_big _ _ _ (by simp; omega)] at hm; exact absurd hm Bool.false_ne_true
    · rintro rfl
      set L := (rawF ∪ (Finset.univ : Finset (Fin n)).image negF).toList
      refine ⟨⟨[], 0⟩, (ok_empty L).1, (ok_empty L).2, ?_, by simp [Circuit.size], fun target => ?_⟩
      · show 0 < L.length + 0
        exact List.length_pos_of_mem (mem_L_true (Finset.univ : Finset (Fin n)))
      · exact computes_input L (fun x => lost x < v x) ⟨[], 0⟩ _ (mem_L_neg _ target (Finset.mem_univ _))

end cube
section marg
variable {n : ℕ}

def wF (t : ℕ) (z : Finset (Fin n)) (f : Finset (Fin n) → Bool) (x : Finset (Fin n)) : ℕ :=
  if x = z ∨ x = Finset.univ \ z then t else t/2 + (if f x then 1 else 0)

def cutF (f : Finset (Fin n) → Bool) (i : Fin n) (x : Finset (Fin n)) : ℕ :=
  if f x = f (insert i x) then 0 else 1

lemma card_lacking (i : Fin n) :
    2 * ((Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x)).card = 2 ^ n := by
  have h := sum_pairs i (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin] at h
  rw [h]; ring

lemma pair_point (h : ℕ) (A B : Prop) [Decidable A] [Decidable B] (fx fy : Bool) (hab : ¬ (A ∧ B)) :
    min (if A then 2*h+1 else h + (if fx then 1 else 0)) (if B then 2*h+1 else h + (if fy then 1 else 0)) +
    min (if B then 2*h+1 else h + (if !fy then 1 else 0)) (if A then 2*h+1 else h + (if !fx then 1 else 0)) +
    (if fx = fy then 0 else 1) = 2*h+1 + (if A ∨ B then (if fx = fy then 0 else 1) else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> cases fx <;> cases fy <;> simp_all <;> omega

lemma compl_insert_compl (i : Fin n) (x : Finset (Fin n)) (hx : i ∉ x) :
    insert i (Finset.univ \ insert i x) = Finset.univ \ x := by
  ext l; by_cases h : l = i <;> simp [h, hx]

lemma compl_compl' (x : Finset (Fin n)) : Finset.univ \ (Finset.univ \ x) = x := by
  ext l; simp

lemma exists_other (hn : 2 ≤ n) (i : Fin n) : ∃ l : Fin n, l ≠ i := by
  by_cases h : i.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
  · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at h; simp at h⟩

lemma ins_ne_compl (hn : 2 ≤ n) (i : Fin n) (y : Finset (Fin n)) : insert i y ≠ Finset.univ \ y := by
  intro h
  obtain ⟨l, hl⟩ := exists_other hn i
  have := congrArg (fun s => l ∈ s) h
  simp only [Finset.mem_insert, hl, false_or, Finset.mem_sdiff, Finset.mem_univ, true_and, eq_iff_iff] at this
  tauto

lemma margin_identity (hn : 2 ≤ n) (t : ℕ) (ht : t % 2 = 1) (z : Finset (Fin n))
    (f : Finset (Fin n) → Bool) (hf : ∀ x, f (Finset.univ \ x) = !f x) (i : Fin n) :
    2 * marginF (wF t z f) i + ∑ x ∈ Finset.univ.filter (fun x => i ∉ x), cutF f i x =
      2 ^ (n-1) * t + 2 * cutF f i (z.erase i) := by
  set s := (Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x) with hs
  set zc := Finset.univ \ z with hzc
  have hre : ∑ x ∈ s, min (wF t z f x) (wF t z f (insert i x)) =
      ∑ x ∈ s, min (wF t z f (Finset.univ \ insert i x)) (wF t z f (insert i (Finset.univ \ insert i x))) := by
    apply Finset.sum_nbij' (fun x => Finset.univ \ insert i x) (fun x => Finset.univ \ insert i x)
    · intro x _; simp [s]
    · intro x _; simp [s]
    · intro x hx; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [compl_insert_compl i x hx, compl_compl']
    · intro x hx; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [compl_insert_compl i x hx, compl_compl']
    · intro x hx; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [compl_insert_compl i x hx, compl_compl']
  have hw : ∀ x, wF t z f x = if (x = z ∨ x = zc) then 2*(t/2)+1 else t/2 + (if f x then 1 else 0) := by
    intro x; unfold wF; split_ifs <;> omega
  have hZc : ∀ x : Finset (Fin n), (Finset.univ \ x = z ∨ Finset.univ \ x = zc) ↔ (x = z ∨ x = zc) := by
    intro x
    constructor
    · rintro (h | h)
      · right; rw [hzc, ← h, compl_compl']
      · left; have := congrArg (fun y => Finset.univ \ y) h; simpa [zc, compl_compl'] using this
    · rintro (h | h)
      · right; rw [h]
      · left; rw [h, hzc, compl_compl']
  have hwc : ∀ x, wF t z f (Finset.univ \ x) =
      if (x = z ∨ x = zc) then 2*(t/2)+1 else t/2 + (if !f x then 1 else 0) := by
    intro x; rw [hw, hf]; simp only [hZc]
  have hpt : ∀ x ∈ s, min (wF t z f x) (wF t z f (insert i x)) +
      min (wF t z f (Finset.univ \ insert i x)) (wF t z f (insert i (Finset.univ \ insert i x))) +
      cutF f i x = 2*(t/2)+1 + (if (x = z ∨ x = zc) ∨ (insert i x = z ∨ insert i x = zc) then cutF f i x else 0) := by
    intro x hx
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [compl_insert_compl i x hx, hwc, hwc, hw, hw]
    have hne : insert i x ≠ x := fun h => hx (h ▸ Finset.mem_insert_self i x)
    have hab : ¬ ((x = z ∨ x = zc) ∧ (insert i x = z ∨ insert i x = zc)) := by
      rintro ⟨h1 | h1, h2 | h2⟩
      · exact hne (h2.trans h1.symm)
      · exact ins_ne_compl hn i x (by rw [h2, hzc, h1])
      · exact ins_ne_compl hn i x (by rw [h2, h1, hzc, compl_compl'])
      · exact hne (h2.trans h1.symm)
    unfold cutF
    exact pair_point (t/2) _ _ (f x) (f (insert i x)) hab
  have htouch : s.filter (fun x => (x = z ∨ x = zc) ∨ (insert i x = z ∨ insert i x = zc)) =
      {z.erase i, zc.erase i} := by
    ext x
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, (h | h) | (h | h)⟩
      · left; rw [h] at hx ⊢; exact (Finset.erase_eq_of_notMem hx).symm
      · right; rw [h] at hx ⊢; exact (Finset.erase_eq_of_notMem hx).symm
      · left; rw [← h, Finset.erase_insert hx]
      · right; rw [← h, Finset.erase_insert hx]
    · rintro (h | h)
      · refine ⟨by simp [h], ?_⟩
        by_cases hiz : i ∈ z
        · right; left; rw [h, Finset.insert_erase hiz]
        · left; left; rw [h, Finset.erase_eq_of_notMem hiz]
      · refine ⟨by simp [h], ?_⟩
        by_cases hiz : i ∈ zc
        · right; right; rw [h, Finset.insert_erase hiz]
        · left; right; rw [h, Finset.erase_eq_of_notMem hiz]
  have hdist : z.erase i ≠ zc.erase i := by
    intro h
    obtain ⟨l, hl⟩ := exists_other hn i
    have := congrArg (fun s => l ∈ s) h
    simp only [Finset.mem_erase, hl, ne_eq, not_false_eq_true, true_and, zc, Finset.mem_sdiff,
      Finset.mem_univ, eq_iff_iff] at this
    tauto
  have hcut2 : cutF f i (zc.erase i) = cutF f i (z.erase i) := by
    have e1 : zc.erase i = Finset.univ \ insert i (z.erase i) := by
      ext l; by_cases h : l = i <;> simp [zc, h]
    have e2 : insert i (zc.erase i) = Finset.univ \ (z.erase i) := by
      rw [e1, compl_insert_compl i _ (Finset.notMem_erase i z)]
    unfold cutF
    rw [e2, e1, hf, hf]
    cases f (z.erase i) <;> cases f (insert i (z.erase i)) <;> simp
  have hsum := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hre, Finset.sum_add_distrib,
    ← Finset.sum_filter, htouch, Finset.sum_pair hdist, hcut2, Finset.sum_const, smul_eq_mul] at hsum
  have hcard := card_lacking (n := n) i
  rw [← hs] at hcard
  have hpow : 2 ^ n = 2 * 2 ^ (n-1) := by
    rw [← pow_succ']; congr 1; omega
  rw [marginF_ins, ← hs]
  have ht2 : t = 2*(t/2)+1 := by omega
  have : s.card = 2^(n-1) := by omega
  rw [this] at hsum
  nth_rewrite 3 [ht2]
  linarith
end marg
section split
variable {n : ℕ}

def repF (K : Finset (Fin n)) (a : Fin n) (x : Finset (Fin n)) : Finset (Fin n) :=
  if a ∈ x then K \ x else x ∩ K
def phaseF (K A : Finset (Fin n)) (a : Fin n) (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) : Bool :=
  xor (decide (repF K a x ∈ P)) (decide (a ∈ x ∧ A.card % 2 = 0))
def liftF (K A : Finset (Fin n)) (a : Fin n) (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) : Bool :=
  xor (phaseF K A a P x) (decide ((x ∩ A).card % 2 = 1))

lemma double_sum (σ : Finset (Fin n) → Finset (Fin n)) (hσ : ∀ x, σ (σ x) = x)
    (q : Finset (Fin n) → Prop) [DecidablePred q] (hq : ∀ x, q (σ x) ↔ ¬ q x)
    (G : Finset (Fin n) → ℕ) (hG : ∀ x, G (σ x) = G x) :
    ∑ x, G x = 2 * ∑ x ∈ Finset.univ.filter q, G x := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ q, two_mul]
  congr 1
  apply Finset.sum_nbij' σ σ
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; rw [hq]; exact hx
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; rw [hq]; simpa using hx
  · intro x _; exact hσ x
  · intro x _; exact hσ x
  · intro x _; exact (hG x).symm

lemma liftF_compl (K A : Finset (Fin n)) (a : Fin n) (hA : ∀ l ∈ A, l ∈ Finset.univ \ K) (haK : a ∈ K)
    (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    liftF K A a P (Finset.univ \ x) = !liftF K A a P x := by
  have hrep : repF K a (Finset.univ \ x) = repF K a x := by
    unfold repF
    by_cases hax : a ∈ x
    · simp only [Finset.mem_sdiff, Finset.mem_univ, hax, not_true_eq_false, and_false, ↓reduceIte, true_and]
      ext l; simp; tauto
    · simp only [Finset.mem_sdiff, Finset.mem_univ, hax, not_false_eq_true, and_self, ↓reduceIte]
      ext l; simp; tauto
  have hcard : ((Finset.univ \ x) ∩ A).card + (x ∩ A).card = A.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext l; by_cases h : l ∈ x <;> simp [h]
    · rw [Finset.disjoint_left]; intro l h1 h2; simp at h1 h2; exact h1.1 h2.1
  have hpar : decide (((Finset.univ \ x) ∩ A).card % 2 = 1) =
      xor (decide ((x ∩ A).card % 2 = 1)) (decide (A.card % 2 = 1)) := by
    rcases Nat.mod_two_eq_zero_or_one (x ∩ A).card with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one A.card with h2 | h2 <;> simp [h1, h2] <;> omega
  have hodd : decide (A.card % 2 = 1) = !decide (A.card % 2 = 0) := by
    rcases Nat.mod_two_eq_zero_or_one A.card with h | h <;> simp [h]
  have hph : phaseF K A a P (Finset.univ \ x) = xor (phaseF K A a P x) (decide (A.card % 2 = 0)) := by
    unfold phaseF; rw [hrep]
    by_cases hax : a ∈ x
    · simp only [Finset.mem_sdiff, Finset.mem_univ, hax, not_true_eq_false, and_false, false_and,
        decide_false, true_and]
      cases decide (repF K a x ∈ P) <;> cases decide (A.card % 2 = 0) <;> rfl
    · simp only [Finset.mem_sdiff, Finset.mem_univ, hax, not_false_eq_true, true_and, false_and,
        decide_false]
      cases decide (repF K a x ∈ P) <;> cases decide (A.card % 2 = 0) <;> rfl
  unfold liftF
  rw [hph, hpar, hodd]
  cases phaseF K A a P x <;> cases decide ((x ∩ A).card % 2 = 1) <;> cases decide (A.card % 2 = 0) <;> rfl

lemma cut_lift (K A : Finset (Fin n)) (a i : Fin n) (hiA : i ∉ A) (P : Finset (Finset (Fin n)))
    (x : Finset (Fin n)) : cutF (liftF K A a P) i x = cutF (phaseF K A a P) i x := by
  have : insert i x ∩ A = x ∩ A := by
    ext l; by_cases h : l = i
    · subst h; simp [hiA]
    · simp [h]
  unfold cutF liftF
  rw [this]
  cases phaseF K A a P x <;> cases phaseF K A a P (insert i x) <;> simp

lemma phase_toggle (K A : Finset (Fin n)) (a j : Fin n) (hjK : j ∉ K) (hja : j ≠ a)
    (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    phaseF K A a P (flipF j x) = phaseF K A a P x := by
  have h1 : (a ∈ flipF j x) ↔ a ∈ x := by
    unfold flipF; split_ifs <;> simp [hja.symm]
  have h2 : ∀ l ∈ K, (l ∈ flipF j x ↔ l ∈ x) := by
    intro l hl
    have : l ≠ j := fun h => hjK (h ▸ hl)
    unfold flipF; split_ifs <;> simp [this]
  have h3 : repF K a (flipF j x) = repF K a x := by
    unfold repF
    simp only [h1]
    split_ifs
    · ext l; simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨hl, h⟩; exact ⟨hl, by rwa [← h2 l hl]⟩
      · rintro ⟨hl, h⟩; exact ⟨hl, by rwa [h2 l hl]⟩
    · ext l; simp only [Finset.mem_inter]
      constructor
      · rintro ⟨h, hl⟩; exact ⟨by rwa [← h2 l hl], hl⟩
      · rintro ⟨h, hl⟩; exact ⟨by rwa [h2 l hl], hl⟩
  unfold phaseF; simp only [h3, h1]

lemma phase_twist (K A : Finset (Fin n)) (a i : Fin n) (haK : a ∈ K) (hiK : i ∈ K)
    (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) (hix : i ∉ x) :
    phaseF K A a P (symmDiff x (K.erase i)) = xor (phaseF K A a P (insert i x)) (decide (A.card % 2 = 0)) ∧
    phaseF K A a P (insert i (symmDiff x (K.erase i))) = xor (phaseF K A a P x) (decide (A.card % 2 = 0)) := by
  have m1 : (a ∈ symmDiff x (K.erase i)) ↔ ¬ (a ∈ insert i x) := by
    by_cases hai : a = i
    · subst hai; simp [Finset.mem_symmDiff, hix]
    · simp [Finset.mem_symmDiff, hai, haK]
  have m2 : (a ∈ insert i (symmDiff x (K.erase i))) ↔ ¬ (a ∈ x) := by
    by_cases hai : a = i
    · subst hai; simp [hix]
    · simp [Finset.mem_symmDiff, hai, haK]
  have r1 : repF K a (symmDiff x (K.erase i)) = repF K a (insert i x) := by
    unfold repF
    by_cases hax : a ∈ insert i x
    · have : a ∉ symmDiff x (K.erase i) := by rw [m1]; simp [hax]
      simp only [this, hax, ↓reduceIte]
      ext l; by_cases hl : l = i
      · subst hl; simp [Finset.mem_symmDiff, hix]
      · simp [Finset.mem_symmDiff, hl]; tauto
    · have : a ∈ symmDiff x (K.erase i) := by rw [m1]; exact hax
      simp only [this, hax, ↓reduceIte]
      ext l; by_cases hl : l = i
      · subst hl; simp [Finset.mem_symmDiff, hix]
      · simp [Finset.mem_symmDiff, hl]; tauto
  have r2 : repF K a (insert i (symmDiff x (K.erase i))) = repF K a x := by
    unfold repF
    by_cases hax : a ∈ x
    · have : a ∉ insert i (symmDiff x (K.erase i)) := by rw [m2]; simp [hax]
      simp only [this, hax, ↓reduceIte]
      ext l; by_cases hl : l = i
      · subst hl; simp [Finset.mem_symmDiff, hix, hiK]
      · simp [Finset.mem_symmDiff, hl]; tauto
    · have : a ∈ insert i (symmDiff x (K.erase i)) := by rw [m2]; exact hax
      simp only [this, hax, ↓reduceIte]
      ext l; by_cases hl : l = i
      · subst hl; simp [Finset.mem_symmDiff, hix, hiK]
      · simp [Finset.mem_symmDiff, hl]; tauto
  unfold phaseF
  rw [r1, r2]
  constructor
  · by_cases h : a ∈ insert i x
    · have : a ∉ symmDiff x (K.erase i) := by rw [m1]; simp [h]
      simp only [this, h, false_and, true_and, decide_false]
      cases decide (repF K a (insert i x) ∈ P) <;> cases decide (A.card % 2 = 0) <;> rfl
    · have : a ∈ symmDiff x (K.erase i) := by rw [m1]; exact h
      simp only [this, h, false_and, true_and, decide_false]
      cases decide (repF K a (insert i x) ∈ P) <;> cases decide (A.card % 2 = 0) <;> rfl
  · by_cases h : a ∈ x
    · have : a ∉ insert i (symmDiff x (K.erase i)) := by rw [m2]; simp [h]
      simp only [this, h, false_and, true_and, decide_false]
      cases decide (repF K a x ∈ P) <;> cases decide (A.card % 2 = 0) <;> rfl
    · have : a ∈ insert i (symmDiff x (K.erase i)) := by rw [m2]; exact h
      simp only [this, h, false_and, true_and, decide_false]
      cases decide (repF K a x ∈ P) <;> cases decide (A.card % 2 = 0) <;> rfl

lemma bool_cut (p q e : Bool) :
    (if xor q e = xor p e then 0 else 1 : ℕ) = if p = q then 0 else 1 := by
  cases p <;> cases q <;> cases e <;> rfl

lemma cut_four (K A : Finset (Fin n)) (a i j b : Fin n) (haK : a ∈ K) (hiK : i ∈ K) (hjK : j ∉ K)
    (hbK : b ∈ K) (hbi : b ≠ i) (P : Finset (Finset (Fin n))) :
    (∑ x ∈ Finset.univ.filter (fun x => i ∉ x), cutF (phaseF K A a P) i x) % 4 = 0 := by
  have hja : j ≠ a := fun h => hjK (h ▸ haK)
  have hji : j ≠ i := fun h => hjK (h ▸ hiK)
  let ph := phaseF K A a P
  let G1 : Finset (Fin n) → ℕ := fun x => if i ∉ x then cutF ph i x else 0
  let G2 : Finset (Fin n) → ℕ := fun x => if j ∉ x then G1 x else 0
  have e0 : ∑ x ∈ Finset.univ.filter (fun x => i ∉ x), cutF ph i x = ∑ x, G1 x := by
    rw [Finset.sum_filter]
  have hflip2 : ∀ x : Finset (Fin n), flipF j (flipF j x) = x := by
    intro x; unfold flipF; by_cases h : j ∈ x <;> simp [h]
  have hflipq : ∀ x : Finset (Fin n), (j ∉ flipF j x) ↔ ¬ (j ∉ x) := by
    intro x; unfold flipF; by_cases h : j ∈ x <;> simp [h]
  have hflipi : ∀ x : Finset (Fin n), (i ∈ flipF j x) ↔ i ∈ x := by
    intro x; unfold flipF; by_cases h : j ∈ x <;> simp [h, hji.symm]
  have hcomm : ∀ x : Finset (Fin n), insert i (flipF j x) = flipF j (insert i x) := by
    intro x; unfold flipF; by_cases h : j ∈ x
    · have : j ∈ insert i x := Finset.mem_insert_of_mem h
      simp only [h, this, if_true]; rw [Finset.erase_insert_of_ne (Ne.symm hji)]
    · have : j ∉ insert i x := by simp [h, hji]
      simp only [h, this, if_false]; exact Finset.insert_comm i j x
  have e1 : ∑ x, G1 x = 2 * ∑ x, G2 x := by
    rw [double_sum (flipF j) hflip2 (fun x => j ∉ x) hflipq G1, Finset.sum_filter]
    intro x
    simp only [G1, hflipi]
    by_cases hi : i ∈ x
    · simp [hi]
    · simp only [hi, not_false_eq_true, if_true]
      unfold cutF; simp only [ph, hcomm, phase_toggle K A a j hjK hja]
  let σ : Finset (Fin n) → Finset (Fin n) := fun x => symmDiff x (K.erase i)
  have hσ : ∀ x, σ (σ x) = x := by intro x; simp [σ, symmDiff_symmDiff_cancel_right]
  have hσq : ∀ x, (b ∉ σ x) ↔ ¬ (b ∉ x) := by
    intro x; simp [σ, Finset.mem_symmDiff, hbi, hbK]
  have hσi : ∀ x, (i ∈ σ x) ↔ i ∈ x := by intro x; simp [σ, Finset.mem_symmDiff]
  have hσj : ∀ x, (j ∈ σ x) ↔ j ∈ x := by
    intro x; simp [σ, Finset.mem_symmDiff, hjK]
  have e2 : ∑ x, G2 x = 2 * ∑ x ∈ Finset.univ.filter (fun x => b ∉ x), G2 x := by
    apply double_sum σ hσ (fun x => b ∉ x) hσq G2
    intro x
    simp only [G2, G1, hσi, hσj]
    by_cases hj : j ∈ x
    · simp [hj]
    · by_cases hi : i ∈ x
      · simp [hj, hi]
      · simp only [hj, hi, not_false_eq_true, if_true]
        obtain ⟨t1, t2⟩ := phase_twist K A a i haK hiK P x hi
        unfold cutF; simp only [ph, σ, t1, t2]
        exact bool_cut _ _ _
  rw [e0, e1, e2]; omega

end split
section rb
variable {n : ℕ}

def gF (K : Finset (Fin n)) (a i : Fin n) : Finset (Fin n) := if i = a then K.erase a else {i}

def rbF (K A : Finset (Fin n)) (a : Fin n) (P : Finset (Finset (Fin n))) (z : Finset (Fin n)) (i : Fin n) : Bool :=
  xor (xor (decide (z ∈ P)) (decide (symmDiff z (gF K a i) ∈ P))) (decide (i = a ∧ A.card % 2 = 0))

lemma bool_ne (p q : Bool) : (if p = q then 0 else 1 : ℕ) = 1 ↔ xor p q = true := by
  cases p <;> cases q <;> simp

lemma phase_inside (K A : Finset (Fin n)) (a : Fin n) (P : Finset (Finset (Fin n))) (y : Finset (Fin n))
    (hy : y ⊆ K) (hay : a ∉ y) : phaseF K A a P y = decide (y ∈ P) := by
  unfold phaseF repF
  have : y ∩ K = y := Finset.inter_eq_left.2 hy
  simp [hay, this]

lemma cut_z (K A : Finset (Fin n)) (a i : Fin n) (haK : a ∈ K) (hiK : i ∈ K) (P : Finset (Finset (Fin n)))
    (z : Finset (Fin n)) (hz : z ⊆ K.erase a) :
    cutF (phaseF K A a P) i (z.erase i) = 1 ↔ rbF K A a P z i = true := by
  have hzK : z ⊆ K := hz.trans (Finset.erase_subset a K)
  have haz : a ∉ z := fun h => by have := hz h; simp at this
  unfold cutF rbF
  rw [bool_ne]
  by_cases hia : i = a
  · subst hia
    rw [Finset.erase_eq_of_notMem haz]
    have hrep : repF K i (insert i z) = symmDiff z (gF K i i) := by
      unfold repF gF
      simp only [Finset.mem_insert_self, if_true]
      ext l; by_cases hl : l = i
      · subst hl; simp [Finset.mem_symmDiff, haz]
      · simp only [Finset.mem_sdiff, Finset.mem_insert, hl, false_or, Finset.mem_symmDiff,
          Finset.mem_erase, ne_eq, not_false_eq_true, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact Or.inr ⟨h1, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact absurd h1 (by intro hh; exact (by have := hz h1; simp at this; tauto : False))
          · exact ⟨h1, h2⟩
    rw [phase_inside K A i P z hzK haz]
    unfold phaseF; rw [hrep]
    simp only [Finset.mem_insert_self, true_and, and_true, if_true]
    cases decide (z ∈ P) <;> cases decide (symmDiff z (gF K i i) ∈ P) <;>
      cases decide (A.card % 2 = 0) <;> rfl
  · have hg : gF K a i = {i} := by simp [gF, hia]
    rw [hg]
    have hand : (decide (i = a ∧ A.card % 2 = 0)) = false := by simp [hia]
    rw [hand, Bool.xor_false]
    have hsub1 : z.erase i ⊆ K := (Finset.erase_subset i z).trans hzK
    have hsub2 : insert i (z.erase i) ⊆ K := Finset.insert_subset hiK hsub1
    have ha1 : a ∉ z.erase i := fun h => haz (Finset.mem_of_mem_erase h)
    have ha2 : a ∉ insert i (z.erase i) := by simp [Ne.symm hia, haz]
    rw [phase_inside K A a P _ hsub1 ha1, phase_inside K A a P _ hsub2 ha2]
    by_cases hiz : i ∈ z
    · have e1 : insert i (z.erase i) = z := Finset.insert_erase hiz
      have e2 : z.erase i = symmDiff z {i} := by
        ext l; by_cases hl : l = i
        · subst hl; simp [Finset.mem_symmDiff, hiz]
        · simp [Finset.mem_symmDiff, hl]
      rw [e1, e2]
      cases decide (z ∈ P) <;> cases decide (symmDiff z {i} ∈ P) <;> rfl
    · have e1 : insert i (z.erase i) = symmDiff z {i} := by
        ext l; by_cases hl : l = i
        · subst hl; simp [Finset.mem_symmDiff, hiz]
        · simp [Finset.mem_symmDiff, hl]
      rw [e1, Finset.erase_eq_of_notMem hiz]

lemma readBit_formula (hn : 2 ≤ n) (K A : Finset (Fin n)) (a i j b : Fin n) (hA : ∀ l ∈ A, l ∉ K)
    (haK : a ∈ K) (hiK : i ∈ K) (hjK : j ∉ K) (hbK : b ∈ K) (hbi : b ≠ i)
    (t : ℕ) (ht : t % 2 = 1) (P : Finset (Finset (Fin n))) (z : Finset (Fin n)) (hz : z ⊆ K.erase a) :
    decide ((t * 2^(n-2) - marginF (wF t z (liftF K A a P)) i) % 2 = 1) = rbF K A a P z i := by
  have hiA : i ∉ A := fun h => hA i h hiK
  have hf : ∀ x, liftF K A a P (Finset.univ \ x) = !liftF K A a P x :=
    liftF_compl K A a (fun l hl => by simp [hA l hl]) haK P
  have hid := margin_identity hn t ht z (liftF K A a P) hf i
  set S := ∑ x ∈ Finset.univ.filter (fun x => i ∉ x), cutF (liftF K A a P) i x with hS
  have hS4 : S % 4 = 0 := by
    rw [hS]; simp only [cut_lift K A a i hiA]; exact cut_four K A a i j b haK hiK hjK hbK hbi P
  have hc1 : cutF (liftF K A a P) i (z.erase i) ≤ 1 := by unfold cutF; split_ifs <;> omega
  have hcS : cutF (liftF K A a P) i (z.erase i) ≤ S := by
    rw [hS]
    exact Finset.single_le_sum (f := fun x => cutF (liftF K A a P) i x) (fun _ _ => Nat.zero_le _)
      (by simp)
  have hpow : 2 ^ (n-1) = 2 * 2^(n-2) := by rw [← pow_succ']; congr 1; omega
  rw [hpow] at hid
  have key : (t * 2^(n-2) - marginF (wF t z (liftF K A a P)) i) % 2 = 1 ↔
      cutF (liftF K A a P) i (z.erase i) = 1 := by
    have : 2 * 2 ^ (n - 2) * t = 2 * (t * 2^(n-2)) := by ring
    rw [this] at hid
    omega
  have := cut_z K A a i haK hiK P z hz
  rw [← cut_lift K A a i hiA, ← key] at this
  rw [Bool.eq_iff_iff, decide_eq_true_iff, this]
end rb
section fold
variable {n : ℕ}

lemma gF_sub (K : Finset (Fin n)) (a i : Fin n) (hi : i ∈ K) : gF K a i ⊆ K.erase a := by
  unfold gF; split_ifs with h
  · exact subset_refl _
  · intro l hl; simp at hl; subst hl; simp [h, hi]

lemma s_sub (K : Finset (Fin n)) (a i : Fin n) (hi : i ∈ K) (z : Finset (Fin n)) (hz : z ⊆ K.erase a) :
    symmDiff z (gF K a i) ⊆ K.erase a := by
  intro l hl
  rw [Finset.mem_symmDiff] at hl
  rcases hl with ⟨h, _⟩ | ⟨h, _⟩
  · exact hz h
  · exact gF_sub K a i hi h

lemma gF_nonempty (K : Finset (Fin n)) (a i : Fin n) (hK : 2 ≤ K.card) (haK : a ∈ K) :
    (gF K a i).Nonempty := by
  unfold gF; split_ifs
  · rw [← Finset.card_pos, Finset.card_erase_of_mem haK]; omega
  · simp

lemma rb_ne (K A : Finset (Fin n)) (a : Fin n) (P R : Finset (Finset (Fin n))) (z : Finset (Fin n)) (i : Fin n) :
    rbF K A a P z i ≠ rbF K A a R z i ↔
      ¬ ((z ∈ symmDiff P R) ↔ (symmDiff z (gF K a i) ∈ symmDiff P R)) := by
  unfold rbF
  generalize decide (i = a ∧ A.card % 2 = 0) = c
  simp only [Finset.mem_symmDiff]
  cases c <;> by_cases h1 : z ∈ P <;> by_cases h2 : z ∈ R <;> by_cases h3 : symmDiff z (gF K a i) ∈ P <;>
    by_cases h4 : symmDiff z (gF K a i) ∈ R <;> simp [h1, h2, h3, h4]

def bd (K : Finset (Fin n)) (a : Fin n) (D : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (K.erase a).powerset.filter (fun z => ∃ i ∈ K, ¬ ((z ∈ D) ↔ (symmDiff z (gF K a i) ∈ D)))

lemma connected (K : Finset (Fin n)) (a : Fin n) (haK : a ∈ K) (D : Finset (Finset (Fin n)))
    (hD : D ⊆ (K.erase a).powerset) (hne : D.Nonempty) (hnV : D ≠ (K.erase a).powerset) :
    ∃ u ∈ D, ∃ i ∈ K, symmDiff u (gF K a i) ∉ D := by
  by_contra H
  push Not at H
  obtain ⟨u0, hu0⟩ := hne
  have step : ∀ T : Finset (Fin n), T ⊆ K.erase a → symmDiff u0 T ∈ D := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; rw [show symmDiff u0 ∅ = u0 by ext; simp [Finset.mem_symmDiff]]; exact hu0
    | @insert l T hl ih =>
      intro hT
      have hlK : l ∈ K.erase a := hT (Finset.mem_insert_self l T)
      have hla : l ≠ a := (Finset.mem_erase.1 hlK).1
      have := H _ (ih ((Finset.subset_insert l T).trans hT)) l (Finset.mem_of_mem_erase hlK)
      have hg : gF K a l = {l} := by simp [gF, hla]
      rw [hg, symmDiff_assoc] at this
      have e : symmDiff T {l} = insert l T := by
        ext m; by_cases hm : m = l
        · subst hm; simp [Finset.mem_symmDiff, hl]
        · simp [Finset.mem_symmDiff, hm]
      rwa [e] at this
  apply hnV
  apply Finset.Subset.antisymm hD
  intro y hy
  have hu0V := Finset.mem_powerset.1 (hD hu0)
  have hyV := Finset.mem_powerset.1 hy
  have := step (symmDiff u0 y) (by
    intro l hl; rw [Finset.mem_symmDiff] at hl
    rcases hl with ⟨h, _⟩ | ⟨h, _⟩
    · exact hu0V h
    · exact hyV h)
  rwa [← symmDiff_assoc, symmDiff_self, bot_symmDiff] at this

end fold
section bound
variable {n : ℕ}

lemma card_gF (K : Finset (Fin n)) (a k : Fin n) (haK : a ∈ K) :
    (gF K a k).card = if k = a then K.card - 1 else 1 := by
  unfold gF; split_ifs
  · exact Finset.card_erase_of_mem haK
  · simp

lemma card_sd (K : Finset (Fin n)) (a i j : Fin n) (haK : a ∈ K) (hi : i ∈ K) (hj : j ∈ K) (hij : i ≠ j) :
    (symmDiff (gF K a i) (gF K a j)).card = if i = a ∨ j = a then K.card - 2 else 2 := by
  by_cases hia : i = a
  · subst hia
    have hjK : j ∈ K.erase i := by simp [Ne.symm hij, hj]
    have : symmDiff (gF K i i) (gF K i j) = (K.erase i).erase j := by
      simp only [gF, if_true, Ne.symm hij, if_false]
      ext l; by_cases hl : l = j
      · subst hl; simp [Finset.mem_symmDiff, Ne.symm hij, hj]
      · simp [Finset.mem_symmDiff, hl]
    rw [this, Finset.card_erase_of_mem hjK, Finset.card_erase_of_mem hi]; simp; omega
  · by_cases hja : j = a
    · subst hja
      have hiK : i ∈ K.erase j := by simp [hia, hi]
      have : symmDiff (gF K j i) (gF K j j) = (K.erase j).erase i := by
        simp only [gF, if_true, hia, if_false]
        ext l; by_cases hl : l = i
        · subst hl; simp [Finset.mem_symmDiff, hia, hi]
        · simp [Finset.mem_symmDiff, hl]
      rw [this, Finset.card_erase_of_mem hiK, Finset.card_erase_of_mem hj]; simp; omega
    · have : symmDiff (gF K a i) (gF K a j) = {i, j} := by
        simp only [gF, hia, hja, if_false]
        ext l; by_cases hl : l = i
        · subst hl; simp [Finset.mem_symmDiff, hij]
        · by_cases hl2 : l = j
          · subst hl2; simp [Finset.mem_symmDiff, hl]
          · simp [Finset.mem_symmDiff, hl, hl2]
      rw [this, Finset.card_pair hij]; simp [hia, hja]

lemma gF_inj (K : Finset (Fin n)) (a j k : Fin n) (haK : a ∈ K) (hK : 3 ≤ K.card)
    (h : gF K a j = gF K a k) : j = k := by
  by_cases hja : j = a
  · by_cases hka : k = a
    · rw [hja, hka]
    · have := congrArg Finset.card h; rw [card_gF K a j haK, card_gF K a k haK] at this
      simp [hja, hka] at this; omega
  · by_cases hka : k = a
    · have := congrArg Finset.card h; rw [card_gF K a j haK, card_gF K a k haK] at this
      simp [hja, hka] at this; omega
    · simpa [gF, hja, hka] using h

lemma gF_tri (K : Finset (Fin n)) (a i j k : Fin n) (haK : a ∈ K) (hK : 4 ≤ K.card)
    (hi : i ∈ K) (hj : j ∈ K) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    symmDiff (gF K a i) (gF K a j) ≠ gF K a k := by
  intro h
  have := congrArg Finset.card h
  rw [card_sd K a i j haK hi hj hij, card_gF K a k haK] at this
  by_cases hia : i = a
  · have : k ≠ a := fun e => hik (hia.trans e.symm)
    simp_all; omega
  · by_cases hja : j = a
    · have : k ≠ a := fun e => hjk (hja.trans e.symm)
      simp_all; omega
    · simp only [hia, hja, or_self, if_false] at this
      split_ifs at this <;> omega

lemma small_case (K : Finset (Fin n)) (a : Fin n) (haK : a ∈ K) (hK3 : K.card ≤ 3)
    (D : Finset (Finset (Fin n))) (hD : D ⊆ (K.erase a).powerset) (hne : D.Nonempty)
    (hnV : D ≠ (K.erase a).powerset) : bd K a D = (K.erase a).powerset := by
  apply Finset.filter_true_of_mem
  intro z hz
  have hzV := Finset.mem_powerset.1 hz
  obtain ⟨y, hyV, hzy⟩ : ∃ y ∈ (K.erase a).powerset, ¬ ((z ∈ D) ↔ (y ∈ D)) := by
    by_cases hzD : z ∈ D
    · obtain ⟨y, hy, hyD⟩ : ∃ y ∈ (K.erase a).powerset, y ∉ D := by
        by_contra H; push Not at H; exact hnV (Finset.Subset.antisymm hD H)
      exact ⟨y, hy, by simp [hzD, hyD]⟩
    · obtain ⟨y, hy⟩ := hne
      exact ⟨y, hD hy, by simp [hzD, hy]⟩
  have hyV' := Finset.mem_powerset.1 hyV
  set T := symmDiff z y with hT
  have hTsub : T ⊆ K.erase a := by
    intro l hl; rw [hT, Finset.mem_symmDiff] at hl
    rcases hl with ⟨h, _⟩ | ⟨h, _⟩
    · exact hzV h
    · exact hyV' h
  have hzne : z ≠ y := by intro e; subst e; simp at hzy
  have hTne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro e
    apply hzne
    have : symmDiff z y = ⊥ := e
    exact symmDiff_eq_bot.1 this
  have hcE : (K.erase a).card ≤ 2 := by rw [Finset.card_erase_of_mem haK]; omega
  obtain ⟨i, hi, hgi⟩ : ∃ i ∈ K, gF K a i = T := by
    by_cases h1 : T.card = 1
    · obtain ⟨l, hl⟩ := Finset.card_eq_one.1 h1
      have hlE : l ∈ K.erase a := hTsub (by rw [hl]; simp)
      have hla : l ≠ a := (Finset.mem_erase.1 hlE).1
      exact ⟨l, Finset.mem_of_mem_erase hlE, by simp [gF, hla, hl]⟩
    · have hc : (K.erase a).card ≤ T.card := by
        have := Finset.card_pos.2 hTne; omega
      exact ⟨a, haK, by simp only [gF, if_true]; exact (Finset.eq_of_subset_of_card_le hTsub hc).symm⟩
  refine ⟨i, hi, ?_⟩
  rw [hgi, hT, ← symmDiff_assoc, symmDiff_self, bot_symmDiff]
  exact hzy

lemma big_case (K : Finset (Fin n)) (a : Fin n) (haK : a ∈ K) (hK4 : 4 ≤ K.card)
    (D : Finset (Finset (Fin n))) (hD : D ⊆ (K.erase a).powerset) (hne : D.Nonempty)
    (hnV : D ≠ (K.erase a).powerset) : K.card + 1 ≤ (bd K a D).card := by
  obtain ⟨u, hu, i, hi, hv⟩ := connected K a haK D hD hne hnV
  set g := gF K a with hg
  obtain ⟨v, hvdef⟩ : ∃ v, v = symmDiff u (g i) := ⟨_, rfl⟩
  have hv0 : v ∉ D := by rw [hvdef]; exact hv
  have huV : u ⊆ K.erase a := Finset.mem_powerset.1 (hD hu)
  have hmemV : ∀ X ⊆ K.erase a, ∀ j ∈ K, symmDiff X (g j) ∈ (K.erase a).powerset :=
    fun X hX j hj => Finset.mem_powerset.2 (s_sub K a j hj X hX)
  have hvV : v ∈ (K.erase a).powerset := by rw [hvdef]; exact hmemV u huV i hi
  have hbd : ∀ z ∈ (K.erase a).powerset, ∀ j ∈ K, ¬ ((z ∈ D) ↔ (symmDiff z (g j) ∈ D)) → z ∈ bd K a D :=
    fun z hz j hj h => Finset.mem_filter.2 ⟨hz, j, hj, h⟩
  have hcancel : ∀ X Y : Finset (Fin n), symmDiff (symmDiff X Y) Y = X :=
    fun X Y => symmDiff_symmDiff_cancel_right Y X
  have huB : u ∈ bd K a D := hbd u (hD hu) i hi (by rw [← hvdef]; simp [hu, hv0])
  have hvB : v ∈ bd K a D := hbd v hvV i hi (by rw [hvdef, hcancel, ← hvdef]; simp [hu, hv0])
  have hpq : ∀ j ∈ K, symmDiff u (g j) ∈ bd K a D ∨ symmDiff v (g j) ∈ bd K a D := by
    intro j hj
    have hpV := hmemV u huV j hj
    have hqV := hmemV v (Finset.mem_powerset.1 hvV) j hj
    by_cases hp : symmDiff u (g j) ∈ D
    · by_cases hq : symmDiff v (g j) ∈ D
      · right; exact hbd _ hqV j hj (by rw [hcancel]; simp [hq, hv0])
      · left; refine hbd _ hpV i hi ?_
        have : symmDiff (symmDiff u (g j)) (g i) = symmDiff v (g j) := by
          rw [hvdef]; exact symmDiff_right_comm u (g j) (g i)
        rw [this]; simp [hp, hq]
    · left; exact hbd _ hpV j hj (by rw [hcancel]; simp [hp, hu])
  let p := fun j => symmDiff u (g j)
  let X := fun j => if p j ∈ bd K a D then g j else symmDiff (g i) (g j)
  let x := fun j => symmDiff u (X j)
  have hxB : ∀ j ∈ K, x j ∈ bd K a D := by
    intro j hj
    simp only [x, X]
    split_ifs with h
    · exact h
    · have := (hpq j hj).resolve_left h
      rw [hvdef, symmDiff_assoc] at this; exact this
  have hK3 : 3 ≤ K.card := by omega
  have hgne : ∀ j, g j ≠ ⊥ := by
    intro j h
    have := gF_nonempty K a j (by omega) haK
    rw [hg] at h; rw [h] at this; simp at this
  have hXne : ∀ j ∈ K.erase i, X j ≠ ⊥ ∧ X j ≠ g i := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    simp only [X]
    split_ifs
    · exact ⟨hgne j, fun h => hji (gF_inj K a j i haK hK3 h)⟩
    · refine ⟨fun h => hji (gF_inj K a j i haK hK3 (symmDiff_eq_bot.1 h).symm), fun h => hgne j ?_⟩
      exact symmDiff_eq_left.1 h
  have hXinj : ∀ j ∈ K.erase i, ∀ k ∈ K.erase i, X j = X k → j = k := by
    intro j hj k hk h
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    have hki : k ≠ i := (Finset.mem_erase.1 hk).1
    have hjK := Finset.mem_of_mem_erase hj
    have hkK := Finset.mem_of_mem_erase hk
    by_contra hjk
    simp only [X] at h
    split_ifs at h
    · exact hjk (gF_inj K a j k haK hK3 h)
    · exact gF_tri K a i k j haK hK4 hi hkK (Ne.symm hki) (Ne.symm hji) (Ne.symm hjk) h.symm
    · exact gF_tri K a i j k haK hK4 hi hjK (Ne.symm hji) (Ne.symm hki) hjk h
    · exact hjk (gF_inj K a j k haK hK3 (symmDiff_right_injective _ h))
  have hsub : insert u (insert v ((K.erase i).image x)) ⊆ bd K a D := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | rfl | ⟨j, hj, rfl⟩
    · exact huB
    · exact hvB
    · exact hxB j (Finset.mem_of_mem_erase hj)
  have hinj : Set.InjOn x (K.erase i) := by
    intro j hj k hk h
    exact hXinj j hj k hk (symmDiff_right_injective _ h)
  have hu_notin : u ∉ insert v ((K.erase i).image x) := by
    simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨fun h => hgne i ?_, fun j hj h => (hXne j hj).1 ?_⟩
    · exact symmDiff_eq_left.1 (by rw [← hvdef]; exact h.symm)
    · exact symmDiff_eq_left.1 h
  have hv_notin : v ∉ (K.erase i).image x := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro j hj h
    rw [hvdef] at h
    exact (hXne j hj).2 (symmDiff_right_injective u h)
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hu_notin, Finset.card_insert_of_notMem hv_notin,
    Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hi] at this
  omega

lemma card_V (K : Finset (Fin n)) (a : Fin n) (haK : a ∈ K) :
    ((K.erase a).powerset).card = 2 ^ (K.card - 1) := by
  rw [Finset.card_powerset, Finset.card_erase_of_mem haK]

lemma lower_bound (K : Finset (Fin n)) (a : Fin n) (haK : a ∈ K) (hK2 : 2 ≤ K.card)
    (D : Finset (Finset (Fin n))) (hD : D ⊆ (K.erase a).powerset) (hne : D.Nonempty)
    (hnV : D ≠ (K.erase a).powerset) :
    min ((K.erase a).powerset).card (K.card + 1) ≤ (bd K a D).card := by
  by_cases h3 : K.card ≤ 3
  · rw [small_case K a haK h3 D hD hne hnV]; exact min_le_left _ _
  · exact (min_le_right _ _).trans (big_case K a haK (by omega) D hD hne hnV)

end bound
section exact
variable {n : ℕ}

lemma pow_ge (k : ℕ) (hk : 3 ≤ k) : k + 1 ≤ 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have h1 := Nat.lt_two_pow_self (n := m)
  have : m + 3 - 1 = m + 2 := by omega
  rw [this, pow_add]; omega

lemma bd_single (K : Finset (Fin n)) (a : Fin n) (haK : a ∈ K) (hK2 : 2 ≤ K.card) :
    (bd K a {∅}).card = min ((K.erase a).powerset).card (K.card + 1) := by
  have hbd : bd K a {∅} = insert ∅ (K.image (gF K a)) := by
    ext z
    simp only [bd, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Finset.mem_insert,
      Finset.mem_image]
    have hsd : ∀ i, symmDiff z (gF K a i) = ∅ ↔ z = gF K a i := fun i => symmDiff_eq_bot
    simp only [hsd]
    constructor
    · rintro ⟨_, i, hi, h⟩
      by_cases hz : z = ∅
      · left; exact hz
      · right; exact ⟨i, hi, (by tauto : gF K a i = z)⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · refine ⟨Finset.empty_subset _, a, haK, ?_⟩
        have := gF_nonempty K a a hK2 haK
        intro h; rw [← h.1 rfl] at this; simp at this
      · refine ⟨gF_sub K a i hi, i, hi, ?_⟩
        have := gF_nonempty K a i hK2 haK
        intro h; exact (Finset.nonempty_iff_ne_empty.1 this) (h.2 rfl)
  have hnot : (∅ : Finset (Fin n)) ∉ K.image (gF K a) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro i _ h
    have := gF_nonempty K a i hK2 haK
    rw [h] at this; simp at this
  rw [hbd, Finset.card_insert_of_notMem hnot, card_V K a haK]
  by_cases h3 : 3 ≤ K.card
  · rw [Finset.card_image_of_injOn (fun j _ k _ h => gF_inj K a j k haK h3 h)]
    have := pow_ge K.card h3
    omega
  · have hK : K.card = 2 := by omega
    have himg : K.image (gF K a) = {K.erase a} := by
      apply Finset.eq_singleton_iff_unique_mem.2
      refine ⟨Finset.mem_image.2 ⟨a, haK, by simp [gF]⟩, ?_⟩
      intro g hg
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
      apply Finset.eq_of_subset_of_card_le (gF_sub K a i hi)
      rw [Finset.card_erase_of_mem haK, card_gF K a i haK]
      split_ifs <;> omega
    rw [himg, Finset.card_singleton, hK]; norm_num

lemma dist_bd (K A : Finset (Fin n)) (a : Fin n) (P R : Finset (Finset (Fin n))) :
    ((K.erase a).powerset.filter (fun z => ∃ i ∈ K, rbF K A a P z i ≠ rbF K A a R z i)) =
      bd K a (symmDiff P R) := by
  unfold bd
  apply Finset.filter_congr
  intro z _
  simp only [rb_ne]

end exact

lemma ar2 (delta u b r x : ℕ) (hlt : delta ≤ u + 2*b) (hr : r = delta - min u delta)
    (hx : x = min b r) : r - x ≤ b := by omega

lemma ar3 (delta u b d e e1 e2 : ℕ) (hlt : u + 2*b < delta) (hd : delta ≤ d) (h : d ≤ e + (e1 + e2))
    (he : e ≤ u) (h1 : e1 ≤ b) (h2 : e2 ≤ b) : False := by omega

section decode
variable {β ι : Type*}

lemma part_four (dec : ∀ P : Prop, Decidable P) (V : Finset β) (K : Finset ι)
    (rb : Finset β → β → ι → Bool) (delta : ℕ)
    (h2 : ∀ P ⊆ V, ∀ R ⊆ V, R ≠ P → R ≠ V \ P →
      delta ≤ (V.filter (fun z => ∃ i ∈ K, rb P z i ≠ rb R z i)).card)
    (h3 : ∀ P ⊆ V, ∃ R ⊆ V, R ≠ P ∧ R ≠ V \ P ∧
      (V.filter (fun z => ∃ i ∈ K, rb P z i ≠ rb R z i)).card = delta) (u b : ℕ) :
    (∀ E ⊆ V, E.card ≤ u → ∀ report : β → ι → Bool, ∀ P ⊆ V, ∀ R ⊆ V,
      ((V \ E).filter (fun z => ∃ i ∈ K, report z i ≠ rb P z i)).card ≤ b →
      ((V \ E).filter (fun z => ∃ i ∈ K, report z i ≠ rb R z i)).card ≤ b → R = P ∨ R = V \ P) ↔
      u + 2*b < delta := by
  constructor
  · intro hid
    by_contra hlt
    push Not at hlt
    obtain ⟨R, hR, hRP, hRV, hcard⟩ := h3 ∅ (Finset.empty_subset _)
    set Dset := V.filter (fun z => ∃ i ∈ K, rb ∅ z i ≠ rb R z i) with hDset
    obtain ⟨E, hE, hEc⟩ := Finset.exists_subset_card_eq (s := Dset) (n := min u delta) (hcard ▸ min_le_right _ _)
    obtain ⟨X1, hX1, hX1c⟩ := Finset.exists_subset_card_eq (s := Dset \ E) (n := min b (Dset \ E).card)
      (min_le_right _ _)
    have hrest : (Dset \ E).card = delta - min u delta := by
      rw [Finset.card_sdiff_of_subset hE, hEc, hcard]
    let report : β → ι → Bool := fun z i => if z ∈ X1 then rb R z i else rb ∅ z i
    have hEV : E ⊆ V := hE.trans (Finset.filter_subset _ _)
    have r := hid E hEV (hEc ▸ min_le_left _ _) report ∅ (Finset.empty_subset _) R hR ?_ ?_
    · rcases r with r | r
      · exact hRP r
      · exact hRV r
    · calc _ ≤ X1.card := by
            apply Finset.card_le_card
            intro z hz
            simp only [Finset.mem_filter, report] at hz
            obtain ⟨_, i, _, hi⟩ := hz
            by_contra hzX; simp [hzX] at hi
        _ ≤ b := hX1c ▸ min_le_left _ _
    · calc _ ≤ ((Dset \ E) \ X1).card := by
            apply Finset.card_le_card
            intro z hz
            simp only [Finset.mem_filter, Finset.mem_sdiff, report] at hz
            obtain ⟨⟨hzV, hzE⟩, i, hiK, hi⟩ := hz
            by_cases hzX : z ∈ X1
            · simp [hzX] at hi
            · simp only [hzX, if_false] at hi
              simp only [Finset.mem_sdiff, hzX, not_false_eq_true, and_true, hzE, hDset,
                Finset.mem_filter]
              exact ⟨hzV, i, hiK, hi⟩
        _ ≤ b := by rw [Finset.card_sdiff_of_subset hX1]; exact ar2 _ _ _ _ _ hlt hrest hX1c
  · intro hlt E hE hEc report P hP R hR e1 e2
    by_contra hne
    push Not at hne
    have hd := h2 P hP R hR hne.1 hne.2
    have hsub : V.filter (fun z => ∃ i ∈ K, rb P z i ≠ rb R z i) ⊆
        E ∪ (((V \ E).filter (fun z => ∃ i ∈ K, report z i ≠ rb P z i)) ∪
          ((V \ E).filter (fun z => ∃ i ∈ K, report z i ≠ rb R z i))) := by
      intro z hz
      simp only [Finset.mem_filter] at hz
      obtain ⟨hzV, i, hiK, hi⟩ := hz
      by_cases hzE : z ∈ E
      · exact Finset.mem_union_left _ hzE
      · apply Finset.mem_union_right
        by_cases hr : report z i = rb P z i
        · apply Finset.mem_union_right
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨⟨hzV, hzE⟩, i, hiK, by rw [hr]; exact hi⟩
        · apply Finset.mem_union_left
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨⟨hzV, hzE⟩, i, hiK, hr⟩
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have := this.trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    exact ar3 _ _ _ _ _ _ _ hlt hd this hEc e1 e2

end decode

end PEqualNP.Outside.L_meta_60472

open PEqualNP.Outside.L_meta_60472 in
theorem PEqualNP.Outside.L_meta_60472 :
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
    2 ≤ K.card → ∀ t : Nat, t % 2 = 1 →
      let readBit := fun (P : Finset W) (z : W) (i : Fin n) =>
        decide ((t*Q - margin (w t z (lift P)) i) % 2 = 1)
      let distance := fun (P R : Finset W) => (V.filter (fun z => ∃ i ∈ K, readBit P z i ≠ readBit R z i)).card
      let errors := fun (E P : Finset W) (report : W → Fin n → Bool) =>
        ((V \ E).filter (fun z => ∃ i ∈ K, report z i ≠ readBit P z i)).card
      let identifies := fun (u b : Nat) => ∀ E ⊆ V, E.card ≤ u → ∀ report : W → Fin n → Bool,
        ∀ P ⊆ V, ∀ R ⊆ V, errors E P report ≤ b → errors E R report ≤ b → R = P ∨ R = V \ P
      let delta := min V.card (K.card+1)
      (∀ P ⊆ V, ∀ z ∈ V, ∀ i ∈ K, ∀ k : Nat,
        protects i k (w t z (lift P)) ↔ k ≤ margin (w t z (lift P)) i) ∧
      (∀ P ⊆ V, ∀ R ⊆ V, R ≠ P → R ≠ V \ P → delta ≤ distance P R) ∧
      (∀ P ⊆ V, ∃ R ⊆ V, R ≠ P ∧ R ≠ V \ P ∧ distance P R = delta) ∧
      (∀ u b : Nat, identifies u b ↔ u + 2*b < delta) := by
  intro n hn
  intro W compl F bit neg raw protects flip Q w margin J A a hJ hAJ haJ K V rep phase lift hK t ht
  intro readBit distance errors identifies delta
  have hRB : ∀ P z i, z ∈ V → i ∈ K → readBit P z i = rbF K A a P z i := by
    intro P z i hz hi
    obtain ⟨j, hj⟩ := hJ
    obtain ⟨b, hb, hbi⟩ : ∃ b ∈ K, b ≠ i := by
      by_contra h; push Not at h
      have : K.card ≤ 1 := Finset.card_le_one.2 (fun x hx y hy => (h x hx).trans (h y hy).symm)
      omega
    have haK : a ∈ K := by simp [K, haJ]
    have := readBit_formula hn K A a i j b (fun l hl => by simp [K, hAJ hl]) haK hi (by simp [K, hj]) hb hbi t ht P z
      (by convert Finset.mem_powerset.1 hz)
    rw [← this]
    simp only [readBit, margin, w, lift, phase, rep, Q, compl]
    unfold marginF wF liftF phaseF repF flipF
    convert rfl
  have haK : a ∈ K := by simp [K, haJ]
  have hVeq : V = (K.erase a).powerset := by simp only [V]; convert rfl
  have hdist : ∀ P R, distance P R = (bd K a (symmDiff P R)).card := by
    intro P R
    simp only [distance]
    rw [← dist_bd K A a P R]
    congr 1
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hz, i, hi, h⟩
      have hz' : z ∈ (K.erase a).powerset := hVeq ▸ hz
      exact ⟨hz', i, hi, by rwa [← hRB P z i hz hi, ← hRB R z i hz hi]⟩
    · rintro ⟨hz', i, hi, h⟩
      have hz : z ∈ V := hVeq ▸ hz'
      exact ⟨hz, i, hi, by rwa [hRB P z i hz hi, hRB R z i hz hi]⟩
  have hsdV : ∀ P R : Finset W, P ⊆ V → R ⊆ V → symmDiff P R ⊆ (K.erase a).powerset := by
    intro P R hP hR z hz
    rw [← hVeq]
    rw [Finset.mem_symmDiff] at hz
    rcases hz with ⟨h, _⟩ | ⟨h, _⟩
    · exact hP h
    · exact hR h
  have hcomp : ∀ P R : Finset W, P ⊆ V → R ⊆ V → symmDiff P R = (K.erase a).powerset → R = @SDiff.sdiff (Finset W) (@Finset.instSDiff W (fun a b => Classical.propDecidable (a = b))) V P := by
    intro P R hP hR h
    rw [← hVeq] at h
    ext z
    have := congrArg (fun S => z ∈ S) h
    simp only [Finset.mem_symmDiff, eq_iff_iff] at this
    rw [@Finset.mem_sdiff _ (fun a b => Classical.propDecidable (a = b))]
    constructor
    · intro hzR; exact ⟨hR hzR, fun hzP => by tauto⟩
    · rintro ⟨hzV, hzP⟩; tauto
  have h2 : ∀ P ⊆ V, ∀ R ⊆ V, R ≠ P → R ≠ @SDiff.sdiff (Finset W) (@Finset.instSDiff W (fun a b => Classical.propDecidable (a = b))) V P → delta ≤ distance P R := by
    intro P hP R hR h1 h2
    rw [hdist]
    simp only [delta]
    rw [hVeq]
    apply lower_bound K a haK hK (symmDiff P R) (hsdV P R hP hR)
    · rw [Finset.nonempty_iff_ne_empty]
      intro h; apply h1
      exact (symmDiff_eq_bot.1 h).symm
    · intro h; exact h2 (hcomp P R hP hR h)
  have h3 : ∀ P ⊆ V, ∃ R ⊆ V, R ≠ P ∧ R ≠ @SDiff.sdiff (Finset W) (@Finset.instSDiff W (fun a b => Classical.propDecidable (a = b))) V P ∧ distance P R = delta := by
    intro P hP
    have he : (∅ : Finset (Fin n)) ∈ V := by rw [hVeq]; exact Finset.empty_mem_powerset _
    refine ⟨symmDiff P {∅}, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [Finset.mem_symmDiff] at hz
      rcases hz with ⟨h, _⟩ | ⟨h, _⟩
      · exact hP h
      · rw [Finset.mem_singleton] at h; rw [h]; exact he
    · intro h
      have : symmDiff P (symmDiff P {∅}) = ∅ := by rw [h]; exact symmDiff_self P
      rw [symmDiff_symmDiff_cancel_left] at this
      simp at this
    · intro h
      have hR : symmDiff P {∅} ⊆ V := by
        intro z hz
        rw [Finset.mem_symmDiff] at hz
        rcases hz with ⟨h, _⟩ | ⟨h, _⟩
        · exact hP h
        · rw [Finset.mem_singleton] at h; rw [h]; exact he
      have hc : symmDiff P (symmDiff P {∅}) = V := by
        rw [h]; ext z; simp only [Finset.mem_symmDiff, @Finset.mem_sdiff _ (fun a b => Classical.propDecidable (a = b))]
        constructor
        · rintro (⟨h1, _⟩ | ⟨⟨h1, _⟩, _⟩)
          · exact hP h1
          · exact h1
        · intro hz; by_cases hzP : z ∈ P
          · left; exact ⟨hzP, fun h' => h'.2 hzP⟩
          · right; exact ⟨⟨hz, hzP⟩, hzP⟩
      rw [symmDiff_symmDiff_cancel_left, hVeq] at hc
      have := congrArg Finset.card hc
      rw [Finset.card_singleton, card_V K a haK] at this
      have : 2 ≤ 2 ^ (K.card - 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (K.card - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [hdist, symmDiff_symmDiff_cancel_left, bd_single K a haK hK]
      simp only [delta]
      rw [hVeq]
  refine ⟨?_, h2, h3, ?_⟩
  · intro P _ z _ i _ k
    have := protects_iff i k (w t z (lift P))
    unfold protectsF marginF rawF negF bitF flipF at this
    simp only [protects, margin, raw, neg, bit, flip]
    convert this
  · intro u b
    exact part_four Classical.propDecidable V K readBit delta h2 h3 u b
