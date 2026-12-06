import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_459_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Code := List Gate
abbrev Signal (n : ℕ) := (Fin n → Bool) → Bool
abbrev Good (c : Code) := Monotone2 (Circuit.mk c 0)

def run (c : Code) (x : List Bool) : List Bool := (Circuit.mk c 0).wires x

theorem run_suffix (c : Code) (x : List Bool) :
    ∃ w, run c x = x ++ w ∧ w.length = c.length := by
  induction c generalizing x with
  | nil => exact ⟨[], by simp [run, Circuit.wires]⟩
  | cons g c ih =>
    let b := g.op.eval (g.inputs.map fun i => x.getD i false)
    obtain ⟨w, h, hn⟩ := ih (x ++ [b])
    refine ⟨b :: w, ?_, by simp [hn]⟩
    change run c (x ++ [b]) = _
    simpa [List.append_assoc] using h

theorem run_length (c : Code) (x : List Bool) : (run c x).length = x.length + c.length := by
  obtain ⟨w, hw, hn⟩ := run_suffix c x
  simp [hw, hn]

theorem run_append (c d : Code) (x : List Bool) : run (c ++ d) x = run d (run c x) := by
  simp only [run, Circuit.wires, List.foldl_append]

def Extension (c d : Code) : Prop := ∃ extra, d = c ++ extra

theorem extend_refl (c : Code) : Extension c c := ⟨[], by simp⟩

theorem extend_trans {c d e : Code} (h : Extension c d) (h' : Extension d e) : Extension c e := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a ++ b, List.append_assoc _ _ _⟩

def read (w : List Bool) (p : Option ℕ) : Bool :=
  (p.map (fun i => w.getD i false)).getD false

def Ready {n : ℕ} (c : Code) (f : Signal n) : Prop :=
  ∃ p : Option ℕ, (∀ i, p = some i → i < n + c.length) ∧ ∀ x, read (run c (List.ofFn x)) p = f x

theorem keep {n : ℕ} {c d : Code} (hd : Extension c d) {f : Signal n} (hf : Ready c f) : Ready d f := by
  obtain ⟨p, hp, hs⟩ := hf
  obtain ⟨e, rfl⟩ := hd
  refine ⟨p, fun i hi => ?_, fun x => ?_⟩
  · have := hp i hi
    simp only [List.length_append]
    omega
  · rw [run_append]
    obtain ⟨w, hw, _⟩ := run_suffix e (run c (List.ofFn x))
    rw [hw, ← hs x]
    cases p with
    | none => rfl
    | some i =>
      have hi : i < (run c (List.ofFn x)).length := by simpa [run_length] using hp i rfl
      exact List.getD_append _ _ _ _ hi

theorem input {n : ℕ} (c : Code) (i : ℕ) :
    Ready c (fun x : Fin n → Bool => (List.ofFn x).getD i false) := by
  by_cases hi : i < n
  · refine ⟨some i, ?_, ?_⟩
    · rintro j ⟨rfl⟩
      omega
    · intro x
      obtain ⟨w, hw, _⟩ := run_suffix c (List.ofFn x)
      rw [hw]
      exact List.getD_append _ _ _ _ (by simpa using hi)
  · refine ⟨none, by simp, fun x => ?_⟩
    change false = (List.ofFn x).getD i false
    rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)]

theorem off {n : ℕ} (c : Code) : Ready c (fun _ : Fin n → Bool => false) :=
  ⟨none, by simp, fun _ => rfl⟩

theorem binary {n : ℕ} {c : Code} (hc : Good c) {f g : Signal n}
    (hf : Ready c f) (hg : Ready c g) (isAnd : Bool) :
    ∃ d, Extension c d ∧ Good d ∧ d.length = c.length + 1 ∧
      Ready d (fun x => if isAnd then f x && g x else f x || g x) := by
  obtain ⟨a, _, ha⟩ := hf
  obtain ⟨b, _, hb⟩ := hg
  let o := n + c.length
  let gate : Gate := ⟨if isAnd then .and else .or, [a.getD o, b.getD o]⟩
  let d := c ++ [gate]
  have hlen : d.length = c.length + 1 := by simp [d]
  refine ⟨d, ⟨[gate], rfl⟩, ?_, hlen, ⟨some o, ?_, ?_⟩⟩
  · intro g hg
    rcases List.mem_append.mp hg with hm | hm
    · exact hc _ hm
    · obtain rfl : g = gate := by simpa using hm
      cases isAnd <;> simp [gate]
  · rintro i ⟨rfl⟩
    simp [o, hlen]
  · intro x
    let w := run c (List.ofFn x)
    have hw : w.length = o := by simp [w, run_length, o]
    have hget (p : Option ℕ) : w.getD (p.getD o) false = read w p := by
      cases p with
      | some i => rfl
      | none => exact List.getD_eq_default _ _ hw.le
    have hrun : run d (List.ofFn x) = w ++ [gate.op.eval (gate.inputs.map (fun i => w.getD i false))] := by
      change run (c ++ [gate]) (List.ofFn x) = _
      rw [run_append]
      rfl
    rw [hrun]
    simp only [read, Option.map_some, Option.getD_some]
    rw [List.getD_append_right _ _ _ _ hw.le, hw, Nat.sub_self]
    have ha' := ha x
    have hb' := hb x
    change read w a = f x at ha'
    change read w b = g x at hb'
    cases isAnd <;> simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    · change gate.op.eval (gate.inputs.map (fun i => w.getD i false)) = (f x || g x)
      simp only [gate, Bool.false_eq_true, ite_false, GateOp.eval, List.map_cons, List.map_nil,
        List.any_cons, List.any_nil, id_eq, Bool.or_false, hget, ha', hb']
    · change gate.op.eval (gate.inputs.map (fun i => w.getD i false)) = (f x && g x)
      simp only [gate, ite_true, GateOp.eval, List.map_cons, List.map_nil,
        List.all_cons, List.all_nil, id_eq, Bool.and_true, hget, ha', hb']

theorem makeAnd {n : ℕ} {c : Code} (hc : Good c) {f g : Signal n} (hf : Ready c f) (hg : Ready c g) :
    ∃ d, Extension c d ∧ Good d ∧ d.length = c.length + 1 ∧ Ready d (fun x => f x && g x) := by
  simpa using binary hc hf hg true

theorem makeOr {n : ℕ} {c : Code} (hc : Good c) {f g : Signal n} (hf : Ready c f) (hg : Ready c g) :
    ∃ d, Extension c d ∧ Good d ∧ d.length = c.length + 1 ∧ Ready d (fun x => f x || g x) := by
  simpa using binary hc hf hg false

theorem buildEach {n : ℕ} {α : Type} (xs : List α) (f : α → Signal n) (b : ℕ) (c : Code)
    (hc : Good c)
    (make : ∀ a ∈ xs, ∀ d, Extension c d → Good d →
      ∃ e, Extension d e ∧ Good e ∧ e.length ≤ d.length + b ∧ Ready e (f a)) :
    ∃ d, Extension c d ∧ Good d ∧ d.length ≤ c.length + xs.length * b ∧ ∀ a ∈ xs, Ready d (f a) := by
  induction xs generalizing c with
  | nil => exact ⟨c, extend_refl c, hc, by simp, by simp⟩
  | cons a xs ih =>
    obtain ⟨d, hd, hgd, hld, ha⟩ := make a (by simp) c (extend_refl c) hc
    obtain ⟨e, he, hge, hle, hr⟩ := ih d hgd
      (fun a ha d' hd' hgd' => make a (List.mem_cons_of_mem _ ha) d' (extend_trans hd hd') hgd')
    refine ⟨e, extend_trans hd he, hge, ?_, ?_⟩
    · simp only [List.length_cons, Nat.succ_mul]
      omega
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact keep he ha
      · exact hr z hz

def threshold {n : ℕ} (fs : List (Signal n)) (k : ℕ) : Signal n :=
  fun x => decide (k ≤ (fs.map (fun f => f x)).count true)

theorem threshold_zero_cons {n : ℕ} (f : Signal n) (fs : List (Signal n)) :
    threshold (f :: fs) 1 = fun x => threshold fs 1 x || f x := by
  funext x
  rw [Bool.eq_iff_iff]
  cases h : f x <;> simp [threshold, h]

theorem threshold_succ_cons {n : ℕ} (f : Signal n) (fs : List (Signal n)) (j : ℕ) :
    threshold (f :: fs) (j + 2) = fun x =>
      threshold fs (j + 2) x || (f x && threshold fs (j+1) x) := by
  funext x
  rw [Bool.eq_iff_iff]
  cases h : f x <;> simp [threshold, h]
  omega

theorem buildThresholds {n : ℕ} (fs : List (Signal n)) (q : ℕ) (c : Code)
    (hc : Good c) (hfs : ∀ f ∈ fs, Ready c f) :
    ∃ d, Extension c d ∧ Good d ∧ d.length ≤ c.length + 2 * fs.length * q ∧
      ∀ j < q, Ready d (threshold fs (j+1)) := by
  induction fs with
  | nil =>
    refine ⟨c, extend_refl c, hc, by simp, fun j _ => ?_⟩
    have hh : threshold (n := n) [] (j+1) = (fun _ => false) := by funext x; simp [threshold]
    rw [hh]
    exact off c
  | cons f fs ih =>
    obtain ⟨d, hd, hgd, hlen, ht⟩ := ih (fun f hf => hfs f (List.mem_cons_of_mem _ hf))
    have make (i : ℕ) (hi : i ∈ List.range q) (a : Code) (hda : Extension d a) (hga : Good a) :
        ∃ b, Extension a b ∧ Good b ∧ b.length ≤ a.length + 2 ∧
          Ready b (threshold (f :: fs) (i+1)) := by
      have hi' := List.mem_range.mp hi
      have fh : Ready a f := keep (extend_trans hd hda) (hfs f List.mem_cons_self)
      have th := keep hda (ht i hi')
      cases i with
      | zero =>
        obtain ⟨b, hb, hgb, hl, hr⟩ := makeOr hga th fh
        exact ⟨b, hb, hgb, by omega, (threshold_zero_cons f fs).symm ▸ hr⟩
      | succ j =>
        have tg := keep hda (ht j (by omega))
        obtain ⟨b, hb, hgb, hl, hr⟩ := makeAnd hga fh tg
        obtain ⟨e, he, hge, heL, heR⟩ := makeOr hgb (keep hb th) hr
        exact ⟨e, extend_trans hb he, hge, by omega, (threshold_succ_cons f fs j).symm ▸ heR⟩
    obtain ⟨e, he, hge, hl, hr⟩ := buildEach (List.range q)
      (fun i => threshold (f :: fs) (i+1)) 2 d hgd make
    refine ⟨e, extend_trans hd he, hge, ?_, fun i hi => hr i (List.mem_range.mpr hi)⟩
    simp only [List.length_range] at hl
    rw [List.length_cons, show 2 * (fs.length + 1) * q = 2 * fs.length * q + q * 2 by ring]
    omega

theorem buildThreshold {n : ℕ} (fs : List (Signal n)) (q : ℕ) (hq : 1 ≤ q) (c : Code)
    (hc : Good c) (hfs : ∀ f ∈ fs, Ready c f) :
    ∃ d, Extension c d ∧ Good d ∧ d.length ≤ c.length + 2 * fs.length * q ∧
      Ready d (threshold fs q) := by
  obtain ⟨d, hd, hgd, hl, hr⟩ := buildThresholds fs q c hc hfs
  have hh := hr (q-1) (by omega)
  rw [show q - 1 + 1 = q by omega] at hh
  exact ⟨d, hd, hgd, hl, hh⟩

theorem finishCode {n : ℕ} (c : Code) (hc : Good c) (f : Signal n) (hf : Ready c f) :
    ∃ C : Circuit, Monotone2 C ∧ C.size = c.length ∧ ∀ x, C.eval (List.ofFn x) = f x := by
  obtain ⟨p, _, hp⟩ := hf
  refine ⟨⟨c, p.getD (n+c.length)⟩, hc, rfl, fun x => ?_⟩
  change (run c (List.ofFn x)).getD (p.getD (n + c.length)) false = f x
  rw [← hp x]
  cases p with
  | some _ => rfl
  | none => exact List.getD_eq_default _ _ (by simp [run_length])

theorem count_toList {α : Type} [DecidableEq α] (S : Finset α) (f : α → Bool) :
    (S.toList.map f).count true = (S.filter fun x => f x = true).card := by
  let L := S.toList.filter f
  have hL : L.toFinset = S.filter fun x => f x = true := by ext i; simp [L]
  rw [← hL, List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _),
    List.count_eq_length_filter, List.filter_map, List.length_map]
  simp [Function.comp_def]

def pairs {N : ℕ} (S : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (S.product S).filter (fun e => e.1 < e.2)

theorem pairs_mem {N : ℕ} {S : Finset (Fin N)} {e : Fin N × Fin N} :
    e ∈ pairs S ↔ e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2 := by
  simp [pairs, and_assoc]

theorem pairs_card {N : ℕ} (S : Finset (Fin N)) : (pairs S).card = S.card.choose 2 := by
  unfold pairs
  convert Finset.card_product_filter_lt (s := S) using 1

abbrev M (N : ℕ) := N * (N-1) / 2

def index {N : ℕ} (e : Fin N × Fin N) : ℕ := e.2.val.choose 2 + e.1.val

theorem index_interval {N : ℕ} {e : Fin N × Fin N} (he : e.1 < e.2) :
    index e < (e.2.val + 1).choose 2 := by
  have h : e.1.val < e.2.val := he
  have key : (e.2.val + 1).choose 2 = e.2.val + e.2.val.choose 2 := by
    simpa [Nat.choose_one_right] using Nat.choose_succ_succ' e.2.val 1
  unfold index
  omega

theorem index_bound {N : ℕ} {e : Fin N × Fin N} (he : e.1 < e.2) : index e < M N := by
  change index e < N * (N - 1) / 2
  rw [← Nat.choose_two_right]
  exact (index_interval he).trans_le (Nat.choose_le_choose 2 (by have := e.2.isLt; omega))

theorem index_inj {N : ℕ} : Set.InjOn (@index N) ↑(pairs (Finset.univ : Finset (Fin N))) := by
  intro a ha b hb hh
  have ha' := (pairs_mem.mp ha).2.2
  have hb' := (pairs_mem.mp hb).2.2
  have key {a b : Fin N × Fin N} (ha : a.1 < a.2) (h : a.2.val < b.2.val) : index a < index b :=
    (index_interval ha).trans_le ((Nat.choose_le_choose 2 (by omega)).trans (Nat.le_add_right _ _))
  have he : a.2 = b.2 := by
    apply Fin.ext
    rcases lt_trichotomy a.2.val b.2.val with h | h | h
    · exact (ne_of_lt (key ha' h) hh).elim
    · exact h
    · exact (ne_of_lt (key hb' h) hh.symm).elim
  apply Prod.ext _ he
  apply Fin.ext
  unfold index at hh
  rw [he] at hh
  omega

def edge {N : ℕ} (e : Fin N × Fin N) : Signal (M N) :=
  fun x => (List.ofFn x).getD (index e) false

def selected {N : ℕ} (x : Fin (M N) → Bool) : Finset (Fin N × Fin N) :=
  (pairs Finset.univ).filter (fun e => edge e x = true)

theorem selected_card {N : ℕ} (x : Fin (M N) → Bool) :
    (selected x).card ≤ (Finset.univ.filter fun b => x b = true).card := by
  let X := Finset.univ.filter (fun b => x b = true)
  have hsub : selected x ⊆ pairs Finset.univ := Finset.filter_subset _ _
  rw [← Finset.card_image_of_injOn (fun a ha b hb h => index_inj (hsub ha) (hsub hb) h),
    ← Finset.card_image_of_injective X Fin.val_injective]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
  have hidx := index_bound (pairs_mem.mp (hsub he)).2.2
  have hb := (Finset.mem_filter.mp he).2
  let i : Fin (M N) := ⟨index e, hidx⟩
  have hv : (List.ofFn x).getD (index e) false = x i := by
    rw [List.getD_eq_getElem _ _ (by simpa using hidx), List.getElem_ofFn]
  exact Finset.mem_image.mpr ⟨i, by simp [X, ← hv, edge] at hb ⊢; exact hb, rfl⟩

def ord {N : ℕ} (i j : Fin N) : Fin N × Fin N := (min i j, max i j)

def other {N : ℕ} (i : Fin N) (e : Fin N × Fin N) : Fin N :=
  if e.1 = i then e.2 else e.1

theorem other_ord {N : ℕ} (i j : Fin N) : other i (ord i j) = j := by
  rcases le_total i j with h | h
  · simp [other, ord, min_eq_left h, max_eq_right h]
  · by_cases e : j = i
    · simp [e, other, ord]
    · simp [other, ord, min_eq_right h, max_eq_left h, e]

def neighbors {N : ℕ} (x : Fin (M N) → Bool) (i : Fin N) : Finset (Fin N) :=
  (Finset.univ.erase i).filter (fun j => edge (ord i j) x = true)

def incident {N : ℕ} (i : Fin N) (e : Fin N × Fin N) : Prop := e.1 = i ∨ e.2 = i

theorem neighbors_image {N : ℕ} (x : Fin (M N) → Bool) (i : Fin N) :
    (neighbors x i).image (ord i) = (selected x).filter (fun e => e.1 = i ∨ e.2 = i) := by
  ext e
  constructor
  · rintro hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    have hj' := Finset.mem_filter.mp hj
    have hne := (Finset.mem_erase.mp hj'.1).1
    have hlt : (ord i j).1 < (ord i j).2 := by
      rcases lt_or_gt_of_ne hne with h | h
      · simpa [ord, min_eq_right h.le, max_eq_left h.le] using h
      · simpa [ord, min_eq_left h.le, max_eq_right h.le] using h
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨pairs_mem.mpr (by simp [hlt]), hj'.2⟩, ?_⟩
    rcases le_total i j with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (max_eq_left h)
  · rintro hm
    obtain ⟨hsel, hinc⟩ := Finset.mem_filter.mp hm
    have ex := Finset.mem_filter.mp hsel
    have he := (pairs_mem.mp ex.1).2.2
    rcases hinc with h | h
    · refine Finset.mem_image.mpr ⟨e.2, ?_, ?_⟩
      · simp [neighbors, ← h, he.ne', ord, min_eq_left he.le, max_eq_right he.le, ex.2]
      · apply Prod.ext <;> simp [ord, ← h, min_eq_left he.le, max_eq_right he.le]
    · refine Finset.mem_image.mpr ⟨e.1, ?_, ?_⟩
      · simp [neighbors, ← h, he.ne, ord, min_eq_right he.le, max_eq_left he.le, ex.2]
      · apply Prod.ext <;> simp [ord, ← h, min_eq_right he.le, max_eq_left he.le]

theorem degree_sum {N : ℕ} (x : Fin (M N) → Bool) :
    (∑ i : Fin N, (neighbors x i).card) = 2 * (selected x).card := by
  classical
  have hs (i : Fin N) : (neighbors x i).card =
      ∑ e ∈ selected x, if e.1 = i ∨ e.2 = i then 1 else 0 := by
    rw [← Finset.card_image_of_injective (neighbors x i) (Function.LeftInverse.injective (other_ord i)),
      neighbors_image, Finset.card_filter]
  simp_rw [hs]
  rw [Finset.sum_comm]
  have h (e : Fin N × Fin N) (he : e ∈ selected x) :
      (∑ i : Fin N, if e.1 = i ∨ e.2 = i then (1 : ℕ) else 0) = 2 := by
    rw [← Finset.card_filter]
    have hh : (Finset.univ.filter fun i : Fin N => e.1 = i ∨ e.2 = i) = {e.1, e.2} := by
      ext i
      simp [eq_comm]
    rw [hh, Finset.card_pair ((pairs_mem.mp (Finset.mem_filter.mp he).1).2.2.ne)]
  rw [Finset.sum_congr rfl h]
  simp [Nat.mul_comm]

def heavy {N : ℕ} (k : ℕ) (x : Fin (M N) → Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun i => k - 1 ≤ (neighbors x i).card)

def inside {N : ℕ} (k : ℕ) (x : Fin (M N) → Bool) : Finset (Fin N × Fin N) :=
  (selected x).filter (fun e => e.1 ∈ heavy k x ∧ e.2 ∈ heavy k x)

theorem heavy_bound {N k : ℕ} (hk : 2 ≤ k) (x : Fin (M N) → Bool)
    (hx : (Finset.univ.filter fun b => x b = true).card ≤ M k + (k-2)/2) :
    (heavy k x).card ≤ k := by
  classical
  have hlo : (heavy k x).card * (k-1) ≤ ∑ i : Fin N, (neighbors x i).card := calc
    _ = ∑ _i ∈ heavy k x, (k-1) := by simp
    _ ≤ ∑ i ∈ heavy k x, (neighbors x i).card := Finset.sum_le_sum fun _ h => (Finset.mem_filter.mp h).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hup := Nat.mul_le_mul_left 2 ((selected_card x).trans hx)
  rw [degree_sum] at hlo
  by_contra hgt
  have hbig := Nat.mul_le_mul_right (k-1) (show k+1 ≤ (heavy k x).card by omega)
  rw [Nat.add_mul, one_mul] at hbig
  change 2 * (selected x).card ≤ 2 * (k * (k-1) / 2 + (k-2)/2) at hup
  omega

def clique {N : ℕ} (k : ℕ) (x : Fin (M N) → Bool) : Prop :=
  ∃ S : Finset (Fin N), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → edge (i,j) x = true

theorem inside_iff {N k : ℕ} (hk : 2 ≤ k) (x : Fin (M N) → Bool)
    (hx : (Finset.univ.filter fun b => x b = true).card ≤ M k + (k-2)/2) :
    k.choose 2 ≤ (inside k x).card ↔ clique k x := by
  classical
  constructor
  · intro h
    have hs : inside k x ⊆ pairs (heavy k x) := by
      intro e he
      obtain ⟨ha, hb⟩ := Finset.mem_filter.mp he
      exact pairs_mem.mpr ⟨hb.1, hb.2, (pairs_mem.mp (Finset.mem_filter.mp ha).1).2.2⟩
    have hchoose := h.trans (Finset.card_le_card hs)
    rw [pairs_card] at hchoose
    have hH := heavy_bound hk x hx
    have hcard : (heavy k x).card = k := by
      by_contra hn
      have hsmall := Nat.choose_le_choose 2 (show (heavy k x).card ≤ k-1 by omega)
      have hstep : k.choose 2 = (k-1).choose 2 + (k-1) := by
        have e : k - 1 + 1 = k := by omega
        rw [← e, Nat.choose_succ_succ' (k-1) 1, Nat.choose_one_right, e, Nat.add_comm]
      omega
    have hsame : inside k x = pairs (heavy k x) :=
      Finset.eq_of_subset_of_card_le hs (by rwa [pairs_card, hcard])
    refine ⟨heavy k x, hcard, fun i hi j hj hij => ?_⟩
    have hm : (i,j) ∈ inside k x := hsame.symm ▸ pairs_mem.mpr ⟨hi,hj,hij⟩
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
  · rintro ⟨S, hS, hs⟩
    have hsub : S ⊆ heavy k x := by
      intro i hi
      have hb : S.erase i ⊆ neighbors x i := by
        intro j hj
        obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
        refine Finset.mem_filter.mpr ⟨by simp [hne], ?_⟩
        rcases lt_or_gt_of_ne hne with h | h
        · simpa [ord, min_eq_right h.le, max_eq_left h.le] using hs j hj' i hi h
        · simpa [ord, min_eq_left h.le, max_eq_right h.le] using hs i hi j hj' h
      have hh := Finset.card_le_card hb
      rw [Finset.card_erase_of_mem hi, hS] at hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
    have hp : pairs S ⊆ inside k x := by
      intro e he
      obtain ⟨ha, hb, hl⟩ := pairs_mem.mp he
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨pairs_mem.mpr (by simp [hl]), hs _ ha _ hb hl⟩, hsub ha, hsub hb⟩
    simpa [pairs_card, hS] using Finset.card_le_card hp

theorem buildClique (N k : ℕ) (hk : 2 ≤ k) :
    ∃ C : Circuit, Monotone2 C ∧
      C.size ≤ 2 * N * (N-1) * (k-1) + 2 * M N + 2 * M N * k.choose 2 ∧
      ∀ x : Fin (M N) → Bool, C.eval (List.ofFn x) = decide (k.choose 2 ≤ (inside k x).card) := by
  let V : Finset (Fin N) := Finset.univ
  let P := pairs V
  let fs (i : Fin N) := (V.erase i).toList.map (fun j => edge (ord i j))
  let hi (i : Fin N) := threshold (fs i) (k-1)
  have hiE (i : Fin N) (x : Fin (M N) → Bool) : hi i x = true ↔ i ∈ heavy k x := by
    simp only [hi, threshold, fs, List.map_map, Function.comp_def, decide_eq_true_eq, count_toList,
      heavy, Finset.mem_filter, Finset.mem_univ, true_and]
    change k - 1 ≤ (neighbors x i).card ↔ _
    rfl
  have starter : Good [] := by simp [Monotone2]
  have nodeBuild (i : Fin N) (c : Code) (_ : Extension [] c) (hc : Good c) :
      ∃ d, Extension c d ∧ Good d ∧ d.length ≤ c.length + 2*(N-1)*(k-1) ∧ Ready d (hi i) := by
    have hl : (fs i).length = N - 1 := by
      simp [fs,V, Finset.card_erase_of_mem (Finset.mem_univ i)]
    have hr : ∀ f ∈ fs i, Ready c f := by
      intro f hf
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
      exact input c (index (ord i j))
    obtain ⟨d, hd, hgd, hld, hot⟩ := buildThreshold (fs i) (k-1) (by omega) c hc hr
    exact ⟨d, hd, hgd, by simpa [hl] using hld, hot⟩
  obtain ⟨c, _, hgc, hlen, hhot⟩ := buildEach V.toList hi (2*(N-1)*(k-1)) [] starter
    (fun i _ c h hc => nodeBuild i c h hc)
  let counted (e : Fin N × Fin N) : Signal (M N) := fun x => hi e.1 x && hi e.2 x && edge e x
  have edgeBuild (e : Fin N × Fin N) (_ : e ∈ P.toList) (d : Code) (hd : Extension c d) (hgd : Good d) :
      ∃ b, Extension d b ∧ Good b ∧ b.length ≤ d.length + 2 ∧ Ready b (counted e) := by
    have ha := keep hd (hhot e.1 (by simp [V]))
    have hb := keep hd (hhot e.2 (by simp [V]))
    obtain ⟨a, haD, hga, hla, hax⟩ := makeAnd hgd ha hb
    obtain ⟨b, hbD, hgb, hlb, hbx⟩ := makeAnd hga hax (input a (index e))
    exact ⟨b, extend_trans haD hbD, hgb, by omega, hbx⟩
  obtain ⟨d, _, hgd, hld, hcnt⟩ := buildEach P.toList counted 2 c hgc edgeBuild
  let t := k.choose 2
  have ht : 1 ≤ t := by
    have hh := Nat.choose_le_choose 2 hk
    exact hh
  have hr : ∀ f ∈ P.toList.map counted, Ready d f := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    exact hcnt e he
  obtain ⟨b, _, hgb, hlb, hq⟩ := buildThreshold (P.toList.map counted) t ht d hgd hr
  obtain ⟨C, hC, hsize, hval⟩ := finishCode b hgb _ hq
  have hP : P.card = M N := by simp [P,V,pairs_card,Nat.choose_two_right]
  have hV : V.card = N := by simp [V]
  refine ⟨C, hC, ?_, ?_⟩
  · simp only [List.length_nil, Finset.length_toList, hV, zero_add] at hlen
    simp only [Finset.length_toList, hP] at hld
    simp only [List.length_map, Finset.length_toList, hP] at hlb
    rw [hsize]
    calc
      _ ≤ _ := hlb
      _ ≤ (2 * N * (N - 1) * (k - 1) + 2 * M N) + 2 * M N * t := by
        have hh : c.length ≤ 2 * N * (N-1) * (k-1) := by
          convert hlen using 1; ring
        have h2 : M N * 2 = 2 * M N := Nat.mul_comm _ _
        omega
  · intro x
    have he : (P.filter (fun e => counted e x = true)) = inside k x := by
      ext e
      simp only [P,V,Finset.mem_filter, inside, selected, counted, Bool.and_eq_true, hiE]
      tauto
    rw [hval]
    simp only [threshold, List.map_map, Function.comp_def, count_toList, he, t]

end PEqualNP.Outside.L_clb_459_aux

theorem PEqualNP.Outside.L_clb_459 :
    ∀ (N k : ℕ), 2 ≤ k →
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧
    M.size ≤ 2 * N * (N - 1) * (k - 1) + N * (N - 1) + N * (N - 1) * (k * (k - 1) / 2) ∧
    ∀ x : Fin (N * (N - 1) / 2) → Bool,
      (Finset.univ.filter (fun b : Fin (N * (N - 1) / 2) => x b = true)).card ≤ k * (k - 1) / 2 + (k - 2) / 2 →
      (M.eval (List.ofFn x) = true ↔
        ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  intro N k hk
  obtain ⟨C, hC, hlen, he⟩ := L_clb_459_aux.buildClique N k hk
  have hb : 2 * L_clb_459_aux.M N ≤ N * (N-1) := by dsimp [L_clb_459_aux.M]; omega
  refine ⟨C, hC, ?_, ?_⟩
  · apply hlen.trans
    rw [← Nat.choose_two_right k]
    gcongr
  · intro x hx
    rw [he, decide_eq_true_eq, L_clb_459_aux.inside_iff hk x hx]
    unfold L_clb_459_aux.clique L_clb_459_aux.edge L_clb_459_aux.index
    simp only [Nat.choose_two_right]
