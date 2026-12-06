import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_614_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped BigOperators
noncomputable section
-- Circuit and graph lemmas adapted from L_clb_459 (Apache-2.0).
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


def clique {N : ℕ} (k : ℕ) (x : Fin (M N) → Bool) : Prop :=
  ∃ S : Finset (Fin N), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → edge (i,j) x = true


def serial {n : ℕ} (both : Bool) (fs : List (Signal n)) : Signal n :=
  fun x=>if both then (fs.map (fun f=>f x)).all id else (fs.map (fun f=>f x)).any id

theorem serial_solo {n : ℕ} (both : Bool) (f : Signal n) : serial both [f]=f := by
  funext x
  cases both <;> simp [serial]

theorem serial_cons {n : ℕ} (both : Bool) (f : Signal n) (fs : List (Signal n)) :
    serial both (f::fs)=fun x=>if both then f x && serial both fs x else f x || serial both fs x := by
  funext x
  cases both <;> rfl

theorem serial_any {n : ℕ} (fs : List (Signal n)) (x : Fin n→Bool) :
    serial false fs x=true ↔ ∃ f∈fs,f x=true := by
  simp [serial,List.any_eq_true]

theorem serial_all {n : ℕ} (fs : List (Signal n)) (x : Fin n→Bool) :
    serial true fs x=true ↔ ∀ f∈fs,f x=true := by
  simp [serial,List.all_eq_true]

theorem build_serial {n : ℕ} (both : Bool) (fs : List (Signal n)) (hs : fs≠[]) (c : Code)
    (hc : Good c) (hF : ∀ f∈fs,Ready c f) :
    ∃ d,Extension c d ∧ Good d ∧ d.length≤c.length+(fs.length-1) ∧ Ready d (serial both fs) := by
  induction fs with
  | nil => exact (hs rfl).elim
  | cons f fs ih =>
    by_cases h : fs=[]
    · subst fs
      exact ⟨c,extend_refl c,hc,by simp,(serial_solo both f).symm ▸ hF f List.mem_cons_self⟩
    · obtain ⟨d,hd,hgd,hld,hT⟩ := ih h (fun a ha=>hF a (List.mem_cons_of_mem _ ha))
      obtain ⟨e,he,hge,hle,hr⟩ := binary hgd (keep hd (hF f List.mem_cons_self)) hT both
      refine ⟨e,extend_trans hd he,hge,?_,(serial_cons both f fs).symm ▸ hr⟩
      have hPos := List.length_pos_iff.mpr h
      simp only [List.length_cons]
      omega


def boot : Code := [⟨.and,[]⟩]

theorem boot_good : Good boot := by
  intro g hg
  have hg' : g = (⟨.and,[]⟩ : Gate) := by simpa [boot] using hg
  subst g
  simp

theorem boot_true (n : ℕ) : Ready boot (fun _ : Fin n→Bool=>true) := by
  refine ⟨some n,by simp [boot],fun x=>?_⟩
  have hx : (List.ofFn x).length=n := List.length_ofFn
  change ((List.ofFn x)++[true]).getD n false=true
  rw [List.getD_append_right _ _ _ _ hx.le,hx,Nat.sub_self]
  rfl


section Cover

variable {A I : Type} [Fintype A] [Fintype I]
open scoped Classical

def missed (S : Finset A) (n : ℕ) : Finset (Fin n → A) :=
  Finset.univ.filter (fun f=>∀ j,f j ∈ S)

theorem missed_card (S : Finset A) (n : ℕ) : (missed S n).card=S.card^n := by
  classical
  let e : (missed S n) ≃ (Fin n → S) :=
    { toFun := fun f j=>⟨f.val j,by
      have h : ∀ j,f.val j ∈ S := by simpa only [missed,Finset.mem_filter,Finset.mem_univ,true_and] using f.property
      exact h j⟩
      invFun := fun f=>⟨fun j=>(f j).val,by
      simp only [missed,Finset.mem_filter,Finset.mem_univ,true_and]
      exact fun j=>(f j).property⟩
      left_inv := fun f=>Subtype.ext (funext (fun j=>rfl))
      right_inv := fun f=>funext (fun j=>Subtype.ext rfl) }
  simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] using Fintype.card_congr e

theorem cover_by_count (S : I → Finset A) (hn : 0 < Fintype.card A) (n : ℕ) (p : ℝ)
    (hP : 0 ≤ 1-p) (hB : ∀ i,((S i).card:ℝ) ≤ (Fintype.card A:ℝ)*(1-p))
    (hT : (Fintype.card I:ℝ)*(1-p)^n < 1) :
    ∃ F : Fin n → A,∀ i,∃ j,F j ∉ S i := by
  classical
  let B := (Finset.univ : Finset I).biUnion (fun i=>missed (S i) n)
  let K : ℝ := (Fintype.card A:ℝ)^n
  have hK : 0 < K := pow_pos (by exact_mod_cast hn) n
  have h₀ : (B.card:ℝ) ≤ ∑ i,((missed (S i) n).card:ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le : B.card ≤ ∑ i,(missed (S i) n).card)
  have h₁ (i : I) : ((missed (S i) n).card:ℝ) ≤ K*(1-p)^n := by
    rw [missed_card,Nat.cast_pow]
    dsimp only [K]
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hB i) _
  have hSmall : (B.card:ℝ) < K := by
    calc
      _ ≤ ∑ i,((missed (S i) n).card:ℝ) := h₀
      _ ≤ ∑ _ : I,K*(1-p)^n := Finset.sum_le_sum (fun i _=>h₁ i)
      _ = (Fintype.card I:ℝ)*(K*(1-p)^n) := by simp [Finset.sum_const,nsmul_eq_mul]
      _ = K*((Fintype.card I:ℝ)*(1-p)^n) := by ring
      _ < K := by simpa only [mul_one] using mul_lt_mul_of_pos_left hT hK
  have hu : (Fintype.card (Fin n → A):ℝ)=K := by
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,K]
  obtain ⟨F,hF⟩ : ∃ F : Fin n → A,F ∉ B := by
    by_contra! h
    have he : B=Finset.univ := Finset.eq_univ_of_forall h
    rw [he,Finset.card_univ,hu] at hSmall
    exact (lt_irrefl _) hSmall
  refine ⟨F,fun i=>?_⟩
  by_contra! h
  apply hF
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩
  simpa only [missed,Finset.mem_filter,Finset.mem_univ,true_and] using h

end Cover

def HashOK {N a : ℕ} (H : Finset (Fin N)) (f : Fin N → Fin a) : Prop :=
  Set.InjOn f ↑H

def goodHashes {N a : ℕ} (H : Finset (Fin N)) : Finset (Fin N → Fin a) :=
  @Finset.filter _ (HashOK H) (fun f=>Classical.propDecidable _) Finset.univ

def badHashes {N a : ℕ} (H : Finset (Fin N)) : Finset (Fin N → Fin a) :=
  @Finset.filter _ (fun f=>¬HashOK H f) (fun f=>Classical.propDecidable _) Finset.univ

theorem count_hashes {N a : ℕ} : Fintype.card (Fin N → Fin a)=a^N := by
  simp only [Fintype.card_fun,Fintype.card_fin]

theorem hash_partition {N a : ℕ} (H : Finset (Fin N)) :
    (goodHashes (a:=a) H).card+(badHashes (a:=a) H).card=a^N := by
  letI : ∀ P : Prop,Decidable P := Classical.propDecidable
  have hu : goodHashes (a:=a) H∪badHashes (a:=a) H=Finset.univ := by
    ext f
    simpa only [goodHashes,badHashes,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true] using
      em (HashOK H f)
  have hd : Disjoint (goodHashes (a:=a) H) (badHashes (a:=a) H) := by
    apply Finset.disjoint_left.mpr
    intro f hf hg
    have hl : HashOK H f := by simpa only [goodHashes,Finset.mem_filter,Finset.mem_univ,true_and] using hf
    have hr : ¬HashOK H f := by simpa only [badHashes,Finset.mem_filter,Finset.mem_univ,true_and] using hg
    exact hr hl
  rw [←Finset.card_union_of_disjoint hd,hu,Finset.card_univ]
  simp only [Fintype.card_fun,Fintype.card_fin]

theorem good_hash_lower {N r : ℕ} (H : Finset (Fin N)) (hH : H.card ≤ r) :
    (2*r)^N ≤ (goodHashes (a:=2*r) H).card*2^r := by
  classical
  let R := (Finset.univ : Finset (Fin N))\H
  let glue (z : (H ↪ Fin (2*r)) × (R → Fin (2*r))) (i : Fin N) : Fin (2*r) :=
    if hi : i ∈ H then z.1 ⟨i,hi⟩ else z.2 ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hGlue (z : (H ↪ Fin (2*r)) × (R → Fin (2*r))) : glue z ∈ goodHashes H := by
    simp only [goodHashes,Finset.mem_filter,Finset.mem_univ,true_and]
    intro a ha b hb he
    have ha' : a ∈ H := ha
    have hb' : b ∈ H := hb
    have eq : z.1 ⟨a,ha'⟩=z.1 ⟨b,hb'⟩ := by simpa only [glue,dif_pos ha',dif_pos hb'] using he
    exact congrArg Subtype.val (z.1.injective eq)
  let enc (z : (H ↪ Fin (2*r)) × (R → Fin (2*r))) : goodHashes (a:=2*r) H := ⟨glue z,hGlue z⟩
  have hi : Function.Injective enc := by
    intro z z' he
    have val := congrArg Subtype.val he
    apply Prod.ext
    · apply Function.Embedding.ext
      intro i
      have hh := congrFun val i.val
      exact (by simpa only [enc,glue,dif_pos i.property] using hh)
    · funext i
      have hh := congrFun val i.val
      have hh' : i.val ∉ H := (Finset.mem_sdiff.mp i.property).2
      exact (by simpa only [enc,glue,dif_neg hh'] using hh)
  have hCard := Fintype.card_le_of_injective enc hi
  rw [Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at hCard
  have hb : r^H.card ≤ (2*r).descFactorial H.card :=
    (Nat.pow_le_pow_left (by omega : r ≤ 2*r+1-H.card) _).trans (Nat.pow_sub_le_descFactorial _ _)
  have hu : R.card+H.card=N := by
    simpa [R] using (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H))
  have hg : r^H.card*(2*r)^R.card ≤ (goodHashes (a:=2*r) H).card :=
    (Nat.mul_le_mul_right _ hb).trans hCard
  have hPow : 2^H.card ≤ 2^r := Nat.pow_le_pow_right (by decide) hH
  calc
    _ = (2*r)^(H.card+R.card) := by congr 1; omega
    _ = (r^H.card*(2*r)^R.card)*2^H.card := by rw [pow_add,mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul hg hPow

theorem hash_bad_real {N r : ℕ} (H : Finset (Fin N)) (hH : H.card ≤ r) :
    ((badHashes (a:=2*r) H).card:ℝ) ≤ (Fintype.card (Fin N → Fin (2*r)):ℝ)*(1-1/(2:ℝ)^r) := by
  have h₀ : (Fintype.card (Fin N → Fin (2*r)):ℝ) ≤ ((goodHashes (a:=2*r) H).card:ℝ)*(2:ℝ)^r := by
    rw [count_hashes]
    exact_mod_cast good_hash_lower H hH
  have h₁ : ((goodHashes (a:=2*r) H).card:ℝ)+((badHashes (a:=2*r) H).card:ℝ)=
      (Fintype.card (Fin N → Fin (2*r)):ℝ) := by
    rw [count_hashes]
    exact_mod_cast hash_partition (a:=2*r) H
  have hd := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^r)).2 h₀
  calc
    _ = (Fintype.card (Fin N → Fin (2*r)):ℝ)-((goodHashes (a:=2*r) H).card:ℝ) := by linarith
    _ ≤ (Fintype.card (Fin N → Fin (2*r)):ℝ)-(Fintype.card (Fin N → Fin (2*r)):ℝ)/(2:ℝ)^r :=
      sub_le_sub_left hd _
    _ = _ := by ring

def hashQuantity (N r : ℕ) := (N+1)*2^r

set_option maxHeartbeats 850000 in
theorem injective_hashes (N r : ℕ) (hr : 0 < r) :
    ∃ F : Fin (hashQuantity N r) → Fin N → Fin (2*r),
      ∀ H : Finset (Fin N),H.card ≤ r → ∃ j,HashOK H (F j) := by
  classical
  let I := {H : Finset (Fin N) // H.card ≤ r}
  let A := Fin N → Fin (2*r)
  let p : ℝ := 1/(2:ℝ)^r
  have hP : 0 ≤ 1-p := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have hh : 0 < Fintype.card A := by dsimp only [A]; rw [count_hashes]; positivity
  have hB (i : I) : ((badHashes (a:=2*r) i.val).card:ℝ) ≤ (Fintype.card A:ℝ)*(1-p) :=
    hash_bad_real i.val i.property
  have hI : (Fintype.card I:ℝ) ≤ (2:ℝ)^N := by
    have he : Fintype.card I ≤ Fintype.card (Finset (Fin N)) :=
      Fintype.card_le_of_injective (fun (i : I)=>i.val) Subtype.val_injective
    simp only [Fintype.card_finset,Fintype.card_fin] at he
    exact_mod_cast he
  have hExp : ((hashQuantity N r:ℕ):ℝ)*(-p)=-((N:ℝ)+1) := by
    simp only [hashQuantity,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,p]
    field_simp
  have hPow : (1-p)^hashQuantity N r ≤ Real.exp (-((N:ℝ)+1)) := by
    rw [←hExp,Real.exp_nat_mul]
    exact pow_le_pow_left₀ hP (Real.one_sub_le_exp_neg p) _
  have hTail : (Fintype.card I:ℝ)*(1-p)^hashQuantity N r < 1 := by
    have hE : (2:ℝ) ≤ Real.exp 1 := by
      rw [show (2:ℝ)=1+1 by norm_num]
      exact Real.add_one_le_exp (1:ℝ)
    calc
      _ ≤ (2:ℝ)^N*Real.exp (-((N:ℝ)+1)) :=
        mul_le_mul hI hPow (pow_nonneg hP _) (by positivity)
      _ ≤ (Real.exp 1)^N*Real.exp (-((N:ℝ)+1)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hE _) (Real.exp_pos _).le
      _ = Real.exp (-1) := by
        rw [←Real.exp_nat_mul,←Real.exp_add]
        congr 1
        ring
      _ < 1 := by rw [←Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  obtain ⟨F,hF⟩ := cover_by_count (A:=A) (I:=I) (fun i=>badHashes i.val) hh (hashQuantity N r) p hP hB hTail
  refine ⟨F,fun H hH=>?_⟩
  obtain ⟨j,hj⟩ := hF ⟨H,hH⟩
  refine ⟨j,?_⟩
  by_contra he
  apply hj
  simpa only [badHashes,Finset.mem_filter,Finset.mem_univ,true_and] using he

abbrev Graph (N : ℕ) := Fin (M N) → Bool

theorem sparse_heavy {N k : ℕ} (hk : 2 ≤ k) (x : Graph N)
    (hx : (Finset.univ.filter (fun i=>x i=true)).card ≤ 2*k^2) :
    (heavy k x).card ≤ 8*k := by
  have low : (heavy k x).card*(k-1) ≤ ∑ u : Fin N,(neighbors x u).card := calc
    _ = ∑ _ ∈ heavy k x,(k-1) := by simp
    _ ≤ ∑ u ∈ heavy k x,(neighbors x u).card := Finset.sum_le_sum (fun _ h=>(Finset.mem_filter.mp h).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
  have high : 2*(selected x).card ≤ 4*k^2 := by
    simpa only [←Nat.mul_assoc] using Nat.mul_le_mul_left 2 ((selected_card x).trans hx)
  rw [degree_sum] at low
  have h8 : 4*k^2 ≤ (8*k)*(k-1) := by
    have h : k ≤ 2*(k-1) := by omega
    calc
      _ = (4*k)*k := by ring
      _ ≤ (4*k)*(2*(k-1)) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right (low.trans (high.trans h8)) (by omega)

theorem all_heavy {N k : ℕ} (x : Graph N) (K : Finset (Fin N)) (hK : K.card=k)
    (h : ∀ i ∈ K,∀ j ∈ K,i < j → edge (i,j) x=true) : K ⊆ heavy k x := by
  intro i hi
  have hSub : K.erase i ⊆ neighbors x i := by
    intro j hj
    obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
    refine Finset.mem_filter.mpr ⟨by simp [hne],?_⟩
    rcases lt_or_gt_of_ne hne with he|he
    · simpa [ord,min_eq_right he.le,max_eq_left he.le] using h j hj' i hi he
    · simpa [ord,min_eq_left he.le,max_eq_right he.le] using h i hi j hj' he
  have hh := Finset.card_le_card hSub
  rw [Finset.card_erase_of_mem hi,hK] at hh
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩

def heavySig {N : ℕ} (k : ℕ) (i : Fin N) : Signal (M N) :=
  fun x=>decide (k-1 ≤ (neighbors x i).card)

theorem heavy_spec {N : ℕ} (k : ℕ) (i : Fin N) (x : Graph N) :
    heavySig k i x=true ↔ i ∈ heavy k x := by simp [heavySig,heavy]

def pairHeavy {N : ℕ} (k : ℕ) (e : Fin N×Fin N) : Signal (M N) :=
  fun x=>heavySig k e.1 x && heavySig k e.2 x

theorem pair_heavy_spec {N : ℕ} (k : ℕ) (e : Fin N×Fin N) (x : Graph N) :
    pairHeavy k e x=true ↔ e.1 ∈ heavy k x ∧ e.2 ∈ heavy k x := by
  simp [pairHeavy,heavy_spec]

def activeEdge {N : ℕ} (k : ℕ) (e : Fin N×Fin N) : Signal (M N) :=
  fun x=>pairHeavy k e x && edge (ord e.1 e.2) x

theorem active_spec {N : ℕ} (k : ℕ) (e : Fin N×Fin N) (x : Graph N) :
    activeEdge k e x=true ↔ e.1 ∈ heavy k x ∧ e.2 ∈ heavy k x ∧ edge (ord e.1 e.2) x=true := by
  simp [activeEdge,pair_heavy_spec,and_assoc]

def collidePairs {N a : ℕ} (F : Fin N → Fin a) : Finset (Fin N×Fin N) :=
  Finset.univ.filter (fun e=>e.1≠e.2 ∧ F e.1=F e.2)

def collision {N a : ℕ} (k : ℕ) (F : Fin N → Fin a) : Signal (M N) :=
  serial false ((collidePairs F).toList.map (pairHeavy k))

theorem collision_spec {N a : ℕ} (k : ℕ) (F : Fin N → Fin a) (x : Graph N) :
    collision k F x=true ↔ ¬HashOK (heavy k x) F := by
  classical
  unfold collision
  rw [serial_any]
  constructor
  · rintro ⟨f,hf,h⟩ hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    have hE := (Finset.mem_filter.mp (Finset.mem_toList.mp he)).2
    obtain ⟨h₀,h₁⟩ := (pair_heavy_spec k e x).1 h
    exact hE.1 (hi h₀ h₁ hE.2)
  · intro hi
    by_contra! h
    apply hi
    intro u hu v hv he
    by_contra hn
    have hM : (u,v) ∈ collidePairs F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn,he⟩
    exact h _ (List.mem_map.mpr ⟨(u,v),Finset.mem_toList.mpr hM,rfl⟩)
      ((pair_heavy_spec k (u,v) x).2 ⟨hu,hv⟩)

def projects {N a : ℕ} (F : Fin N → Fin a) (p : Fin a×Fin a) : Finset (Fin N×Fin N) :=
  Finset.univ.filter (fun e=>F e.1=p.1 ∧ F e.2=p.2)

def projEdge {N a : ℕ} (k : ℕ) (F : Fin N → Fin a) (p : Fin a×Fin a) : Signal (M N) :=
  serial false ((projects F p).toList.map (activeEdge k))

theorem project_spec {N a : ℕ} (k : ℕ) (F : Fin N → Fin a) (p : Fin a×Fin a) (x : Graph N) :
    projEdge k F p x=true ↔ ∃ u ∈ heavy k x,∃ v ∈ heavy k x,
      F u=p.1 ∧ F v=p.2 ∧ edge (ord u v) x=true := by
  unfold projEdge
  rw [serial_any]
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨⟨u,v⟩,he,rfl⟩ := List.mem_map.mp hf
    obtain ⟨h₀,h₁⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp he)).2
    obtain ⟨hu,hv,hr⟩ := (active_spec k (u,v) x).1 h
    exact ⟨u,hu,v,hv,h₀,h₁,hr⟩
  · rintro ⟨u,hu,v,hv,h₀,h₁,hr⟩
    have he : (u,v) ∈ projects F p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₀,h₁⟩
    exact ⟨activeEdge k (u,v),List.mem_map.mpr ⟨(u,v),Finset.mem_toList.mpr he,rfl⟩,
      (active_spec k (u,v) x).2 ⟨hu,hv,hr⟩⟩

def candidate {N a : ℕ} (k : ℕ) (F : Fin N → Fin a) (T : Finset (Fin a)) : Signal (M N) :=
  serial true ((pairs T).toList.map (projEdge k F))

theorem candidate_spec {N a : ℕ} (k : ℕ) (F : Fin N → Fin a) (T : Finset (Fin a)) (x : Graph N) :
    candidate k F T x=true ↔ ∀ u ∈ T,∀ v ∈ T,u < v → projEdge k F (u,v) x=true := by
  unfold candidate
  rw [serial_all]
  constructor
  · intro h u hu v hv huv
    have hp : (u,v) ∈ pairs T := pairs_mem.mpr ⟨hu,hv,huv⟩
    exact h _ (List.mem_map.mpr ⟨(u,v),Finset.mem_toList.mpr hp,rfl⟩)
  · intro h f hf
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := List.mem_map.mp hf
    obtain ⟨hu,hv,huv⟩ := pairs_mem.mp (Finset.mem_toList.mp hp)
    exact h u hu v hv huv

def chooseColors (a k : ℕ) : Finset (Finset (Fin a)) := (Finset.univ : Finset (Fin a)).powersetCard k

def quotient {N a : ℕ} (k : ℕ) (F : Fin N → Fin a) : Signal (M N) :=
  serial false ((chooseColors a k).toList.map (candidate k F))

theorem quotient_spec {N a : ℕ} (k : ℕ) (F : Fin N → Fin a) (x : Graph N) :
    quotient k F x=true ↔ ∃ T : Finset (Fin a),T.card=k ∧
      ∀ u ∈ T,∀ v ∈ T,u < v → projEdge k F (u,v) x=true := by
  unfold quotient
  rw [serial_any]
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨T,ht,rfl⟩ := List.mem_map.mp hf
    have he : T.card=k := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp ht)).2
    exact ⟨T,he,(candidate_spec k F T x).1 h⟩
  · rintro ⟨T,ht,h⟩
    have hp : T ∈ chooseColors a k := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,ht⟩
    exact ⟨candidate k F T,List.mem_map.mpr ⟨T,Finset.mem_toList.mpr hp,rfl⟩,
      (candidate_spec k F T x).2 h⟩

theorem ordered_edge {N : ℕ} {u v : Fin N} (h : u < v) : ord u v=(u,v) := by
  simp [ord,min_eq_left h.le,max_eq_right h.le]

theorem swapped_edge {N : ℕ} {u v : Fin N} (h : v < u) : ord u v=(v,u) := by
  simp [ord,min_eq_right h.le,max_eq_left h.le]

theorem quotient_yes {N a k : ℕ} (F : Fin N → Fin a) (x : Graph N)
    (hInj : HashOK (heavy k x) F) (hC : clique k x) : quotient k F x=true := by
  obtain ⟨K,hK,hE⟩ := hC
  have hH := all_heavy x K hK hE
  apply (quotient_spec k F x).2
  refine ⟨K.image F,(Finset.card_image_of_injOn (hInj.mono hH)).trans hK,?_⟩
  intro a ha b hb hab
  obtain ⟨u,hu,hau⟩ := Finset.mem_image.mp ha
  obtain ⟨v,hv,hbv⟩ := Finset.mem_image.mp hb
  apply (project_spec k F (a,b) x).2
  refine ⟨u,hH hu,v,hH hv,hau,hbv,?_⟩
  have hne : u≠v := fun h=>hab.ne (hau.symm.trans ((congrArg F h).trans hbv))
  rcases lt_or_gt_of_ne hne with h|h
  · rw [ordered_edge h]
    exact hE u hu v hv h
  · rw [swapped_edge h]
    exact hE v hv u hu h

theorem quotient_no {N a k : ℕ} (hk : 2 ≤ k) (F : Fin N → Fin a) (x : Graph N)
    (hInj : HashOK (heavy k x) F) (hC : quotient k F x=true) : clique k x := by
  obtain ⟨T,hCard,hT⟩ := (quotient_spec k F x).1 hC
  let S := (heavy k x).filter (fun u=>F u ∈ T)
  have hFact (u : Fin N) (hu : u ∈ S) : u ∈ heavy k x ∧ F u ∈ T := Finset.mem_filter.mp hu
  have hh : S.image F=T := by
    ext u
    constructor
    · intro hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      exact (hFact v hv).2
    · intro hu
      have hP : (T.erase u).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu,hCard]; omega)
      obtain ⟨v,hv⟩ := hP
      obtain ⟨hne,hv'⟩ := Finset.mem_erase.mp hv
      rcases lt_or_gt_of_ne hne with h|h
      · obtain ⟨b,_,a,ha,_,he,_⟩ := (project_spec k F (v,u) x).1 (hT v hv' u hu h)
        exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,by simpa only [he] using hu⟩,he⟩
      · obtain ⟨a,ha,b,_,he,_,_⟩ := (project_spec k F (u,v) x).1 (hT u hu v hv' h)
        exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,by simpa only [he] using hu⟩,he⟩
  have hSub : S ⊆ heavy k x := fun u hu=>(hFact u hu).1
  have hc : S.card=k := by rw [←Finset.card_image_of_injOn (hInj.mono hSub),hh,hCard]
  refine ⟨S,hc,?_⟩
  intro u hu v hv huv
  have huNE : u≠v := fun h=>huv.ne (congrArg Fin.val h)
  have hDiff : F u≠F v := fun he=>huNE (hInj (hSub hu) (hSub hv) he)
  rcases lt_or_gt_of_ne hDiff with h|h
  · obtain ⟨u',hu',v',hv',h₀,h₁,hE⟩ :=
      (project_spec k F (F u,F v) x).1 (hT _ (hFact u hu).2 _ (hFact v hv).2 h)
    have e₀ := hInj hu' (hSub hu) h₀
    have e₁ := hInj hv' (hSub hv) h₁
    have huv' : u < v := huv
    simpa only [e₀,e₁,ordered_edge huv'] using hE
  · obtain ⟨v',hv',u',hu',h₀,h₁,hE⟩ :=
      (project_spec k F (F v,F u) x).1 (hT _ (hFact v hv).2 _ (hFact u hu).2 h)
    have e₀ := hInj hu' (hSub hu) h₁
    have e₁ := hInj hv' (hSub hv) h₀
    have huv' : u < v := huv
    simpa only [e₀,e₁,swapped_edge huv'] using hE

def hashTest {N a : ℕ} (k : ℕ) (F : Fin N → Fin a) : Signal (M N) :=
  fun x=>collision k F x || quotient k F x

theorem hash_test_yes {N a k : ℕ} (F : Fin N → Fin a) (x : Graph N) (hc : clique k x) :
    hashTest k F x=true := by
  unfold hashTest
  by_cases h : HashOK (heavy k x) F
  · simp [quotient_yes F x h hc]
  · simp [(collision_spec k F x).2 h]

theorem hash_test_sound {N a k : ℕ} (hk : 2 ≤ k) (F : Fin N → Fin a) (x : Graph N)
    (hi : HashOK (heavy k x) F) (h : hashTest k F x=true) : clique k x := by
  have hh : collision k F x=true ∨ quotient k F x=true := by
    simpa only [hashTest,Bool.or_eq_true] using h
  rcases hh with ha|ha
  · exact (((collision_spec k F x).1 ha) hi).elim
  · exact quotient_no hk F x hi ha

theorem serial_ready {n : ℕ} (b : Bool) (fs : List (Signal n)) (c : Code) (hc : Good c)
    (ht : Ready c (fun _ : Fin n → Bool=>true)) (hF : ∀ f ∈ fs,Ready c f) :
    ∃ d,Extension c d ∧ Good d ∧ d.length ≤ c.length+fs.length ∧ Ready d (serial b fs) := by
  by_cases he : fs=[]
  · subst fs
    refine ⟨c,extend_refl c,hc,by simp,?_⟩
    cases b
    · exact off c
    · exact ht
  · obtain ⟨d,hd,hg,hl,hR⟩ := build_serial b fs he c hc hF
    exact ⟨d,hd,hg,hl.trans (by omega),hR⟩

theorem build_table {n : ℕ} {A : Type} [Fintype A] (f : A → Signal n) (b : ℕ) (c : Code) (hc : Good c)
    (mk : ∀ a d,Extension c d → Good d → 
      ∃ e,Extension d e ∧ Good e ∧ e.length ≤ d.length+b ∧ Ready e (f a)) :
    ∃ d,Extension c d ∧ Good d ∧ d.length ≤ c.length+Fintype.card A*b ∧ ∀ a,Ready d (f a) := by
  classical
  let ls := (Finset.univ : Finset A).toList
  obtain ⟨d,hd,hg,hl,hR⟩ := buildEach ls f b c hc (fun a _ d=>mk a d)
  exact ⟨d,hd,hg,by simpa [ls] using hl,fun a=>hR a (by simp [ls])⟩

theorem build_heavy {N k : ℕ} (hk : 2 ≤ k) (c : Code) (hc : Good c) :
    ∃ d,Extension c d ∧ Good d ∧ d.length ≤ c.length+2*N^2*k ∧ ∀ i : Fin N,Ready d (heavySig k i) := by
  have one (i : Fin N) (d : Code) (_ : Extension c d) (hg : Good d) :
      ∃ e,Extension d e ∧ Good e ∧ e.length ≤ d.length+2*N*k ∧ Ready e (heavySig k i) := by
    let S := Finset.univ.erase i
    let fs := S.toList.map (fun j=>edge (ord i j))
    have hF (f : Signal (M N)) (hf : f ∈ fs) : Ready d f := by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
      exact input d (index (ord i j))
    have he : threshold fs (k-1)=heavySig k i := by
      funext x
      simp only [fs,threshold,heavySig,neighbors,S,List.map_map,Function.comp_def,count_toList]
      exact decide_eq_decide.mpr Iff.rfl
    obtain ⟨e,hext,hg',hl,hR⟩ := buildThreshold fs (k-1) (by omega) d hg hF
    refine ⟨e,hext,hg',hl.trans ?_,he ▸ hR⟩
    have hL : fs.length ≤ N := by simpa [fs] using Finset.card_le_univ S
    exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) (Nat.sub_le _ _)) _
  obtain ⟨d,hd,hgd,hl,hR⟩ := build_table (heavySig k) (2*N*k) c hc one
  refine ⟨d,hd,hgd,hl.trans_eq ?_,hR⟩
  rw [Fintype.card_fin]
  ring

theorem pair_count (N : ℕ) : Fintype.card (Fin N×Fin N)=N^2 := by
  simp [pow_two]

theorem build_heavy_pairs {N k : ℕ} (c : Code) (hc : Good c) (hH : ∀ i : Fin N,Ready c (heavySig k i)) :
    ∃ d,Extension c d ∧ Good d ∧ d.length ≤ c.length+N^2 ∧
      ∀ e : Fin N×Fin N,Ready d (pairHeavy k e) := by
  obtain ⟨d,hd,hg,hl,hR⟩ := build_table (pairHeavy (N:=N) k) 1 c hc (by
    intro e d he hg
    obtain ⟨w,hw,hgw,hl,hr⟩ := makeAnd hg (keep he (hH e.1)) (keep he (hH e.2))
    exact ⟨w,hw,hgw,hl.le,hr⟩)
  exact ⟨d,hd,hg,by simpa only [pair_count,mul_one] using hl,hR⟩

theorem build_active_edges {N k : ℕ} (c : Code) (hc : Good c)
    (hH : ∀ e : Fin N×Fin N,Ready c (pairHeavy k e)) :
    ∃ d,Extension c d ∧ Good d ∧ d.length ≤ c.length+N^2 ∧
      ∀ e : Fin N×Fin N,Ready d (activeEdge k e) := by
  obtain ⟨d,hd,hg,hl,hR⟩ := build_table (activeEdge (N:=N) k) 1 c hc (by
    intro e c' he hg
    obtain ⟨w,hw,hgw,hl,hr⟩ := makeAnd hg (keep he (hH e)) (input c' (index (ord e.1 e.2)))
    exact ⟨w,hw,hgw,hl.le,hr⟩)
  exact ⟨d,hd,hg,by simpa only [pair_count,mul_one] using hl,hR⟩

theorem build_collision {N a k : ℕ} (F : Fin N → Fin a) (c : Code) (hc : Good c)
    (ht : Ready c (fun _ : Fin (M N) → Bool=>true))
    (hH : ∀ e : Fin N×Fin N,Ready c (pairHeavy k e)) :
    ∃ d,Extension c d ∧ Good d ∧ d.length ≤ c.length+N^2 ∧
      Ready d (collision k F) := by
  let fs := (collidePairs F).toList.map (pairHeavy k)
  obtain ⟨d,hd,hgd,hl,hR⟩ := serial_ready false fs c hc ht (by
    intro f hf
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hf
    exact hH e)
  have hLen : fs.length ≤ N^2 := by
    simpa [fs,pow_two] using Finset.card_le_univ (collidePairs F)
  exact ⟨d,hd,hgd,hl.trans (Nat.add_le_add_left hLen _),hR⟩

theorem build_proj {N a k : ℕ} (F : Fin N → Fin a) (c : Code) (hc : Good c)
    (ht : Ready c (fun _ : Fin (M N) → Bool=>true))
    (hH : ∀ e : Fin N×Fin N,Ready c (activeEdge k e)) :
    ∃ d,Extension c d ∧ Good d ∧ d.length ≤ c.length+a^2*N^2 ∧
      ∀ e : Fin a×Fin a,Ready d (projEdge k F e) := by
  obtain ⟨d,hd,hgd,hl,hR⟩ := build_table (projEdge k F) (N^2) c hc (by
    intro e d hd hg
    let fs := (projects F e).toList.map (activeEdge k)
    obtain ⟨w,hw,hgw,hl,hR⟩ := serial_ready false fs d hg (keep hd ht) (by
      intro f hf
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
      exact keep hd (hH j))
    have hLen : fs.length ≤ N^2 := by
      simpa [fs,pow_two] using Finset.card_le_univ (projects F e)
    exact ⟨w,hw,hgw,hl.trans (Nat.add_le_add_left hLen _),hR⟩)
  exact ⟨d,hd,hgd,by simpa only [pair_count] using hl,hR⟩

theorem build_quotient {N a k : ℕ} (F : Fin N → Fin a) (c : Code) (hc : Good c)
    (ht : Ready c (fun _ : Fin (M N) → Bool=>true))
    (hP : ∀ e : Fin a×Fin a,Ready c (projEdge k F e)) :
    ∃ d,Extension c d ∧ Good d ∧ d.length ≤ c.length+2^a*(a^2+1) ∧
      Ready d (quotient k F) := by
  let ls := (chooseColors a k).toList
  have make (T : Finset (Fin a)) (_ : T ∈ ls) (d : Code) (hd : Extension c d) (hg : Good d) :
      ∃ w,Extension d w ∧ Good w ∧ w.length ≤ d.length+a^2 ∧ Ready w (candidate k F T) := by
    let fs := (pairs T).toList.map (projEdge k F)
    obtain ⟨w,hw,hgw,hl,hR⟩ := serial_ready true fs d hg (keep hd ht) (by
      intro f hf
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hf
      exact keep hd (hP p))
    have hLen : fs.length ≤ a^2 := by
      simpa [fs,pow_two] using Finset.card_le_univ (pairs T)
    exact ⟨w,hw,hgw,hl.trans (Nat.add_le_add_left hLen _),hR⟩
  obtain ⟨d,hd,hgd,hld,hD⟩ := buildEach ls (candidate k F) (a^2) c hc make
  obtain ⟨w,hw,hgw,hlw,hR⟩ := serial_ready false (ls.map (candidate k F)) d hgd (keep hd ht) (by
    intro f hf
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hf
    exact hD T hT)
  have hL : ls.length ≤ 2^a := by
    simpa [ls,Fintype.card_finset] using Finset.card_le_univ (chooseColors a k)
  refine ⟨w,extend_trans hd hw,hgw,?_,hR⟩
  simp only [List.length_map] at hlw
  have he : ls.length*(a^2+1) ≤ 2^a*(a^2+1) := Nat.mul_le_mul_right _ hL
  rw [Nat.mul_add,mul_one] at he
  omega

def hashCost (N a : ℕ) := (a^2+1)*N^2+2^a*(a^2+1)+1

theorem hash_ready {N a k : ℕ} (F : Fin N → Fin a) (c : Code) (hc : Good c)
    (ht : Ready c (fun _ : Fin (M N) → Bool=>true))
    (hP : ∀ e : Fin N×Fin N,Ready c (pairHeavy k e))
    (hA : ∀ e : Fin N×Fin N,Ready c (activeEdge k e)) :
    ∃ d,Extension c d ∧ Good d ∧ d.length ≤ c.length+hashCost N a ∧ Ready d (hashTest k F) := by
  obtain ⟨d,hd,hg,hl,hR⟩ := build_collision F c hc ht hP
  obtain ⟨w,hw,hgw,hlw,hW⟩ := build_proj F d hg (keep hd ht) (fun e=>keep hd (hA e))
  obtain ⟨v,hv,hgv,hlv,hV⟩ := build_quotient F w hgw (keep (extend_trans hd hw) ht) hW
  obtain ⟨e,he,hge,hle,hE⟩ := makeOr hgv (keep (extend_trans hw hv) hR) hV
  refine ⟨e,extend_trans hd (extend_trans hw (extend_trans hv he)),hge,?_,hE⟩
  rw [hashCost,Nat.add_mul,one_mul]
  omega

def sparseCost (N k : ℕ) :=
  1+2*N^2*k+2*N^2+hashQuantity N (8*k)*(hashCost N (2*(8*k))+1)

set_option maxHeartbeats 900000 in
theorem sparse_upper (N k : ℕ) (hk : 2 ≤ k) :
    ∃ D : Circuit,Monotone2 D ∧ D.size ≤ sparseCost N k ∧
      ∀ x : Graph N,(Finset.univ.filter (fun i=>x i=true)).card ≤ 2*k^2 → 
        (D.eval (List.ofFn x)=true ↔ clique k x) := by
  let r := 8*k
  obtain ⟨F,hF⟩ := injective_hashes N r (by dsimp [r]; omega)
  let ls : List (Signal (M N)) := List.ofFn (fun j=>hashTest k (F j))
  obtain ⟨d,hd,hgd,hld,hD⟩ := build_heavy hk boot boot_good
  obtain ⟨w,hw,hgw,hlw,hW⟩ := build_heavy_pairs d hgd hD
  obtain ⟨v,hv,hgv,hlv,hV⟩ := build_active_edges w hgw hW
  have hTrue : Ready v (fun _ : Fin (M N) → Bool=>true) :=
    keep (extend_trans hd (extend_trans hw hv)) (boot_true _)
  obtain ⟨e,he,hge,hle,hE⟩ := build_table (fun j=>hashTest k (F j)) (hashCost N (2*r)) v hgv (by
    intro j z hz hgz
    exact hash_ready (F j) z hgz (keep hz hTrue)
      (fun p=>keep (extend_trans hv hz) (hW p)) (fun p=>keep hz (hV p)))
  obtain ⟨b,_,hgb,hlb,hB⟩ := serial_ready true ls e hge (keep he hTrue) (by
    intro f hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    exact hE j)
  obtain ⟨C,hGC,hLC,hC⟩ := finishCode b hgb _ hB
  refine ⟨C,hGC,?_,?_⟩
  · have hL : ls.length=hashQuantity N r := List.length_ofFn
    rw [Fintype.card_fin] at hle
    rw [hL] at hlb
    change d.length ≤ 1+2*N^2*k at hld
    change C.size ≤ 1+2*N^2*k+2*N^2+hashQuantity N r*(hashCost N (2*r)+1)
    rw [Nat.mul_add,mul_one]
    omega
  · intro x hx
    rw [hC x,serial_all]
    constructor
    · intro he
      have hSmall : (heavy k x).card ≤ r := sparse_heavy hk x hx
      obtain ⟨j,hj⟩ := hF _ hSmall
      exact hash_test_sound hk (F j) x hj (he _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
    · intro hc f hf
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
      exact hash_test_yes (F j) x hc

theorem sparse_cost_power (j : ℕ) (hj : 7 ≤ j) :
    sparseCost (2^j) (6*j) ≤ (2^j)^160 := by
  let N := 2^j
  let k := 6*j
  let a := 2*(8*k)
  have hN : 128 ≤ N := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
  have hjN : j ≤ N := Nat.lt_two_pow_self.le
  have hN1 : 1 ≤ N := by omega
  have hN2 : 4 ≤ N^2 := by
    simpa using Nat.pow_le_pow_left (by omega : 2 ≤ N) 2
  have ha : a=96*j := by dsimp [a,k]; ring
  have haN : a ≤ N^2 := by
    rw [ha,pow_two]
    exact Nat.mul_le_mul (by omega) hjN
  have hkN : k ≤ N^2 := by
    change 6*j ≤ _
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) hjN
  have haPow : 2^a=N^96 := by
    rw [ha,Nat.mul_comm 96, pow_mul]
  have hrPow : 2^(8*k)=N^48 := by
    have h : 8*k=j*48 := by dsimp [k]; ring
    rw [h,pow_mul]
  have growing {u v : ℕ} (h : u ≤ v) : N^u ≤ N^v := Nat.pow_le_pow_right (by omega) h
  have hp : a^2+1 ≤ N^5 := by
    have h₁ : a^2 ≤ N^4 := (Nat.pow_le_pow_left haN 2).trans_eq (by rw [←pow_mul])
    have h₂ : 1 ≤ N^4 := one_le_pow₀ hN1
    calc
      _ ≤ 2*N^4 := by omega
      _ ≤ N*N^4 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [←pow_succ']
  have hQ : hashQuantity N (8*k) ≤ N^50 := by
    rw [hashQuantity,hrPow]
    have hB : N+1 ≤ N^2 := by
      calc
        _ ≤ N*2 := by omega
        _ ≤ N*N := Nat.mul_le_mul_left _ (by omega)
        _ = N^2 := by rw [pow_two]
    exact (Nat.mul_le_mul_right _ hB).trans_eq (by rw [←pow_add])
  have hC : hashCost N a+1 ≤ N^103 := by
    have h₁ : (a^2+1)*N^2 ≤ N^101 := by
      refine (Nat.mul_le_mul_right _ hp).trans ?_
      rw [←pow_add]
      exact growing (by decide)
    have h₂ : 2^a*(a^2+1) ≤ N^101 := by
      rw [haPow]
      exact (Nat.mul_le_mul_left _ hp).trans_eq (by rw [←pow_add])
    have h₃ : 2 ≤ N^101 := by
      exact (by omega : 2 ≤ N^2).trans (growing (by decide))
    calc
      _ ≤ 3*N^101 := by unfold hashCost; omega
      _ ≤ N^2*N^101 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [←pow_add]
  have hProduct : hashQuantity N (8*k)*(hashCost N a+1) ≤ N^153 :=
    (Nat.mul_le_mul hQ hC).trans_eq (by rw [←pow_add])
  have hMid : 2*N^2*k ≤ N^153 := by
    calc
      _ ≤ (N*N^2)*(N^2) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hkN
      _ = N^5 := by ring
      _ ≤ _ := growing (by decide)
  have hSmall : 2*N^2 ≤ N^153 := by
    calc
      _ ≤ N*N^2 := Nat.mul_le_mul_right _ (by omega)
      _ = N^3 := by ring
      _ ≤ _ := growing (by decide)
  have hOne : 1 ≤ N^153 := one_le_pow₀ hN1
  change 1+2*N^2*k+2*N^2+hashQuantity N (8*k)*(hashCost N a+1) ≤ N^160
  calc
    _ ≤ 4*N^153 := by omega
    _ ≤ N^2*N^153 := Nat.mul_le_mul_right _ hN2
    _ = N^155 := by rw [←pow_add]
    _ ≤ _ := growing (by decide)

theorem false_lower_bound : ¬ (∀ c : ℕ, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → 
  ∀ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M → 
    (∀ z : Fin (N * (N - 1) / 2) → Bool,
      (Finset.univ.filter (fun b : Fin (N * (N - 1) / 2) => z b = true)).card ≤ 
        2 * (6 * Nat.clog 2 N) ^ 2 → 
      (M.eval (List.ofFn z) = true ↔ 
        ∃ K : Finset (Fin N), K.card = 6 * Nat.clog 2 N ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → 
          (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) → 
    N ^ c < M.size) := by
  intro hyp
  obtain ⟨N0,hN⟩ := hyp 160
  let j := max N0 7
  let N := 2^j
  have hj : 7 ≤ j := le_max_right _ _
  have hn : N0 ≤ N := (le_max_left _ _).trans (show j ≤ N from Nat.lt_two_pow_self.le)
  have hard := hN N hn
  obtain ⟨C,hMono,hCost,hC⟩ := sparse_upper N (6*j) (by omega)
  have hlog : Nat.clog 2 N=j := Nat.clog_pow 2 j (by decide)
  have hSmall : C.size ≤ N^160 := hCost.trans (sparse_cost_power j hj)
  apply (not_lt_of_ge hSmall)
  apply hard C hMono
  intro z hz
  rw [hlog] at hz ⊢
  refine (hC z hz).trans ?_
  unfold clique edge index
  simp only [Nat.choose_two_right]

end
end PEqualNP.Outside.L_clb_614_aux

theorem PEqualNP.Outside.L_clb_614 : ¬ (∀ c : ℕ, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
  ∀ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M →
    (∀ z : Fin (N * (N - 1) / 2) → Bool,
      (Finset.univ.filter (fun b : Fin (N * (N - 1) / 2) => z b = true)).card ≤
        2 * (6 * Nat.clog 2 N) ^ 2 →
      (M.eval (List.ofFn z) = true ↔
        ∃ K : Finset (Fin N), K.card = 6 * Nat.clog 2 N ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
          (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
    N ^ c < M.size) := by
  exact PEqualNP.Outside.L_clb_614_aux.false_lower_bound
