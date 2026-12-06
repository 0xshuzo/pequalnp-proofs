import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2880

open PEqualNP.MetaComplexity

abbrev Cell := ℤ × ℤ

def cellAdj (x y : Cell) : Prop :=
  (x.1 - y.1).natAbs + (x.2 - y.2).natAbs = 1

def cellPt {n : ℕ} (i j : Fin n) : Cell :=
  ((i.val : ℤ), (j.val : ℤ))

def cellPtNat (i j : ℕ) : Cell :=
  ((i : ℤ), (j : ℤ))

def gridU (n : ℕ) : Finset Cell :=
  (Finset.univ : Finset (Fin n × Fin n)).image (fun p => cellPt p.1 p.2)

lemma cellPtNat_mem_gridU {n i j : ℕ} (hi : i < n) (hj : j < n) :
    cellPtNat i j ∈ gridU n := by
  simp only [gridU, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨⟨i, hi⟩, ⟨j, hj⟩, rfl⟩

lemma cellPtNat_inj {r₁ c₁ r₂ c₂ : ℕ} (h : cellPtNat r₁ c₁ = cellPtNat r₂ c₂) :
    r₁ = r₂ ∧ c₁ = c₂ := by
  simp only [cellPtNat, Prod.mk.injEq, Nat.cast_inj] at h
  exact h

lemma cellAdj_right (i j : ℕ) : cellAdj (cellPtNat i j) (cellPtNat i (j + 1)) := by
  simp [cellAdj, cellPtNat]

lemma cellAdj_left (i j : ℕ) : cellAdj (cellPtNat i (j + 1)) (cellPtNat i j) := by
  simp [cellAdj, cellPtNat]

lemma cellAdj_up (i j : ℕ) : cellAdj (cellPtNat (i + 1) j) (cellPtNat i j) := by
  simp [cellAdj, cellPtNat]

lemma cellAdj_down (i j : ℕ) : cellAdj (cellPtNat i j) (cellPtNat (i + 1) j) := by
  simp [cellAdj, cellPtNat]

def NetReach (S : Finset Cell) (a b : Cell) : Prop :=
  Relation.ReflTransGen (fun x y : Cell => x ∈ S ∧ y ∈ S ∧ cellAdj x y) a b

lemma netReach_refl (S : Finset Cell) (a : Cell) : NetReach S a a :=
  Relation.ReflTransGen.refl

lemma netReach_step {S : Finset Cell} {a b c : Cell}
    (ha : a ∈ S) (hb : b ∈ S) (hadj : cellAdj a b) (hrest : NetReach S b c) :
    NetReach S a c :=
  Relation.ReflTransGen.head ⟨ha, hb, hadj⟩ hrest

lemma netReach_single_step {S : Finset Cell} {a b : Cell}
    (ha : a ∈ S) (hb : b ∈ S) (hadj : cellAdj a b) :
    NetReach S a b :=
  netReach_step ha hb hadj (netReach_refl S b)

def lNet (n i : ℕ) : Finset Cell :=
  (Finset.Ico i n).image (fun c => cellPtNat i c) ∪
  (Finset.range (i + 1)).image (fun r => cellPtNat r i)

lemma mem_lNet_iff {n i : ℕ} (hi : i < n) (r c : ℕ) :
    cellPtNat r c ∈ lNet n i ↔ (r = i ∧ i ≤ c ∧ c < n) ∨ (c = i ∧ r ≤ i) := by
  simp only [lNet, Finset.mem_union, Finset.mem_image, Finset.mem_Ico, Finset.mem_range,
    cellPtNat, Prod.mk.injEq, Nat.cast_inj]
  constructor
  · rintro (⟨c', ⟨h1, h2⟩, hr, hc⟩ | ⟨r', h1, hr, hc⟩)
    · left; exact ⟨hr.symm, hc ▸ h1, hc ▸ h2⟩
    · right; exact ⟨hc.symm, by omega⟩
  · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩)
    · left; exact ⟨c, ⟨h1, h2⟩, rfl, rfl⟩
    · right; exact ⟨r, by omega, rfl, rfl⟩

lemma lNet_subset_gridU {n i : ℕ} (hi : i < n) : lNet n i ⊆ gridU n := by
  intro x hx
  simp only [lNet, Finset.mem_union, Finset.mem_image, Finset.mem_Ico, Finset.mem_range] at hx
  rcases hx with ⟨c, ⟨_, hcn⟩, rfl⟩ | ⟨r, hri, rfl⟩
  · exact cellPtNat_mem_gridU hi hcn
  · exact cellPtNat_mem_gridU (by omega) hi

lemma lNet_mem_diag {n i : ℕ} (hi : i < n) : cellPtNat i i ∈ lNet n i :=
  (mem_lNet_iff hi i i).mpr (Or.inl ⟨rfl, le_refl i, hi⟩)

lemma lNet_reach_right {n i : ℕ} (hi : i < n) :
    ∀ k : ℕ, i + k < n → NetReach (lNet n i) (cellPtNat i i) (cellPtNat i (i + k)) := by
  intro k
  induction k with
  | zero => intro _; exact netReach_refl _ _
  | succ k ih =>
    intro hlt
    have hprev := ih (by omega)
    have hm1 : cellPtNat i (i + k) ∈ lNet n i :=
      (mem_lNet_iff hi i (i + k)).mpr (Or.inl ⟨rfl, by omega, by omega⟩)
    have hm2 : cellPtNat i (i + (k + 1)) ∈ lNet n i :=
      (mem_lNet_iff hi i (i + (k + 1))).mpr (Or.inl ⟨rfl, by omega, hlt⟩)
    have hadj : cellAdj (cellPtNat i (i + k)) (cellPtNat i (i + (k + 1))) := by
      have : i + (k + 1) = (i + k) + 1 := by omega
      rw [this]
      exact cellAdj_right i (i + k)
    exact Relation.ReflTransGen.tail hprev ⟨hm1, hm2, hadj⟩

lemma lNet_reach_up {n i : ℕ} (hi : i < n) :
    ∀ k : ℕ, k ≤ i → NetReach (lNet n i) (cellPtNat i i) (cellPtNat (i - k) i) := by
  intro k
  induction k with
  | zero => intro _; simpa using netReach_refl (lNet n i) (cellPtNat i i)
  | succ k ih =>
    intro hle
    have hprev := ih (by omega)
    have hm1 : cellPtNat (i - k) i ∈ lNet n i :=
      (mem_lNet_iff hi (i - k) i).mpr (Or.inr ⟨rfl, by omega⟩)
    have hm2 : cellPtNat (i - (k + 1)) i ∈ lNet n i :=
      (mem_lNet_iff hi (i - (k + 1)) i).mpr (Or.inr ⟨rfl, by omega⟩)
    have hadj : cellAdj (cellPtNat (i - k) i) (cellPtNat (i - (k + 1)) i) := by
      have : i - k = (i - (k + 1)) + 1 := by omega
      rw [this]
      exact cellAdj_up (i - (k + 1)) i
    exact Relation.ReflTransGen.tail hprev ⟨hm1, hm2, hadj⟩

lemma lNet_reach_row {n i j : ℕ} (hi : i < n) (hij : i ≤ j) (hj : j < n) :
    NetReach (lNet n i) (cellPtNat i i) (cellPtNat i j) := by
  have := lNet_reach_right hi (j - i) (by omega)
  rwa [Nat.add_sub_of_le hij] at this

lemma lNet_reach_col {n r j : ℕ} (hj : j < n) (hrj : r ≤ j) :
    NetReach (lNet n j) (cellPtNat j j) (cellPtNat r j) := by
  have := lNet_reach_up hj (j - r) (by omega)
  rwa [Nat.sub_sub_self hrj] at this

lemma wires_append (gs₁ gs₂ : List BinaryGate) (x : List Bool) :
    (BinaryCircuit.mk (gs₁ ++ gs₂) 0).wires x =
    (BinaryCircuit.mk gs₂ 0).wires ((BinaryCircuit.mk gs₁ 0).wires x) := by
  simp [BinaryCircuit.wires, List.foldl_append]

lemma wires_length (gs : List BinaryGate) (x : List Bool) :
    ((BinaryCircuit.mk gs 0).wires x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [BinaryCircuit.wires]
  | cons g gs ih =>
    simp only [BinaryCircuit.wires, List.foldl_cons, List.length_cons]
    have := ih (x ++ [g.op (x.getD g.left false) (x.getD g.right false)])
    simp only [BinaryCircuit.wires, List.length_append, List.length_singleton] at this
    omega

lemma wires_prefix_eq (gs₁ gs₂ : List BinaryGate) (x : List Bool) :
    ∃ ext : List Bool,
      (BinaryCircuit.mk (gs₁ ++ gs₂) 0).wires x = (BinaryCircuit.mk gs₁ 0).wires x ++ ext := by
  rw [wires_append]
  generalize (BinaryCircuit.mk gs₁ 0).wires x = w
  induction gs₂ generalizing w with
  | nil => exact ⟨[], by simp [BinaryCircuit.wires]⟩
  | cons g gs ih =>
    simp only [BinaryCircuit.wires, List.foldl_cons]
    rcases ih (w ++ [g.op (w.getD g.left false) (w.getD g.right false)]) with ⟨ext, hext⟩
    exact ⟨[g.op (w.getD g.left false) (w.getD g.right false)] ++ ext, by
      simpa [BinaryCircuit.wires, List.append_assoc] using hext⟩

lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  have h1 : i < (l₁ ++ l₂).length := by simp; omega
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]

lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  by_cases hlt : i < (l₁ ++ l₂).length
  · have h2 : i - l₁.length < l₂.length := by simp at hlt; omega
    rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ h2, List.getElem_append_right hi]
  · have h2 : ¬ i - l₁.length < l₂.length := by simp at hlt; omega
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

lemma wires_getD_prefix (gs₁ gs₂ : List BinaryGate) (x : List Bool) (u : ℕ)
    (hu : u < x.length + gs₁.length) :
    ((BinaryCircuit.mk (gs₁ ++ gs₂) 0).wires x).getD u false =
    ((BinaryCircuit.mk gs₁ 0).wires x).getD u false := by
  rcases wires_prefix_eq gs₁ gs₂ x with ⟨ext, hext⟩
  rw [hext]
  apply list_getD_append_left
  rw [wires_length]
  exact hu

lemma wires_getD_push (gs : List BinaryGate) (g : BinaryGate) (x : List Bool) :
    ((BinaryCircuit.mk (gs ++ [g]) 0).wires x).getD (x.length + gs.length) false =
    g.op (((BinaryCircuit.mk gs 0).wires x).getD g.left false)
         (((BinaryCircuit.mk gs 0).wires x).getD g.right false) := by
  rw [wires_append]
  set w := (BinaryCircuit.mk gs 0).wires x with hw
  have hlen : w.length = x.length + gs.length := by rw [hw]; exact wires_length gs x
  simp only [BinaryCircuit.wires, List.foldl_cons, List.foldl_nil]
  rw [list_getD_append_right _ _ _ _ (by omega), hlen]
  simp

lemma flatten_ofFn_length {n : ℕ} (w : Fin n → Fin 2 → Bool) :
    (List.ofFn (fun i : Fin n => List.ofFn (w i))).flatten.length = 2 * n := by
  rw [List.length_flatten, List.map_ofFn]
  have hfun : (List.length ∘ fun i : Fin n => List.ofFn (w i)) = (fun _ : Fin n => 2) := by
    funext x
    simp
  rw [hfun, List.sum_ofFn]
  simp [Nat.mul_comm]

lemma flatten_ofFn_getD {n : ℕ} (w : Fin n → Fin 2 → Bool) (i : Fin n) (j : Fin 2) :
    (List.ofFn (fun k : Fin n => List.ofFn (w k))).flatten.getD (2 * i.val + j.val) false = w i j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ ?_ i
    · have hj : j.val < (List.ofFn (w 0)).length := by rw [List.length_ofFn]; exact j.2
      rw [show 2 * (0 : Fin (m + 1)).val + j.val = j.val by simp]
      rw [list_getD_append_left _ _ _ _ hj, List.getD_eq_getElem _ _ hj, List.getElem_ofFn]
    · intro k
      have hlen0 : (List.ofFn (w 0)).length = 2 := by simp
      have hge : (List.ofFn (w 0)).length ≤ 2 * k.succ.val + j.val := by
        simp [Fin.val_succ]; omega
      rw [list_getD_append_right _ _ _ _ hge, hlen0]
      have hsub : 2 * k.succ.val + j.val - 2 = 2 * k.val + j.val := by
        simp [Fin.val_succ]; omega
      rw [hsub]
      exact ih (fun r => w r.succ) k

structure AGate where
  gate : BinaryGate
  pos : Cell
  gnet : Finset Cell

def placeOf (h : ℕ) (inPlace : ℕ → Cell) (gs : List AGate) (u : ℕ) : Cell :=
  if u < h then inPlace u else (gs.getD (u - h) ⟨⟨fun _ _ => false, 0, 0⟩, (0, 0), ∅⟩).pos

def netOf (h : ℕ) (inNet : ℕ → Finset Cell) (gs : List AGate) (u : ℕ) : Finset Cell :=
  if u < h then inNet u else (gs.getD (u - h) ⟨⟨fun _ _ => false, 0, 0⟩, (0, 0), ∅⟩).gnet

lemma placeOf_prefix (h : ℕ) (inPlace : ℕ → Cell) (gs₁ gs₂ : List AGate) (u : ℕ)
    (hu : u < h + gs₁.length) :
    placeOf h inPlace (gs₁ ++ gs₂) u = placeOf h inPlace gs₁ u := by
  unfold placeOf
  split_ifs with hlt
  · rfl
  · rw [list_getD_append_left gs₁ gs₂ (u - h) _ (by omega)]

lemma netOf_prefix (h : ℕ) (inNet : ℕ → Finset Cell) (gs₁ gs₂ : List AGate) (u : ℕ)
    (hu : u < h + gs₁.length) :
    netOf h inNet (gs₁ ++ gs₂) u = netOf h inNet gs₁ u := by
  unfold netOf
  split_ifs with hlt
  · rfl
  · rw [list_getD_append_left gs₁ gs₂ (u - h) _ (by omega)]

lemma placeOf_last (h : ℕ) (inPlace : ℕ → Cell) (gs : List AGate) (ag : AGate) :
    placeOf h inPlace (gs ++ [ag]) (h + gs.length) = ag.pos := by
  unfold placeOf
  rw [if_neg (by omega)]
  have : h + gs.length - h = gs.length := by omega
  rw [this, list_getD_append_right gs [ag] gs.length _ (le_refl _)]
  simp

lemma netOf_last (h : ℕ) (inNet : ℕ → Finset Cell) (gs : List AGate) (ag : AGate) :
    netOf h inNet (gs ++ [ag]) (h + gs.length) = ag.gnet := by
  unfold netOf
  rw [if_neg (by omega)]
  have : h + gs.length - h = gs.length := by omega
  rw [this, list_getD_append_right gs [ag] gs.length _ (le_refl _)]
  simp

def ValidLayout (n h : ℕ) (inPlace : ℕ → Cell) (inNet : ℕ → Finset Cell) (gs : List AGate) : Prop :=
  (∀ ag ∈ gs, ag.gnet ⊆ gridU n ∧ ag.pos ∈ ag.gnet) ∧
  (∀ t : Fin gs.length, ∀ u : ℕ, (u = (gs.get t).gate.left ∨ u = (gs.get t).gate.right) →
    u < h + t.val ∧ (gs.get t).pos ∈ netOf h inNet gs u ∧
      NetReach (netOf h inNet gs u) (placeOf h inPlace gs u) (gs.get t).pos)

lemma validLayout_nil (n h : ℕ) (inPlace : ℕ → Cell) (inNet : ℕ → Finset Cell) :
    ValidLayout n h inPlace inNet [] := by
  refine ⟨by simp, fun t => Fin.elim0 t⟩

lemma validLayout_push {n h : ℕ} {inPlace : ℕ → Cell} {inNet : ℕ → Finset Cell}
    {gs : List AGate} (hv : ValidLayout n h inPlace inNet gs) (ag : AGate)
    (hsub : ag.gnet ⊆ gridU n) (hmem : ag.pos ∈ ag.gnet)
    (hl_lt : ag.gate.left < h + gs.length)
    (hl_mem : ag.pos ∈ netOf h inNet gs ag.gate.left)
    (hl_reach : NetReach (netOf h inNet gs ag.gate.left) (placeOf h inPlace gs ag.gate.left) ag.pos)
    (hr_lt : ag.gate.right < h + gs.length)
    (hr_mem : ag.pos ∈ netOf h inNet gs ag.gate.right)
    (hr_reach : NetReach (netOf h inNet gs ag.gate.right) (placeOf h inPlace gs ag.gate.right) ag.pos) :
    ValidLayout n h inPlace inNet (gs ++ [ag]) := by
  constructor
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hv.1 x hx
    · exact ⟨hsub, hmem⟩
  · intro t u hu
    by_cases hlt : t.val < gs.length
    · have hget : (gs ++ [ag]).get t = gs.get ⟨t.val, hlt⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hlt]
      rw [hget] at hu ⊢
      rcases hv.2 ⟨t.val, hlt⟩ u hu with ⟨hult, humem, hureach⟩
      have hu' : u < h + gs.length := by omega
      rw [netOf_prefix h inNet gs [ag] u hu', placeOf_prefix h inPlace gs [ag] u hu']
      exact ⟨hult, humem, hureach⟩
    · have hteq : t.val = gs.length := by
        have := t.isLt
        simp at this
        omega
      have hget : (gs ++ [ag]).get t = ag := by
        simp [List.get_eq_getElem, hteq]
      rw [hget] at hu ⊢
      rcases hu with rfl | rfl
      · rw [netOf_prefix h inNet gs [ag] _ hl_lt, placeOf_prefix h inPlace gs [ag] _ hl_lt]
        exact ⟨by omega, hl_mem, hl_reach⟩
      · rw [netOf_prefix h inNet gs [ag] _ hr_lt, placeOf_prefix h inPlace gs [ag] _ hr_lt]
        exact ⟨by omega, hr_mem, hr_reach⟩

lemma filter_range_netOf_card (h : ℕ) (inNet : ℕ → Finset Cell) (gs : List AGate) (x : Cell) :
    ((Finset.range (h + gs.length)).filter (fun u => x ∈ netOf h inNet gs u)).card =
    ((Finset.range h).filter (fun u => x ∈ inNet u)).card +
      gs.countP (fun ag => decide (x ∈ ag.gnet)) := by
  induction gs using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil, add_zero, List.countP_nil]
    congr 1
    apply Finset.filter_congr
    intro u hu
    rw [Finset.mem_range] at hu
    simp [netOf, hu]
  | append_singleton gs ag ih =>
    have hlen : h + (gs ++ [ag]).length = (h + gs.length) + 1 := by simp; omega
    rw [hlen, Finset.range_add_one, Finset.filter_insert]
    have hnotmem : h + gs.length ∉ Finset.range (h + gs.length) := by simp
    have hfilter_eq : (Finset.range (h + gs.length)).filter
        (fun u => x ∈ netOf h inNet (gs ++ [ag]) u) =
        (Finset.range (h + gs.length)).filter (fun u => x ∈ netOf h inNet gs u) := by
      apply Finset.filter_congr
      intro u hu
      rw [Finset.mem_range] at hu
      rw [netOf_prefix h inNet gs [ag] u hu]
    rw [hfilter_eq, netOf_last, List.countP_append, List.countP_singleton]
    by_cases hx : x ∈ ag.gnet
    · simp only [hx, decide_true, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun hm => hnotmem (Finset.mem_filter.mp hm).1), ih]
      omega
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      omega

noncomputable section MainConstruction

def edgeCheckGateCount : Option ℕ → ℕ
  | none => 4
  | some _ => 5

lemma edgeCheckGateCount_le_five (o : Option ℕ) : edgeCheckGateCount o ≤ 5 := by
  cases o <;> simp [edgeCheckGateCount]

def prevWireVal (gs : List AGate) (inp : List Bool) : Option ℕ → Bool
  | none => true
  | some prev => ((BinaryCircuit.mk (gs.map AGate.gate) 0).wires inp).getD prev false

lemma sub_lt_helper {n i k : ℕ} (hk : k + 1 ≤ n - 1 - i) : i < n - 1 - k := by omega

lemma sub_sub_helper {n i : ℕ} (hi : 0 < n - 1 - i) : n - (n - 1 - i) = i + 1 := by omega

lemma validCode_iff {n : ℕ} (w : Fin n → Fin 2 → Bool) (i : Fin n) :
    (!(w i 0 && w i 1) = true) ↔
    ∃ a : Fin 3, ∀ j : Fin 2, w i j = (if j.val = 0 then decide (a.val = 1) else decide (a.val = 2)) := by
  constructor
  · intro h
    cases h0 : w i 0 <;> cases h1 : w i 1
    · refine ⟨⟨0, by omega⟩, fun j => ?_⟩
      fin_cases j <;> simp [h0, h1]
    · refine ⟨⟨2, by omega⟩, fun j => ?_⟩
      fin_cases j <;> simp [h0, h1]
    · refine ⟨⟨1, by omega⟩, fun j => ?_⟩
      fin_cases j <;> simp [h0, h1]
    · simp [h0, h1] at h
  · rintro ⟨a, ha⟩
    have h0 := ha 0
    have h1 := ha 1
    fin_cases a <;> simp [h0, h1]

lemma proper_iff_bits {n : ℕ}
    (G : Finset (Finset (Fin n)))
    (hGE : G ⊆ (Finset.univ : Finset (Finset (Fin n))).filter (fun e => e.card = 2))
    (w : Fin n → Fin 2 → Bool) :
    (∃ c : Fin n → Fin 3,
      (∀ e ∈ G, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → c u ≠ c v) ∧
      ∀ i j, w i j = (if j.val = 0 then decide ((c i).val = 1) else decide ((c i).val = 2))) ↔
    (∀ i : Fin n, !(w i 0 && w i 1) = true) ∧
    (∀ i j : Fin n, i < j → ({i, j} : Finset (Fin n)) ∈ G →
      (w i 0 != w j 0 || w i 1 != w j 1) = true) := by
  constructor
  · rintro ⟨c, hprop, hw⟩
    refine ⟨fun i => (validCode_iff w i).mpr ⟨c i, hw i⟩, ?_⟩
    intro i j hij hG
    have hne : c i ≠ c j := hprop {i, j} hG i (by simp) j (by simp) (ne_of_lt hij)
    rw [hw i 0, hw j 0, hw i 1, hw j 1]
    generalize hc1 : c i = a at hne ⊢
    generalize hc2 : c j = b at hne ⊢
    fin_cases a <;> fin_cases b <;> simp_all
  · rintro ⟨hval, hedge⟩
    have hex : ∀ i : Fin n, ∃ a : Fin 3,
        ∀ j : Fin 2, w i j = (if j.val = 0 then decide (a.val = 1) else decide (a.val = 2)) :=
      fun i => (validCode_iff w i).mp (hval i)
    let c : Fin n → Fin 3 := fun i => (hex i).choose
    have hc : ∀ i j, w i j = (if j.val = 0 then decide ((c i).val = 1) else decide ((c i).val = 2)) :=
      fun i => (hex i).choose_spec
    refine ⟨c, ?_, hc⟩
    intro e heG u hu v hv huv hceq
    have heE := hGE heG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heE
    have he_eq : e = {u, v} := by
      have hsub : ({u, v} : Finset (Fin n)) ⊆ e := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hcard : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hdiff : (w u 0 != w v 0 || w u 1 != w v 1) = true := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact hedge u v hlt (he_eq ▸ heG)
      · have he_eq2 : e = {v, u} := by rw [he_eq, Finset.pair_comm]
        have hd := hedge v u hgt (he_eq2 ▸ heG)
        cases h0u : w u 0 <;> cases h0v : w v 0 <;> cases h1u : w u 1 <;> cases h1v : w v 1 <;>
          simp_all
    rw [hc u 0, hc v 0, hc u 1, hc v 1, hceq] at hdiff
    simp at hdiff

lemma pair_eq_pair_ordered {α : Type*} [LinearOrder α] {a b c d : α}
    (h1 : a < b) (h2 : c < d) (heq : ({a, b} : Finset α) = {c, d}) : a = c ∧ b = d := by
  have ha : a ∈ ({c, d} : Finset α) := heq ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset α) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd h1 (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exfalso; exact lt_asymm h1 h2
  · exact absurd h1 (lt_irrefl _)

def buildEdgeCheck {n m : ℕ} (phase : Finset (Fin n) → Bool)
    (edgeIdxOf : ∀ i j : Fin n, i < j → Fin m)
    (i j : Fin n) (hij : i < j) (gs : List AGate) (prevOpt : Option ℕ) :
    List AGate × ℕ :=
  let h := m + 2 * n
  let pos := cellPtNat i.val j.val
  let sgn : Finset Cell := {pos}
  let w_i0 := m + 2 * i.val
  let w_i1 := m + 2 * i.val + 1
  let w_j0 := m + 2 * j.val
  let w_j1 := m + 2 * j.val + 1
  let e_wire := (edgeIdxOf i j hij).val
  let ph := phase {i, j}
  let g0 : AGate := ⟨⟨fun a b => a != b, w_i0, w_j0⟩, pos, sgn⟩
  let u0 := h + gs.length
  let g1 : AGate := ⟨⟨fun a b => a != b, w_i1, w_j1⟩, pos, sgn⟩
  let u1 := h + gs.length + 1
  let g2 : AGate := ⟨⟨fun a b => a || b, u0, u1⟩, pos, sgn⟩
  let u2 := h + gs.length + 2
  let outNet : Finset Cell := {pos, cellPtNat i.val (j.val - 1)}
  match prevOpt with
  | none =>
    let g3 : AGate := ⟨⟨fun eRaw diff => !(eRaw != ph) || diff, e_wire, u2⟩, pos, outNet⟩
    (gs ++ [g0, g1, g2, g3], h + gs.length + 3)
  | some prev =>
    let g3 : AGate := ⟨⟨fun eRaw diff => !(eRaw != ph) || diff, e_wire, u2⟩, pos, sgn⟩
    let u3 := h + gs.length + 3
    let g4 : AGate := ⟨⟨fun a b => a && b, prev, u3⟩, pos, outNet⟩
    (gs ++ [g0, g1, g2, g3, g4], h + gs.length + 4)

lemma buildEdgeCheck_spec {n m : ℕ}
    (phase : Finset (Fin n) → Bool)
    (inPlace : ℕ → Cell) (inNet : ℕ → Finset Cell)
    (hin_w : ∀ (a : Fin n) (b : Fin 2),
      inPlace (m + 2 * a.val + b.val) = cellPtNat a.val a.val ∧
      inNet (m + 2 * a.val + b.val) = lNet n a.val)
    (edgeIdxOf : ∀ i j : Fin n, i < j → Fin m)
    (hedge_in : ∀ (i j : Fin n) (hij : i < j),
      inPlace (edgeIdxOf i j hij).val = cellPtNat i.val j.val ∧
      inNet (edgeIdxOf i j hij).val = {cellPtNat i.val j.val})
    (i j : Fin n) (hij : i < j)
    (gs : List AGate) (hv : ValidLayout n (m + 2 * n) inPlace inNet gs)
    (prevOpt : Option ℕ)
    (hprev : ∀ prev, prevOpt = some prev →
      prev < m + 2 * n + gs.length ∧
      cellPtNat i.val j.val ∈ netOf (m + 2 * n) inNet gs prev ∧
      NetReach (netOf (m + 2 * n) inNet gs prev)
        (placeOf (m + 2 * n) inPlace gs prev) (cellPtNat i.val j.val)) :
    let res := buildEdgeCheck phase edgeIdxOf i j hij gs prevOpt
    (∃ ext : List AGate, res.1 = gs ++ ext ∧ ext.length ≤ 5 ∧
      (∀ x : Cell, ext.countP (fun ag => decide (x ∈ ag.gnet)) =
        (if x = cellPtNat i.val j.val then edgeCheckGateCount prevOpt else 0) +
        (if x = cellPtNat i.val (j.val - 1) then 1 else 0))) ∧
    ValidLayout n (m + 2 * n) inPlace inNet res.1 ∧
    res.2 < m + 2 * n + res.1.length ∧
    placeOf (m + 2 * n) inPlace res.1 res.2 = cellPtNat i.val j.val ∧
    netOf (m + 2 * n) inNet res.1 res.2 = {cellPtNat i.val j.val, cellPtNat i.val (j.val - 1)} ∧
    (∀ (inp : List Bool), inp.length = m + 2 * n →
      ((BinaryCircuit.mk (res.1.map AGate.gate) 0).wires inp).getD res.2 false =
      (prevWireVal gs inp prevOpt &&
       (!(inp.getD (edgeIdxOf i j hij).val false != phase {i, j}) ||
        ((inp.getD (m + 2 * i.val) false != inp.getD (m + 2 * j.val) false) ||
         (inp.getD (m + 2 * i.val + 1) false != inp.getD (m + 2 * j.val + 1) false))))) := by
  let h := m + 2 * n
  have hpos_U : cellPtNat i.val j.val ∈ gridU n := cellPtNat_mem_gridU i.2 j.2
  have hleft_U : cellPtNat i.val (j.val - 1) ∈ gridU n := cellPtNat_mem_gridU i.2 (by omega)
  have hne_cell : cellPtNat i.val j.val ≠ cellPtNat i.val (j.val - 1) := by
    intro heq
    have := (cellPtNat_inj heq).2
    have : i.val < j.val := hij
    omega
  have hsgn_sub : ({cellPtNat i.val j.val} : Finset Cell) ⊆ gridU n := by
    intro x hx; rw [Finset.mem_singleton] at hx; exact hx ▸ hpos_U
  have hout_sub : ({cellPtNat i.val j.val, cellPtNat i.val (j.val - 1)} : Finset Cell) ⊆ gridU n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hpos_U
    · exact hleft_U
  have hwi0_lt : m + 2 * i.val < h := by omega
  have hwi1_lt : m + 2 * i.val + 1 < h := by omega
  have hwj0_lt : m + 2 * j.val < h := by omega
  have hwj1_lt : m + 2 * j.val + 1 < h := by omega
  have he_lt : (edgeIdxOf i j hij).val < h := by have := (edgeIdxOf i j hij).2; omega
  have hnet_i0 : netOf h inNet gs (m + 2 * i.val) = lNet n i.val := by
    unfold netOf; rw [if_pos hwi0_lt]; simpa using (hin_w i 0).2
  have hpl_i0 : placeOf h inPlace gs (m + 2 * i.val) = cellPtNat i.val i.val := by
    unfold placeOf; rw [if_pos hwi0_lt]; simpa using (hin_w i 0).1
  have hnet_i1 : netOf h inNet gs (m + 2 * i.val + 1) = lNet n i.val := by
    unfold netOf; rw [if_pos hwi1_lt]; simpa using (hin_w i 1).2
  have hpl_i1 : placeOf h inPlace gs (m + 2 * i.val + 1) = cellPtNat i.val i.val := by
    unfold placeOf; rw [if_pos hwi1_lt]; simpa using (hin_w i 1).1
  have hnet_j0 : netOf h inNet gs (m + 2 * j.val) = lNet n j.val := by
    unfold netOf; rw [if_pos hwj0_lt]; simpa using (hin_w j 0).2
  have hpl_j0 : placeOf h inPlace gs (m + 2 * j.val) = cellPtNat j.val j.val := by
    unfold placeOf; rw [if_pos hwj0_lt]; simpa using (hin_w j 0).1
  have hnet_j1 : netOf h inNet gs (m + 2 * j.val + 1) = lNet n j.val := by
    unfold netOf; rw [if_pos hwj1_lt]; simpa using (hin_w j 1).2
  have hpl_j1 : placeOf h inPlace gs (m + 2 * j.val + 1) = cellPtNat j.val j.val := by
    unfold placeOf; rw [if_pos hwj1_lt]; simpa using (hin_w j 1).1
  have hnet_e : netOf h inNet gs (edgeIdxOf i j hij).val = {cellPtNat i.val j.val} := by
    unfold netOf; rw [if_pos he_lt]; exact (hedge_in i j hij).2
  have hpl_e : placeOf h inPlace gs (edgeIdxOf i j hij).val = cellPtNat i.val j.val := by
    unfold placeOf; rw [if_pos he_lt]; exact (hedge_in i j hij).1
  have hmem_li : cellPtNat i.val j.val ∈ lNet n i.val :=
    (mem_lNet_iff i.2 i.val j.val).mpr (Or.inl ⟨rfl, le_of_lt hij, j.2⟩)
  have hmem_lj : cellPtNat i.val j.val ∈ lNet n j.val :=
    (mem_lNet_iff j.2 i.val j.val).mpr (Or.inr ⟨rfl, le_of_lt hij⟩)
  have hreach_li : NetReach (lNet n i.val) (cellPtNat i.val i.val) (cellPtNat i.val j.val) :=
    lNet_reach_row i.2 (le_of_lt hij) j.2
  have hreach_lj : NetReach (lNet n j.val) (cellPtNat j.val j.val) (cellPtNat i.val j.val) :=
    lNet_reach_col j.2 (le_of_lt hij)
  let pos := cellPtNat i.val j.val
  let sgn : Finset Cell := {pos}
  let outNet : Finset Cell := {pos, cellPtNat i.val (j.val - 1)}
  let g0 : AGate := ⟨⟨fun a b => a != b, m + 2 * i.val, m + 2 * j.val⟩, pos, sgn⟩
  let g1 : AGate := ⟨⟨fun a b => a != b, m + 2 * i.val + 1, m + 2 * j.val + 1⟩, pos, sgn⟩
  let g2 : AGate := ⟨⟨fun a b => a || b, h + gs.length, h + gs.length + 1⟩, pos, sgn⟩
  have hv0 : ValidLayout n h inPlace inNet (gs ++ [g0]) := by
    refine validLayout_push hv g0 hsgn_sub (Finset.mem_singleton_self _)
      (by dsimp only [g0]; omega) (by rw [hnet_i0]; exact hmem_li) (by rw [hnet_i0, hpl_i0]; exact hreach_li)
      (by dsimp only [g0]; omega) (by rw [hnet_j0]; exact hmem_lj) (by rw [hnet_j0, hpl_j0]; exact hreach_lj)
  have hv1 : ValidLayout n h inPlace inNet (gs ++ [g0] ++ [g1]) := by
    refine validLayout_push hv0 g1 hsgn_sub (Finset.mem_singleton_self _)
      (by dsimp only [g1]; simp; omega)
      (by dsimp only [g1]; rw [netOf_prefix h inNet gs [g0] _ (by omega), hnet_i1]; exact hmem_li)
      (by dsimp only [g1]; rw [netOf_prefix h inNet gs [g0] _ (by omega), placeOf_prefix h inPlace gs [g0] _ (by omega), hnet_i1, hpl_i1]; exact hreach_li)
      (by dsimp only [g1]; simp; omega)
      (by dsimp only [g1]; rw [netOf_prefix h inNet gs [g0] _ (by omega), hnet_j1]; exact hmem_lj)
      (by dsimp only [g1]; rw [netOf_prefix h inNet gs [g0] _ (by omega), placeOf_prefix h inPlace gs [g0] _ (by omega), hnet_j1, hpl_j1]; exact hreach_lj)
  have hpl_u0 : placeOf h inPlace (gs ++ [g0] ++ [g1]) (h + gs.length) = pos := by
    rw [placeOf_prefix h inPlace (gs ++ [g0]) [g1] _ (by simp), placeOf_last]
  have hnet_u0 : netOf h inNet (gs ++ [g0] ++ [g1]) (h + gs.length) = sgn := by
    rw [netOf_prefix h inNet (gs ++ [g0]) [g1] _ (by simp), netOf_last]
  have hpl_u1 : placeOf h inPlace (gs ++ [g0] ++ [g1]) (h + gs.length + 1) = pos := by
    have : h + gs.length + 1 = h + (gs ++ [g0]).length := by simp only [List.length_append, List.length_singleton]; omega
    rw [this, placeOf_last]
  have hnet_u1 : netOf h inNet (gs ++ [g0] ++ [g1]) (h + gs.length + 1) = sgn := by
    have : h + gs.length + 1 = h + (gs ++ [g0]).length := by simp only [List.length_append, List.length_singleton]; omega
    rw [this, netOf_last]
  have hv2 : ValidLayout n h inPlace inNet (gs ++ [g0] ++ [g1] ++ [g2]) := by
    refine validLayout_push hv1 g2 hsgn_sub (Finset.mem_singleton_self _)
      (by dsimp only [g2]; simp only [List.length_append, List.length_singleton]; omega) (by rw [hnet_u0]; exact Finset.mem_singleton_self _)
      (by rw [hpl_u0]; exact netReach_refl _ _)
      (by dsimp only [g2]; simp only [List.length_append, List.length_singleton]; omega) (by rw [hnet_u1]; exact Finset.mem_singleton_self _)
      (by rw [hpl_u1]; exact netReach_refl _ _)
  have hpl_u2 : placeOf h inPlace (gs ++ [g0] ++ [g1] ++ [g2]) (h + gs.length + 2) = pos := by
    have : h + gs.length + 2 = h + (gs ++ [g0] ++ [g1]).length := by simp only [List.length_append, List.length_singleton]; omega
    rw [this, placeOf_last]
  have hnet_u2 : netOf h inNet (gs ++ [g0] ++ [g1] ++ [g2]) (h + gs.length + 2) = sgn := by
    have : h + gs.length + 2 = h + (gs ++ [g0] ++ [g1]).length := by simp only [List.length_append, List.length_singleton]; omega
    rw [this, netOf_last]
  have hnet_e2 : netOf h inNet (gs ++ [g0] ++ [g1] ++ [g2]) (edgeIdxOf i j hij).val = sgn := by
    have h1 : gs ++ [g0] ++ [g1] ++ [g2] = gs ++ [g0, g1, g2] := by simp
    rw [h1, netOf_prefix h inNet gs [g0, g1, g2] _ (by omega), hnet_e]
  have hpl_e2 : placeOf h inPlace (gs ++ [g0] ++ [g1] ++ [g2]) (edgeIdxOf i j hij).val = pos := by
    have h1 : gs ++ [g0] ++ [g1] ++ [g2] = gs ++ [g0, g1, g2] := by simp
    rw [h1, placeOf_prefix h inPlace gs [g0, g1, g2] _ (by omega), hpl_e]
  cases prevOpt with
  | none =>
    let g3 : AGate := ⟨⟨fun eRaw diff => !(eRaw != phase {i, j}) || diff, (edgeIdxOf i j hij).val, h + gs.length + 2⟩, pos, outNet⟩
    have hres_eq : buildEdgeCheck phase edgeIdxOf i j hij gs none = (gs ++ [g0, g1, g2, g3], h + gs.length + 3) := rfl
    have hlist_eq : gs ++ [g0, g1, g2, g3] = gs ++ [g0] ++ [g1] ++ [g2] ++ [g3] := by simp
    have hv3 : ValidLayout n h inPlace inNet (gs ++ [g0, g1, g2, g3]) := by
      rw [hlist_eq]
      refine validLayout_push hv2 g3 hout_sub (Finset.mem_insert_self _ _)
        (by dsimp only [g3]; simp only [List.length_append, List.length_singleton]; omega) (by rw [hnet_e2]; exact Finset.mem_singleton_self _)
        (by rw [hpl_e2]; exact netReach_refl _ _)
        (by dsimp only [g3]; simp only [List.length_append, List.length_singleton]; omega) (by rw [hnet_u2]; exact Finset.mem_singleton_self _)
        (by rw [hpl_u2]; exact netReach_refl _ _)
    refine ⟨⟨[g0, g1, g2, g3], rfl, by simp, ?_⟩, hv3, by simp only [hres_eq, List.length_append, List.length_cons, List.length_nil]; omega, ?_, ?_, ?_⟩
    · intro x
      by_cases hx1 : x = pos
      · subst hx1
        simp [g0, g1, g2, g3, sgn, outNet, pos, edgeCheckGateCount, hne_cell]
      · by_cases hx2 : x = cellPtNat i.val (j.val - 1)
        · subst hx2
          simp [g0, g1, g2, g3, sgn, outNet, pos, edgeCheckGateCount, hne_cell.symm]
        · simp [g0, g1, g2, g3, sgn, outNet, pos, edgeCheckGateCount, hx1, hx2]
    · simp only [hres_eq]
      rw [hlist_eq]
      have : h + gs.length + 3 = h + (gs ++ [g0] ++ [g1] ++ [g2]).length := by simp only [List.length_append, List.length_singleton]; omega
      rw [this, placeOf_last]
    · simp only [hres_eq]
      rw [hlist_eq]
      have : h + gs.length + 3 = h + (gs ++ [g0] ++ [g1] ++ [g2]).length := by simp only [List.length_append, List.length_singleton]; omega
      rw [this, netOf_last]
    · intro inp hinp
      simp only [hres_eq, prevWireVal, Bool.true_and]
      have hmap : (gs ++ [g0, g1, g2, g3]).map AGate.gate =
          gs.map AGate.gate ++ [g0.gate] ++ [g1.gate] ++ [g2.gate] ++ [g3.gate] := by simp
      rw [hmap]
      have hl3 : h + gs.length + 3 = inp.length + (gs.map AGate.gate ++ [g0.gate] ++ [g1.gate] ++ [g2.gate]).length := by
        simp only [List.length_append, List.length_map, List.length_singleton, hinp, h]; omega
      rw [hl3, wires_getD_push]
      have he_val : ((BinaryCircuit.mk (gs.map AGate.gate ++ [g0.gate] ++ [g1.gate] ++ [g2.gate]) 0).wires inp).getD (edgeIdxOf i j hij).val false =
          inp.getD (edgeIdxOf i j hij).val false := by
        simpa [BinaryCircuit.wires] using
          wires_getD_prefix [] (gs.map AGate.gate ++ [g0.gate] ++ [g1.gate] ++ [g2.gate]) inp (edgeIdxOf i j hij).val
            (by simp only [List.length_nil, add_zero, hinp, h]; exact he_lt)
      have hu2_val : ((BinaryCircuit.mk (gs.map AGate.gate ++ [g0.gate] ++ [g1.gate] ++ [g2.gate]) 0).wires inp).getD (h + gs.length + 2) false =
          ((inp.getD (m + 2 * i.val) false != inp.getD (m + 2 * j.val) false) ||
           (inp.getD (m + 2 * i.val + 1) false != inp.getD (m + 2 * j.val + 1) false)) := by
        have hl2 : h + gs.length + 2 = inp.length + (gs.map AGate.gate ++ [g0.gate] ++ [g1.gate]).length := by
          simp only [List.length_append, List.length_map, List.length_singleton, hinp, h]; omega
        rw [hl2, wires_getD_push]
        have hu0_v : ((BinaryCircuit.mk (gs.map AGate.gate ++ [g0.gate] ++ [g1.gate]) 0).wires inp).getD (h + gs.length) false =
            (inp.getD (m + 2 * i.val) false != inp.getD (m + 2 * j.val) false) := by
          rw [wires_getD_prefix (gs.map AGate.gate ++ [g0.gate]) [g1.gate] inp (h + gs.length)
            (by simp only [List.length_append, List.length_map, List.length_singleton, hinp, h]; omega)]
          have hl0 : h + gs.length = inp.length + (gs.map AGate.gate).length := by
            simp only [List.length_map, hinp, h]
          rw [hl0, wires_getD_push]
          have hwi0 : ((BinaryCircuit.mk (gs.map AGate.gate) 0).wires inp).getD (m + 2 * i.val) false = inp.getD (m + 2 * i.val) false := by
            simpa [BinaryCircuit.wires] using wires_getD_prefix [] (gs.map AGate.gate) inp (m + 2 * i.val)
              (by simp only [List.length_nil, add_zero, hinp, h]; exact hwi0_lt)
          have hwj0 : ((BinaryCircuit.mk (gs.map AGate.gate) 0).wires inp).getD (m + 2 * j.val) false = inp.getD (m + 2 * j.val) false := by
            simpa [BinaryCircuit.wires] using wires_getD_prefix [] (gs.map AGate.gate) inp (m + 2 * j.val)
              (by simp only [List.length_nil, add_zero, hinp, h]; exact hwj0_lt)
          dsimp only [g0]; rw [hwi0, hwj0]
        have hu1_v : ((BinaryCircuit.mk (gs.map AGate.gate ++ [g0.gate] ++ [g1.gate]) 0).wires inp).getD (h + gs.length + 1) false =
            (inp.getD (m + 2 * i.val + 1) false != inp.getD (m + 2 * j.val + 1) false) := by
          have hl1 : h + gs.length + 1 = inp.length + (gs.map AGate.gate ++ [g0.gate]).length := by
            simp only [List.length_append, List.length_map, List.length_singleton, hinp, h]; omega
          rw [hl1, wires_getD_push]
          have hwi1 : ((BinaryCircuit.mk (gs.map AGate.gate ++ [g0.gate]) 0).wires inp).getD (m + 2 * i.val + 1) false = inp.getD (m + 2 * i.val + 1) false := by
            simpa [BinaryCircuit.wires] using wires_getD_prefix [] (gs.map AGate.gate ++ [g0.gate]) inp (m + 2 * i.val + 1)
              (by simp only [List.length_nil, add_zero, hinp, h]; exact hwi1_lt)
          have hwj1 : ((BinaryCircuit.mk (gs.map AGate.gate ++ [g0.gate]) 0).wires inp).getD (m + 2 * j.val + 1) false = inp.getD (m + 2 * j.val + 1) false := by
            simpa [BinaryCircuit.wires] using wires_getD_prefix [] (gs.map AGate.gate ++ [g0.gate]) inp (m + 2 * j.val + 1)
              (by simp only [List.length_nil, add_zero, hinp, h]; exact hwj1_lt)
          dsimp only [g1]; rw [hwi1, hwj1]
        dsimp only [g2]; rw [hu0_v, hu1_v]
      dsimp only [g3]; rw [he_val, hu2_val]
  | some prev =>
    rcases hprev prev rfl with ⟨hp_lt, hp_mem, hp_reach⟩
    let g3 : AGate := ⟨⟨fun eRaw diff => !(eRaw != phase {i, j}) || diff, (edgeIdxOf i j hij).val, h + gs.length + 2⟩, pos, sgn⟩
    let g4 : AGate := ⟨⟨fun a b => a && b, prev, h + gs.length + 3⟩, pos, outNet⟩
    have hres_eq : buildEdgeCheck phase edgeIdxOf i j hij gs (some prev) = (gs ++ [g0, g1, g2, g3, g4], h + gs.length + 4) := rfl
    have hlist_eq : gs ++ [g0, g1, g2, g3, g4] = gs ++ [g0] ++ [g1] ++ [g2] ++ [g3] ++ [g4] := by simp
    have hv3 : ValidLayout n h inPlace inNet (gs ++ [g0] ++ [g1] ++ [g2] ++ [g3]) := by
      refine validLayout_push hv2 g3 hsgn_sub (Finset.mem_singleton_self _)
        (by dsimp only [g3]; simp only [List.length_append, List.length_singleton]; omega) (by rw [hnet_e2]; exact Finset.mem_singleton_self _)
        (by rw [hpl_e2]; exact netReach_refl _ _)
        (by dsimp only [g3]; simp only [List.length_append, List.length_singleton]; omega) (by rw [hnet_u2]; exact Finset.mem_singleton_self _)
        (by rw [hpl_u2]; exact netReach_refl _ _)
    have hpl_u3 : placeOf h inPlace (gs ++ [g0] ++ [g1] ++ [g2] ++ [g3]) (h + gs.length + 3) = pos := by
      have : h + gs.length + 3 = h + (gs ++ [g0] ++ [g1] ++ [g2]).length := by simp only [List.length_append, List.length_singleton]; omega
      rw [this, placeOf_last]
    have hnet_u3 : netOf h inNet (gs ++ [g0] ++ [g1] ++ [g2] ++ [g3]) (h + gs.length + 3) = sgn := by
      have : h + gs.length + 3 = h + (gs ++ [g0] ++ [g1] ++ [g2]).length := by simp only [List.length_append, List.length_singleton]; omega
      rw [this, netOf_last]
    have hnet_p : netOf h inNet (gs ++ [g0] ++ [g1] ++ [g2] ++ [g3]) prev = netOf h inNet gs prev := by
      have h1 : gs ++ [g0] ++ [g1] ++ [g2] ++ [g3] = gs ++ [g0, g1, g2, g3] := by simp
      rw [h1, netOf_prefix h inNet gs [g0, g1, g2, g3] prev hp_lt]
    have hpl_p : placeOf h inPlace (gs ++ [g0] ++ [g1] ++ [g2] ++ [g3]) prev = placeOf h inPlace gs prev := by
      have h1 : gs ++ [g0] ++ [g1] ++ [g2] ++ [g3] = gs ++ [g0, g1, g2, g3] := by simp
      rw [h1, placeOf_prefix h inPlace gs [g0, g1, g2, g3] prev hp_lt]
    have hv4 : ValidLayout n h inPlace inNet (gs ++ [g0, g1, g2, g3, g4]) := by
      rw [hlist_eq]
      refine validLayout_push hv3 g4 hout_sub (Finset.mem_insert_self _ _)
        (by dsimp only [g4]; simp only [List.length_append, List.length_singleton]; omega) (by rw [hnet_p]; exact hp_mem) (by rw [hnet_p, hpl_p]; exact hp_reach)
        (by dsimp only [g4]; simp only [List.length_append, List.length_singleton]; omega) (by rw [hnet_u3]; exact Finset.mem_singleton_self _)
        (by rw [hpl_u3]; exact netReach_refl _ _)
    refine ⟨⟨[g0, g1, g2, g3, g4], rfl, by simp, ?_⟩, hv4, by simp only [hres_eq, List.length_append, List.length_cons, List.length_nil]; omega, ?_, ?_, ?_⟩
    · intro x
      by_cases hx1 : x = pos
      · subst hx1
        simp [g0, g1, g2, g3, g4, sgn, outNet, pos, edgeCheckGateCount, hne_cell]
      · by_cases hx2 : x = cellPtNat i.val (j.val - 1)
        · subst hx2
          simp [g0, g1, g2, g3, g4, sgn, outNet, pos, edgeCheckGateCount, hne_cell.symm]
        · simp [g0, g1, g2, g3, g4, sgn, outNet, pos, edgeCheckGateCount, hx1, hx2]
    · simp only [hres_eq]
      rw [hlist_eq]
      have : h + gs.length + 4 = h + (gs ++ [g0] ++ [g1] ++ [g2] ++ [g3]).length := by simp only [List.length_append, List.length_singleton]; omega
      rw [this, placeOf_last]
    · simp only [hres_eq]
      rw [hlist_eq]
      have : h + gs.length + 4 = h + (gs ++ [g0] ++ [g1] ++ [g2] ++ [g3]).length := by simp only [List.length_append, List.length_singleton]; omega
      rw [this, netOf_last]
    · intro inp hinp
      simp only [hres_eq, prevWireVal]
      have hmap : (gs ++ [g0, g1, g2, g3, g4]).map AGate.gate =
          gs.map AGate.gate ++ [g0.gate] ++ [g1.gate] ++ [g2.gate] ++ [g3.gate] ++ [g4.gate] := by simp
      rw [hmap]
      have hl4 : h + gs.length + 4 = inp.length + (gs.map AGate.gate ++ [g0.gate] ++ [g1.gate] ++ [g2.gate] ++ [g3.gate]).length := by
        simp only [List.length_append, List.length_map, List.length_singleton, hinp, h]; omega
      rw [hl4, wires_getD_push]
      have hprev_v : ((BinaryCircuit.mk (gs.map AGate.gate ++ [g0.gate] ++ [g1.gate] ++ [g2.gate] ++ [g3.gate]) 0).wires inp).getD prev false =
          ((BinaryCircuit.mk (gs.map AGate.gate) 0).wires inp).getD prev false := by
        have h1 : gs.map AGate.gate ++ [g0.gate] ++ [g1.gate] ++ [g2.gate] ++ [g3.gate] =
            gs.map AGate.gate ++ [g0.gate, g1.gate, g2.gate, g3.gate] := by simp
        rw [h1]
        exact wires_getD_prefix (gs.map AGate.gate) [g0.gate, g1.gate, g2.gate, g3.gate] inp prev
          (by simp only [List.length_map, hinp, h]; exact hp_lt)
      have hu3_v : ((BinaryCircuit.mk (gs.map AGate.gate ++ [g0.gate] ++ [g1.gate] ++ [g2.gate] ++ [g3.gate]) 0).wires inp).getD (h + gs.length + 3) false =
          (!(inp.getD (edgeIdxOf i j hij).val false != phase {i, j}) ||
            ((inp.getD (m + 2 * i.val) false != inp.getD (m + 2 * j.val) false) ||
             (inp.getD (m + 2 * i.val + 1) false != inp.getD (m + 2 * j.val + 1) false))) := by
        have hl3 : h + gs.length + 3 = inp.length + (gs.map AGate.gate ++ [g0.gate] ++ [g1.gate] ++ [g2.gate]).length := by
          simp only [List.length_append, List.length_map, List.length_singleton, hinp, h]; omega
        rw [hl3, wires_getD_push]
        have he_val : ((BinaryCircuit.mk (gs.map AGate.gate ++ [g0.gate] ++ [g1.gate] ++ [g2.gate]) 0).wires inp).getD (edgeIdxOf i j hij).val false =
            inp.getD (edgeIdxOf i j hij).val false := by
          simpa [BinaryCircuit.wires] using
            wires_getD_prefix [] (gs.map AGate.gate ++ [g0.gate] ++ [g1.gate] ++ [g2.gate]) inp (edgeIdxOf i j hij).val
              (by simp only [List.length_nil, add_zero, hinp, h]; exact he_lt)
        have hu2_val : ((BinaryCircuit.mk (gs.map AGate.gate ++ [g0.gate] ++ [g1.gate] ++ [g2.gate]) 0).wires inp).getD (h + gs.length + 2) false =
            ((inp.getD (m + 2 * i.val) false != inp.getD (m + 2 * j.val) false) ||
             (inp.getD (m + 2 * i.val + 1) false != inp.getD (m + 2 * j.val + 1) false)) := by
          have hl2 : h + gs.length + 2 = inp.length + (gs.map AGate.gate ++ [g0.gate] ++ [g1.gate]).length := by
            simp only [List.length_append, List.length_map, List.length_singleton, hinp, h]; omega
          rw [hl2, wires_getD_push]
          have hu0_v : ((BinaryCircuit.mk (gs.map AGate.gate ++ [g0.gate] ++ [g1.gate]) 0).wires inp).getD (h + gs.length) false =
              (inp.getD (m + 2 * i.val) false != inp.getD (m + 2 * j.val) false) := by
            rw [wires_getD_prefix (gs.map AGate.gate ++ [g0.gate]) [g1.gate] inp (h + gs.length)
              (by simp only [List.length_append, List.length_map, List.length_singleton, hinp, h]; omega)]
            have hl0 : h + gs.length = inp.length + (gs.map AGate.gate).length := by
              simp only [List.length_map, hinp, h]
            rw [hl0, wires_getD_push]
            have hwi0 : ((BinaryCircuit.mk (gs.map AGate.gate) 0).wires inp).getD (m + 2 * i.val) false = inp.getD (m + 2 * i.val) false := by
              simpa [BinaryCircuit.wires] using wires_getD_prefix [] (gs.map AGate.gate) inp (m + 2 * i.val)
                (by simp only [List.length_nil, add_zero, hinp, h]; exact hwi0_lt)
            have hwj0 : ((BinaryCircuit.mk (gs.map AGate.gate) 0).wires inp).getD (m + 2 * j.val) false = inp.getD (m + 2 * j.val) false := by
              simpa [BinaryCircuit.wires] using wires_getD_prefix [] (gs.map AGate.gate) inp (m + 2 * j.val)
                (by simp only [List.length_nil, add_zero, hinp, h]; exact hwj0_lt)
            dsimp only [g0]; rw [hwi0, hwj0]
          have hu1_v : ((BinaryCircuit.mk (gs.map AGate.gate ++ [g0.gate] ++ [g1.gate]) 0).wires inp).getD (h + gs.length + 1) false =
              (inp.getD (m + 2 * i.val + 1) false != inp.getD (m + 2 * j.val + 1) false) := by
            have hl1 : h + gs.length + 1 = inp.length + (gs.map AGate.gate ++ [g0.gate]).length := by
              simp only [List.length_append, List.length_map, List.length_singleton, hinp, h]; omega
            rw [hl1, wires_getD_push]
            have hwi1 : ((BinaryCircuit.mk (gs.map AGate.gate ++ [g0.gate]) 0).wires inp).getD (m + 2 * i.val + 1) false = inp.getD (m + 2 * i.val + 1) false := by
              simpa [BinaryCircuit.wires] using wires_getD_prefix [] (gs.map AGate.gate ++ [g0.gate]) inp (m + 2 * i.val + 1)
                (by simp only [List.length_nil, add_zero, hinp, h]; exact hwi1_lt)
            have hwj1 : ((BinaryCircuit.mk (gs.map AGate.gate ++ [g0.gate]) 0).wires inp).getD (m + 2 * j.val + 1) false = inp.getD (m + 2 * j.val + 1) false := by
              simpa [BinaryCircuit.wires] using wires_getD_prefix [] (gs.map AGate.gate ++ [g0.gate]) inp (m + 2 * j.val + 1)
                (by simp only [List.length_nil, add_zero, hinp, h]; exact hwj1_lt)
            dsimp only [g1]; rw [hwi1, hwj1]
          dsimp only [g2]; rw [hu0_v, hu1_v]
        dsimp only [g3]; rw [he_val, hu2_val]
      dsimp only [g4]; rw [hprev_v, hu3_v]

def buildRowEdges {n m : ℕ} (phase : Finset (Fin n) → Bool)
    (edgeIdxOf : ∀ i j : Fin n, i < j → Fin m)
    (i : Fin n) (gs : List AGate) :
    ∀ k : ℕ, k ≤ n - 1 - i.val → List AGate × Option ℕ
  | 0, _ => (gs, none)
  | k + 1, hk =>
    let prev := buildRowEdges phase edgeIdxOf i gs k (by omega)
    let j : Fin n := ⟨n - 1 - k, by omega⟩
    have hij : i < j := by show i.val < j.val; simp [j]; omega
    let step := buildEdgeCheck phase edgeIdxOf i j hij prev.1 prev.2
    (step.1, some step.2)

lemma buildRowEdges_spec {n m : ℕ}
    (phase : Finset (Fin n) → Bool)
    (inPlace : ℕ → Cell) (inNet : ℕ → Finset Cell)
    (hin_w : ∀ (a : Fin n) (b : Fin 2),
      inPlace (m + 2 * a.val + b.val) = cellPtNat a.val a.val ∧
      inNet (m + 2 * a.val + b.val) = lNet n a.val)
    (edgeIdxOf : ∀ i j : Fin n, i < j → Fin m)
    (hedge_in : ∀ (i j : Fin n) (hij : i < j),
      inPlace (edgeIdxOf i j hij).val = cellPtNat i.val j.val ∧
      inNet (edgeIdxOf i j hij).val = {cellPtNat i.val j.val})
    (i : Fin n) (gs : List AGate) (hv : ValidLayout n (m + 2 * n) inPlace inNet gs) :
    ∀ (k : ℕ) (hk : k ≤ n - 1 - i.val),
      let res := buildRowEdges phase edgeIdxOf i gs k hk
      (∃ ext : List AGate, res.1 = gs ++ ext ∧ ext.length ≤ 5 * k ∧
        (∀ x : Cell, ext.countP (fun ag => decide (x ∈ ag.gnet)) ≤
          if ∃ c ∈ Finset.Ico (n - k) n, x = cellPtNat i.val c then 6
          else if 0 < k ∧ x = cellPtNat i.val (n - 1 - k) then 1 else 0)) ∧
      ValidLayout n (m + 2 * n) inPlace inNet res.1 ∧
      (k = 0 → res.2 = none) ∧
      (∀ (hkpos : 0 < k), ∃ u : ℕ, res.2 = some u ∧ u < m + 2 * n + res.1.length ∧
        placeOf (m + 2 * n) inPlace res.1 u = cellPtNat i.val (n - k) ∧
        netOf (m + 2 * n) inNet res.1 u = {cellPtNat i.val (n - k), cellPtNat i.val (n - k - 1)} ∧
        ∀ (inp : List Bool), inp.length = m + 2 * n →
          (((BinaryCircuit.mk (res.1.map AGate.gate) 0).wires inp).getD u false = true ↔
            ∀ (j : Fin n) (hij : i < j), n - k ≤ j.val →
              (!(inp.getD (edgeIdxOf i j hij).val false != phase {i, j}) ||
               ((inp.getD (m + 2 * i.val) false != inp.getD (m + 2 * j.val) false) ||
                (inp.getD (m + 2 * i.val + 1) false != inp.getD (m + 2 * j.val + 1) false))) = true)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨⟨[], by simp [buildRowEdges], by simp, fun x => by simp⟩, hv, fun _ => rfl, fun h => by omega⟩
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨⟨ext₁, hext₁, hlen₁, hcnt₁⟩, hv₁, hnone₁, hsome₁⟩
    let j : Fin n := ⟨n - 1 - k, by omega⟩
    have hij : i < j := sub_lt_helper hk
    have hprev_cond : ∀ prev, (buildRowEdges phase edgeIdxOf i gs k (by omega)).2 = some prev →
        prev < m + 2 * n + (buildRowEdges phase edgeIdxOf i gs k (by omega)).1.length ∧
        cellPtNat i.val j.val ∈ netOf (m + 2 * n) inNet (buildRowEdges phase edgeIdxOf i gs k (by omega)).1 prev ∧
        NetReach (netOf (m + 2 * n) inNet (buildRowEdges phase edgeIdxOf i gs k (by omega)).1 prev)
          (placeOf (m + 2 * n) inPlace (buildRowEdges phase edgeIdxOf i gs k (by omega)).1 prev)
          (cellPtNat i.val j.val) := by
      intro prev hpeq
      have hkpos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hnone₁ hk0] at hpeq
        cases hpeq
      rcases hsome₁ hkpos with ⟨u, hu, hult, hpl, hnet, _⟩
      rw [hu] at hpeq
      cases hpeq
      have hj_eq : n - k - 1 = j.val := by simp [j]; omega
      have hnk_eq : n - k = j.val + 1 := by simp [j]; omega
      refine ⟨hult, ?_, ?_⟩
      · rw [hnet, hj_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · rw [hnet, hpl, hj_eq, hnk_eq]
        exact netReach_single_step (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (cellAdj_left i.val j.val)
    have hstep := buildEdgeCheck_spec phase inPlace inNet hin_w edgeIdxOf hedge_in
      i j hij (buildRowEdges phase edgeIdxOf i gs k (by omega)).1 hv₁
      (buildRowEdges phase edgeIdxOf i gs k (by omega)).2 hprev_cond
    rcases hstep with ⟨⟨ext₂, hext₂, hlen₂, hcnt₂⟩, hv₂, hu₂_lt, hpl₂, hnet₂, heval₂⟩
    have hres1 : (buildRowEdges phase edgeIdxOf i gs (k + 1) hk).1 = gs ++ (ext₁ ++ ext₂) := by
      simp only [buildRowEdges]
      rw [hext₂, hext₁, List.append_assoc]
    have hj_val : j.val = n - (k + 1) := by simp [j]; omega
    refine ⟨⟨ext₁ ++ ext₂, hres1, by simp; omega, ?_⟩, hv₂, fun h => by omega, fun _ => ?_⟩
    · intro x
      rw [List.countP_append]
      have hc1 := hcnt₁ x
      have hc2 := hcnt₂ x
      by_cases hcur : x = cellPtNat i.val j.val
      · subst hcur
        have hex_new : ∃ c ∈ Finset.Ico (n - (k + 1)) n, cellPtNat i.val j.val = cellPtNat i.val c :=
          ⟨j.val, Finset.mem_Ico.mpr ⟨by omega, j.2⟩, rfl⟩
        rw [if_pos hex_new]
        have hnot_old : ¬ ∃ c ∈ Finset.Ico (n - k) n, cellPtNat i.val j.val = cellPtNat i.val c := by
          rintro ⟨c, hc, heq⟩
          rcases Finset.mem_Ico.mp hc with ⟨hcge, _⟩
          have := (cellPtNat_inj heq).2
          simp [j] at this
          omega
        rw [if_neg hnot_old] at hc1
        have hne_prev : cellPtNat i.val j.val ≠ cellPtNat i.val (j.val - 1) := by
          intro heq
          have := (cellPtNat_inj heq).2
          have : i.val < j.val := hij
          omega
        have hc2_le : ext₂.countP (fun ag => decide (cellPtNat i.val j.val ∈ ag.gnet)) ≤ 5 := by
          rw [hc2, if_pos rfl, if_neg hne_prev, add_zero]
          exact edgeCheckGateCount_le_five _
        have hc1_le : ext₁.countP (fun ag => decide (cellPtNat i.val j.val ∈ ag.gnet)) ≤ 1 := by
          split_ifs at hc1 <;> omega
        omega
      · by_cases hleft : x = cellPtNat i.val (j.val - 1)
        · subst hleft
          have hnot_new : ¬ ∃ c ∈ Finset.Ico (n - (k + 1)) n, cellPtNat i.val (j.val - 1) = cellPtNat i.val c := by
            rintro ⟨c, hc, heq⟩
            rcases Finset.mem_Ico.mp hc with ⟨hcge, _⟩
            have := (cellPtNat_inj heq).2
            have : i.val < j.val := hij
            omega
          have hnot_old : ¬ ∃ c ∈ Finset.Ico (n - k) n, cellPtNat i.val (j.val - 1) = cellPtNat i.val c := by
            rintro ⟨c, hc, heq⟩
            rcases Finset.mem_Ico.mp hc with ⟨hcge, _⟩
            have := (cellPtNat_inj heq).2
            have : i.val < j.val := hij
            omega
          have hne_old : cellPtNat i.val (j.val - 1) ≠ cellPtNat i.val (n - 1 - k) := by
            intro heq
            have := (cellPtNat_inj heq).2
            have : i.val < j.val := hij
            simp [j] at this ⊢
            omega
          have hmatch_new : 0 < k + 1 ∧ cellPtNat i.val (j.val - 1) = cellPtNat i.val (n - 1 - (k + 1)) := by
            refine ⟨by omega, ?_⟩
            have hjj : j.val - 1 = n - 1 - (k + 1) := by simp [j]; omega
            rw [hjj]
          rw [if_neg hnot_new, if_pos hmatch_new]
          rw [if_neg hnot_old, if_neg (fun h => hne_old h.2)] at hc1
          rw [hc2, if_neg hcur, if_pos rfl]
          omega
        · have hc2_zero : ext₂.countP (fun ag => decide (x ∈ ag.gnet)) = 0 := by
            rw [hc2, if_neg hcur, if_neg hleft]
          rw [hc2_zero, add_zero]
          by_cases hold : ∃ c ∈ Finset.Ico (n - k) n, x = cellPtNat i.val c
          · rcases hold with ⟨c, hc, h3⟩
            rcases Finset.mem_Ico.mp hc with ⟨h1, h2⟩
            have hnew : ∃ c' ∈ Finset.Ico (n - (k + 1)) n, x = cellPtNat i.val c' :=
              ⟨c, Finset.mem_Ico.mpr ⟨by omega, h2⟩, h3⟩
            rw [if_pos hnew]
            rw [if_pos ⟨c, Finset.mem_Ico.mpr ⟨h1, h2⟩, h3⟩] at hc1
            exact hc1
          · have hnot_new : ¬ ∃ c' ∈ Finset.Ico (n - (k + 1)) n, x = cellPtNat i.val c' := by
              rintro ⟨c', hc', h3⟩
              rcases Finset.mem_Ico.mp hc' with ⟨h1, h2⟩
              by_cases hceq : c' = j.val
              · exact hcur (hceq ▸ h3)
              · exact hold ⟨c', Finset.mem_Ico.mpr ⟨by simp [j] at hceq; omega, h2⟩, h3⟩
            rw [if_neg hnot_new]
            rw [if_neg hold] at hc1
            have hne_old : x ≠ cellPtNat i.val (n - 1 - k) := by
              intro hx; exact hcur (by simpa [j] using hx)
            rw [if_neg (fun h => hne_old h.2)] at hc1
            split_ifs <;> omega
    · refine ⟨(buildEdgeCheck phase edgeIdxOf i j hij (buildRowEdges phase edgeIdxOf i gs k (by omega)).1
        (buildRowEdges phase edgeIdxOf i gs k (by omega)).2).2, rfl, hu₂_lt,
        by simp only [buildRowEdges]; rwa [← hj_val],
        by simp only [buildRowEdges]; rwa [← hj_val], ?_⟩
      intro inp hinp
      simp only [buildRowEdges]
      rw [heval₂ inp hinp, Bool.and_eq_true]
      by_cases hk0 : k = 0
      · subst hk0
        rw [hnone₁ rfl]
        simp only [prevWireVal, true_and]
        constructor
        · intro hok j' hij' hj'ge
          have hjeq : j' = j := Fin.ext (by simp [j]; omega)
          subst hjeq
          exact hok
        · intro hall
          exact hall j hij (by simp [j])
      · have hkpos : 0 < k := by omega
        rcases hsome₁ hkpos with ⟨u, hu, _, _, _, hev₁⟩
        rw [hu]
        simp only [prevWireVal]
        rw [hev₁ inp hinp]
        constructor
        · rintro ⟨hprev_ok, hcur_ok⟩ j' hij' hj'ge
          by_cases hjeq : j'.val = j.val
          · have hfin : j' = j := Fin.ext hjeq
            subst hfin
            exact hcur_ok
          · exact hprev_ok j' hij' (by simp [j] at hjeq; omega)
        · intro hall
          exact ⟨fun j' hij' hj'ge => hall j' hij' (by omega), hall j hij (by simp [j]; omega)⟩

def diagOutNet (n i : ℕ) : Finset Cell :=
  if i + 1 < n then {cellPtNat i i, cellPtNat (i + 1) i, cellPtNat (i + 1) (i + 1)}
  else {cellPtNat i i}

lemma diagOutNet_sub {n i : ℕ} (hi : i < n) : diagOutNet n i ⊆ gridU n := by
  intro x hx
  unfold diagOutNet at hx
  split_ifs at hx with hlt
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact cellPtNat_mem_gridU hi hi
    · exact cellPtNat_mem_gridU hlt hi
    · exact cellPtNat_mem_gridU hlt hlt
  · rw [Finset.mem_singleton] at hx
    exact hx ▸ cellPtNat_mem_gridU hi hi

lemma diagOutNet_mem_self {n i : ℕ} : cellPtNat i i ∈ diagOutNet n i := by
  unfold diagOutNet
  split_ifs <;> simp

lemma diagOutNet_mem_next {n i : ℕ} (hlt : i + 1 < n) :
    cellPtNat (i + 1) (i + 1) ∈ diagOutNet n i := by
  unfold diagOutNet
  rw [if_pos hlt]
  simp

lemma diagOutNet_reach_next {n i : ℕ} (hlt : i + 1 < n) :
    NetReach (diagOutNet n i) (cellPtNat i i) (cellPtNat (i + 1) (i + 1)) := by
  have hm0 : cellPtNat i i ∈ diagOutNet n i := diagOutNet_mem_self
  have hm1 : cellPtNat (i + 1) i ∈ diagOutNet n i := by
    unfold diagOutNet; rw [if_pos hlt]; simp
  have hm2 : cellPtNat (i + 1) (i + 1) ∈ diagOutNet n i := diagOutNet_mem_next hlt
  exact netReach_step hm0 hm1 (cellAdj_down i i)
    (netReach_single_step hm1 hm2 (cellAdj_right (i + 1) i))

def buildOneRow {n m : ℕ} (phase : Finset (Fin n) → Bool)
    (edgeIdxOf : ∀ i j : Fin n, i < j → Fin m)
    (i : Fin n) (gs : List AGate) (prevDiag : Option ℕ) : List AGate × ℕ :=
  let h := m + 2 * n
  let step1 := buildRowEdges phase edgeIdxOf i gs (n - 1 - i.val) (le_refl _)
  let pos := cellPtNat i.val i.val
  let sgn : Finset Cell := {pos}
  let gVal : AGate := ⟨⟨fun a b => !(a && b), m + 2 * i.val, m + 2 * i.val + 1⟩, pos, sgn⟩
  let gs2 := step1.1 ++ [gVal]
  let uVal := h + step1.1.length
  let pair3 : List AGate × ℕ :=
    match step1.2 with
    | none => (gs2, uVal)
    | some uEdge =>
      let gRow : AGate := ⟨⟨fun a b => a && b, uVal, uEdge⟩, pos, sgn⟩
      (gs2 ++ [gRow], h + gs2.length)
  let dNet := diagOutNet n i.val
  match prevDiag with
  | none =>
    let gDiag : AGate := ⟨⟨fun a _ => a, pair3.2, pair3.2⟩, pos, dNet⟩
    (pair3.1 ++ [gDiag], h + pair3.1.length)
  | some uPrev =>
    let gDiag : AGate := ⟨⟨fun a b => a && b, uPrev, pair3.2⟩, pos, dNet⟩
    (pair3.1 ++ [gDiag], h + pair3.1.length)

lemma buildOneRow_spec {n m : ℕ}
    (phase : Finset (Fin n) → Bool)
    (inPlace : ℕ → Cell) (inNet : ℕ → Finset Cell)
    (hin_w : ∀ (a : Fin n) (b : Fin 2),
      inPlace (m + 2 * a.val + b.val) = cellPtNat a.val a.val ∧
      inNet (m + 2 * a.val + b.val) = lNet n a.val)
    (edgeIdxOf : ∀ i j : Fin n, i < j → Fin m)
    (hedge_in : ∀ (i j : Fin n) (hij : i < j),
      inPlace (edgeIdxOf i j hij).val = cellPtNat i.val j.val ∧
      inNet (edgeIdxOf i j hij).val = {cellPtNat i.val j.val})
    (i : Fin n) (gs : List AGate) (hv : ValidLayout n (m + 2 * n) inPlace inNet gs)
    (prevDiag : Option ℕ)
    (hprev : ∀ uPrev, prevDiag = some uPrev →
      uPrev < m + 2 * n + gs.length ∧
      cellPtNat i.val i.val ∈ netOf (m + 2 * n) inNet gs uPrev ∧
      NetReach (netOf (m + 2 * n) inNet gs uPrev)
        (placeOf (m + 2 * n) inPlace gs uPrev) (cellPtNat i.val i.val)) :
    let res := buildOneRow phase edgeIdxOf i gs prevDiag
    (∃ ext : List AGate, res.1 = gs ++ ext ∧ ext.length ≤ 5 * n ∧
      (∀ r c : ℕ, ext.countP (fun ag => decide (cellPtNat r c ∈ ag.gnet)) ≤
        (if r = i.val ∧ i.val < c ∧ c < n then 6 else 0) +
        (if r = i.val ∧ c = i.val then 4 else 0) +
        (if r = i.val + 1 ∧ c = i.val then 1 else 0) +
        (if r = i.val + 1 ∧ c = i.val + 1 then 1 else 0))) ∧
    ValidLayout n (m + 2 * n) inPlace inNet res.1 ∧
    res.2 < m + 2 * n + res.1.length ∧
    placeOf (m + 2 * n) inPlace res.1 res.2 = cellPtNat i.val i.val ∧
    netOf (m + 2 * n) inNet res.1 res.2 = diagOutNet n i.val ∧
    (∀ (inp : List Bool), inp.length = m + 2 * n →
      (((BinaryCircuit.mk (res.1.map AGate.gate) 0).wires inp).getD res.2 false = true ↔
        (prevWireVal gs inp prevDiag = true ∧
         !(inp.getD (m + 2 * i.val) false && inp.getD (m + 2 * i.val + 1) false) = true ∧
         ∀ (j : Fin n) (hij : i < j),
           (!(inp.getD (edgeIdxOf i j hij).val false != phase {i, j}) ||
            ((inp.getD (m + 2 * i.val) false != inp.getD (m + 2 * j.val) false) ||
             (inp.getD (m + 2 * i.val + 1) false != inp.getD (m + 2 * j.val + 1) false))) = true))) := by
  let h := m + 2 * n
  have hstep1 := buildRowEdges_spec phase inPlace inNet hin_w edgeIdxOf hedge_in i gs hv (n - 1 - i.val) (le_refl _)
  rcases hstep1 with ⟨⟨ext₁, hext₁, hlen₁, hcnt₁⟩, hv₁, hnone₁, hsome₁⟩
  set step1 := buildRowEdges phase edgeIdxOf i gs (n - 1 - i.val) (le_refl _)
  let pos := cellPtNat i.val i.val
  let sgn : Finset Cell := {pos}
  let gVal : AGate := ⟨⟨fun a b => !(a && b), m + 2 * i.val, m + 2 * i.val + 1⟩, pos, sgn⟩
  let gs2 := step1.1 ++ [gVal]
  let uVal := h + step1.1.length
  have hpos_U : pos ∈ gridU n := cellPtNat_mem_gridU i.2 i.2
  have hsgn_sub : sgn ⊆ gridU n := by
    intro x hx; rw [Finset.mem_singleton] at hx; exact hx ▸ hpos_U
  have hwi0_lt : m + 2 * i.val < h := by omega
  have hwi1_lt : m + 2 * i.val + 1 < h := by omega
  have hnet_i0 : netOf h inNet step1.1 (m + 2 * i.val) = lNet n i.val := by
    unfold netOf; rw [if_pos hwi0_lt]; simpa using (hin_w i 0).2
  have hpl_i0 : placeOf h inPlace step1.1 (m + 2 * i.val) = pos := by
    unfold placeOf; rw [if_pos hwi0_lt]; simpa using (hin_w i 0).1
  have hnet_i1 : netOf h inNet step1.1 (m + 2 * i.val + 1) = lNet n i.val := by
    unfold netOf; rw [if_pos hwi1_lt]; simpa using (hin_w i 1).2
  have hpl_i1 : placeOf h inPlace step1.1 (m + 2 * i.val + 1) = pos := by
    unfold placeOf; rw [if_pos hwi1_lt]; simpa using (hin_w i 1).1
  have hv2 : ValidLayout n h inPlace inNet gs2 := by
    refine validLayout_push hv₁ gVal hsgn_sub (Finset.mem_singleton_self _)
      (by dsimp only [gVal]; omega) (by rw [hnet_i0]; exact lNet_mem_diag i.2) (by rw [hpl_i0]; exact netReach_refl _ _)
      (by dsimp only [gVal]; omega) (by rw [hnet_i1]; exact lNet_mem_diag i.2) (by rw [hpl_i1]; exact netReach_refl _ _)
  have hval_eval : ∀ (inp : List Bool), inp.length = h →
      ((BinaryCircuit.mk (gs2.map AGate.gate) 0).wires inp).getD uVal false =
      !(inp.getD (m + 2 * i.val) false && inp.getD (m + 2 * i.val + 1) false) := by
    intro inp hinp
    have hmap : gs2.map AGate.gate = step1.1.map AGate.gate ++ [gVal.gate] := by simp [gs2]
    rw [hmap]
    have hlen_u : uVal = inp.length + (step1.1.map AGate.gate).length := by simp [uVal, hinp]
    rw [hlen_u, wires_getD_push]
    have hi0 : ((BinaryCircuit.mk (step1.1.map AGate.gate) 0).wires inp).getD (m + 2 * i.val) false = inp.getD (m + 2 * i.val) false := by
      simpa [BinaryCircuit.wires] using wires_getD_prefix [] (step1.1.map AGate.gate) inp (m + 2 * i.val)
        (by simp only [List.length_nil, add_zero, hinp, h]; exact hwi0_lt)
    have hi1 : ((BinaryCircuit.mk (step1.1.map AGate.gate) 0).wires inp).getD (m + 2 * i.val + 1) false = inp.getD (m + 2 * i.val + 1) false := by
      simpa [BinaryCircuit.wires] using wires_getD_prefix [] (step1.1.map AGate.gate) inp (m + 2 * i.val + 1)
        (by simp only [List.length_nil, add_zero, hinp, h]; exact hwi1_lt)
    dsimp only [gVal]; rw [hi0, hi1]
  let pair3 : List AGate × ℕ :=
    match step1.2 with
    | none => (gs2, uVal)
    | some uEdge =>
      let gRow : AGate := ⟨⟨fun a b => a && b, uVal, uEdge⟩, pos, sgn⟩
      (gs2 ++ [gRow], h + gs2.length)
  have hpair3 : (∃ ext3 : List AGate, pair3.1 = gs ++ ext3 ∧ ext3.length ≤ 5 * (n - 1 - i.val) + 2 ∧
      (∀ r c : ℕ, ext3.countP (fun ag => decide (cellPtNat r c ∈ ag.gnet)) ≤
        (if r = i.val ∧ i.val < c ∧ c < n then 6 else 0) +
        (if r = i.val ∧ c = i.val then 3 else 0))) ∧
      ValidLayout n h inPlace inNet pair3.1 ∧
      pair3.2 < h + pair3.1.length ∧
      placeOf h inPlace pair3.1 pair3.2 = pos ∧
      netOf h inNet pair3.1 pair3.2 = sgn ∧
      (∀ (inp : List Bool), inp.length = h →
        (((BinaryCircuit.mk (pair3.1.map AGate.gate) 0).wires inp).getD pair3.2 false = true ↔
          (!(inp.getD (m + 2 * i.val) false && inp.getD (m + 2 * i.val + 1) false) = true ∧
           ∀ (j : Fin n) (hij : i < j),
             (!(inp.getD (edgeIdxOf i j hij).val false != phase {i, j}) ||
              ((inp.getD (m + 2 * i.val) false != inp.getD (m + 2 * j.val) false) ||
               (inp.getD (m + 2 * i.val + 1) false != inp.getD (m + 2 * j.val + 1) false))) = true))) := by
    cases hst2 : step1.2 with
    | none =>
      have hk0 : n - 1 - i.val = 0 := by
        by_contra hpos
        rcases hsome₁ (by omega) with ⟨u, hu, _⟩
        rw [hst2] at hu
        cases hu
      have hpair_eq : pair3 = (gs2, uVal) := by simp [pair3, hst2]
      refine ⟨⟨ext₁ ++ [gVal], by simp [hpair_eq, gs2, hext₁], by simp; omega, ?_⟩,
        by rw [hpair_eq]; exact hv2, by simp [hpair_eq, gs2, uVal],
        by simp only [hpair_eq, gs2, uVal]; exact placeOf_last h inPlace step1.1 gVal,
        by simp only [hpair_eq, gs2, uVal]; exact netOf_last h inNet step1.1 gVal, ?_⟩
      · intro r c
        rw [List.countP_append, List.countP_singleton]
        have hc1 := hcnt₁ (cellPtNat r c)
        have hnot1 : ¬ ∃ c' ∈ Finset.Ico (n - (n - 1 - i.val)) n, cellPtNat r c = cellPtNat i.val c' := by
          rintro ⟨c', hc', _⟩
          rcases Finset.mem_Ico.mp hc' with ⟨h1, h2⟩
          omega
        rw [if_neg hnot1, if_neg (by omega)] at hc1
        by_cases hrc : r = i.val ∧ c = i.val
        · rcases hrc with ⟨rfl, rfl⟩
          simp only [gVal, sgn, pos, Finset.mem_singleton, decide_true, ↓reduceIte,
            true_and, lt_irrefl, false_and]
          omega
        · have hne : cellPtNat r c ≠ cellPtNat i.val i.val := fun heq => hrc (cellPtNat_inj heq)
          simp only [gVal, sgn, pos, Finset.mem_singleton, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> omega
      · intro inp hinp
        rw [hpair_eq, hval_eval inp hinp]
        constructor
        · intro hok
          refine ⟨hok, fun j hij => by exfalso; have := j.2; have : i.val < j.val := hij; omega⟩
        · exact And.left
    | some uEdge =>
      have hkpos : 0 < n - 1 - i.val := by
        by_contra h0
        have : n - 1 - i.val = 0 := by omega
        have := hnone₁ this
        rw [hst2] at this
        cases this
      rcases hsome₁ hkpos with ⟨u', hu', hu_lt, hpl_u, hnet_u, hev_u⟩
      rw [hst2] at hu'
      cases hu'
      let gRow : AGate := ⟨⟨fun a b => a && b, uVal, uEdge⟩, pos, sgn⟩
      have hpair_eq : pair3 = (gs2 ++ [gRow], h + gs2.length) := by simp [pair3, hst2, gRow]
      have hnk1 : n - (n - 1 - i.val) = i.val + 1 := sub_sub_helper hkpos
      have hpl_u' : placeOf h inPlace gs2 uEdge = cellPtNat i.val (i.val + 1) := by
        rw [placeOf_prefix h inPlace step1.1 [gVal] uEdge hu_lt, hpl_u, hnk1]
      have hnet_u' : netOf h inNet gs2 uEdge = {cellPtNat i.val (i.val + 1), pos} := by
        rw [netOf_prefix h inNet step1.1 [gVal] uEdge hu_lt, hnet_u, hnk1]
        simp only [Nat.add_sub_cancel]; rfl
      have hv3 : ValidLayout n h inPlace inNet (gs2 ++ [gRow]) := by
        refine validLayout_push hv2 gRow hsgn_sub (Finset.mem_singleton_self _)
          (by dsimp only [gRow, gs2, uVal]; simp)
          (by dsimp only [gRow, gs2, uVal]; rw [netOf_last]; exact Finset.mem_singleton_self _)
          (by dsimp only [gRow, gs2, uVal]; rw [placeOf_last]; exact netReach_refl _ _)
          (by dsimp only [gRow, gs2]; simp only [List.length_append, List.length_singleton]; omega)
          (by dsimp only [gRow]; rw [hnet_u']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (by
            dsimp only [gRow]
            rw [hnet_u', hpl_u']
            exact netReach_single_step (Finset.mem_insert_self _ _)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (cellAdj_left i.val i.val))
      refine ⟨⟨ext₁ ++ [gVal, gRow], by simp [hpair_eq, gs2, hext₁], by simp; omega, ?_⟩,
        by rw [hpair_eq]; exact hv3, by simp [hpair_eq],
        by simp only [hpair_eq]; exact placeOf_last h inPlace gs2 gRow,
        by simp only [hpair_eq]; exact netOf_last h inNet gs2 gRow, ?_⟩
      · intro r c
        rw [List.countP_append, List.countP_cons, List.countP_cons, List.countP_nil]
        have hc1 := hcnt₁ (cellPtNat r c)
        have hsub0 : n - 1 - (n - 1 - i.val) = i.val := by omega
        simp only [gVal, gRow, sgn, pos, Finset.mem_singleton]
        by_cases hgt : r = i.val ∧ i.val < c ∧ c < n
        · rcases hgt with ⟨rfl, h1, h2⟩
          have hex : ∃ c' ∈ Finset.Ico (n - (n - 1 - i.val)) n, cellPtNat i.val c = cellPtNat i.val c' :=
            ⟨c, Finset.mem_Ico.mpr ⟨by omega, h2⟩, rfl⟩
          rw [if_pos hex] at hc1
          have hne : cellPtNat i.val c ≠ cellPtNat i.val i.val := by
            intro heq; have := (cellPtNat_inj heq).2; omega
          have hnec : ¬ c = i.val := by omega
          simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, h1, h2, hnec, true_and, and_true, and_false]
          omega
        · by_cases hdiag : r = i.val ∧ c = i.val
          · rcases hdiag with ⟨rfl, rfl⟩
            have hnot : ¬ ∃ c' ∈ Finset.Ico (n - (n - 1 - i.val)) n, cellPtNat i.val i.val = cellPtNat i.val c' := by
              rintro ⟨c', hc', heq⟩
              rcases Finset.mem_Ico.mp hc' with ⟨h1, _⟩
              have := (cellPtNat_inj heq).2
              omega
            rw [if_neg hnot, if_pos ⟨hkpos, by rw [hsub0]⟩] at hc1
            simp only [decide_true, ↓reduceIte, true_and, lt_irrefl, false_and]
            omega
          · have hnot : ¬ ∃ c' ∈ Finset.Ico (n - (n - 1 - i.val)) n, cellPtNat r c = cellPtNat i.val c' := by
              rintro ⟨c', hc', heq⟩
              rcases Finset.mem_Ico.mp hc' with ⟨h1, h2⟩
              rcases cellPtNat_inj heq with ⟨rfl, rfl⟩
              exact hgt ⟨rfl, by omega, h2⟩
            have hne : cellPtNat r c ≠ cellPtNat i.val i.val := fun heq => hdiag (cellPtNat_inj heq)
            rw [if_neg hnot, if_neg (fun hm => hne (by rw [hsub0] at hm; exact hm.2))] at hc1
            simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [if_neg hgt, if_neg hdiag]
            omega
      · intro inp hinp
        rw [hpair_eq]
        have hmap : (gs2 ++ [gRow]).map AGate.gate = gs2.map AGate.gate ++ [gRow.gate] := by simp
        rw [hmap]
        have hlen_r : h + gs2.length = inp.length + (gs2.map AGate.gate).length := by simp [hinp]
        rw [hlen_r, wires_getD_push]
        simp only [gRow, Bool.and_eq_true]
        rw [hval_eval inp hinp]
        have hedge_v : ((BinaryCircuit.mk (gs2.map AGate.gate) 0).wires inp).getD uEdge false =
            ((BinaryCircuit.mk (step1.1.map AGate.gate) 0).wires inp).getD uEdge false := by
          have hmap2 : gs2.map AGate.gate = step1.1.map AGate.gate ++ [gVal.gate] := by simp [gs2]
          rw [hmap2]
          exact wires_getD_prefix (step1.1.map AGate.gate) [gVal.gate] inp uEdge (by simp [hinp]; omega)
        rw [hedge_v, hev_u inp hinp]
        constructor
        · rintro ⟨hv_ok, he_ok⟩
          refine ⟨hv_ok, fun j hij => he_ok j hij (by have : i.val < j.val := hij; omega)⟩
        · rintro ⟨hv_ok, he_ok⟩
          exact ⟨hv_ok, fun j hij _ => he_ok j hij⟩
  rcases hpair3 with ⟨⟨ext3, hext3, hlen3, hcnt3⟩, hv3, hu3_lt, hpl3, hnet3, hev3⟩
  let dNet := diagOutNet n i.val
  have hd_sub : dNet ⊆ gridU n := diagOutNet_sub i.2
  have hd_mem : pos ∈ dNet := diagOutNet_mem_self
  have h5n : ext3.length + 1 ≤ 5 * n := by
    by_cases hn1 : n = 1
    · have hi0 : i.val = 0 := by omega
      have hst2_none : step1.2 = none := hnone₁ (by omega)
      have hp_eq : pair3.1 = gs2 := by simp [pair3, hst2_none]
      have hl1 : ext₁.length = 0 := by omega
      have hl3_eq : ext3.length = 1 := by
        have hlen_eq : (gs ++ ext3).length = (gs ++ ext₁ ++ [gVal]).length := by
          rw [← hext3, hp_eq]; simp [gs2, hext₁]
        simp at hlen_eq
        omega
      omega
    · have : 2 ≤ n := by omega
      by_cases hi0 : i.val < n - 1
      · omega
      · omega
  cases prevDiag with
  | none =>
    let gDiag : AGate := ⟨⟨fun a _ => a, pair3.2, pair3.2⟩, pos, dNet⟩
    have hres_eq : buildOneRow phase edgeIdxOf i gs none = (pair3.1 ++ [gDiag], h + pair3.1.length) := rfl
    have hv4 : ValidLayout n h inPlace inNet (pair3.1 ++ [gDiag]) :=
      validLayout_push hv3 gDiag hd_sub hd_mem hu3_lt (by rw [hnet3]; exact Finset.mem_singleton_self _)
        (by rw [hpl3]; exact netReach_refl _ _) hu3_lt (by rw [hnet3]; exact Finset.mem_singleton_self _)
        (by rw [hpl3]; exact netReach_refl _ _)
    refine ⟨⟨ext3 ++ [gDiag], by simp [hres_eq, hext3], by simp; omega, ?_⟩,
      by rw [hres_eq]; exact hv4,
      by simp only [hres_eq, List.length_append, List.length_singleton, h]; omega,
      by simp only [hres_eq]; exact placeOf_last h inPlace pair3.1 gDiag,
      by simp only [hres_eq]; exact netOf_last h inNet pair3.1 gDiag, ?_⟩
    · intro r c
      rw [List.countP_append]
      have hc3 := hcnt3 r c
      have hd_cnt : [gDiag].countP (fun ag => decide (cellPtNat r c ∈ ag.gnet)) ≤
          (if r = i.val ∧ c = i.val then 1 else 0) +
          (if r = i.val + 1 ∧ c = i.val then 1 else 0) +
          (if r = i.val + 1 ∧ c = i.val + 1 then 1 else 0) := by
        rw [List.countP_singleton]
        dsimp only [gDiag]
        by_cases hm : cellPtNat r c ∈ dNet
        · simp only [hm, decide_true, ↓reduceIte]
          unfold dNet diagOutNet at hm
          split_ifs at hm
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h1 | h1
            · rcases cellPtNat_inj h1 with ⟨rfl, rfl⟩; simp
            · rcases cellPtNat_inj h1 with ⟨rfl, rfl⟩; simp
            · rcases cellPtNat_inj h1 with ⟨rfl, rfl⟩; simp
          · rw [Finset.mem_singleton] at hm
            rcases cellPtNat_inj hm with ⟨rfl, rfl⟩; simp
        · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      by_cases hrc : r = i.val ∧ c = i.val
      · rw [if_pos hrc] at hc3 hd_cnt ⊢; omega
      · rw [if_neg hrc] at hc3 hd_cnt ⊢; omega
    · intro inp hinp
      rw [hres_eq]
      have hmap : (pair3.1 ++ [gDiag]).map AGate.gate = pair3.1.map AGate.gate ++ [gDiag.gate] := by simp
      rw [hmap]
      have hlen_d : h + pair3.1.length = inp.length + (pair3.1.map AGate.gate).length := by
        simp only [List.length_map, hinp, h]
      rw [hlen_d, wires_getD_push]
      simp only [gDiag, prevWireVal, true_and]
      exact hev3 inp hinp
  | some uPrev =>
    rcases hprev uPrev rfl with ⟨hp_lt, hp_mem, hp_reach⟩
    let gDiag : AGate := ⟨⟨fun a b => a && b, uPrev, pair3.2⟩, pos, dNet⟩
    have hres_eq : buildOneRow phase edgeIdxOf i gs (some uPrev) = (pair3.1 ++ [gDiag], h + pair3.1.length) := rfl
    have hnet_p : netOf h inNet pair3.1 uPrev = netOf h inNet gs uPrev := by
      rw [hext3, netOf_prefix h inNet gs ext3 uPrev hp_lt]
    have hpl_p : placeOf h inPlace pair3.1 uPrev = placeOf h inPlace gs uPrev := by
      rw [hext3, placeOf_prefix h inPlace gs ext3 uPrev hp_lt]
    have hv4 : ValidLayout n h inPlace inNet (pair3.1 ++ [gDiag]) :=
      validLayout_push hv3 gDiag hd_sub hd_mem
        (by dsimp only [gDiag]; rw [hext3]; simp only [List.length_append, h]; omega)
        (by rw [hnet_p]; exact hp_mem) (by rw [hnet_p, hpl_p]; exact hp_reach)
        hu3_lt (by rw [hnet3]; exact Finset.mem_singleton_self _)
        (by rw [hpl3]; exact netReach_refl _ _)
    refine ⟨⟨ext3 ++ [gDiag], by simp [hres_eq, hext3], by simp; omega, ?_⟩,
      by rw [hres_eq]; exact hv4,
      by simp only [hres_eq, List.length_append, List.length_singleton, h]; omega,
      by simp only [hres_eq]; exact placeOf_last h inPlace pair3.1 gDiag,
      by simp only [hres_eq]; exact netOf_last h inNet pair3.1 gDiag, ?_⟩
    · intro r c
      rw [List.countP_append]
      have hc3 := hcnt3 r c
      have hd_cnt : [gDiag].countP (fun ag => decide (cellPtNat r c ∈ ag.gnet)) ≤
          (if r = i.val ∧ c = i.val then 1 else 0) +
          (if r = i.val + 1 ∧ c = i.val then 1 else 0) +
          (if r = i.val + 1 ∧ c = i.val + 1 then 1 else 0) := by
        rw [List.countP_singleton]
        dsimp only [gDiag]
        by_cases hm : cellPtNat r c ∈ dNet
        · simp only [hm, decide_true, ↓reduceIte]
          unfold dNet diagOutNet at hm
          split_ifs at hm
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h1 | h1
            · rcases cellPtNat_inj h1 with ⟨rfl, rfl⟩; simp
            · rcases cellPtNat_inj h1 with ⟨rfl, rfl⟩; simp
            · rcases cellPtNat_inj h1 with ⟨rfl, rfl⟩; simp
          · rw [Finset.mem_singleton] at hm
            rcases cellPtNat_inj hm with ⟨rfl, rfl⟩; simp
        · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      by_cases hrc : r = i.val ∧ c = i.val
      · rw [if_pos hrc] at hc3 hd_cnt ⊢; omega
      · rw [if_neg hrc] at hc3 hd_cnt ⊢; omega
    · intro inp hinp
      rw [hres_eq]
      have hmap : (pair3.1 ++ [gDiag]).map AGate.gate = pair3.1.map AGate.gate ++ [gDiag.gate] := by simp
      rw [hmap]
      have hlen_d : h + pair3.1.length = inp.length + (pair3.1.map AGate.gate).length := by
        simp only [List.length_map, hinp, h]
      rw [hlen_d, wires_getD_push]
      simp only [gDiag, prevWireVal, Bool.and_eq_true]
      have hp_ev : ((BinaryCircuit.mk (pair3.1.map AGate.gate) 0).wires inp).getD uPrev false =
          ((BinaryCircuit.mk (gs.map AGate.gate) 0).wires inp).getD uPrev false := by
        rw [hext3, List.map_append]
        exact wires_getD_prefix (gs.map AGate.gate) (ext3.map AGate.gate) inp uPrev
          (by simp only [List.length_map, hinp, h]; exact hp_lt)
      rw [hp_ev, hev3 inp hinp]
      exact Iff.rfl

def buildAllRows {n m : ℕ} (phase : Finset (Fin n) → Bool)
    (edgeIdxOf : ∀ i j : Fin n, i < j → Fin m) :
    ∀ k : ℕ, k ≤ n → List AGate × Option ℕ
  | 0, _ => ([], none)
  | k + 1, hk =>
    let prev := buildAllRows phase edgeIdxOf k (by omega)
    let step := buildOneRow phase edgeIdxOf ⟨k, by omega⟩ prev.1 prev.2
    (step.1, some step.2)

lemma buildAllRows_spec {n m : ℕ}
    (phase : Finset (Fin n) → Bool)
    (inPlace : ℕ → Cell) (inNet : ℕ → Finset Cell)
    (hin_w : ∀ (a : Fin n) (b : Fin 2),
      inPlace (m + 2 * a.val + b.val) = cellPtNat a.val a.val ∧
      inNet (m + 2 * a.val + b.val) = lNet n a.val)
    (edgeIdxOf : ∀ i j : Fin n, i < j → Fin m)
    (hedge_in : ∀ (i j : Fin n) (hij : i < j),
      inPlace (edgeIdxOf i j hij).val = cellPtNat i.val j.val ∧
      inNet (edgeIdxOf i j hij).val = {cellPtNat i.val j.val}) :
    ∀ (k : ℕ) (hk : k ≤ n),
      let res := buildAllRows phase edgeIdxOf k hk
      res.1.length ≤ k * (5 * n) ∧
      (∀ r c : ℕ, res.1.countP (fun ag => decide (cellPtNat r c ∈ ag.gnet)) ≤
        (if r < k ∧ r < c ∧ c < n then 6 else 0) +
        (if r < k ∧ r = c then 4 else 0) +
        (if 0 < r ∧ r ≤ k ∧ r = c then 1 else 0) +
        (if c < k ∧ r = c + 1 then 1 else 0)) ∧
      ValidLayout n (m + 2 * n) inPlace inNet res.1 ∧
      (k = 0 → res.2 = none) ∧
      (∀ (hkpos : 0 < k), ∃ u : ℕ, res.2 = some u ∧ u < m + 2 * n + res.1.length ∧
        placeOf (m + 2 * n) inPlace res.1 u = cellPtNat (k - 1) (k - 1) ∧
        netOf (m + 2 * n) inNet res.1 u = diagOutNet n (k - 1) ∧
        ∀ (inp : List Bool), inp.length = m + 2 * n →
          (((BinaryCircuit.mk (res.1.map AGate.gate) 0).wires inp).getD u false = true ↔
            (∀ (i : Fin n), i.val < k →
              !(inp.getD (m + 2 * i.val) false && inp.getD (m + 2 * i.val + 1) false) = true) ∧
            (∀ (i j : Fin n) (hij : i < j), i.val < k →
              (!(inp.getD (edgeIdxOf i j hij).val false != phase {i, j}) ||
               ((inp.getD (m + 2 * i.val) false != inp.getD (m + 2 * j.val) false) ||
                (inp.getD (m + 2 * i.val + 1) false != inp.getD (m + 2 * j.val + 1) false))) = true))) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨by simp [buildAllRows], fun r c => by simp [buildAllRows],
      validLayout_nil n (m + 2 * n) inPlace inNet, fun _ => rfl, fun h => by omega⟩
  | succ k ih =>
    intro hk
    set prev := buildAllRows phase edgeIdxOf k (by omega) with hprev_def
    have hih := ih (by omega)
    dsimp only at hih
    rw [← hprev_def] at hih
    rcases hih with ⟨hlen₁, hcnt₁, hv₁, hnone₁, hsome₁⟩
    have hprev_cond : ∀ uPrev, prev.2 = some uPrev →
        uPrev < m + 2 * n + prev.1.length ∧
        cellPtNat k k ∈ netOf (m + 2 * n) inNet prev.1 uPrev ∧
        NetReach (netOf (m + 2 * n) inNet prev.1 uPrev)
          (placeOf (m + 2 * n) inPlace prev.1 uPrev) (cellPtNat k k) := by
      intro uPrev huEq
      have hkpos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hnone₁ hk0] at huEq
        cases huEq
      rcases hsome₁ hkpos with ⟨u, hu, hult, hpl, hnet, _⟩
      rw [hu] at huEq
      cases huEq
      have hk1 : (k - 1) + 1 = k := by omega
      refine ⟨hult, ?_, ?_⟩
      · rw [hnet]; simpa [hk1] using diagOutNet_mem_next (n := n) (i := k - 1) (by omega)
      · rw [hnet, hpl]; simpa [hk1] using diagOutNet_reach_next (n := n) (i := k - 1) (by omega)
    have hstep := buildOneRow_spec phase inPlace inNet hin_w edgeIdxOf hedge_in
      ⟨k, by omega⟩ prev.1 hv₁ prev.2 hprev_cond
    rcases hstep with ⟨⟨ext, hext, hlen_e, hcnt_e⟩, hv₂, hu₂_lt, hpl₂, hnet₂, hev₂⟩
    have hstep1 : (buildAllRows phase edgeIdxOf (k + 1) hk).1 =
        (buildOneRow phase edgeIdxOf ⟨k, by omega⟩ prev.1 prev.2).1 := rfl
    have hres1 : (buildAllRows phase edgeIdxOf (k + 1) hk).1 = prev.1 ++ ext := hext
    refine ⟨?_, ?_, hv₂, fun h => by omega, fun _ => ?_⟩
    · rw [hres1, List.length_append]
      have : (k + 1) * (5 * n) = k * (5 * n) + 5 * n := by ring
      omega
    · intro r c
      rw [hres1, List.countP_append]
      have hc1 := hcnt₁ r c
      have hce := hcnt_e r c
      dsimp only at hce
      rcases lt_trichotomy r c with hlt | rfl | hgt
      · by_cases hrk : r < k
        · have h1 : ¬ r = k := by omega
          have h2 : ¬ r = k + 1 := by omega
          have h3 : r < k + 1 := by omega
          have hne : ¬ r = c := ne_of_lt hlt
          have hns : ¬ r = c + 1 := by omega
          by_cases hcn : c < n <;>
            simp only [hlt, hrk, h1, h2, h3, hcn, hne, hns, true_and, and_true, false_and, and_false, ↓reduceIte] at hc1 hce ⊢ <;>
            omega
        · by_cases hrkeq : r = k
          · subst hrkeq
            have hne : ¬ r = c := ne_of_lt hlt
            have hne' : ¬ c = r := ne_of_gt hlt
            have hns : ¬ r = c + 1 := by omega
            have h1 : ¬ r < r := by omega
            have h2 : r < r + 1 := by omega
            have h3 : ¬ r = r + 1 := by omega
            by_cases hcn : c < n <;>
              simp only [hlt, hcn, hne, hne', hns, h1, h2, h3, eq_self_iff_true, true_and, and_true, false_and, and_false, ↓reduceIte] at hc1 hce ⊢ <;>
              omega
          · have h1 : ¬ r < k + 1 := by omega
            have hne : ¬ r = c := ne_of_lt hlt
            have hns : ¬ r = c + 1 := by omega
            have h2 : ¬ (r = k + 1 ∧ c = k) := by omega
            have h3 : ¬ (r = k + 1 ∧ c = k + 1) := by omega
            simp only [hlt, hrk, hrkeq, h1, hne, hns, h2, h3, true_and, and_true, false_and, and_false, ↓reduceIte] at hc1 hce ⊢
            omega
      · have hnl : ¬ r < r := lt_irrefl r
        have hns : ¬ r = r + 1 := by omega
        by_cases hrk : r < k
        · have h1 : r < k + 1 := by omega
          have h2 : r ≤ k := by omega
          have h3 : r ≤ k + 1 := by omega
          have h4 : ¬ r = k := by omega
          have h5 : ¬ r = k + 1 := by omega
          by_cases hr0 : 0 < r <;>
            simp only [hrk, hr0, hnl, hns, h1, h2, h3, h4, h5, eq_self_iff_true, true_and, and_true, false_and, and_false, ↓reduceIte] at hc1 hce ⊢ <;>
            omega
        · by_cases hrkeq : r = k
          · subst hrkeq
            have h1 : r < r + 1 := by omega
            have h2 : r ≤ r := le_refl r
            have h3 : r ≤ r + 1 := by omega
            by_cases hr0 : 0 < r <;>
              simp only [hr0, hnl, hns, h1, h2, h3, eq_self_iff_true, true_and, and_true, false_and, and_false, ↓reduceIte] at hc1 hce ⊢ <;>
              omega
          · by_cases hrk1 : r = k + 1
            · subst hrk1
              have h1 : ¬ k + 1 < k := by omega
              have h2 : ¬ k + 1 ≤ k := by omega
              have h3 : k + 1 ≤ k + 1 := le_refl _
              have h4 : 0 < k + 1 := by omega
              have h5 : ¬ k + 1 = k := by omega
              simp only [hnl, hns, h1, h2, h3, h4, h5, eq_self_iff_true, true_and, and_true, false_and, and_false, ↓reduceIte] at hc1 hce ⊢
              omega
            · have h1 : ¬ r < k + 1 := by omega
              have h2 : ¬ r ≤ k := by omega
              have h3 : ¬ r ≤ k + 1 := by omega
              simp only [hrk, hrkeq, hrk1, hnl, hns, h1, h2, h3, eq_self_iff_true, true_and, and_true, false_and, and_false, ↓reduceIte] at hc1 hce ⊢
              omega
      · have hne : ¬ r = c := ne_of_gt hgt
        have hnotlt : ¬ r < c := not_lt.mpr (le_of_lt hgt)
        by_cases hsub : r = c + 1
        · subst hsub
          by_cases hck : c < k
          · have h1 : c < k + 1 := by omega
            have h2 : ¬ c + 1 = k + 1 := by omega
            have h3 : ¬ k < c := by omega
            have h4 : ¬ c = k := by omega
            have h5 : ¬ c = k + 1 := by omega
            simp only [hne, hnotlt, hck, h1, h2, h3, h4, h5, eq_self_iff_true, true_and, and_true, false_and, and_false, ↓reduceIte] at hc1 hce ⊢
            omega
          · by_cases hckeq : c = k
            · subst hckeq
              have h1 : ¬ c < c := lt_irrefl c
              have h2 : c < c + 1 := by omega
              have h3 : ¬ c + 1 = c := by omega
              have h4 : ¬ c = c + 1 := by omega
              simp only [hne, hnotlt, h1, h2, h3, h4, eq_self_iff_true, true_and, and_true, false_and, and_false, ↓reduceIte] at hc1 hce ⊢
              omega
            · have h1 : ¬ c < k + 1 := by omega
              have h2 : ¬ (c + 1 = k + 1 ∧ c = k) := by omega
              have h3 : ¬ (c + 1 = k + 1 ∧ c = k + 1) := by omega
              have h4 : ¬ (c + 1 = k ∧ k < c ∧ c < n) := by omega
              have h5 : ¬ (c + 1 = k ∧ c = k) := by omega
              simp only [hne, hnotlt, hck, hckeq, h1, h2, h3, h4, h5, eq_self_iff_true, true_and, and_true, false_and, and_false, ↓reduceIte] at hc1 hce ⊢
              omega
        · have h1 : ¬ (r = k + 1 ∧ c = k) := by omega
          have h2 : ¬ (r = k + 1 ∧ c = k + 1) := by omega
          have h3 : ¬ (r = k ∧ k < c ∧ c < n) := by omega
          have h4 : ¬ (r = k ∧ c = k) := by omega
          simp only [hne, hnotlt, hsub, h1, h2, h3, h4, true_and, and_true, false_and, and_false, ↓reduceIte] at hc1 hce ⊢
          omega
    · refine ⟨(buildOneRow phase edgeIdxOf ⟨k, by omega⟩ prev.1 prev.2).2, rfl, hu₂_lt,
        by rw [hstep1]; exact hpl₂, by rw [hstep1]; exact hnet₂, ?_⟩
      intro inp hinp
      rw [hstep1, hev₂ inp hinp]
      by_cases hk0 : k = 0
      · subst hk0
        rw [hnone₁ rfl]
        simp only [prevWireVal, true_and]
        have h0n : 0 < n := by omega
        constructor
        · rintro ⟨hval0, hedge0⟩
          refine ⟨fun i hi => ?_, fun i j hij hi => ?_⟩
          · have hi0 : i = ⟨0, h0n⟩ := Fin.ext (by dsimp only; omega)
            rw [hi0]
            exact hval0
          · have hi0 : i = ⟨0, h0n⟩ := Fin.ext (by dsimp only; omega)
            rw [hi0] at hij
            simpa [hi0] using hedge0 j hij
        · rintro ⟨hval, hedge⟩
          exact ⟨hval ⟨0, h0n⟩ (Nat.lt_succ_self 0), fun j hij => hedge ⟨0, h0n⟩ j hij (Nat.lt_succ_self 0)⟩
      · have hkpos : 0 < k := by omega
        rcases hsome₁ hkpos with ⟨u, hu, _, _, _, hev₁⟩
        rw [hu]
        simp only [prevWireVal]
        rw [hev₁ inp hinp]
        have hk_lt : k < n := by omega
        constructor
        · rintro ⟨⟨hval_prev, hedge_prev⟩, hval_k, hedge_k⟩
          refine ⟨fun i hi => ?_, fun i j hij hi => ?_⟩
          · by_cases hik : i.val = k
            · have hi_eq : i = ⟨k, hk_lt⟩ := Fin.ext hik
              subst hi_eq
              exact hval_k
            · exact hval_prev i (by omega)
          · by_cases hik : i.val = k
            · have hi_eq : i = ⟨k, hk_lt⟩ := Fin.ext hik
              rw [hi_eq] at hij
              simpa [hi_eq] using hedge_k j hij
            · exact hedge_prev i j hij (by omega)
        · rintro ⟨hval, hedge⟩
          exact ⟨⟨fun i hi => hval i (by omega), fun i j hij hi => hedge i j hij (by omega)⟩,
            hval ⟨k, hk_lt⟩ (Nat.lt_succ_self k), fun j hij => hedge ⟨k, hk_lt⟩ j hij (Nat.lt_succ_self k)⟩

def toFinset_std {n : ℕ} (layout : List (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  layout.toFinset

def E_std (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter (fun e => e.card = 2)

def data_std {n : ℕ} (layout : List (Finset (Fin n))) (phase : Finset (Fin n) → Bool)
    (G : Finset (Finset (Fin n))) : List Bool :=
  layout.map (fun e => decide (e ∈ G) != phase e)

def code_std (a : Fin 3) (j : Fin 2) : Bool :=
  if j.val = 0 then decide (a.val = 1) else decide (a.val = 2)

def finPair {n : ℕ} (i j : Fin n) : Finset (Fin n) := {i, j}

lemma bool_edge_helper (ph diff : Bool)
    (h : (!((true != ph) != ph) || diff) = true) : diff = true := by
  cases ph <;> cases diff <;> simp at h ⊢

lemma main_theorem (n : ℕ) (hn : 1 ≤ n)
    (layout : List (Finset (Fin n))) (phase : Finset (Fin n) → Bool)
    (hnodup : layout.Nodup) (htoFin : toFinset_std layout = E_std n) :
    let m := layout.length
    let h := m + 2 * n
    ∃ (C : BinaryCircuit) (place : ℕ → Cell) (net : ℕ → Finset Cell),
      C.size ≤ 5 * n ^ 2 ∧ C.output < h + C.size ∧
      (∀ G ⊆ E_std n, ∀ w : Fin n → Fin 2 → Bool,
        C.eval (data_std layout phase G ++ (List.ofFn (fun i : Fin n => List.ofFn (w i))).flatten) = true ↔
          ∃ c : Fin n → Fin 3, (∀ e ∈ G, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → c u ≠ c v) ∧
            ∀ i j, w i j = code_std (c i) j) ∧
      (∀ t : Fin m, ∀ i j : Fin n, i < j → layout.get t = finPair i j → place t.val = cellPt i j) ∧
      (∀ (i : Fin n) (j : Fin 2), place (m + 2 * i.val + j.val) = cellPt i i) ∧
      (∀ u < h + C.size, net u ⊆ gridU n ∧ place u ∈ net u) ∧
      (∀ t : Fin C.gates.length, ∀ u : ℕ, (u = (C.gates.get t).left ∨ u = (C.gates.get t).right) →
        u < h + t.val ∧ place (h + t.val) ∈ net u ∧
          Relation.ReflTransGen (fun x y : Cell => x ∈ net u ∧ y ∈ net u ∧ cellAdj x y)
            (place u) (place (h + t.val))) ∧
      ∀ x ∈ gridU n, ((Finset.range (h + C.size)).filter (fun u => x ∈ net u)).card ≤ 12 := by
  intro m h
  dsimp only [toFinset_std] at htoFin
  have hmem_E : ∀ t : Fin m, layout.get t ∈ E_std n := by
    intro t
    rw [← htoFin, List.mem_toFinset]
    exact List.get_mem layout t
  have hpair_of_t : ∀ t : Fin m, ∃ i j : Fin n, i < j ∧ layout.get t = {i, j} := by
    intro t
    have htE := hmem_E t
    simp only [E_std, Finset.mem_filter, Finset.mem_univ, true_and] at htE
    rcases Finset.card_eq_two.mp htE with ⟨a, b, hab, heq⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, heq⟩
    · exact ⟨b, a, hgt, by rw [heq, Finset.pair_comm]⟩
  have hex_edge : ∀ (i j : Fin n), i < j → ∃ t : Fin m, layout.get t = {i, j} := by
    intro i j hij
    have hmem : ({i, j} : Finset (Fin n)) ∈ layout := by
      rw [← List.mem_toFinset, htoFin]
      simp only [E_std, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.card_pair (ne_of_lt hij)
    rcases List.mem_iff_get.mp hmem with ⟨t, ht⟩
    exact ⟨t, ht⟩
  let edgeIdxOf : ∀ i j : Fin n, i < j → Fin m := fun i j hij => (hex_edge i j hij).choose
  have hedgeIdxOf_spec : ∀ (i j : Fin n) (hij : i < j), layout.get (edgeIdxOf i j hij) = {i, j} :=
    fun i j hij => (hex_edge i j hij).choose_spec
  let inPlace : ℕ → Cell := fun u =>
    if hu : u < m then
      cellPtNat (hpair_of_t ⟨u, hu⟩).choose.val (hpair_of_t ⟨u, hu⟩).choose_spec.choose.val
    else
      cellPtNat ((u - m) / 2) ((u - m) / 2)
  let inNet : ℕ → Finset Cell := fun u =>
    if hu : u < m then {inPlace u} else lNet n ((u - m) / 2)
  have hinPlace_t : ∀ (t : Fin m) (i j : Fin n), i < j → layout.get t = {i, j} →
      inPlace t.val = cellPtNat i.val j.val := by
    intro t i j hij hget
    simp only [inPlace, dif_pos t.2]
    have hsp := (hpair_of_t ⟨t.val, t.2⟩).choose_spec.choose_spec
    have hget' : layout.get ⟨t.val, t.2⟩ = {i, j} := hget
    have heq := pair_eq_pair_ordered hsp.1 hij (hsp.2.symm.trans hget')
    exact congrArg₂ cellPtNat (congrArg Fin.val heq.1) (congrArg Fin.val heq.2)
  have hin_w : ∀ (a : Fin n) (b : Fin 2),
      inPlace (m + 2 * a.val + b.val) = cellPtNat a.val a.val ∧
      inNet (m + 2 * a.val + b.val) = lNet n a.val := by
    intro a b
    have hnot : ¬ (m + 2 * a.val + b.val < m) := by omega
    have hdiv : (m + 2 * a.val + b.val - m) / 2 = a.val := by
      have : b.val < 2 := b.2
      omega
    simp only [inPlace, inNet, dif_neg hnot, hdiv, and_self]
  have hedge_in : ∀ (i j : Fin n) (hij : i < j),
      inPlace (edgeIdxOf i j hij).val = cellPtNat i.val j.val ∧
      inNet (edgeIdxOf i j hij).val = {cellPtNat i.val j.val} := by
    intro i j hij
    have hp := hinPlace_t (edgeIdxOf i j hij) i j hij (hedgeIdxOf_spec i j hij)
    refine ⟨hp, ?_⟩
    simp only [inNet, dif_pos (edgeIdxOf i j hij).2, hp]
  have hall := buildAllRows_spec phase inPlace inNet hin_w edgeIdxOf hedge_in n (le_refl n)
  rcases hall with ⟨hlen, hcnt, hv, _, hsome⟩
  rcases hsome (by omega) with ⟨outWire, _, houtLt, _, _, heval⟩
  let gs := (buildAllRows phase edgeIdxOf n (le_refl n)).1
  let C : BinaryCircuit := ⟨gs.map AGate.gate, outWire⟩
  let place := placeOf h inPlace gs
  let net := netOf h inNet gs
  refine ⟨C, place, net, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (gs.map AGate.gate).length ≤ 5 * n ^ 2
    rw [List.length_map]
    calc gs.length ≤ n * (5 * n) := hlen
      _ = 5 * n ^ 2 := by ring
  · change outWire < h + (gs.map AGate.gate).length
    rw [List.length_map]
    exact houtLt
  · intro G hGE w
    let wList := (List.ofFn (fun i : Fin n => List.ofFn (w i))).flatten
    have hlen_inp : (data_std layout phase G ++ wList).length = m + 2 * n := by
      rw [List.length_append, show (data_std layout phase G).length = m by simp [data_std, m],
        flatten_ofFn_length]
    change ((BinaryCircuit.mk (gs.map AGate.gate) 0).wires (data_std layout phase G ++ wList)).getD outWire false = true ↔ _
    rw [heval (data_std layout phase G ++ wList) hlen_inp]
    have hget_w : ∀ (a : Fin n) (b : Fin 2),
        (data_std layout phase G ++ wList).getD (m + 2 * a.val + b.val) false = w a b := by
      intro a b
      have hlen_d : (data_std layout phase G).length = m := by simp [data_std, m]
      rw [list_getD_append_right _ _ _ _ (by omega), hlen_d]
      have hsub : m + 2 * a.val + b.val - m = 2 * a.val + b.val := by omega
      rw [hsub]
      exact flatten_ofFn_getD w a b
    have hget_e : ∀ (i j : Fin n) (hij : i < j),
        (data_std layout phase G ++ wList).getD (edgeIdxOf i j hij).val false =
          (decide (({i, j} : Finset (Fin n)) ∈ G) != phase {i, j}) := by
      intro i j hij
      have hlt : (edgeIdxOf i j hij).val < (data_std layout phase G).length := by simp [data_std, m]
      rw [list_getD_append_left _ _ _ _ hlt, List.getD_eq_getElem _ _ hlt]
      simp only [data_std, List.getElem_map]
      have hge : layout[(edgeIdxOf i j hij).val]'(by exact (edgeIdxOf i j hij).2) = {i, j} := by
        simpa [List.get_eq_getElem] using hedgeIdxOf_spec i j hij
      rw [hge]
    dsimp only [code_std]
    rw [proper_iff_bits G hGE w]
    constructor
    · rintro ⟨hval, hedge⟩
      refine ⟨fun i => ?_, fun i j hij hmemG => ?_⟩
      · have h0 := hval i i.2
        have hw0 := hget_w i 0
        have hw1 := hget_w i 1
        simp only [Fin.val_zero, add_zero, Fin.val_one] at hw0 hw1
        rwa [hw0, hw1] at h0
      · have h0 := hedge i j hij i.2
        rw [hget_e i j hij] at h0
        have hw_i0 := hget_w i 0
        have hw_i1 := hget_w i 1
        have hw_j0 := hget_w j 0
        have hw_j1 := hget_w j 1
        simp only [Fin.val_zero, add_zero, Fin.val_one] at hw_i0 hw_i1 hw_j0 hw_j1
        rw [hw_i0, hw_i1, hw_j0, hw_j1] at h0
        have hdec : decide (({i, j} : Finset (Fin n)) ∈ G) = true := decide_eq_true hmemG
        rw [hdec] at h0
        exact bool_edge_helper (phase {i, j}) _ h0
    · rintro ⟨hval, hedge⟩
      refine ⟨fun i _ => ?_, fun i j hij _ => ?_⟩
      · have hw0 := hget_w i 0
        have hw1 := hget_w i 1
        simp only [Fin.val_zero, add_zero, Fin.val_one] at hw0 hw1
        rw [hw0, hw1]
        exact hval i
      · rw [hget_e i j hij]
        have hw_i0 := hget_w i 0
        have hw_i1 := hget_w i 1
        have hw_j0 := hget_w j 0
        have hw_j1 := hget_w j 1
        simp only [Fin.val_zero, add_zero, Fin.val_one] at hw_i0 hw_i1 hw_j0 hw_j1
        rw [hw_i0, hw_i1, hw_j0, hw_j1]
        by_cases hmemG : ({i, j} : Finset (Fin n)) ∈ G
        · have hdiff := hedge i j hij hmemG
          rw [hdiff]
          simp
        · have hdec : decide (({i, j} : Finset (Fin n)) ∈ G) = false := decide_eq_false hmemG
          rw [hdec]
          cases phase {i, j} <;> simp
  · intro t i j hij hget
    change placeOf h inPlace gs t.val = cellPt i j
    unfold placeOf
    rw [if_pos (by have := t.2; omega)]
    exact hinPlace_t t i j hij hget
  · intro i j
    change placeOf h inPlace gs (m + 2 * i.val + j.val) = cellPt i i
    unfold placeOf
    rw [if_pos (by have := i.2; have := j.2; omega)]
    exact (hin_w i j).1
  · intro u hu
    change netOf h inNet gs u ⊆ gridU n ∧ placeOf h inPlace gs u ∈ netOf h inNet gs u
    unfold netOf placeOf
    by_cases huh : u < h
    · rw [if_pos huh, if_pos huh]
      by_cases hum : u < m
      · simp only [inNet, dif_pos hum]
        refine ⟨?_, Finset.mem_singleton_self _⟩
        intro x hx
        rw [Finset.mem_singleton] at hx
        rw [hx]
        simp only [inPlace, dif_pos hum]
        exact cellPtNat_mem_gridU
          (hpair_of_t ⟨u, hum⟩).choose.2 (hpair_of_t ⟨u, hum⟩).choose_spec.choose.2
      · simp only [inNet, inPlace, dif_neg hum]
        have hdiv_lt : (u - m) / 2 < n := by omega
        exact ⟨lNet_subset_gridU hdiv_lt, lNet_mem_diag hdiv_lt⟩
    · rw [if_neg huh, if_neg huh]
      have hidx : u - h < gs.length := by
        simp only [C, BinaryCircuit.size, List.length_map] at hu
        omega
      rw [List.getD_eq_getElem _ _ hidx]
      exact hv.1 (gs[u - h]'hidx) (List.getElem_mem hidx)
  · intro t u hu
    have hlt_gs : t.val < gs.length := by simpa [C] using t.2
    have hgt : (C.gates.get t) = (gs.get ⟨t.val, hlt_gs⟩).gate := by
      simp [C, List.get_eq_getElem]
    rw [hgt] at hu
    have hpl_t : place (h + t.val) = (gs.get ⟨t.val, hlt_gs⟩).pos := by
      change placeOf h inPlace gs (h + t.val) = _
      unfold placeOf
      rw [if_neg (by omega)]
      have hsub : h + t.val - h = t.val := by omega
      rw [hsub, List.getD_eq_getElem _ _ hlt_gs]
      rfl
    rw [hpl_t]
    exact hv.2 ⟨t.val, hlt_gs⟩ u hu
  · intro x hx
    simp only [gridU, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at hx
    rcases hx with ⟨r, c, rfl⟩
    have hsz : C.size = gs.length := by simp [C, BinaryCircuit.size]
    rw [hsz]
    change ((Finset.range (h + gs.length)).filter (fun u => cellPtNat r.val c.val ∈ netOf h inNet gs u)).card ≤ 12
    rw [filter_range_netOf_card h inNet gs (cellPtNat r.val c.val)]
    have hgate_cnt : gs.countP (fun ag => decide (cellPtNat r.val c.val ∈ ag.gnet)) ≤
        (if r.val < n ∧ r.val < c.val ∧ c.val < n then 6 else 0) +
        (if r.val < n ∧ r.val = c.val then 4 else 0) +
        (if 0 < r.val ∧ r.val ≤ n ∧ r.val = c.val then 1 else 0) +
        (if c.val < n ∧ r.val = c.val + 1 then 1 else 0) := hcnt r.val c.val
    have hin_split : ((Finset.range h).filter (fun u => cellPtNat r.val c.val ∈ inNet u)).card =
        ((Finset.range m).filter (fun u => cellPtNat r.val c.val ∈ inNet u)).card +
        ((Finset.Ico m (m + 2 * n)).filter (fun u => cellPtNat r.val c.val ∈ inNet u)).card := by
      have hunion : Finset.range m ∪ Finset.Ico m (m + 2 * n) = Finset.range h := by
        ext u
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico, h]
        omega
      have hdisj : Disjoint (Finset.range m) (Finset.Ico m (m + 2 * n)) := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
        omega
      rw [← hunion, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    have hedge_card : ((Finset.range m).filter (fun u => cellPtNat r.val c.val ∈ inNet u)).card ≤
        if r.val < c.val then 1 else 0 := by
      by_cases hrc : r.val < c.val
      · rw [if_pos hrc]
        apply Finset.card_le_one.mpr
        intro u₁ hu₁ u₂ hu₂
        simp only [Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
        have h1 : cellPtNat r.val c.val = inPlace u₁ := by
          have := hu₁.2; simp only [inNet, dif_pos hu₁.1, Finset.mem_singleton] at this; exact this
        have h2 : cellPtNat r.val c.val = inPlace u₂ := by
          have := hu₂.2; simp only [inNet, dif_pos hu₂.1, Finset.mem_singleton] at this; exact this
        have heq1 : layout.get ⟨u₁, hu₁.1⟩ = {r, c} := by
          simp only [inPlace, dif_pos hu₁.1] at h1
          rcases cellPtNat_inj h1 with ⟨ha, hb⟩
          have hsp := (hpair_of_t ⟨u₁, hu₁.1⟩).choose_spec.choose_spec.2
          have ha' : (hpair_of_t ⟨u₁, hu₁.1⟩).choose = r := Fin.ext ha.symm
          have hb' : (hpair_of_t ⟨u₁, hu₁.1⟩).choose_spec.choose = c := Fin.ext hb.symm
          rw [hsp]
          exact congrArg₂ (fun x y => ({x, y} : Finset (Fin n))) ha' hb'
        have heq2 : layout.get ⟨u₂, hu₂.1⟩ = {r, c} := by
          simp only [inPlace, dif_pos hu₂.1] at h2
          rcases cellPtNat_inj h2 with ⟨ha, hb⟩
          have hsp := (hpair_of_t ⟨u₂, hu₂.1⟩).choose_spec.choose_spec.2
          have ha' : (hpair_of_t ⟨u₂, hu₂.1⟩).choose = r := Fin.ext ha.symm
          have hb' : (hpair_of_t ⟨u₂, hu₂.1⟩).choose_spec.choose = c := Fin.ext hb.symm
          rw [hsp]
          exact congrArg₂ (fun x y => ({x, y} : Finset (Fin n))) ha' hb'
        have hget_eq : layout.get ⟨u₁, hu₁.1⟩ = layout.get ⟨u₂, hu₂.1⟩ := heq1.trans heq2.symm
        exact congrArg Fin.val ((List.Nodup.get_inj_iff hnodup).mp hget_eq)
      · rw [if_neg hrc, Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_range] at hu
        have hm := hu.2
        simp only [inNet, inPlace, dif_pos hu.1, Finset.mem_singleton] at hm
        rcases cellPtNat_inj hm with ⟨ha, hb⟩
        have hlt := (hpair_of_t ⟨u, hu.1⟩).choose_spec.choose_spec.1
        have : (hpair_of_t ⟨u, hu.1⟩).choose.val < (hpair_of_t ⟨u, hu.1⟩).choose_spec.choose.val := hlt
        omega
    have hw_card : ((Finset.Ico m (m + 2 * n)).filter (fun u => cellPtNat r.val c.val ∈ inNet u)).card ≤
        if r.val < c.val then 4 else if r.val = c.val then 2 else 0 := by
      by_cases hrc : r.val < c.val
      · rw [if_pos hrc]
        have hsub : (Finset.Ico m (m + 2 * n)).filter (fun u => cellPtNat r.val c.val ∈ inNet u) ⊆
            {m + 2 * r.val, m + 2 * r.val + 1, m + 2 * c.val, m + 2 * c.val + 1} := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_Ico] at hu
          have hnot : ¬ u < m := by omega
          have hm := hu.2
          simp only [inNet, dif_neg hnot] at hm
          have hdiv_lt : (u - m) / 2 < n := by omega
          rw [mem_lNet_iff hdiv_lt r.val c.val] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hm with ⟨hr, _, _⟩ | ⟨hc, _⟩ <;> omega
        calc ((Finset.Ico m (m + 2 * n)).filter (fun u => cellPtNat r.val c.val ∈ inNet u)).card
            ≤ ({m + 2 * r.val, m + 2 * r.val + 1, m + 2 * c.val, m + 2 * c.val + 1} : Finset ℕ).card :=
              Finset.card_le_card hsub
          _ ≤ 4 := by
              calc ({m + 2 * r.val, m + 2 * r.val + 1, m + 2 * c.val, m + 2 * c.val + 1} : Finset ℕ).card
                  ≤ ({m + 2 * r.val + 1, m + 2 * c.val, m + 2 * c.val + 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
                _ ≤ ({m + 2 * c.val, m + 2 * c.val + 1} : Finset ℕ).card + 1 + 1 := by linarith [Finset.card_insert_le (m + 2 * r.val + 1) {m + 2 * c.val, m + 2 * c.val + 1}]
                _ ≤ ({m + 2 * c.val + 1} : Finset ℕ).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le (m + 2 * c.val) {m + 2 * c.val + 1}]
                _ = 4 := by simp
      · by_cases hreq : r.val = c.val
        · rw [if_neg hrc, if_pos hreq]
          have hsub : (Finset.Ico m (m + 2 * n)).filter (fun u => cellPtNat r.val c.val ∈ inNet u) ⊆
              {m + 2 * r.val, m + 2 * r.val + 1} := by
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_Ico] at hu
            have hnot : ¬ u < m := by omega
            have hm := hu.2
            simp only [inNet, dif_neg hnot] at hm
            have hdiv_lt : (u - m) / 2 < n := by omega
            rw [mem_lNet_iff hdiv_lt r.val c.val] at hm
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hm with ⟨hr, _, _⟩ | ⟨hc, _⟩ <;> omega
          calc ((Finset.Ico m (m + 2 * n)).filter (fun u => cellPtNat r.val c.val ∈ inNet u)).card
              ≤ ({m + 2 * r.val, m + 2 * r.val + 1} : Finset ℕ).card := Finset.card_le_card hsub
            _ ≤ ({m + 2 * r.val + 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
            _ = 2 := by simp
        · rw [if_neg hrc, if_neg hreq, Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_Ico] at hu
          have hnot : ¬ u < m := by omega
          have hm := hu.2
          simp only [inNet, dif_neg hnot] at hm
          have hdiv_lt : (u - m) / 2 < n := by omega
          rw [mem_lNet_iff hdiv_lt r.val c.val] at hm
          rcases hm with ⟨hr, hle, _⟩ | ⟨hc, hle⟩ <;> omega
    rw [hin_split]
    have hrn : r.val < n := r.2
    have hcn : c.val < n := c.2
    rcases lt_trichotomy r.val c.val with hlt | heq | hgt
    · have hne : ¬ r.val = c.val := ne_of_lt hlt
      have hns : ¬ r.val = c.val + 1 := by omega
      simp only [hlt, hrn, hcn, hne, hns, true_and, and_true, false_and, and_false, ↓reduceIte] at hedge_card hw_card hgate_cnt
      omega
    · have hcle : c.val ≤ n := le_of_lt hcn
      have hcl : ¬ c.val < c.val := lt_irrefl _
      have hcs : ¬ c.val = c.val + 1 := by omega
      by_cases hc0 : 0 < c.val <;>
        simp only [heq, hcn, hc0, hcl, hcs, hcle, eq_self_iff_true, true_and, and_true, false_and, and_false, ↓reduceIte] at hedge_card hw_card hgate_cnt ⊢ <;>
        omega
    · have hne : ¬ r.val = c.val := ne_of_gt hgt
      have hnl : ¬ r.val < c.val := not_lt.mpr (le_of_lt hgt)
      by_cases hsub : r.val = c.val + 1
      · have hne' : ¬ c.val + 1 = c.val := by omega
        have hnl' : ¬ c.val + 1 < c.val := by omega
        simp only [hsub, hcn, hne', hnl', eq_self_iff_true, true_and, and_true, false_and, and_false, ↓reduceIte] at hedge_card hw_card hgate_cnt ⊢
        omega
      · simp only [hsub, hrn, hcn, hne, hnl, true_and, and_true, false_and, and_false, ↓reduceIte] at hedge_card hw_card hgate_cnt ⊢
        omega

end MainConstruction

end PEqualNP.Outside.L_lib_2880

theorem PEqualNP.Outside.L_lib_2880 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ n : Nat, 1 ≤ n →
    let E := (Finset.univ : Finset (Finset (Fin n))).filter (fun e => e.card = 2)
    let proper := fun (G : Finset (Finset (Fin n))) (c : Fin n → Fin 3) =>
      ∀ e ∈ G, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → c u ≠ c v
    ∀ (layout : List (Finset (Fin n))) (phase : Finset (Fin n) → Bool),
      layout.Nodup → layout.toFinset = E →
      let m := layout.length
      let data := fun G : Finset (Finset (Fin n)) => layout.map (fun e => decide (e ∈ G) != phase e)
      let code := fun (a : Fin 3) (j : Fin 2) =>
        if j.val = 0 then decide (a.val = 1) else decide (a.val = 2)
      let h := m + 2*n
      let Cell := ℤ × ℤ
      let adj := fun (x y : Cell) => (x.1-y.1).natAbs + (x.2-y.2).natAbs = 1
      let point := fun (i j : Fin n) => ((i.val : ℤ), (j.val : ℤ))
      let U := (Finset.univ : Finset (Fin n × Fin n)).image (fun p => point p.1 p.2)
      ∃ (C : PEqualNP.MetaComplexity.BinaryCircuit) (place : Nat → Cell) (net : Nat → Finset Cell),
        C.size ≤ 5*n^2 ∧ C.output < h+C.size ∧
        (∀ G ⊆ E, ∀ w : Fin n → Fin 2 → Bool,
          C.eval (data G ++ (List.ofFn (fun i : Fin n => List.ofFn (w i))).flatten) = true ↔
            ∃ c : Fin n → Fin 3, proper G c ∧ ∀ i j, w i j = code (c i) j) ∧
        (∀ t : Fin m, ∀ i j : Fin n, i < j → layout.get t = {i,j} → place t.val = point i j) ∧
        (∀ (i : Fin n) (j : Fin 2), place (m+2*i.val+j.val) = point i i) ∧
        (∀ u < h+C.size, net u ⊆ U ∧ place u ∈ net u) ∧
        (∀ t : Fin C.gates.length, ∀ u : Nat, (u = (C.gates.get t).left ∨ u = (C.gates.get t).right) →
          u < h+t.val ∧ place (h+t.val) ∈ net u ∧
            Relation.ReflTransGen (fun x y : Cell => x ∈ net u ∧ y ∈ net u ∧ adj x y)
              (place u) (place (h+t.val))) ∧
        ∀ x ∈ U, ((Finset.range (h+C.size)).filter (fun u => x ∈ net u)).card ≤ 12
  ) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n hn E proper layout phase hnodup htoFin m data code h Cell adj point U
  have hE_eq : E = PEqualNP.Outside.L_lib_2880.E_std n := by
    ext e
    simp [E, PEqualNP.Outside.L_lib_2880.E_std]
  have hU_eq : U = PEqualNP.Outside.L_lib_2880.gridU n := by
    ext x
    simp [U, point, PEqualNP.Outside.L_lib_2880.gridU, PEqualNP.Outside.L_lib_2880.cellPt]
  have htoFin' : PEqualNP.Outside.L_lib_2880.toFinset_std layout = PEqualNP.Outside.L_lib_2880.E_std n := by
    ext e
    have h1 : e ∈ layout.toFinset ↔ e ∈ E := by rw [htoFin]
    simp only [PEqualNP.Outside.L_lib_2880.toFinset_std, List.mem_toFinset] at h1 ⊢
    rw [← hE_eq]
    exact h1
  rcases PEqualNP.Outside.L_lib_2880.main_theorem n hn layout phase hnodup htoFin' with
    ⟨C, place, net, hsz, hout, heval, hpl_e, hpl_w, hnet_sub, hreach, hcong⟩
  refine ⟨C, place, net, hsz, hout, ?_, ?_, hpl_w, ?_, hreach, ?_⟩
  · intro G hGE w
    have hdata_eq : data G = PEqualNP.Outside.L_lib_2880.data_std layout phase G := by
      simp only [data, PEqualNP.Outside.L_lib_2880.data_std]
      congr 1
      funext e
      by_cases hm : e ∈ G <;> cases phase e <;> simp [hm]
    have hcode_eq : ∀ a j, code a j = PEqualNP.Outside.L_lib_2880.code_std a j := by
      intro a j
      dsimp only [code, PEqualNP.Outside.L_lib_2880.code_std]
      split_ifs <;> simp [decide_eq_decide]
    rw [hdata_eq, heval G (hE_eq ▸ hGE) w]
    simp only [proper, hcode_eq]
  · intro t i j hij hget
    have hpair : ({i, j} : Finset (Fin n)) = PEqualNP.Outside.L_lib_2880.finPair i j := by
      ext z
      simp [PEqualNP.Outside.L_lib_2880.finPair]
    exact hpl_e t i j hij (hget.trans hpair)
  · intro u hu
    rw [hU_eq]
    exact hnet_sub u hu
  · intro x hx
    rw [hU_eq] at hx
    convert hcong x hx
