import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_785
open PEqualNP.CircuitLowerBounds
open Finset

abbrev Pt := Fin 64

def bit (p : Pt) (c : ℕ) : Bool := p.val.testBit c

def lit (i : ℕ) (p : Pt) : Bool := if i < 6 then bit p i else !(bit p (i - 6))

def triB (p : Pt) : Bool :=
  (bit p 0 && bit p 1 && bit p 2) || (bit p 0 && bit p 3 && bit p 4) ||
  (bit p 1 && bit p 3 && bit p 5) || (bit p 2 && bit p 4 && bit p 5)

def InSpan (L : List Pt) (t : Pt) : Bool :=
  (List.range 6).all fun c => L.any fun a => bit a c == bit t c

def Cube (h : Pt → Bool) : Prop :=
  ∀ L : List Pt, L ≠ [] → (∀ a ∈ L, h a = true) → ∀ t, InSpan L t = true → h t = true

def Clause (h : Pt → Bool) : Prop := Cube (fun p => !h p)

def Tp : Fin 4 → Pt := ![7, 25, 42, 52]
def Mf : Fin 7 → Pt := ![11, 21, 30, 38, 45, 51, 56]

def OWL : List (List Pt) := [[0, 0, 0, 0, 0], [1, 11, 13, 19, 21], [2, 11, 14, 35, 38], [4, 21, 22, 37, 38], [1, 11, 13, 19, 21], [0, 0, 0, 0, 0], [8, 11, 26, 41, 56], [16, 21, 28, 49, 56], [2, 11, 14, 35, 38], [8, 11, 26, 41, 56], [0, 0, 0, 0, 0], [32, 38, 44, 50, 56], [4, 21, 22, 37, 38], [16, 21, 28, 49, 56], [32, 38, 44, 50, 56], [0, 0, 0, 0, 0]]
def FCL : List (List Pt) := [[1, 6], [1, 24], [2, 40], [4, 48]]
def W1L : List (List Pt) := [[], [], [], [7, 25], [], [15, 27], [23, 29], [7, 25], [], [7, 42], [7, 52], [7, 25], [46, 54], [7, 27], [7, 29], [7, 25], [], [15, 43], [29, 53], [7, 25], [15, 60], [15, 25], [7, 29], [7, 25], [39, 46], [7, 42], [7, 29], [7, 25], [7, 46], [7, 25], [7, 29], [7, 25], [], [27, 43], [23, 53], [7, 25], [23, 58], [7, 27], [23, 25], [7, 25], [39, 54], [7, 27], [7, 52], [7, 25], [7, 42], [7, 27], [7, 25], [7, 25], [39, 57], [7, 25], [7, 25], [7, 25], [7, 57], [7, 25], [7, 25], [7, 25], [39, 42], [7, 25], [7, 25], [7, 25], [7, 42], [7, 25], [7, 25], [7, 25], [], [25, 42], [25, 52], [7, 25], [58, 60], [15, 25], [23, 25], [7, 25], [42, 52], [7, 25], [7, 25], [7, 25], [42, 52], [7, 25], [7, 25], [7, 25], [57, 60], [15, 25], [25, 52], [7, 25], [15, 57], [15, 25], [7, 25], [7, 25], [39, 42], [7, 25], [7, 25], [7, 25], [7, 42], [7, 25], [7, 25], [7, 25], [57, 58], [25, 42], [23, 25], [7, 25], [23, 57], [7, 25], [23, 25], [7, 25], [39, 42], [7, 25], [7, 25], [7, 25], [7, 42], [7, 25], [7, 25], [7, 25], [39, 57], [7, 25], [7, 25], [7, 25], [7, 57], [7, 25], [7, 25], [7, 25], [39, 42], [7, 25], [7, 25], [7, 25], [7, 42], [7, 25], [7, 25], [7, 25]]
def W2L : List (List Pt) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [7, 25, 42], [], [], [], [], [], [], [], [7, 25, 42], [], [], [], [7, 25, 42], [], [7, 25, 42], [7, 29, 46], [7, 25, 42], [], [], [], [], [], [], [], [7, 25, 42], [], [], [], [7, 25, 42], [], [7, 27, 42], [7, 25, 46], [7, 25, 42], [], [], [], [7, 25, 43], [], [7, 25, 42], [7, 25, 52], [7, 25, 42], [], [7, 25, 42], [7, 25, 46], [7, 25, 42], [7, 42, 52], [7, 25, 42], [7, 25, 46], [7, 25, 42], [], [], [], [], [], [], [], [7, 25, 42], [], [], [], [7, 25, 42], [], [7, 25, 42], [7, 25, 42], [7, 25, 42], [], [], [], [7, 25, 42], [], [15, 25, 42], [7, 25, 52], [7, 25, 42], [], [7, 25, 42], [7, 25, 42], [7, 25, 42], [7, 42, 52], [7, 25, 42], [7, 25, 42], [7, 25, 42], [], [], [], [7, 25, 42], [], [7, 25, 42], [23, 25, 52], [7, 25, 42], [], [7, 25, 42], [7, 25, 42], [7, 25, 42], [7, 42, 52], [7, 25, 42], [7, 25, 42], [7, 25, 42], [], [7, 25, 42], [7, 25, 52], [7, 25, 42], [7, 57, 58], [7, 25, 42], [7, 25, 52], [7, 25, 42], [39, 42, 52], [7, 25, 42], [7, 25, 42], [7, 25, 42], [7, 42, 52], [7, 25, 42], [7, 25, 42], [7, 25, 42]]
def W3 : List Pt := [7, 25, 42, 52]

def OW (t u : Fin 4) (k : Fin 5) : Pt := ((OWL.getD (4 * t.val + u.val) []).getD k.val 0)
def FC (t : Fin 4) : List Pt := FCL.getD t.val []
def code (r : Fin 7 → Bool) : ℕ := (List.finRange 7).foldr (fun m s => (if r m then 2 ^ m.val else 0) + s) 0
def MfL (r : Fin 7 → Bool) : List Pt := ((List.finRange 7).filter r).map Mf
def W1 (r : Fin 7 → Bool) : List Pt := W1L.getD (code r) []
def W2 (r : Fin 7 → Bool) : List Pt := W2L.getD (code r) []

def GoodW (r : Fin 7 → Bool) (W : List Pt) : Bool :=
  W.Nodup && W.all (fun w => triB w && InSpan (MfL r) w) &&
  W.all (fun w1 => W.all (fun w2 => w1 == w2 || (List.finRange 7).any (fun m => r m && InSpan [w1, w2] (Mf m))))

theorem fA : ∀ i : Fin 12, ∃ p : Pt, lit i p = true ∧ triB p = false := by decide +kernel
theorem fB : ∀ i : Fin 12, ∃ p : Pt, triB p = true ∧ lit i p = false := by decide +kernel
theorem fT : ∀ t : Fin 4, triB (Tp t) = true := by decide +kernel
theorem fM : ∀ m : Fin 7, triB (Mf m) = false := by decide +kernel
theorem fTinj : ∀ t u : Fin 4, Tp t = Tp u → t = u := by decide +kernel
theorem fC : ∀ t : Fin 4, FC t ≠ [] ∧ (∀ a ∈ FC t, triB a = false) ∧ InSpan (FC t) (Tp t) = true := by
  decide +kernel
theorem fD : ∀ m : Fin 7, InSpan [Tp 0, Tp 1, Tp 2, Tp 3] (Mf m) = true := by decide +kernel
theorem fE1 : ∀ t u : Fin 4, t ≠ u → ∀ k : Fin 5,
    InSpan [Tp t, Tp u] (OW t u k) = true ∧ triB (OW t u k) = false := by decide +kernel
theorem fE2 : ∀ t u : Fin 4, t ≠ u → ∀ col : Fin 5 → Bool, ∃ a b c : Fin 5, col a = col b ∧ col b = col c ∧
    (InSpan [OW t u a, OW t u b, OW t u c] (Tp t) = true ∨
     InSpan [OW t u a, OW t u b, OW t u c] (Tp u) = true) := by decide +kernel
theorem fF1 : ∀ r : Fin 7 → Bool, 2 ≤ ((Finset.univ : Finset (Fin 7)).filter (fun m => r m = true)).card →
    GoodW r (W1 r) = true ∧ (W1 r).length = 2 := by decide +kernel
theorem fF2 : ∀ r : Fin 7 → Bool, 4 ≤ ((Finset.univ : Finset (Fin 7)).filter (fun m => r m = true)).card →
    GoodW r (W2 r) = true ∧ (W2 r).length = 3 := by decide +kernel
theorem fF3 : GoodW (fun _ => true) W3 = true ∧ W3.length = 4 := by decide +kernel

def gstp {α : Type} (d : α) (F : Gate → List α → α) (w : List α) (g : Gate) : List α :=
  w ++ [F g (g.inputs.map fun i => w.getD i d)]

theorem gfold_prefix {α : Type} (d : α) (F : Gate → List α → α) (gs : List Gate) (w : List α) :
    ∃ r, gs.foldl (gstp d F) w = w ++ r ∧ (gs.foldl (gstp d F) w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    obtain ⟨r, hr, hl⟩ := ih (gstp d F w g)
    refine ⟨[F g (g.inputs.map fun i => w.getD i d)] ++ r, ?_, ?_⟩
    · rw [List.foldl_cons, hr]; simp [gstp]
    · rw [List.foldl_cons, hl]; simp [gstp]; omega

theorem ggetD_lt {α : Type} (d : α) (w r : List α) (i : ℕ) (h : i < w.length) :
    (w ++ r).getD i d = w.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem gfold_gate {α : Type} (d : α) (F : Gate → List α → α) (gs : List Gate) (y : List α)
    (j : ℕ) (hj : j < gs.length) :
    (gs.foldl (gstp d F) y).getD (y.length + j) d =
      F gs[j] (gs[j].inputs.map fun i =>
        if i < y.length + j then (gs.foldl (gstp d F) y).getD i d else d) := by
  have hsplit : gs = gs.take j ++ (gs[j] :: gs.drop (j+1)) := by simp
  set w := (gs.take j).foldl (gstp d F) y with hw
  have hwl : w.length = y.length + j := by
    obtain ⟨_, _, hl⟩ := gfold_prefix d F (gs.take j) y
    rw [hw, hl]; simp; omega
  have key : gs.foldl (gstp d F) y = (gs[j] :: gs.drop (j+1)).foldl (gstp d F) w := by
    conv_lhs => rw [hsplit]
    rw [List.foldl_append]
  rw [key, List.foldl_cons]
  obtain ⟨r, hr, _⟩ := gfold_prefix d F (gs.drop (j+1)) (gstp d F w gs[j])
  rw [hr]
  simp only [gstp, List.append_assoc]
  rw [← hwl]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero, Option.getD_some]
  congr 1
  apply List.map_congr_left
  intro i _
  split_ifs with hi
  · rw [ggetD_lt _ _ _ _ hi]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

theorem gfold_low {α : Type} (d : α) (F : Gate → List α → α) (gs : List Gate) (y : List α)
    (i : ℕ) (hi : i < y.length) : (gs.foldl (gstp d F) y).getD i d = y.getD i d := by
  obtain ⟨r, hr, _⟩ := gfold_prefix d F gs y
  rw [hr, ggetD_lt _ _ _ _ hi]

theorem gfold_high {α : Type} (d : α) (F : Gate → List α → α) (gs : List Gate) (y : List α)
    (i : ℕ) (hi : y.length + gs.length ≤ i) : (gs.foldl (gstp d F) y).getD i d = d := by
  obtain ⟨_, _, hl⟩ := gfold_prefix d F gs y
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

def xs (p : Pt) : List Bool := [bit p 0, bit p 1, bit p 2, bit p 3, bit p 4, bit p 5]
def inp (p : Pt) : List Bool := xs p ++ (xs p).map (fun b => !b)

theorem inp_length (p : Pt) : (inp p).length = 12 := rfl

theorem inp_getD (p : Pt) (i : ℕ) (hi : i < 12) : (inp p).getD i false = lit i p := by
  interval_cases i <;> simp [inp, xs, lit]

def V (C : Circuit) (ι : ℕ) (p : Pt) : Bool := (C.wires (inp p)).getD ι false
def Dp (C : Circuit) (ι : ℕ) : ℕ := (C.depths 12).getD ι 0
def isG (C : Circuit) (ι : ℕ) : Prop := 12 ≤ ι ∧ ι < 12 + C.gates.length
def opw (C : Circuit) (ι : ℕ) : GateOp := (C.gates[ι - 12]?.map Gate.op).getD .and
def insw (C : Circuit) (ι : ℕ) : List ℕ := (C.gates[ι - 12]?.map Gate.inputs).getD []
def cvf (C : Circuit) (ι i : ℕ) (p : Pt) : Bool := decide (i < ι) && V C i p

theorem wires_g (C : Circuit) (y : List Bool) :
    C.wires y = C.gates.foldl (gstp false (fun g l => g.op.eval l)) y := rfl

theorem depths_g (C : Circuit) (N : ℕ) :
    C.depths N = C.gates.foldl (gstp 0 (fun _ l => l.foldr max 0 + 1)) (List.replicate N 0) := rfl

theorem V_low (C : Circuit) {ι : ℕ} (h : ι < 12) (p : Pt) : V C ι p = lit ι p := by
  unfold V; rw [wires_g, gfold_low _ _ _ _ _ (by rw [inp_length]; exact h), inp_getD _ _ h]

theorem V_high (C : Circuit) {ι : ℕ} (h : 12 + C.gates.length ≤ ι) (p : Pt) : V C ι p = false := by
  unfold V; rw [wires_g, gfold_high _ _ _ _ _ (by rw [inp_length]; exact h)]

theorem D_low (C : Circuit) {ι : ℕ} (h : ι < 12) : Dp C ι = 0 := by
  unfold Dp; rw [depths_g, gfold_low _ _ _ _ _ (by simp; exact h)]
  interval_cases ι <;> rfl

theorem D_high (C : Circuit) {ι : ℕ} (h : 12 + C.gates.length ≤ ι) : Dp C ι = 0 := by
  unfold Dp; rw [depths_g, gfold_high _ _ _ _ _ (by simp; exact h)]

theorem V_gate (C : Circuit) {ι : ℕ} (h : isG C ι) (p : Pt) :
    V C ι p = (opw C ι).eval ((insw C ι).map fun i => cvf C ι i p) := by
  obtain ⟨h1, h2⟩ := h
  have hj : ι - 12 < C.gates.length := by omega
  have := gfold_gate false (fun g l => g.op.eval l) C.gates (inp p) (ι - 12) hj
  rw [inp_length, show 12 + (ι - 12) = ι by omega] at this
  unfold V; rw [wires_g, this]
  simp only [opw, insw, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  congr 1
  apply List.map_congr_left
  intro i _
  unfold cvf V; rw [wires_g]
  by_cases hi : i < ι <;> simp [hi]

theorem D_gate (C : Circuit) {ι : ℕ} (h : isG C ι) :
    Dp C ι = ((insw C ι).map fun i => if i < ι then Dp C i else 0).foldr max 0 + 1 := by
  obtain ⟨h1, h2⟩ := h
  have hj : ι - 12 < C.gates.length := by omega
  have := gfold_gate 0 (fun _ l => l.foldr max 0 + 1) C.gates (List.replicate 12 0) (ι - 12) hj
  rw [List.length_replicate, show 12 + (ι - 12) = ι by omega] at this
  unfold Dp; rw [depths_g, this]
  simp only [insw, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]

theorem V_and (C : Circuit) {ι : ℕ} (h : isG C ι) (ho : opw C ι = .and) (p : Pt) :
    V C ι p = (insw C ι).all (fun i => cvf C ι i p) := by
  rw [V_gate C h, ho]; simp [GateOp.eval, List.all_map]

theorem V_or (C : Circuit) {ι : ℕ} (h : isG C ι) (ho : opw C ι = .or) (p : Pt) :
    V C ι p = (insw C ι).any (fun i => cvf C ι i p) := by
  rw [V_gate C h, ho]; simp [GateOp.eval, List.any_map]

theorem dep_child (C : Circuit) {ι i : ℕ} (h : isG C ι) (hi : i ∈ insw C ι) (hlt : i < ι) :
    Dp C i + 1 ≤ Dp C ι := by
  rw [D_gate C h]
  have : Dp C i ≤ ((insw C ι).map fun i => if i < ι then Dp C i else 0).foldr max 0 := by
    apply le_foldr_max; rw [List.mem_map]; exact ⟨i, hi, by simp [hlt]⟩
  omega

theorem dep_pos (C : Circuit) {ι : ℕ} (h : isG C ι) : 1 ≤ Dp C ι := by
  rw [D_gate C h]; omega

theorem nonG (C : Circuit) {ι : ℕ} (h : ¬ isG C ι) :
    Dp C ι = 0 ∧ ((ι < 12 ∧ ∀ p, V C ι p = lit ι p) ∨ ∀ p, V C ι p = false) := by
  unfold isG at h
  by_cases h1 : ι < 12
  · exact ⟨D_low C h1, Or.inl ⟨h1, fun p => V_low C h1 p⟩⟩
  · have h2 : 12 + C.gates.length ≤ ι := by omega
    exact ⟨D_high C h2, Or.inr fun p => V_high C h2 p⟩

theorem isG_of_dep (C : Circuit) {ι : ℕ} (h : 1 ≤ Dp C ι) : isG C ι := by
  by_contra hc; have := (nonG C hc).1; omega

theorem opw_ok (C : Circuit) (hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    {ι : ℕ} (h : isG C ι) : opw C ι = .and ∨ opw C ι = .or := by
  obtain ⟨h1, h2⟩ := h
  have hj : ι - 12 < C.gates.length := by omega
  simp only [opw, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  exact hops _ (List.getElem_mem hj)

theorem cube_const (b : Bool) : Cube (fun _ => b) := by
  intro L hL hall t _
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil L hL
  exact hall a ha

theorem clause_const (b : Bool) : Clause (fun _ => b) := cube_const (!b)

theorem span_bit {L : List Pt} {t : Pt} (hs : InSpan L t = true) {c : ℕ} (hc : c < 6) :
    ∃ a ∈ L, bit a c = bit t c := by
  unfold InSpan at hs
  rw [List.all_eq_true] at hs
  have := hs c (List.mem_range.2 hc)
  rw [List.any_eq_true] at this
  obtain ⟨a, ha, he⟩ := this
  exact ⟨a, ha, by simpa using he⟩

theorem cube_lit {i : ℕ} (hi : i < 12) : Cube (lit i) := by
  intro L _ hall t hs
  by_cases h6 : i < 6
  · obtain ⟨a, ha, he⟩ := span_bit hs h6
    have := hall a ha; simp only [lit, h6, ite_true] at this ⊢; rw [← he]; exact this
  · obtain ⟨a, ha, he⟩ := span_bit hs (show i - 6 < 6 by omega)
    have := hall a ha; simp only [lit, h6, ite_false] at this ⊢; rw [← he]; exact this

theorem clause_lit {i : ℕ} (hi : i < 12) : Clause (lit i) := by
  intro L _ hall t hs
  by_cases h6 : i < 6
  · obtain ⟨a, ha, he⟩ := span_bit hs h6
    have := hall a ha; simp only [lit, h6, ite_true] at this ⊢; rw [← he]; exact this
  · obtain ⟨a, ha, he⟩ := span_bit hs (show i - 6 < 6 by omega)
    have := hall a ha; simp only [lit, h6, ite_false] at this ⊢; rw [← he]; exact this

theorem cube_all (L : List ℕ) (F : ℕ → Pt → Bool) (h : ∀ i ∈ L, Cube (F i)) :
    Cube (fun p => L.all fun i => F i p) := by
  intro M hM hall t hs
  simp only [List.all_eq_true] at hall ⊢
  intro i hi
  exact h i hi M hM (fun a ha => hall a ha i hi) t hs

theorem clause_any (L : List ℕ) (F : ℕ → Pt → Bool) (h : ∀ i ∈ L, Clause (F i)) :
    Clause (fun p => L.any fun i => F i p) := by
  intro M hM hall t hs
  simp only [Bool.not_eq_true', List.any_eq_false] at hall ⊢
  intro i hi
  have := h i hi M hM (fun a ha => by simpa using hall a ha i hi) t hs
  simpa using this

theorem cube_span {h : Pt → Bool} (hc : Cube h) {L : List Pt} (hL : L ≠ []) (hall : ∀ a ∈ L, h a = true)
    {t : Pt} (hs : InSpan L t = true) : h t = true := hc L hL hall t hs

theorem clause_span {h : Pt → Bool} (hc : Clause h) {L : List Pt} (hL : L ≠ [])
    (hall : ∀ a ∈ L, h a = false) {t : Pt} (hs : InSpan L t = true) : h t = false := by
  have := hc L hL (fun a ha => by simp [hall a ha]) t hs
  simpa using this

theorem cc_nonG (C : Circuit) {ι : ℕ} (h : ¬ isG C ι) : Cube (V C ι) ∧ Clause (V C ι) := by
  rcases (nonG C h).2 with ⟨h1, h2⟩ | h2
  · have e : V C ι = lit ι := funext h2
    rw [e]; exact ⟨cube_lit h1, clause_lit h1⟩
  · have e : V C ι = fun _ => false := funext h2
    rw [e]; exact ⟨cube_const _, clause_const _⟩

theorem cvf_low (C : Circuit) {ι i : ℕ} (h : isG C ι) (hd : Dp C ι ≤ 1) (hi : i ∈ insw C ι) :
    Cube (cvf C ι i) ∧ Clause (cvf C ι i) := by
  by_cases hlt : i < ι
  · have := dep_child C h hi hlt
    have hng : ¬ isG C i := fun hg => by have := dep_pos C hg; omega
    have e : cvf C ι i = V C i := funext fun p => by simp [cvf, hlt]
    rw [e]; exact cc_nonG C hng
  · have e : cvf C ι i = fun _ => false := funext fun p => by simp [cvf, hlt]
    rw [e]; exact ⟨cube_const _, clause_const _⟩

theorem lo_cube (C : Circuit) {ι : ℕ} (h : isG C ι) (ho : opw C ι = .and) (hd : Dp C ι ≤ 1) :
    Cube (V C ι) := by
  have e : V C ι = fun p => (insw C ι).all (fun i => cvf C ι i p) := funext (V_and C h ho)
  rw [e]; exact cube_all _ _ (fun i hi => (cvf_low C h hd hi).1)

theorem lo_clause (C : Circuit) {ι : ℕ} (h : isG C ι) (ho : opw C ι = .or) (hd : Dp C ι ≤ 1) :
    Clause (V C ι) := by
  have e : V C ι = fun p => (insw C ι).any (fun i => cvf C ι i p) := funext (V_or C h ho)
  rw [e]; exact clause_any _ _ (fun i hi => (cvf_low C h hd hi).2)

theorem f4 {K D1 D2 : Pt → Bool} (hK : Cube K) (h1 : Clause D1) (h2 : Clause D2)
    (hle : ∀ p, K p = true → D1 p = true → D2 p = true → triB p = true) {t u : Fin 4} (htu : t ≠ u)
    (hKt : K (Tp t) = true) (hKu : K (Tp u) = true) (h1t : D1 (Tp t) = true) (h1u : D1 (Tp u) = true)
    (h2t : D2 (Tp t) = true) (h2u : D2 (Tp u) = true) : False := by
  have hw : ∀ k, K (OW t u k) = true := fun k =>
    cube_span hK (by simp) (by simp [hKt, hKu]) (fE1 t u htu k).1
  have hn : ∀ k, D1 (OW t u k) = false ∨ D2 (OW t u k) = false := by
    intro k
    by_contra hc
    simp only [not_or, Bool.not_eq_false] at hc
    have := hle _ (hw k) hc.1 hc.2
    rw [(fE1 t u htu k).2] at this; cases this
  obtain ⟨a, b, c, hab, hbc, hs⟩ := fE2 t u htu (fun k => D1 (OW t u k))
  cases hca : D1 (OW t u a)
  · have hall : ∀ x ∈ [OW t u a, OW t u b, OW t u c], D1 x = false := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hca
      · rw [← hab]; exact hca
      · rw [← hbc, ← hab]; exact hca
    rcases hs with hs | hs
    · have := clause_span h1 (by simp) hall hs; rw [h1t] at this; cases this
    · have := clause_span h1 (by simp) hall hs; rw [h1u] at this; cases this
  · have hall : ∀ x ∈ [OW t u a, OW t u b, OW t u c], D2 x = false := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      have h1' : ∀ k, D1 (OW t u k) = true → D2 (OW t u k) = false := by
        intro k hk; rcases hn k with h | h
        · rw [hk] at h; cases h
        · exact h
      rcases hx with rfl | rfl | rfl
      · exact h1' a hca
      · exact h1' b (by rw [← hab]; exact hca)
      · exact h1' c (by rw [← hbc, ← hab]; exact hca)
    rcases hs with hs | hs
    · have := clause_span h2 (by simp) hall hs; rw [h2t] at this; cases this
    · have := clause_span h2 (by simp) hall hs; rw [h2u] at this; cases this

theorem pad2 (S : Finset ℕ) (F : ℕ → Pt → Bool) (hS : S.card ≤ 2) (hF : ∀ b ∈ S, Clause (F b)) :
    ∃ D1 D2 : Pt → Bool, Clause D1 ∧ Clause D2 ∧
      ∀ p, ((∀ b ∈ S, F b p = true) ↔ D1 p = true ∧ D2 p = true) := by
  interval_cases h : S.card
  · rw [Finset.card_eq_zero] at h; subst h
    exact ⟨fun _ => true, fun _ => true, clause_const _, clause_const _, by simp⟩
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 h
    exact ⟨F b, fun _ => true, hF b (by simp), clause_const _, by simp⟩
  · obtain ⟨b1, b2, _, rfl⟩ := Finset.card_eq_two.1 h
    exact ⟨F b1, F b2, hF b1 (by simp), hF b2 (by simp), by simp⟩

theorem nonG_le (C : Circuit) {i : ℕ} (h : ¬ isG C i) (hle : ∀ p, V C i p = true → triB p = true)
    {q : Pt} (hq : V C i q = true) : False := by
  rcases (nonG C h).2 with ⟨h1, h2⟩ | h2
  · obtain ⟨p, hp1, hp2⟩ := fA ⟨i, h1⟩
    have := hle p (by rw [h2]; exact hp1); rw [hp2] at this; cases this
  · rw [h2] at hq; cases hq

section OrCase
variable (C : Circuit) (o : ℕ)

noncomputable def Ap : Finset ℕ := by
  classical exact (Finset.range o).filter (fun ι => isG C ι ∧ opw C ι = .and ∧ Dp C ι ≤ 2 ∧
    ∀ p, V C ι p = true → triB p = true)
noncomputable def Bs : Finset ℕ := by
  classical exact (Finset.range o).filter (fun ι => isG C ι ∧ opw C ι = .or ∧ Dp C ι ≤ 1)
noncomputable def Bch (α : ℕ) : Finset ℕ := by
  classical exact (Bs C o).filter (fun b => b ∈ insw C α ∧ b < α)

theorem mem_Ap {ι : ℕ} : ι ∈ Ap C o ↔ ι < o ∧ isG C ι ∧ opw C ι = .and ∧ Dp C ι ≤ 2 ∧
    ∀ p, V C ι p = true → triB p = true := by
  classical simp [Ap]
theorem mem_Bs {ι : ℕ} : ι ∈ Bs C o ↔ ι < o ∧ isG C ι ∧ opw C ι = .or ∧ Dp C ι ≤ 1 := by
  classical simp [Bs]
theorem mem_Bch {α b : ℕ} : b ∈ Bch C o α ↔ b ∈ Bs C o ∧ b ∈ insw C α ∧ b < α := by
  classical simp [Bch]

variable (hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
include hops

theorem acc_from {i : ℕ} (hio : i < o) (hle : ∀ p, V C i p = true → triB p = true) (hd : Dp C i ≤ 2)
    {t : Fin 4} (ht : V C i (Tp t) = true) : ∃ α ∈ Ap C o, V C α (Tp t) = true := by
  by_cases hg : isG C i
  · rcases opw_ok C hops hg with ho | ho
    · exact ⟨i, (mem_Ap C o).2 ⟨hio, hg, ho, hd, hle⟩, ht⟩
    · rw [V_or C hg ho, List.any_eq_true] at ht
      obtain ⟨i', hi', hc⟩ := ht
      simp only [cvf, Bool.and_eq_true, decide_eq_true_eq] at hc
      have hd' := dep_child C hg hi' hc.1
      have hle' : ∀ p, V C i' p = true → triB p = true := by
        intro p hp; apply hle; rw [V_or C hg ho, List.any_eq_true]
        exact ⟨i', hi', by simp [cvf, hc.1, hp]⟩
      by_cases hg' : isG C i'
      · rcases opw_ok C hops hg' with ho' | ho'
        · exact ⟨i', (mem_Ap C o).2 ⟨by omega, hg', ho', by omega, hle'⟩, hc.2⟩
        · exfalso
          have hcl := lo_clause C hg' ho' (by omega)
          obtain ⟨hne, hfa, hsp⟩ := fC t
          have := clause_span hcl hne (fun a ha => by
            cases hv : V C i' a
            · rfl
            · have := hle' a hv; rw [hfa a ha] at this; cases this) hsp
          rw [hc.2] at this; cases this
      · exact (nonG_le C hg' hle' hc.2).elim
  · exact (nonG_le C hg hle ht).elim

theorem acc_one {α : ℕ} (hα : α ∈ Ap C o) (hB : (Bch C o α).card ≤ 2) {t u : Fin 4}
    (ht : V C α (Tp t) = true) (hu : V C α (Tp u) = true) : t = u := by
  obtain ⟨hαo, hg, ho, hd, hle⟩ := (mem_Ap C o).1 hα
  classical
  let K : Pt → Bool := fun p => (insw C α).all (fun i => decide (i ∈ Bch C o α) || cvf C α i p)
  have hK : Cube K := by
    apply cube_all
    intro i hi
    by_cases hb : i ∈ Bch C o α
    · have e : (fun p => decide (i ∈ Bch C o α) || cvf C α i p) = fun _ => true := by
        funext p; simp [hb]
      rw [e]; exact cube_const _
    · have e : (fun p => decide (i ∈ Bch C o α) || cvf C α i p) = cvf C α i := by
        funext p; simp [hb]
      rw [e]
      by_cases hlt : i < α
      · have e2 : cvf C α i = V C i := funext fun p => by simp [cvf, hlt]
        rw [e2]
        have hdi := dep_child C hg hi hlt
        by_cases hgi : isG C i
        · rcases opw_ok C hops hgi with hoi | hoi
          · exact lo_cube C hgi hoi (by omega)
          · exact (hb ((mem_Bch C o).2 ⟨(mem_Bs C o).2 ⟨by omega, hgi, hoi, by omega⟩, hi, hlt⟩)).elim
        · exact (cc_nonG C hgi).1
      · have e2 : cvf C α i = fun _ => false := funext fun p => by simp [cvf, hlt]
        rw [e2]; exact cube_const _
  have hcl : ∀ b ∈ Bch C o α, Clause (V C b) := by
    intro b hb
    obtain ⟨hbB, _, _⟩ := (mem_Bch C o).1 hb
    obtain ⟨_, hgb, hob, hdb⟩ := (mem_Bs C o).1 hbB
    exact lo_clause C hgb hob hdb
  have fwd : ∀ p, V C α p = true → K p = true ∧ ∀ b ∈ Bch C o α, V C b p = true := by
    intro p hp
    rw [V_and C hg ho, List.all_eq_true] at hp
    refine ⟨?_, ?_⟩
    · simp only [K, List.all_eq_true]; intro i hi; simp [hp i hi]
    · intro b hb
      obtain ⟨_, hbi, hblt⟩ := (mem_Bch C o).1 hb
      have := hp b hbi; simp [cvf, hblt] at this; exact this
  have bwd : ∀ p, K p = true → (∀ b ∈ Bch C o α, V C b p = true) → V C α p = true := by
    intro p hK hBp
    rw [V_and C hg ho, List.all_eq_true]
    intro i hi
    simp only [K, List.all_eq_true] at hK
    by_cases hb : i ∈ Bch C o α
    · obtain ⟨_, _, hblt⟩ := (mem_Bch C o).1 hb
      simp [cvf, hblt, hBp i hb]
    · have := hK i hi; simpa [hb] using this
  obtain ⟨D1, D2, h1, h2, hD⟩ := pad2 _ (V C) hB hcl
  by_contra htu
  have ft := fwd _ ht; have fu := fwd _ hu
  have dt := (hD _).1 ft.2; have du := (hD _).1 fu.2
  exact f4 hK h1 h2 (fun p hk hd1 hd2 => hle p (bwd p hk ((hD p).2 ⟨hd1, hd2⟩))) htu
    ft.1 fu.1 dt.1 du.1 dt.2 du.2

theorem or_lb (hgo : isG C o) (hop : opw C o = .or) (hd : Dp C o ≤ 3) (hf : ∀ p, V C o p = triB p) :
    5 ≤ C.gates.length := by
  classical
  have step1 : ∀ t : Fin 4, ∃ α ∈ Ap C o, V C α (Tp t) = true := by
    intro t
    have hv : V C o (Tp t) = true := by rw [hf]; exact fT t
    rw [V_or C hgo hop, List.any_eq_true] at hv
    obtain ⟨i, hi, hc⟩ := hv
    simp only [cvf, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hdi := dep_child C hgo hi hc.1
    refine acc_from C o hops hc.1 ?_ (by omega) hc.2
    intro p hp; rw [← hf, V_or C hgo hop, List.any_eq_true]
    exact ⟨i, hi, by simp [cvf, hc.1, hp]⟩
  have hsub : Ap C o ∪ Bs C o ⊆ Finset.Ico 12 o := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨h1, h2, _⟩ := (mem_Ap C o).1 h; exact Finset.mem_Ico.2 ⟨h2.1, h1⟩
    · obtain ⟨h1, h2, _⟩ := (mem_Bs C o).1 h; exact Finset.mem_Ico.2 ⟨h2.1, h1⟩
  have hdisj : Disjoint (Ap C o) (Bs C o) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := ((mem_Ap C o).1 h1).2.2.1; rw [((mem_Bs C o).1 h2).2.2.1] at this; cases this
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico] at hcard
  have hlen := hgo.2
  suffices h4 : 4 ≤ (Ap C o).card + (Bs C o).card by omega
  by_cases hbig : ∃ α ∈ Ap C o, 3 ≤ (Bch C o α).card
  · obtain ⟨α, hα, h3⟩ := hbig
    have : (Bch C o α).card ≤ (Bs C o).card :=
      Finset.card_le_card (fun b hb => ((mem_Bch C o).1 hb).1)
    have : 1 ≤ (Ap C o).card := Finset.card_pos.2 ⟨α, hα⟩
    omega
  · push_neg at hbig
    choose φ hφ using step1
    have hinj : Function.Injective φ := by
      intro t u h
      have hu := (hφ u).2; rw [← h] at hu
      exact acc_one C o hops (hφ t).1 (by have := hbig _ (hφ t).1; omega) (hφ t).2 hu
    have : (Finset.univ.image φ).card ≤ (Ap C o).card :=
      Finset.card_le_card (fun x hx => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hx; exact (hφ t).1)
    rw [Finset.card_image_of_injective _ hinj] at this
    simp at this; omega

end OrCase

def Rb : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 3
  | 3 => 6
  | _ => 7

theorem Rb_mono {a b : ℕ} (h : a ≤ b) : Rb a ≤ Rb b := by
  rcases Nat.lt_or_ge b 4 with hb | hb
  · interval_cases b <;> interval_cases a <;> decide
  · have : Rb b = 7 := by
      match b, hb with
      | n + 4, _ => rfl
    rw [this]
    rcases Nat.lt_or_ge a 4 with ha | ha
    · interval_cases a <;> decide
    · match a, ha with
      | n + 4, _ => exact le_refl _

theorem rejLemma (D : Pt → Bool) (S : Finset ℕ) (K : ℕ → Pt → Bool) (hD : Clause D)
    (hK : ∀ k ∈ S, Cube (K k)) (hcov : ∀ p, triB p = true → D p = true ∨ ∃ k ∈ S, K k p = true)
    (r : Fin 7 → Bool) (hr : ∀ m, r m = true → D (Mf m) = false ∧ ∀ k ∈ S, K k (Mf m) = false) :
    ((Finset.univ : Finset (Fin 7)).filter (fun m => r m = true)).card ≤ Rb S.card := by
  classical
  by_contra hlt
  push_neg at hlt
  have hc7 : ((Finset.univ : Finset (Fin 7)).filter (fun m => r m = true)).card ≤ 7 := by
    calc _ ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 7 := by simp
  have key : ∃ W : List Pt, GoodW r W = true ∧ S.card < W.length ∧
      2 ≤ ((Finset.univ : Finset (Fin 7)).filter (fun m => r m = true)).card := by
    rcases Nat.lt_or_ge S.card 4 with hs | hs
    · interval_cases h : S.card
      · have := fF1 r (by simp [Rb] at hlt; omega)
        exact ⟨W1 r, this.1, by omega, by simp [Rb] at hlt; omega⟩
      · have := fF1 r (by simp [Rb] at hlt; omega)
        exact ⟨W1 r, this.1, by omega, by simp [Rb] at hlt; omega⟩
      · have := fF2 r (by simp [Rb] at hlt; omega)
        exact ⟨W2 r, this.1, by omega, by simp [Rb] at hlt; omega⟩
      · have h7 : ((Finset.univ : Finset (Fin 7)).filter (fun m => r m = true)).card = 7 := by
          simp [Rb] at hlt; omega
        have hall : ∀ m, r m = true := by
          have : (Finset.univ : Finset (Fin 7)).filter (fun m => r m = true) = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa using h7)
          intro m
          have hm : m ∈ (Finset.univ : Finset (Fin 7)).filter (fun m => r m = true) := by
            rw [this]; exact Finset.mem_univ _
          simpa using hm
        have hr' : r = fun _ => true := funext hall
        subst hr'
        exact ⟨W3, fF3.1, by rw [fF3.2]; omega, by omega⟩
    · have : Rb S.card = 7 := by
        match S.card, hs with
        | n + 4, _ => rfl
      omega
  obtain ⟨W, hW, hWl, h2⟩ := key
  simp only [GoodW, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true, decide_eq_true_eq] at hW
  obtain ⟨⟨hnd, hin⟩, hpair⟩ := hW
  have hMne : MfL r ≠ [] := by
    obtain ⟨m, hm⟩ : ((Finset.univ : Finset (Fin 7)).filter (fun m => r m = true)).Nonempty :=
      Finset.card_pos.1 (by omega)
    simp only [Finset.mem_filter] at hm
    intro h
    have : Mf m ∈ MfL r := List.mem_map.2 ⟨m, List.mem_filter.2 ⟨List.mem_finRange m, by simp [hm.2]⟩, rfl⟩
    rw [h] at this; cases this
  have hDM : ∀ a ∈ MfL r, D a = false := by
    intro a ha
    simp only [MfL, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at ha
    obtain ⟨m, hm, rfl⟩ := ha
    exact (hr m hm).1
  have hacc : ∀ w ∈ W, ∃ k ∈ S, K k w = true := by
    intro w hw
    have h1 := hin w hw
    have hDw := clause_span hD hMne hDM h1.2
    rcases hcov w h1.1 with h | h
    · rw [hDw] at h; cases h
    · exact h
  choose! σ hσ using hacc
  have hcardW : W.toFinset.card = W.length := List.toFinset_card_of_nodup (by simpa using hnd)
  obtain ⟨w1, hw1, w2, hw2, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := W.toFinset) (t := S) (f := σ) (by omega)
    (fun w hw => (hσ w (List.mem_toFinset.1 hw)).1)
  rw [List.mem_toFinset] at hw1 hw2
  rcases hpair w1 hw1 w2 hw2 with h | ⟨m, -, hrm, hsp⟩
  · exact hne h
  · have hk := hσ w1 hw1
    have hk2 := hσ w2 hw2
    rw [← heq] at hk2
    have := cube_span (hK _ hk.1) (by simp) (by simp [hk.2, hk2.2]) hsp
    rw [(hr m hrm).2 _ hk.1] at this; cases this

theorem nonG_ge (C : Circuit) {i : ℕ} (h : ¬ isG C i) (hge : ∀ p, triB p = true → V C i p = true)
    {q : Pt} (hq : V C i q = false) : False := by
  rcases (nonG C h).2 with ⟨h1, h2⟩ | h2
  · obtain ⟨p, hp1, hp2⟩ := fB ⟨i, h1⟩
    have := hge p hp1; rw [h2] at this; rw [hp2] at this; cases this
  · have := hge (Tp 0) (fT 0); rw [h2] at this; cases this

section AndCase
variable (C : Circuit) (o : ℕ)

noncomputable def Os : Finset ℕ := by
  classical exact (Finset.range o).filter (fun ι => isG C ι ∧ opw C ι = .or ∧ Dp C ι ≤ 2 ∧
    ∀ p, triB p = true → V C ι p = true)
noncomputable def As : Finset ℕ := by
  classical exact (Finset.range o).filter (fun ι => isG C ι ∧ opw C ι = .and ∧ Dp C ι ≤ 1)
noncomputable def Ach (ρ : ℕ) : Finset ℕ := by
  classical exact (As C o).filter (fun k => k ∈ insw C ρ ∧ k < ρ)

theorem mem_Os {ι : ℕ} : ι ∈ Os C o ↔ ι < o ∧ isG C ι ∧ opw C ι = .or ∧ Dp C ι ≤ 2 ∧
    ∀ p, triB p = true → V C ι p = true := by
  classical simp [Os]
theorem mem_As {ι : ℕ} : ι ∈ As C o ↔ ι < o ∧ isG C ι ∧ opw C ι = .and ∧ Dp C ι ≤ 1 := by
  classical simp [As]
theorem mem_Ach {ρ k : ℕ} : k ∈ Ach C o ρ ↔ k ∈ As C o ∧ k ∈ insw C ρ ∧ k < ρ := by
  classical simp [Ach]

variable (hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
include hops

theorem and_child_lt {i : ℕ} (hg : isG C i) (ho : opw C i = .and)
    (hge : ∀ p, triB p = true → V C i p = true) {q : Pt} (hq : V C i q = false) :
    ∃ i' ∈ insw C i, i' < i ∧ V C i' q = false := by
  rw [V_and C hg ho, List.all_eq_false] at hq
  obtain ⟨i', hi', hc⟩ := hq
  by_cases hlt : i' < i
  · refine ⟨i', hi', hlt, ?_⟩; simpa [cvf, hlt] using hc
  · exfalso
    have := hge (Tp 0) (fT 0)
    rw [V_and C hg ho, List.all_eq_true] at this
    have := this i' hi'; simp [cvf, hlt] at this

theorem rej_from {i : ℕ} (hio : i < o) (hge : ∀ p, triB p = true → V C i p = true) (hd : Dp C i ≤ 2)
    {m : Fin 7} (hm : V C i (Mf m) = false) : ∃ ρ ∈ Os C o, V C ρ (Mf m) = false := by
  by_cases hg : isG C i
  · rcases opw_ok C hops hg with ho | ho
    · obtain ⟨i', hi', hlt, hc⟩ := and_child_lt C hops hg ho hge hm
      have hd' := dep_child C hg hi' hlt
      have hge' : ∀ p, triB p = true → V C i' p = true := by
        intro p hp
        have := hge p hp
        rw [V_and C hg ho, List.all_eq_true] at this
        simpa [cvf, hlt] using this i' hi'
      by_cases hg' : isG C i'
      · rcases opw_ok C hops hg' with ho' | ho'
        · exfalso
          have hcu := lo_cube C hg' ho' (by omega)
          have := cube_span hcu (L := [Tp 0, Tp 1, Tp 2, Tp 3]) (by simp)
            (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with rfl | rfl | rfl | rfl <;> exact hge' _ (fT _)) (fD m)
          rw [hc] at this; cases this
        · exact ⟨i', (mem_Os C o).2 ⟨by omega, hg', ho', by omega, hge'⟩, hc⟩
      · exact (nonG_ge C hg' hge' hc).elim
    · exact ⟨i, (mem_Os C o).2 ⟨hio, hg, ho, hd, hge⟩, hm⟩
  · exact (nonG_ge C hg hge hm).elim

theorem rej_count {ρ : ℕ} (hρ : ρ ∈ Os C o) :
    ((Finset.univ : Finset (Fin 7)).filter (fun m => (!V C ρ (Mf m)) = true)).card ≤
      Rb (Ach C o ρ).card := by
  classical
  obtain ⟨hρo, hg, ho, hd, hge⟩ := (mem_Os C o).1 hρ
  let Df : Pt → Bool := fun p => (insw C ρ).any (fun i => !decide (i ∈ Ach C o ρ) && cvf C ρ i p)
  have hD : Clause Df := by
    apply clause_any
    intro i hi
    by_cases hb : i ∈ Ach C o ρ
    · have e : (fun p => !decide (i ∈ Ach C o ρ) && cvf C ρ i p) = fun _ => false := by
        funext p; simp [hb]
      rw [e]; exact clause_const _
    · have e : (fun p => !decide (i ∈ Ach C o ρ) && cvf C ρ i p) = cvf C ρ i := by
        funext p; simp [hb]
      rw [e]
      by_cases hlt : i < ρ
      · have e2 : cvf C ρ i = V C i := funext fun p => by simp [cvf, hlt]
        rw [e2]
        have hdi := dep_child C hg hi hlt
        by_cases hgi : isG C i
        · rcases opw_ok C hops hgi with hoi | hoi
          · exact (hb ((mem_Ach C o).2 ⟨(mem_As C o).2 ⟨by omega, hgi, hoi, by omega⟩, hi, hlt⟩)).elim
          · exact lo_clause C hgi hoi (by omega)
        · exact (cc_nonG C hgi).2
      · have e2 : cvf C ρ i = fun _ => false := funext fun p => by simp [cvf, hlt]
        rw [e2]; exact clause_const _
  have hK : ∀ k ∈ Ach C o ρ, Cube (V C k) := by
    intro k hk
    obtain ⟨hkA, _, _⟩ := (mem_Ach C o).1 hk
    obtain ⟨_, hgk, hok, hdk⟩ := (mem_As C o).1 hkA
    exact lo_cube C hgk hok hdk
  have hcov : ∀ p, triB p = true → Df p = true ∨ ∃ k ∈ Ach C o ρ, V C k p = true := by
    intro p hp
    have := hge p hp
    rw [V_or C hg ho, List.any_eq_true] at this
    obtain ⟨i, hi, hc⟩ := this
    by_cases hb : i ∈ Ach C o ρ
    · right; obtain ⟨_, _, hlt⟩ := (mem_Ach C o).1 hb
      exact ⟨i, hb, by simpa [cvf, hlt] using hc⟩
    · left; simp only [Df, List.any_eq_true]; exact ⟨i, hi, by simp [hb, hc]⟩
  apply rejLemma Df (Ach C o ρ) (V C) hD hK hcov
  intro m hm
  simp only [Bool.not_eq_true'] at hm
  refine ⟨?_, ?_⟩
  · cases hdf : Df (Mf m)
    · rfl
    · exfalso
      simp only [Df, List.any_eq_true, Bool.and_eq_true] at hdf
      obtain ⟨i, hi, _, hc⟩ := hdf
      have : V C ρ (Mf m) = true := by
        rw [V_or C hg ho, List.any_eq_true]; exact ⟨i, hi, hc⟩
      rw [hm] at this; cases this
  · intro k hk
    cases hv : V C k (Mf m)
    · rfl
    · exfalso
      obtain ⟨_, hki, hlt⟩ := (mem_Ach C o).1 hk
      have : V C ρ (Mf m) = true := by
        rw [V_or C hg ho, List.any_eq_true]; exact ⟨k, hki, by simp [cvf, hlt, hv]⟩
      rw [hm] at this; cases this

theorem and_lb (hgo : isG C o) (hop : opw C o = .and) (hd : Dp C o ≤ 3) (hf : ∀ p, V C o p = triB p) :
    6 ≤ C.gates.length := by
  classical
  have hge0 : ∀ i ∈ insw C o, i < o → ∀ p, triB p = true → V C i p = true := by
    intro i hi hlt p hp
    have := hf p; rw [hp, V_and C hgo hop, List.all_eq_true] at this
    simpa [cvf, hlt] using this i hi
  have step1 : ∀ m : Fin 7, ∃ ρ ∈ Os C o, V C ρ (Mf m) = false := by
    intro m
    have hv : V C o (Mf m) = false := by rw [hf]; exact fM m
    obtain ⟨i, hi, hlt, hc⟩ := and_child_lt C hops hgo hop (fun p hp => by rw [hf]; exact hp) hv
    have hdi := dep_child C hgo hi hlt
    exact rej_from C o hops hlt (hge0 i hi hlt) (by omega) hc
  choose φ hφ using step1
  have hcnt := Finset.card_le_mul_card_image_of_maps_to (s := (Finset.univ : Finset (Fin 7)))
    (t := Os C o) (f := φ) (fun m _ => (hφ m).1) (Rb (As C o).card) (by
      intro ρ hρ
      calc _ ≤ ((Finset.univ : Finset (Fin 7)).filter (fun m => (!V C ρ (Mf m)) = true)).card := by
            apply Finset.card_le_card
            intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            rw [← hm, (hφ m).2]; rfl
        _ ≤ Rb (Ach C o ρ).card := rej_count C o hops hρ
        _ ≤ Rb (As C o).card := Rb_mono (Finset.card_le_card (fun k hk => ((mem_Ach C o).1 hk).1)))
  simp only [Finset.card_univ, Fintype.card_fin] at hcnt
  have hsub : As C o ∪ Os C o ⊆ Finset.Ico 12 o := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨h1, h2, _⟩ := (mem_As C o).1 h; exact Finset.mem_Ico.2 ⟨h2.1, h1⟩
    · obtain ⟨h1, h2, _⟩ := (mem_Os C o).1 h; exact Finset.mem_Ico.2 ⟨h2.1, h1⟩
  have hdisj : Disjoint (As C o) (Os C o) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := ((mem_As C o).1 h1).2.2.1; rw [((mem_Os C o).1 h2).2.2.1] at this; cases this
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico] at hcard
  have hlen := hgo.2
  by_contra hlt
  have h4 : (As C o).card + (Os C o).card ≤ 4 := by omega
  generalize (As C o).card = a at hcnt h4
  generalize (Os C o).card = b at hcnt h4
  have ha : a ≤ 4 := by omega
  interval_cases a <;> simp [Rb] at hcnt <;> omega

end AndCase

theorem ex_xs (x : List Bool) (hx : x.length = 6) : ∃ p : Pt, x = xs p := by
  match x, hx with
  | [a, b, c, d, e, f], _ => revert a b c d e f; decide +kernel

theorem fRHS : ∀ p : Pt, ((∃ S : Finset (Fin 4), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
    (xs p).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔ triB p = true) := by
  decide +kernel

def COr : Circuit :=
  { gates := [⟨.and, [0, 1, 2]⟩, ⟨.and, [0, 3, 4]⟩, ⟨.and, [1, 3, 5]⟩, ⟨.and, [2, 4, 5]⟩,
      ⟨.or, [12, 13, 14, 15]⟩], output := 16 }
def CAnd : Circuit := { gates := COr.gates ++ [⟨.and, [16]⟩], output := 17 }

theorem COr_fun : ∀ p : Pt, COr.eval (xs p ++ (xs p).map (fun b => !b)) = triB p := by decide +kernel
theorem CAnd_fun : ∀ p : Pt, CAnd.eval (xs p ++ (xs p).map (fun b => !b)) = triB p := by decide +kernel
theorem COr_dep : COr.depth 12 ≤ 3 := by decide +kernel
theorem CAnd_dep : CAnd.depth 12 ≤ 3 := by decide +kernel

theorem lb_core (C : Circuit) (hdep : C.depth 12 ≤ 3) (hout : 12 ≤ C.output) {g : Gate}
    (hg : C.gates[C.output - 12]? = some g)
    (hfun : ∀ x : List Bool, x.length = 6 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin 4), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) :
    isG C C.output ∧ opw C C.output = g.op ∧ Dp C C.output ≤ 3 ∧ ∀ p, V C C.output p = triB p := by
  have hlt := (List.getElem?_eq_some_iff.1 hg).1
  refine ⟨⟨hout, by omega⟩, by simp [opw, hg], hdep, ?_⟩
  intro p
  have := (hfun (xs p) rfl).trans (fRHS p)
  change V C C.output p = true ↔ triB p = true at this
  cases h1 : V C C.output p <;> cases h2 : triB p <;> simp_all

end PEqualNP.Outside.L_clb_785
theorem PEqualNP.Outside.L_clb_785 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
    C.depth 12 ≤ 3 ∧
    (12 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 12]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
    (∀ x : List Bool, x.length = 6 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin 4), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) ∧
    C.size = 5) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    C.depth 12 ≤ 3 →
    (12 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 12]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    (∀ x : List Bool, x.length = 6 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin 4), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
    5 ≤ C.size) ∧
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
    C.depth 12 ≤ 3 ∧
    (12 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 12]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.and) ∧
    (∀ x : List Bool, x.length = 6 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin 4), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) ∧
    C.size = 6) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    C.depth 12 ≤ 3 →
    (12 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 12]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.and) →
    (∀ x : List Bool, x.length = 6 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin 4), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
    6 ≤ C.size) := by
  open PEqualNP.Outside.L_clb_785 in
  refine ⟨⟨COr, ?_, COr_dep, ⟨by decide, _, rfl, rfl⟩, ?_, rfl⟩, ?_,
    ⟨CAnd, ?_, CAnd_dep, ⟨by decide, _, rfl, rfl⟩, ?_, rfl⟩, ?_⟩
  · intro g hg; simp [COr] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x hx
    obtain ⟨p, rfl⟩ := ex_xs x hx
    rw [COr_fun p]; exact (fRHS p).symm
  · intro C hops hdep ⟨hout, g, hg, hgop⟩ hfun
    obtain ⟨h1, h2, h3, h4⟩ := lb_core C hdep hout hg hfun
    exact or_lb C C.output hops h1 (h2.trans hgop) h3 h4
  · intro g hg; simp [CAnd, COr] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x hx
    obtain ⟨p, rfl⟩ := ex_xs x hx
    rw [CAnd_fun p]; exact (fRHS p).symm
  · intro C hops hdep ⟨hout, g, hg, hgop⟩ hfun
    obtain ⟨h1, h2, h3, h4⟩ := lb_core C hdep hout hg hfun
    exact and_lb C C.output hops h1 (h2.trans hgop) h3 h4
