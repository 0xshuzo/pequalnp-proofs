import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2860

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

private def runGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private def run (gs : List Gate) (w : List Bool) : List Bool := gs.foldl runGate w

private theorem run_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    run (g :: gs) w = run gs (runGate w g) := rfl

private theorem run_len (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => rw [run_cons, ih]; simp [runGate]; omega

private theorem run_keep (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [run_cons, ih (runGate w g) (by simp [runGate]; omega)]
    exact List.getD_append _ _ _ _ hi

private theorem run_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length)
    (before : ∀ i ∈ gs[j].inputs, i < w.length + j) :
    (run gs w).getD (w.length + j) false =
      gs[j].op.eval (gs[j].inputs.map (fun i => (run gs w).getD i false)) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero] at before ⊢
      rw [run_cons, run_keep gs (runGate w g) w.length (by simp [runGate])]
      have next : (runGate w g).getD w.length false =
          g.op.eval (g.inputs.map (fun i => w.getD i false)) := by
        simp [runGate]
      rw [next]
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [run_keep gs (runGate w g) i (by have := before i hi; simp [runGate]; omega)]
      exact (List.getD_append _ _ _ _ (before i hi)).symm
    | succ j =>
      simp only [List.getElem_cons_succ]
      rw [run_cons, show w.length + (j+1) = (runGate w g).length + j by simp [runGate]; omega]
      exact ih (runGate w g) j (by simp at hj; omega) (by
        intro i hi
        have h := before i (by simpa only [List.getElem_cons_succ] using hi)
        simp [runGate]; omega)

inductive Lit (N : ℕ)
  | var (i : Fin N) (sign : Bool)
  | const (value : Bool)

abbrev Clause (N : ℕ) := Lit N × Lit N × Lit N

def Lit.eval {N : ℕ} (r : Fin N → Bool) : Lit N → Bool
  | .var i s => r i == s
  | .const b => b

def Sat {N : ℕ} (r : Fin N → Bool) (clause : Clause N) : Prop :=
  (clause.1.eval r || clause.2.1.eval r || clause.2.2.eval r) = true

def wire {N : ℕ} (r : Fin N → Bool) (i : ℕ) : Bool :=
  if hi : i < N then r ⟨i, hi⟩ else false

def bit {N : ℕ} (r : Fin N → Bool) : Option ℕ → Bool
  | none => false
  | some i => wire r i

def mismatch (N : ℕ) (i : Option ℕ) (b : Bool) : Lit N :=
  match i with
  | none => .const b
  | some j => if hj : j < N then .var ⟨j, hj⟩ (!b) else .const b

theorem mismatch_eval {N : ℕ} (r : Fin N → Bool) (i : Option ℕ) (b : Bool) :
    (mismatch N i b).eval r = true ↔ bit r i ≠ b := by
  cases i with
  | none => cases b <;> simp [mismatch, bit, Lit.eval]
  | some i =>
    by_cases hi : i < N
    · cases b <;> cases hv : r ⟨i,hi⟩ <;> simp [mismatch, bit, wire, Lit.eval, hi, hv]
    · cases b <;> simp [mismatch, bit, wire, Lit.eval, hi]

def gateTruth (g : Gate) (a b : Bool) : Bool :=
  g.op.eval ([a,b].take g.inputs.length)

private theorem gateTruth_sound {N : ℕ} (r : Fin N → Bool) (g : Gate)
    (hs : g.inputs.length ≤ 2) :
    gateTruth g (bit r g.inputs[0]?) (bit r g.inputs[1]?) =
      g.op.eval (g.inputs.map (wire r)) := by
  rcases g with ⟨op, inputs⟩
  rcases inputs with _ | ⟨x, _ | ⟨y, tl⟩⟩
  · rfl
  · rfl
  · have h : tl.length = 0 := by
      change tl.length + 1 + 1 ≤ 2 at hs
      omega
    have he : tl = [] := List.eq_nil_of_length_eq_zero h
    subst tl
    rfl

abbrev Index (C : Circuit) := (Fin C.size × Bool × Bool × Bool) ⊕ Unit

theorem index_card (C : Circuit) : Fintype.card (Index C) = 8 * C.size + 1 := by
  simp [Index, Fintype.card_prod]
  omega

def clause (m : ℕ) (C : Circuit) (hOut : C.output < m+C.size) : Index C → Clause (m+C.size)
  | .inr _ => (.var ⟨C.output,hOut⟩ true, .const false, .const false)
  | .inl (j, a, b, o) =>
      let g := gateAt C j
      if o = gateTruth g a b then (.const true, .const false, .const false) else
        (mismatch (m+C.size) g.inputs[0]? a, mismatch (m+C.size) g.inputs[1]? b,
          .var (Fin.natAdd m j) (!o))

private theorem gate_at_get (C : Circuit) (j : Fin C.size) :
    gateAt C j = C.gates[j.val] := List.getD_eq_getElem _ _ j.isLt

private theorem bool_opposite (a b : Bool) : (a == !b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private theorem sat_bad {N : ℕ} (r : Fin N → Bool) (p q : Option ℕ) (t : Fin N)
    (a b o : Bool) :
    Sat r (mismatch N p a, mismatch N q b, .var t (!o)) ↔
      (bit r p ≠ a ∨ bit r q ≠ b) ∨ r t ≠ o := by
  change (((mismatch N p a).eval r || (mismatch N q b).eval r) || (r t == !o)) = true ↔ _
  simp only [Bool.or_eq_true, mismatch_eval, bool_opposite]

theorem sat_clause_iff (m : ℕ) (C : Circuit) (hOut : C.output < m+C.size)
    (hWidth : ∀ j : Fin C.size, (gateAt C j).inputs.length ≤ 2) (r : Fin (m+C.size) → Bool) :
    (∀ i, Sat r (clause m C hOut i)) ↔
      r ⟨C.output, hOut⟩ = true ∧
      ∀ j : Fin C.size, r (Fin.natAdd m j) = (gateAt C j).op.eval
        ((gateAt C j).inputs.map (wire r)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [Sat, clause, Lit.eval] using h (Sum.inr ())
    · intro j
      let g := gateAt C j
      let a := bit r g.inputs[0]?
      let b := bit r g.inputs[1]?
      let o := r (Fin.natAdd m j)
      have he : o = gateTruth g a b := by
        by_contra hne
        have hs := h (Sum.inl (j,a,b,o))
        change Sat r (if o = gateTruth g a b then _ else _) at hs
        rw [ite_eq_right hne, sat_bad] at hs
        exact hs.elim (fun h' ↦ h'.elim (fun hn ↦ hn rfl) (fun hn ↦ hn rfl))
          (fun hn ↦ hn rfl)
      exact he.trans (gateTruth_sound r g (hWidth j))
  · rintro ⟨hO, hG⟩ i
    rcases i with ⟨j,a,b,o⟩ | ⟨⟩
    · let g := gateAt C j
      change Sat r (if o = gateTruth g a b then _ else _)
      split
      · rfl
      · rename_i hne
        rw [sat_bad]
        by_contra hs
        have h₁ : bit r g.inputs[0]? = a := by
          by_contra hn
          exact hs (Or.inl (Or.inl hn))
        have h₂ : bit r g.inputs[1]? = b := by
          by_contra hn
          exact hs (Or.inl (Or.inr hn))
        have h₃ : r (Fin.natAdd m j) = o := by
          by_contra hn
          exact hs (Or.inr hn)
        have eq := hG j
        change r (Fin.natAdd m j) = g.op.eval (g.inputs.map (wire r)) at eq
        rw [← gateTruth_sound r g (hWidth j), h₁, h₂, h₃] at eq
        exact hne eq
    · simpa [Sat, clause, Lit.eval] using hO

private theorem wires_len (C : Circuit) (x : List Bool) : (C.wires x).length = x.length+C.size :=
  run_len C.gates x

private theorem wires_keep (C : Circuit) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false := run_keep C.gates x i hi

private theorem wires_gate (m : ℕ) (C : Circuit) (readBack : ReadsBack m C)
    (x : List Bool) (hx : x.length = m) (j : Fin C.size) :
    (C.wires x).getD (m+j.val) false = (gateAt C j).op.eval
      ((gateAt C j).inputs.map (fun i ↦ (C.wires x).getD i false)) := by
  have before : ∀ i ∈ C.gates[j.val].inputs, i < x.length+j.val := by
    intro i hi
    rw [hx]
    apply readBack j.val j.isLt i
    simpa only [gate_at_get] using hi
  rw [gate_at_get, ← hx]
  exact run_gate C.gates x j.val j.isLt before

theorem compiled_iff (m : ℕ) (C : Circuit) (readBack : ReadsBack m C)
    (hOut : C.output < m+C.size) (hWidth : ∀ j : Fin C.size, (gateAt C j).inputs.length ≤ 2)
    (x : List Bool) (hx : x.length = m) :
    (∃ (r : Fin (m+C.size) → Bool),
      (∀ i : Fin m, r (i.castAdd C.size) = x.getD i.val false) ∧
      ∀ j, Sat r (clause m C hOut j)) ↔ C.eval x = true := by
  constructor
  · rintro ⟨r,hFix,hC⟩
    obtain ⟨hOutVal, hRule⟩ := (sat_clause_iff m C hOut hWidth r).mp hC
    have hVal (i : ℕ) : i < m+C.size → wire r i = (C.wires x).getD i false := by
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi
        by_cases hM : i < m
        · have eq := hFix ⟨i, hM⟩
          rw [wires_keep C x i (by omega)]
          simpa [wire, hi] using eq
        · let j : Fin C.size := ⟨i-m, by omega⟩
          have he : m+j.val = i := by dsimp [j]; omega
          have hFin : Fin.natAdd m j = ⟨i,hi⟩ := Fin.ext he
          have hg := hRule j
          rw [hFin] at hg
          rw [wire, dite_eq_left hi, hg, ← he, wires_gate m C readBack x hx j]
          congr 1
          apply List.map_congr_left
          intro k hk
          have hlt := readBack j.val j.isLt k hk
          exact ih k (by omega) (by omega)
    have hv := hVal C.output hOut
    unfold Circuit.eval
    rw [← hv, wire, dite_eq_left hOut, hOutVal]
  · intro ho
    let r : Fin (m+C.size) → Bool := fun i ↦ (C.wires x).getD i.val false
    refine ⟨r, ?_, (sat_clause_iff m C hOut hWidth r).mpr ⟨ho, ?_⟩⟩
    · intro i
      exact wires_keep C x i.val (by rw [hx]; exact i.isLt)
    · intro j
      unfold r
      rw [show (Fin.natAdd m j).val = m+j.val from rfl, wires_gate m C readBack x hx j]
      congr 1
      apply List.map_congr_left
      intro i hi
      have hB := readBack j.val j.isLt i hi
      have h : i < m+C.size := by have := j.isLt; omega
      simp [wire, h]

abbrev K := Fin 3
abbrev Base (v n : ℕ) := Fin v ⊕ (K ⊕ Fin n)
abbrev Aux (n : ℕ) (I : Type) := (K ⊕ Fin n) ⊕ (I × (Unit ⊕ K × K))
abbrev Vtx (v n : ℕ) (I : Type) := Fin v ⊕ Aux n I

def liftB {v n I} : Base v n → Vtx v n I
  | .inl x => .inl x
  | .inr x => .inr (.inl x)

def palette {v n I} (a : K) : Vtx v n I := .inr (.inl (.inl a))
def sel {v n I} (i : I) : Vtx v n I := .inr (.inr (i,.inl ()))
def aux {v n I} (i : I) (k b : K) : Vtx v n I := .inr (.inr (i,.inr (k,b)))

abbrev PairEdge := K × (Fin 5 ⊕ K)
def path (k a : K) : Fin 7 → PairEdge :=
  let anchor (b : K) : Fin 5 ⊕ K := .inl (b.castAdd 2)
  if k = a then
    ![(0,.inl 3),(0,anchor (k+2)),(0,.inr 1),(1,anchor k),
      (1,.inr 2),(2,anchor (k+1)),(2,.inl 4)]
  else
    ![(0,.inl 3),(0,anchor a),(0,.inr 1),(1,anchor k),
      (1,.inl 4),(1,.inl 4),(1,.inl 4)]

def pin5 {T : Type} (pal : K → T) (s p : T) : Fin 5 → T :=
  ![pal 0,pal 1,pal 2,s,p]

theorem path_spec : ∀ k a s p : K,
    (∃ f : K → K, ∀ j, f (path k a j).1 ≠
      Sum.elim (pin5 id s p) f (path k a j).2) ↔ (s ≠ k ∨ p ≠ a) := by
  decide +kernel

theorem path_distinct : ∀ k a : K, ∀ j b, (path k a j).2 = .inr b →
    (path k a j).1 ≠ b := by decide +kernel

abbrev EI (I : Type) := {p : K × K // p.1 ≠ p.2} ⊕ (I × K × Fin 7)

def ends {v n I} (pins : I → K → Base v n) (bad : I → K → K) :
    EI I → Vtx v n I × Vtx v n I
  | .inl p => (palette p.val.1, palette p.val.2)
  | .inr (i,k,j) =>
    let e := path k (bad i k) j
    (aux i k e.1, Sum.elim (pin5 palette (sel i) (liftB (pins i k))) (aux i k) e.2)

theorem pin5_map {T U : Type} (g : T → U) (p : K → T) (s x : T) :
    (fun j => g (pin5 p s x j)) = pin5 (g ∘ p) (g s) (g x) := by
  funext j
  fin_cases j <;> rfl

theorem aux_ne_pin {v n I} (i : I) (k b : K) (x : Base v n) (j : Fin 5) :
    aux i k b ≠ pin5 (palette (v := v) (n := n)) (sel i) (liftB x) j := by
  cases x <;> fin_cases j <;> simp [pin5,aux,palette,sel,liftB]

theorem shape {v n I} (p : I → K → Base v n) (b : I → K → K) (e : EI I) :
    (ends p b e).1 ≠ (ends p b e).2 ∧ ∃ x, (ends p b e).1 = .inr x := by
  rcases e with ⟨⟨a,d⟩,hn⟩ | ⟨i,k,j⟩
  · exact ⟨fun h => hn (by simpa [ends,palette] using h), _, rfl⟩
  · refine ⟨?_, _,rfl⟩
    unfold ends
    dsimp only
    cases he : (path k (b i k) j).2 with
    | inl t => exact aux_ne_pin i k _ _ t
    | inr t =>
      simpa [aux] using path_distinct k (b i k) j t he

def Valid {v n I} (pins : I → K → Base v n) (bad : I → K → K)
    (f : Base v n → K) := ∀ i, ∃ k, f (pins i k) ≠ bad i k

theorem leg {v n I} (p : I → K → Base v n) (b : I → K → K)
    (g : Vtx v n I → K) (hp : ∀ a, g (palette a) = a) :
    (∀ e, g (ends p b e).1 ≠ g (ends p b e).2) ↔
    ∀ i k j, let e := path k (b i k) j
      g (aux i k e.1) ≠ Sum.elim (pin5 id (g (sel i)) (g (liftB (p i k))))
        (fun t => g (aux i k t)) e.2 := by
  have hpal : g ∘ palette = id := funext hp
  have loc (i k j) :
      g (ends p b (.inr (i,k,j))).2 =
        Sum.elim (pin5 id (g (sel i)) (g (liftB (p i k)))) (fun t => g (aux i k t))
          (path k (b i k) j).2 := by
    simp only [ends]
    cases (path k (b i k) j).2 with
    | inr _ => rfl
    | inl t =>
      have hh := pin5_map g palette (sel i) (liftB (p i k))
      rw [hpal] at hh
      exact congrFun hh t
  constructor
  · intro h i k j
    have hh := h (.inr (i,k,j))
    rw [loc] at hh
    exact hh
  · rintro h (⟨⟨a,d⟩,hd⟩ | ⟨i,k,j⟩)
    · simpa [ends,hp] using hd
    · rw [loc]; exact h i k j

theorem extension {v n I} (p : I → K → Base v n) (b : I → K → K)
    (f : Base v n → K) (hp : ∀ a, f (.inr (.inl a)) = a) :
    (∃ g : Vtx v n I → K, (∀ x, g (liftB x) = f x) ∧
      ∀ e, g (ends p b e).1 ≠ g (ends p b e).2) ↔ Valid p b f := by
  constructor
  · rintro ⟨g,hg,he⟩ i
    have hpal (a) : g (palette a) = a := (hg (.inr (.inl a))).trans (hp a)
    let k := g (sel i)
    have h := (path_spec k (b i k) k (g (liftB (p i k)))).mp
      ⟨fun t => g (aux i k t), (leg p b g hpal).mp he i k⟩
    exact ⟨k, by simpa [hg] using h⟩
  · intro h
    choose s hs using h
    have localOk (i k) := (path_spec k (b i k) (s i) (f (p i k))).mpr
      (by
        by_cases hk : s i = k
        · exact Or.inr (hk ▸ hs i)
        · exact Or.inl hk)
    choose t ht using localOk
    let g : Vtx v n I → K := Sum.elim (fun x => f (.inl x)) (Sum.elim
      (fun x => f (.inr x)) (fun z => Sum.elim (fun _ => s z.1)
        (fun kb => t z.1 kb.1 kb.2) z.2))
    have hg (x) : g (liftB x) = f x := by cases x <;> rfl
    refine ⟨g,hg,(leg p b g hp).mpr ?_⟩
    intro i k j
    rw [hg]
    exact ht i k j

def bitCol (b : Bool) : K := if b then 1 else 0

abbrev Row (r n : ℕ) (C : Circuit) := Fin n ⊕ ((Fin r × K × K) ⊕ Index C)

def litPort {v n} : Lit n → Base v n
  | .var i _ => .inr (.inr i)
  | .const b => .inr (.inl (bitCol b))

def litBad {n} : Lit n → K
  | .var _ s => bitCol (!s)
  | .const _ => 0

def tri {T : Type} (x : T × T × T) : K → T := ![x.1,x.2.1,x.2.2]
theorem tri_ex (P : K → Prop) : (∃ k, P k) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨k,h⟩; fin_cases k <;> tauto
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

def pins {v r n C} (l u : Fin r → Fin v) (input : Fin r → Fin n)
    (cs : Index C → Clause n) : Row r n C → K → Base v n
  | .inl j => fun _ => .inr (.inr j)
  | .inr (.inl (i,_,_)) => ![.inl (l i), .inl (u i), .inr (.inr (input i))]
  | .inr (.inr j) => fun k => litPort (tri (cs j) k)

def bads {r n C} (cs : Index C → Clause n) : Row r n C → K → K
  | .inl _ => fun _ => 2
  | .inr (.inl (_,a,b)) => ![a,b,bitCol (decide (a ≠ b))]
  | .inr (.inr j) => fun k => litBad (tri (cs j) k)

def paint {v n} (a : Fin v → K) (z : Fin n → Bool) : Base v n → K :=
  Sum.elim a (Sum.elim id (bitCol ∘ z))

theorem lit_spec {v n} (a : Fin v → K) (z : Fin n → Bool) (q : Lit n) :
    paint a z (litPort q) ≠ litBad q ↔ q.eval z = true := by
  cases q with
  | const b => cases b <;> simp [paint,litPort,litBad,Lit.eval,bitCol]
  | var i s => cases s <;> cases h : z i <;> simp [paint,litPort,litBad,Lit.eval,bitCol,h]

theorem clauses_spec {v r n C} (l u : Fin r → Fin v) (input : Fin r → Fin n)
    (cs : Index C → Clause n) (a : Fin v → K) (z : Fin n → Bool) :
    Valid (pins l u input cs) (bads cs) (paint a z) ↔
      (∀ i, a (l i) = a (u i) ↔ z (input i) = true) ∧ ∀ j, Sat z (cs j) := by
  have eqtest (x y : K) (t : Bool) :
      (∀ b d : K, x ≠ b ∨ y ≠ d ∨ bitCol t ≠ bitCol (decide (b ≠ d))) ↔
      (x = y ↔ t = true) := by decide +revert
  have eqrow (i : Fin r) (x y : K) :
      (∃ k, paint a z (pins l u input cs (.inr (.inl (i,x,y))) k) ≠
        bads cs (.inr (.inl (i,x,y))) k) ↔
      a (l i) ≠ x ∨ a (u i) ≠ y ∨ bitCol (z (input i)) ≠ bitCol (decide (x ≠ y)) :=
    tri_ex _
  have crow (j : Index C) :
      (∃ k, paint a z (pins l u input cs (.inr (.inr j)) k) ≠
        bads (r := r) cs (.inr (.inr j)) k) ↔ Sat z (cs j) := by
    change (∃ k, paint a z (litPort (tri (cs j) k)) ≠ litBad (tri (cs j) k)) ↔ _
    simp only [lit_spec,tri_ex,Sat,Bool.or_eq_true]
    exact or_assoc.symm
  constructor
  · intro h
    exact ⟨fun i => (eqtest _ _ _).mp (fun x y => (eqrow i x y).mp (h _)),
      fun j => (crow j).mp (h _)⟩
  · rintro ⟨he,hc⟩ (j | (⟨i,x,y⟩ | j))
    · refine ⟨0,?_⟩
      change bitCol (z j) ≠ 2
      cases z j <;> decide
    · exact (eqrow i x y).mpr ((eqtest _ _ _).mpr (he i) x y)
    · exact (crow j).mpr (hc j)

theorem decode {v r n C} (l u : Fin r → Fin v) (input : Fin r → Fin n)
    (cs : Index C → Clause n) (f : Base v n → K) (hp : ∀ a, f (.inr (.inl a)) = a)
    (h : Valid (pins l u input cs) (bads cs) f) :
    ∃ z, f = paint (fun i => f (.inl i)) z := by
  have bits (j : Fin n) : ∃ b, f (.inr (.inr j)) = bitCol b := by
    obtain ⟨k,hk⟩ := h (.inl j)
    change f (.inr (.inr j)) ≠ 2 at hk
    have small : ∀ a : K, a ≠ 2 → ∃ b, a = bitCol b := by decide
    exact small _ hk
  choose z hz using bits
  refine ⟨z,funext ?_⟩
  rintro (i | (a | j))
  · rfl
  · exact hp a
  · exact hz j

noncomputable def codeV {v n I} [Fintype I] :
    Vtx v n I ≃ Fin v ⊕ Fin (Fintype.card (Aux n I)) :=
  Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)

noncomputable def family {v n I} [Fintype I] (p : I → K → Base v n) (b : I → K → K) :
    Finset (Finset (Fin v ⊕ Fin (Fintype.card (Aux n I)))) := by
  classical
  exact Finset.univ.image (fun e : EI I => {codeV (ends p b e).1, codeV (ends p b e).2})

theorem family_ok {v n I} [Fintype I] (p : I → K → Base v n) (b : I → K → K)
    (g : Fin v ⊕ Fin (Fintype.card (Aux n I)) → K) :
    (∀ x y, {x,y} ∈ family p b → g x ≠ g y) ↔
      ∀ e, (g ∘ codeV) (ends p b e).1 ≠ (g ∘ codeV) (ends p b e).2 := by
  classical
  constructor
  · intro h e; apply h; exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
  · intro h x y he
    obtain ⟨e,_,eq⟩ := Finset.mem_image.mp he
    have hx : x ∈ ({codeV (ends p b e).1,codeV (ends p b e).2} : Finset _) := eq ▸ Finset.mem_insert_self _ _
    have hy : y ∈ ({codeV (ends p b e).1,codeV (ends p b e).2} : Finset _) := eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hn := h e
    change g _ ≠ g _ at hn
    have hxy : x ≠ y := Finset.card_pair_eq_two_iff.mp
      (eq ▸ Finset.card_pair (fun h' => hn (congrArg g h')))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> grind

end PEqualNP.Outside.L_lib_2860

open PEqualNP.Outside.L_lib_2860
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

theorem PEqualNP.Outside.L_lib_2860 : (∃ c : ℕ, 0 < c ∧ ∀ v r w : ℕ, ∀ l u : Fin r → Fin v,
  (∀ i, l i < u i) → Function.Injective (fun i => (l i, u i)) →
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (r+w) C → C.output < r+w+C.size →
  ∃ h : ℕ, ∃ mark : (Fin 3 ⊕ (Fin r ⊕ Fin w)) ↪ Fin h,
    ∃ F : Finset (Finset (Fin v ⊕ Fin h)),
      h+F.card ≤ c*(v+r+w+C.size+1) ∧
      (∀ e ∈ F, e.card = 2 ∧ ∃ j : Fin h, Sum.inr j ∈ e) ∧
      (∀ a b : Fin 3, a ≠ b →
        {Sum.inr (mark (Sum.inl a)), Sum.inr (mark (Sum.inl b))} ∈ F) ∧
      ∀ X Y : Finset (Fin r), ∀ W : Finset (Fin w),
        (∃ col : Fin v ⊕ Fin h → Fin 3,
          (∀ a : Fin 3, col (Sum.inr (mark (Sum.inl a))) = a) ∧
          (∀ a b, {a,b} ∈ F → col a ≠ col b) ∧
          (∀ i, i ∉ X → col (Sum.inl (l i)) ≠ col (Sum.inl (u i))) ∧
          (∀ i, col (Sum.inr (mark (Sum.inr (Sum.inl i)))) = (if i ∈ Y then 1 else 0)) ∧
          (∀ j, col (Sum.inr (mark (Sum.inr (Sum.inr j)))) = (if j ∈ W then 1 else 0))) ↔
        Y ⊆ X ∧ (∃ a : Fin v → Fin 3, ∀ i, a (l i) = a (u i) ↔ i ∈ Y) ∧
        C.eval ((List.ofFn (fun i : Fin r => decide (i ∈ Y))) ++
          (List.ofFn (fun j : Fin w => decide (j ∈ W)))) = true) := by
  classical
  refine ⟨400,by decide,?_⟩
  intro v r w l u _ _ C hfan hback hout
  let n := r+w+C.size
  let I := Row r n C
  let tap (x : Fin r ⊕ Fin w) : Fin n := (finSumFinEquiv x).castAdd C.size
  let input (i : Fin r) := tap (.inl i)
  let cs := clause (r+w) C hout
  let p : I → K → Base v n := pins l u input cs
  let b : I → K → K := bads cs
  let h := Fintype.card (Aux n I)
  let named : K ⊕ (Fin r ⊕ Fin w) → Aux n I := Sum.elim
    (fun a => .inl (.inl a)) (fun x => .inl (.inr (tap x)))
  have inj : Function.Injective named := by
    rintro (a|x) (d|y) he <;> simp [named,tap] at he ⊢
    · exact he
    · exact finSumFinEquiv.injective (Fin.ext (congrArg (fun i : Fin n => i.val) he))
  let enc := Fintype.equivFin (Aux n I)
  let mark : (K ⊕ (Fin r ⊕ Fin w)) ↪ Fin h := ⟨enc ∘ named,enc.injective.comp inj⟩
  refine ⟨h,mark,family p b,?_,?_,?_,?_⟩
  · have hc : (family p b).card ≤ Fintype.card (EI I) := Finset.card_image_le.trans_eq Finset.card_univ
    have hPairs : Fintype.card {x : K × K // x.1 ≠ x.2} ≤ 9 :=
      (Fintype.card_subtype_le _).trans_eq (by decide)
    have hi : Fintype.card I = n+r*(3*3)+(8*C.size+1) := by
      simp [I,Row,Fintype.card_prod,K,Nat.add_assoc,Nat.mul_comm 8]
    have hh : h = (3+n)+Fintype.card I*10 := by simp [h,Fintype.card_prod,K]
    have ee : Fintype.card (EI I) = Fintype.card {x : K × K // x.1 ≠ x.2} + Fintype.card I*21 := by
      simp [EI,Fintype.card_prod,K]
    apply (Nat.add_le_add_left hc h).trans
    rw [hh,ee,hi]
    dsimp only [n]
    omega
  · intro e he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hne,t,ht⟩ := shape p b j
    exact ⟨Finset.card_pair (codeV.injective.ne hne),enc t,by rw [ht]; exact Finset.mem_insert_self _ _⟩
  · intro a d had
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (.inl ⟨(a,d),had⟩ : EI I))
  · intro X Y W
    let x := List.ofFn (fun i : Fin r => decide (i ∈ Y)) ++ List.ofFn (fun j : Fin w => decide (j ∈ W))
    have hx : x.length = r+w := by simp [x]
    have width (j : Fin C.size) : (gateAt C j).inputs.length ≤ 2 := by
      rw [show gateAt C j = C.gates[j.val] from List.getD_eq_getElem _ _ j.isLt]
      exact (hfan _ (List.getElem_mem j.isLt)).2
    have circuit := compiled_iff (r+w) C hback hout width x hx
    have getL (i : Fin r) : x.getD (finSumFinEquiv (.inl i : Fin r ⊕ Fin w)).val false = decide (i ∈ Y) := by
      change x.getD i.val false = _
      dsimp only [x]
      rw [List.getD_append _ _ _ _ (by simp)]
      simp
    have getR (i : Fin w) : x.getD (finSumFinEquiv (.inr i : Fin r ⊕ Fin w)).val false = decide (i ∈ W) := by
      change x.getD (r+i.val) false = _
      dsimp only [x]
      rw [List.getD_append_right _ _ _ _ (by simp)]
      simp
    have bitInj : Function.Injective bitCol := by decide
    constructor
    · rintro ⟨col,pal,good,rel,hy,hw⟩
      let g := col ∘ (codeV (v := v) (n := n) (I := I))
      let f := g ∘ liftB
      have hp (a : K) : f (.inr (.inl a)) = a := pal a
      have hv := (extension p b f hp).mp ⟨g,fun _ => rfl,(family_ok p b col).mp good⟩
      obtain ⟨z,hz⟩ := decode l u input cs f hp hv
      let a (j : Fin v) := f (.inl j)
      change f = paint a z at hz
      rw [hz] at hv
      obtain ⟨eqs,sat⟩ := (clauses_spec l u input cs a z).mp hv
      have read (j : Fin n) : f (.inr (.inr j)) = bitCol (z j) := congrFun hz _
      have yl (i : Fin r) : z (input i) = decide (i ∈ Y) := by
        apply bitInj
        rw [← read]
        change col (.inr (mark (.inr (.inl i)))) = _
        simpa [bitCol] using hy i
      have wr (i : Fin w) : z (tap (.inr i)) = decide (i ∈ W) := by
        apply bitInj
        rw [← read]
        change col (.inr (mark (.inr (.inr i)))) = _
        simpa [bitCol] using hw i
      have mask (i) : a (l i) = a (u i) ↔ i ∈ Y := by simpa [yl] using eqs i
      refine ⟨?_,⟨a,mask⟩,circuit.mp ⟨z,?_,sat⟩⟩
      · intro i hY
        by_contra hn
        exact rel i hn ((mask i).mpr hY)
      · intro j
        obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
        cases i with
        | inl i => exact (yl i).trans (getL i).symm
        | inr i => exact (wr i).trans (getR i).symm
    · rintro ⟨sub,⟨a,mask⟩,accept⟩
      obtain ⟨z,fixZ,sat⟩ := circuit.mpr accept
      have yl (i : Fin r) : z (input i) = decide (i ∈ Y) := (fixZ _).trans (getL i)
      have wr (i : Fin w) : z (tap (.inr i)) = decide (i ∈ W) := (fixZ _).trans (getR i)
      have hv := (clauses_spec l u input cs a z).mpr
        ⟨fun i => by simpa [yl] using mask i,sat⟩
      obtain ⟨g,ag,good⟩ := (extension p b (paint a z) (fun _ => rfl)).mpr hv
      let col := g ∘ (codeV (v := v) (n := n) (I := I)).symm
      have back (q : Vtx v n I) : col (codeV q) = g q := by simp [col]
      have old (q : Base v n) : col (codeV (liftB q : Vtx v n I)) = paint a z q := (back _).trans (ag q)
      refine ⟨col,fun d => old (.inr (.inl d)),(family_ok p b col).mpr ?_,?_,?_,?_⟩
      · intro e
        simpa only [Function.comp_apply,back] using (show g _ ≠ g _ from good e)
      · intro i hn he
        apply hn
        apply sub
        apply (mask i).mp
        exact (old (.inl (l i))).symm.trans (he.trans (old (.inl (u i))))
      · intro i
        have hh := old (.inr (.inr (input i)))
        change col (.inr (mark (.inr (.inl i)))) = bitCol (z (input i)) at hh
        simpa [yl,bitCol] using hh
      · intro i
        have hh := old (.inr (.inr (tap (.inr i))))
        change col (.inr (mark (.inr (.inr i)))) = bitCol (z (tap (.inr i))) at hh
        simpa [wr,bitCol] using hh
