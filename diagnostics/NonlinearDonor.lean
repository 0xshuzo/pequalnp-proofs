import PEqualNP.Outside.L_meta_46336
namespace NonlinearDonor9755
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_46336

def board (x : Fin 10 → Bool) : Bool := (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 2) || (x 1 && x 6) || (x 2 && x 3) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 8) || (x 4 && x 9) || (x 5 && x 7) || (x 5 && x 8) || (x 6 && x 8) || (x 6 && x 9) || (x 7 && x 9)

def chart0 (x : Fin 6 → Bool) (i : Fin 10) : Bool :=
  match i.val with
  | 0 => (x 5 && x 1)
  | 1 => x 5
  | 2 => x 0
  | 3 => x 1
  | 4 => x 4
  | 5 => x 3
  | 6 => (x 4 && x 2)
  | 7 => x 2
  | 8 => (x 0 && x 4)
  | _ => (x 5 && x 1)
def chart1 (x : Fin 6 → Bool) (i : Fin 10) : Bool :=
  match i.val with
  | 0 => (x 5 && x 1)
  | 1 => x 5
  | 2 => x 0
  | 3 => x 1
  | 4 => x 4
  | 5 => x 3
  | 6 => (x 4 && x 2)
  | 7 => x 2
  | 8 => (x 5 && x 2)
  | _ => (x 0 && x 3)
def chart2 (x : Fin 6 → Bool) (i : Fin 10) : Bool :=
  match i.val with
  | 0 => (x 5 && x 2)
  | 1 => x 5
  | 2 => x 0
  | 3 => x 1
  | 4 => x 4
  | 5 => x 3
  | 6 => (x 1 && x 3)
  | 7 => x 2
  | 8 => (x 0 && x 4)
  | _ => (x 5 && x 1)
def chart3 (x : Fin 6 → Bool) (i : Fin 10) : Bool :=
  match i.val with
  | 0 => (x 5 && x 2)
  | 1 => x 5
  | 2 => x 0
  | 3 => x 1
  | 4 => x 4
  | 5 => x 3
  | 6 => (x 1 && x 3)
  | 7 => x 2
  | 8 => (x 5 && x 2)
  | _ => (x 0 && x 3)
def chart4 (x : Fin 6 → Bool) (i : Fin 10) : Bool :=
  match i.val with
  | 0 => x 3
  | 1 => x 1
  | 2 => x 0
  | 3 => x 2
  | 4 => (x 1 && x 5)
  | 5 => (x 2 && x 4)
  | 6 => x 4
  | 7 => x 5
  | 8 => (x 3 && x 2)
  | _ => (x 3 && x 0)
def chart5 (x : Fin 6 → Bool) (i : Fin 10) : Bool :=
  match i.val with
  | 0 => x 3
  | 1 => x 1
  | 2 => x 0
  | 3 => x 5
  | 4 => (x 4 && x 2)
  | 5 => (x 1 && x 5)
  | 6 => x 4
  | 7 => x 2
  | 8 => (x 3 && x 0)
  | _ => (x 3 && x 2)
def chart6 (x : Fin 6 → Bool) (i : Fin 10) : Bool :=
  match i.val with
  | 0 => (x 1 && x 5)
  | 1 => x 1
  | 2 => x 0
  | 3 => x 2
  | 4 => x 3
  | 5 => (x 2 && x 4)
  | 6 => x 4
  | 7 => x 5
  | 8 => (x 0 && x 3)
  | _ => (x 1 && x 2)
def chart7 (x : Fin 6 → Bool) (i : Fin 10) : Bool :=
  match i.val with
  | 0 => x 3
  | 1 => x 4
  | 2 => x 1
  | 3 => x 0
  | 4 => x 2
  | 5 => (x 4 && x 0)
  | 6 => (x 3 && x 1)
  | 7 => (x 2 && x 5)
  | 8 => x 5
  | _ => (x 4 && x 5)
def chart8 (x : Fin 6 → Bool) (i : Fin 10) : Bool :=
  match i.val with
  | 0 => x 3
  | 1 => x 4
  | 2 => x 1
  | 3 => x 0
  | 4 => x 2
  | 5 => (x 4 && x 2)
  | 6 => (x 3 && x 0)
  | 7 => (x 3 && x 5)
  | 8 => x 5
  | _ => (x 1 && x 5)
def chart9 (x : Fin 6 → Bool) (i : Fin 10) : Bool :=
  match i.val with
  | 0 => (x 4 && x 2)
  | 1 => x 4
  | 2 => x 1
  | 3 => x 0
  | 4 => x 5
  | 5 => x 3
  | 6 => (x 1 && x 5)
  | 7 => (x 4 && x 0)
  | 8 => x 2
  | _ => (x 1 && x 3)
def chart10 (x : Fin 6 → Bool) (i : Fin 10) : Bool :=
  match i.val with
  | 0 => (x 4 && x 2)
  | 1 => x 4
  | 2 => x 1
  | 3 => x 0
  | 4 => x 5
  | 5 => x 3
  | 6 => (x 0 && x 3)
  | 7 => (x 5 && x 2)
  | 8 => x 2
  | _ => (x 1 && x 3)
def chart11 (x : Fin 6 → Bool) (i : Fin 10) : Bool :=
  match i.val with
  | 0 => x 3
  | 1 => x 5
  | 2 => x 0
  | 3 => x 1
  | 4 => (x 3 && x 2)
  | 5 => (x 5 && x 1)
  | 6 => (x 3 && x 0)
  | 7 => x 2
  | 8 => x 4
  | _ => (x 5 && x 4)
def chart12 (x : Fin 6 → Bool) (i : Fin 10) : Bool :=
  match i.val with
  | 0 => x 3
  | 1 => (x 3 && x 5)
  | 2 => x 1
  | 3 => x 0
  | 4 => x 2
  | 5 => (x 1 && x 2)
  | 6 => (x 2 && x 4)
  | 7 => x 4
  | 8 => x 5
  | _ => (x 3 && x 0)
def deck : List ((Fin 6 → Bool) → Fin 10 → Bool) := [chart0, chart1, chart2, chart3, chart4, chart5, chart6, chart7, chart8, chart9, chart10, chart11, chart12]

set_option maxRecDepth 12000 in
lemma eq0 : ∀ x : Fin 6 → Bool, board (chart0 x) = f x := by
  decide +kernel

set_option maxRecDepth 12000 in
lemma eq1 : ∀ x : Fin 6 → Bool, board (chart1 x) = f x := by
  decide +kernel

set_option maxRecDepth 12000 in
lemma eq2 : ∀ x : Fin 6 → Bool, board (chart2 x) = f x := by
  decide +kernel

set_option maxRecDepth 12000 in
lemma eq3 : ∀ x : Fin 6 → Bool, board (chart3 x) = f x := by
  decide +kernel

set_option maxRecDepth 12000 in
lemma eq4 : ∀ x : Fin 6 → Bool, board (chart4 x) = f x := by
  decide +kernel

set_option maxRecDepth 12000 in
lemma eq5 : ∀ x : Fin 6 → Bool, board (chart5 x) = f x := by
  decide +kernel

set_option maxRecDepth 12000 in
lemma eq6 : ∀ x : Fin 6 → Bool, board (chart6 x) = f x := by
  decide +kernel

set_option maxRecDepth 12000 in
lemma eq7 : ∀ x : Fin 6 → Bool, board (chart7 x) = f x := by
  decide +kernel

set_option maxRecDepth 12000 in
lemma eq8 : ∀ x : Fin 6 → Bool, board (chart8 x) = f x := by
  decide +kernel

set_option maxRecDepth 12000 in
lemma eq9 : ∀ x : Fin 6 → Bool, board (chart9 x) = f x := by
  decide +kernel

set_option maxRecDepth 12000 in
lemma eq10 : ∀ x : Fin 6 → Bool, board (chart10 x) = f x := by
  decide +kernel

set_option maxRecDepth 12000 in
lemma eq11 : ∀ x : Fin 6 → Bool, board (chart11 x) = f x := by
  decide +kernel

set_option maxRecDepth 12000 in
lemma eq12 : ∀ x : Fin 6 → Bool, board (chart12 x) = f x := by
  decide +kernel

theorem everyChart {p} (hp : p ∈ deck) : ∀ x : Fin 6 → Bool, board (p x) = f x := by
  simp only [deck, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact eq0
  · exact eq1
  · exact eq2
  · exact eq3
  · exact eq4
  · exact eq5
  · exact eq6
  · exact eq7
  · exact eq8
  · exact eq9
  · exact eq10
  · exact eq11
  · exact eq12

theorem paidFloor {p} (hp : p ∈ deck) (D : Circuit) (fits : FanInTwo D)
    (ok : ∀ x : Fin 6 → Bool, D.eval (List.ofFn x) = board (p x)) : 12 ≤ D.size := by
  by_contra! h
  exact iroot D.size h (bridge D fits fun x => (ok x).trans (everyChart hp x))

theorem survivingInverter {p} (hp : p ∈ deck) (gs : List Gate) (o : ℕ)
    (fits : FanInTwo ⟨gs, o⟩) (neg : ∃ g ∈ gs, g.op = GateOp.not)
    (ok : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = board (p x)) :
    13 ≤ gs.length := by
  have hf : ∀ y : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn y) = f y :=
    fun x => (ok x).trans (everyChart hp x)
  by_contra small
  by_cases lo : gs.length < 12
  · exact iroot gs.length lo (bridge ⟨gs, o⟩ fits hf)
  · have eq12 : gs.length = 12 := by omega
    rcases bridge_not gs o fits neg hf with h | ⟨t, ht, S, hS, hl⟩
    · exact iroot (gs.length - 1) (by omega) h
    · rw [eq12] at hl
      exact iroot_pos ht hS hl
end NonlinearDonor9755
