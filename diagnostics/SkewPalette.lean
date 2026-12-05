import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_181.SkewPalette

abbrev X := Fin 8
def parity (f x : X) : Bool :=
  ((f.val.testBit 0 && x.val.testBit 0) ^^ (f.val.testBit 1 && x.val.testBit 1)) ^^
    (f.val.testBit 2 && x.val.testBit 2)
def color (x : X) : Fin 4 :=
  if x = 0 ∨ x = 1 then 0 else if x = 2 ∨ x = 4 then 1
  else if x = 3 ∨ x = 6 then 2 else 3
def palette (f : X) (b : Bool) : Finset (Fin 4) :=
  (Finset.univ.filter fun x : X => parity f x = b).image color

private theorem first_price : ∀ f : X, f ≠ 0 →
    6 ≤ (palette f false).card + (palette f true).card := by decide +kernel

inductive Tree where
  | leaf (c : Fin 4)
  | node (f : X) (left right : Tree)

def Tree.run : Tree → X → Fin 4
  | .leaf c, _ => c
  | .node f l r, x => if parity f x then r.run x else l.run x

def Tree.labels : Tree → List (Fin 4)
  | .leaf c => [c]
  | .node _ l r => l.labels ++ r.labels

private theorem hit (t : Tree) (x : X) : t.run x ∈ t.labels := by
  induction t with
  | leaf c => simp [Tree.run, Tree.labels]
  | node f l r il ir =>
    cases h : parity f x <;> simp [Tree.run, Tree.labels, h, il, ir]

theorem six (t : Tree) (h : ∀ x, t.run x = color x) : 6 ≤ t.labels.length := by
  induction t with
  | leaf c =>
    have h0 : c = 0 := h 0
    have h2 : c = 1 := h 2
    have v : (0 : Fin 4) = 1 := h0.symm.trans h2
    exact False.elim ((by decide : (0 : Fin 4) ≠ 1) v)
  | node f l r il ir =>
    by_cases z : f = 0
    · subst f
      have he : ∀ x : X, parity 0 x = false := by decide
      have ll : ∀ x, l.run x = color x := by
        intro x
        simpa [Tree.run, he x] using h x
      have hl := il ll
      simp only [Tree.labels, List.length_append]
      omega
    · have left : palette f false ⊆ l.labels.toFinset := by
        intro v hv
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
        have b := (Finset.mem_filter.mp hx).2
        have eq : l.run x = color x := by simpa [Tree.run, b] using h x
        exact List.mem_toFinset.mpr (by rw [←eq]; exact hit l x)
      have right : palette f true ⊆ r.labels.toFinset := by
        intro v hv
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
        have b := (Finset.mem_filter.mp hx).2
        have eq : r.run x = color x := by simpa [Tree.run, b] using h x
        exact List.mem_toFinset.mpr (by rw [←eq]; exact hit r x)
      have bound := first_price f z
      have h1 := Finset.card_le_card left
      have h2 := Finset.card_le_card right
      have h3 := List.toFinset_card_le l.labels
      have h4 := List.toFinset_card_le r.labels
      simp only [Tree.labels, List.length_append]
      omega

def formula (c y : Nat) : Bool :=
  (List.range 14).any fun j => c.testBit j &&
    (y.testBit (j / 2) == decide (j % 2 = 1))
def pairs0 : List Nat := [136, 2056, 2176]
def pairs1 : List Nat := [1026, 4098, 5120]
def pairs2 : List Nat := [260, 8196, 8448]
def pairs3 : List Nat := [65, 513, 576]

set_option maxHeartbeats 4000000 in
private theorem checked : (pairs0.all fun a => pairs1.all fun b =>
    pairs2.all fun c => pairs3.all fun d => (List.range 128).any fun y =>
    formula a y && formula b y && formula c y && formula d y) = true := by decide +kernel

theorem independent_assignment {a b c d : Nat}
    (ha : a ∈ pairs0) (hb : b ∈ pairs1) (hc : c ∈ pairs2) (hd : d ∈ pairs3) :
    ∃ y < 128, formula a y = true ∧ formula b y = true ∧
      formula c y = true ∧ formula d y = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp checked a ha) b hb) c hc) d hd
  obtain ⟨y,hy,hv⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hv
  exact ⟨y,List.mem_range.mp hy,hv.1.1.1,hv.1.1.2,hv.1.2,hv.2⟩

end PEqualNP.Outside.L_pcx_181.SkewPalette
