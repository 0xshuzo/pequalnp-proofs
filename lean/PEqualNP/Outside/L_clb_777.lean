import PEqualNP.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PEqualNP.Outside.L_clb_777

abbrev Bits (d : ℕ) := Fin d → Bool

def Prefix {X Y : Type} {d : ℕ} (τ : X → Y → Bits d) (t : ℕ) (w : Bits d) (x : X) (y : Y) : Prop :=
  ∀ u : Fin d, u.val < t → τ x y u = w u

def Protocol {X Y : Type} {d : ℕ} (τ : X → Y → Bits d) : Prop :=
  ∀ t : Fin d, ∀ w : Bits d,
    (∀ x y y', Prefix τ t w x y → Prefix τ t w x y' → τ x y t = τ x y' t) ∨
    (∀ x x' y, Prefix τ t w x y → Prefix τ t w x' y → τ x y t = τ x' y t)

theorem prefix_mono {X Y : Type} {d t u : ℕ} {τ : X → Y → Bits d} {w : Bits d} {x : X} {y : Y}
    (h : Prefix τ t w x y) (hu : u ≤ t) : Prefix τ u w x y := by
  intro i hi; exact h i (by omega)

theorem rectangle {X Y : Type} {d : ℕ} {τ : X → Y → Bits d} (hp : Protocol τ) :
    ∀ t, t ≤ d → ∀ (w : Bits d) (x x' : X) (y y' : Y),
      Prefix τ t w x y → Prefix τ t w x' y' →
      Prefix τ t w x y' ∧ Prefix τ t w x' y := by
  intro t
  induction t with
  | zero => intro _ w x x' y y' _ _; constructor <;> intro u hu <;> omega
  | succ t ih =>
    intro ht w x x' y y' hxy hx'y'
    have h1 := prefix_mono hxy (Nat.le_succ t)
    have h2 := prefix_mono hx'y' (Nat.le_succ t)
    obtain ⟨h3,h4⟩ := ih (by omega) w x x' y y' h1 h2
    let i : Fin d := ⟨t,by omega⟩
    have h5 : τ x y' i = w i ∧ τ x' y i = w i := by
      rcases hp i w with ha | hb
      · exact ⟨(ha x y' y h3 h1).trans (hxy i (by dsimp [i]; omega)),
          (ha x' y y' h4 h2).trans (hx'y' i (by dsimp [i]; omega))⟩
      · exact ⟨(hb x x' y' h3 h2).trans (hx'y' i (by dsimp [i]; omega)),
          (hb x' x y h4 h1).trans (hxy i (by dsimp [i]; omega))⟩
    constructor
    · intro u hu
      by_cases h : u.val < t
      · exact h3 u h
      · have he : u = i := Fin.ext (by dsimp [i]; omega)
        simpa [he] using h5.1
    · intro u hu
      by_cases h : u.val < t
      · exact h4 u h
      · have he : u = i := Fin.ext (by dsimp [i]; omega)
        simpa [he] using h5.2

theorem transcript_rectangle {X Y : Type} {d : ℕ} {τ : X → Y → Bits d} (hp : Protocol τ)
    {w : Bits d} {x x' : X} {y y' : Y} (h : τ x y = w) (h' : τ x' y' = w) :
    τ x y' = w ∧ τ x' y = w := by
  have h1 : Prefix τ d w x y := by intro u _; exact congrFun h u
  have h2 : Prefix τ d w x' y' := by intro u _; exact congrFun h' u
  obtain ⟨h3,h4⟩ := rectangle hp d le_rfl w x x' y y' h1 h2
  constructor
  · funext u; exact h3 u u.isLt
  · funext u; exact h4 u u.isLt

inductive Tree (n : ℕ) where
 | leaf : Fin n → Tree n
 | and : Tree n → Tree n → Tree n
 | or : Tree n → Tree n → Tree n

def Tree.eval {n : ℕ} : Tree n → (Fin n → Bool) → Bool
 | .leaf i,x => x i
 | .and a b,x => a.eval x && b.eval x
 | .or a b,x => a.eval x || b.eval x

def Tree.depth {n : ℕ} : Tree n → ℕ
 | .leaf _ => 0
 | .and a b => max a.depth b.depth + 1
 | .or a b => max a.depth b.depth + 1

def Tree.leaves {n : ℕ} : Tree n → ℕ
 | .leaf _ => 1
 | .and a b => a.leaves + b.leaves
 | .or a b => a.leaves + b.leaves

noncomputable def traces {X Y : Type} {d : ℕ} (τ : X → Y → Bits d) (A : Finset X) (B : Finset Y) : Finset (Bits d) := by
  classical
  exact (A ×ˢ B).image (fun p => τ p.1 p.2)

def Restricted {X Y : Type} {d : ℕ} (τ : X → Y → Bits d) (A : Finset X) (B : Finset Y) : Prop :=
  ∀ t : Fin d, ∀ w : Bits d,
    (∀ x ∈ A, ∀ y ∈ B, ∀ y' ∈ B, Prefix τ t w x y → Prefix τ t w x y' → τ x y t = τ x y' t) ∨
    (∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, Prefix τ t w x y → Prefix τ t w x' y → τ x y t = τ x' y t)

def tail {X Y : Type} {d : ℕ} (τ : X → Y → Bits (d+1)) (x : X) (y : Y) : Bits d :=
  fun i => τ x y i.succ

theorem cons_tail {d : ℕ} (w : Bits (d+1)) : Fin.cases (w 0) (fun i => w i.succ) = w := by
  funext i; exact Fin.cases rfl (fun _ => rfl) i

theorem prefix_extend {X Y : Type} {d : ℕ} {τ : X → Y → Bits (d+1)}
    (t : Fin d) (w : Bits d) (b : Bool) (x : X) (y : Y)
    (h0 : τ x y 0 = b) (h : Prefix (tail τ) t w x y) :
    Prefix τ t.succ (Fin.cases b w) x y := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · intro _; exact h0
  · intro hj
    exact h j (by change j.val < t.val; change j.val+1 < t.val+1 at hj; omega)

theorem restricted_tail {X Y : Type} {d : ℕ} {τ : X → Y → Bits (d+1)}
    {A A' : Finset X} {B B' : Finset Y} (hp : Restricted τ A B)
    (ha : A' ⊆ A) (hb : B' ⊆ B) (b : Bool)
    (h0 : ∀ x ∈ A', ∀ y ∈ B', τ x y 0 = b) : Restricted (tail τ) A' B' := by
  intro t w
  rcases hp t.succ (Fin.cases b w) with h | h
  · left
    intro x hx y hy y' hy' hxy hxy'
    exact h x (ha hx) y (hb hy) y' (hb hy')
      (prefix_extend t w b x y (h0 x hx y hy) hxy)
      (prefix_extend t w b x y' (h0 x hx y' hy') hxy')
  · right
    intro x hx x' hx' y hy hxy hx'y
    exact h x (ha hx) x' (ha hx') y (hb hy)
      (prefix_extend t w b x y (h0 x hx y hy) hxy)
      (prefix_extend t w b x' y (h0 x' hx' y hy) hx'y)

theorem traces_mono {X Y : Type} {d : ℕ} (τ : X → Y → Bits d)
    {A A' : Finset X} {B B' : Finset Y} (ha : A' ⊆ A) (hb : B' ⊆ B) :
    traces τ A' B' ⊆ traces τ A B := by
  classical
  apply Finset.image_subset_image
  exact Finset.product_subset_product ha hb

theorem traces_tail_le {X Y : Type} {d : ℕ} (τ : X → Y → Bits (d+1)) (A : Finset X) (B : Finset Y) :
    (traces (tail τ) A B).card ≤ (traces τ A B).card := by
  classical
  have he : traces (tail τ) A B = (traces τ A B).image (fun w i => w i.succ) := by
    simp only [traces, Finset.image_image]
    rfl
  rw [he]; exact Finset.card_image_le

theorem traces_disjoint {X Y : Type} {d : ℕ} (τ : X → Y → Bits (d+1))
    (A₀ A₁ : Finset X) (B₀ B₁ : Finset Y)
    (h0 : ∀ x ∈ A₀, ∀ y ∈ B₀, τ x y 0 = false)
    (h1 : ∀ x ∈ A₁, ∀ y ∈ B₁, τ x y 0 = true) :
    Disjoint (traces τ A₀ B₀) (traces τ A₁ B₁) := by
  classical
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨⟨x',y'⟩,hp',he⟩ := Finset.mem_image.mp hw'
  have h := congrFun he 0
  rw [h0 x (Finset.mem_product.mp hp).1 y (Finset.mem_product.mp hp).2,
    h1 x' (Finset.mem_product.mp hp').1 y' (Finset.mem_product.mp hp').2] at h
  contradiction

theorem traces_split_le {X Y : Type} {d : ℕ} (τ : X → Y → Bits (d+1))
    (A A₀ A₁ : Finset X) (B B₀ B₁ : Finset Y)
    (ha0 : A₀ ⊆ A) (ha1 : A₁ ⊆ A) (hb0 : B₀ ⊆ B) (hb1 : B₁ ⊆ B)
    (h0 : ∀ x ∈ A₀, ∀ y ∈ B₀, τ x y 0 = false)
    (h1 : ∀ x ∈ A₁, ∀ y ∈ B₁, τ x y 0 = true) :
    (traces (tail τ) A₀ B₀).card + (traces (tail τ) A₁ B₁).card ≤ (traces τ A B).card := by
  classical
  have hc := Finset.card_union_of_disjoint (traces_disjoint τ A₀ A₁ B₀ B₁ h0 h1)
  have hs : traces τ A₀ B₀ ∪ traces τ A₁ B₁ ⊆ traces τ A B :=
    Finset.union_subset (traces_mono τ ha0 hb0) (traces_mono τ ha1 hb1)
  have hl := Finset.card_le_card hs
  have h00 := traces_tail_le τ A₀ B₀
  have h11 := traces_tail_le τ A₁ B₁
  omega

theorem build_tree {n : ℕ} (d : ℕ) :
    ∀ (τ : (Fin n → Bool) → (Fin n → Bool) → Bits d) (o : Bits d → Fin n)
      (A B : Finset (Fin n → Bool)), A.Nonempty → B.Nonempty → Restricted τ A B →
      (∀ x ∈ A, ∀ y ∈ B, x (o (τ x y)) = true ∧ y (o (τ x y)) = false) →
      ∃ T : Tree n, T.depth ≤ d ∧ T.leaves ≤ (traces τ A B).card ∧
        (∀ x ∈ A, T.eval x = true) ∧ (∀ y ∈ B, T.eval y = false) := by
  classical
  induction d with
  | zero =>
    intro τ o A B hA hB hp hc
    obtain ⟨x₀,hx₀⟩ := hA
    obtain ⟨y₀,hy₀⟩ := hB
    let w : Bits 0 := fun i => Fin.elim0 i
    have he (x y : Fin n → Bool) : τ x y = w := by funext i; exact Fin.elim0 i
    have hne : (traces τ A B).Nonempty :=
      ⟨τ x₀ y₀, Finset.mem_image.mpr ⟨(x₀,y₀),Finset.mem_product.mpr ⟨hx₀,hy₀⟩,rfl⟩⟩
    refine ⟨.leaf (o w), by simp [Tree.depth], Finset.one_le_card.mpr hne, ?_, ?_⟩
    · intro x hx
      simpa [Tree.eval, he] using (hc x hx y₀ hy₀).1
    · intro y hy
      simpa [Tree.eval, he] using (hc x₀ hx₀ y hy).2
  | succ d ih =>
    intro τ o A B hA hB hp hc
    have solve (A' B' : Finset (Fin n → Bool)) (ha : A' ⊆ A) (hb : B' ⊆ B)
        (hA' : A'.Nonempty) (hB' : B'.Nonempty) (b : Bool)
        (hbit : ∀ x ∈ A', ∀ y ∈ B', τ x y 0 = b) :
        ∃ T : Tree n, T.depth ≤ d ∧ T.leaves ≤ (traces (tail τ) A' B').card ∧
          (∀ x ∈ A', T.eval x = true) ∧ (∀ y ∈ B', T.eval y = false) := by
      apply ih (tail τ) (fun w => o (Fin.cases b w)) A' B' hA' hB'
        (restricted_tail hp ha hb b hbit)
      intro x hx y hy
      have he : Fin.cases b (tail τ x y) = τ x y := by
        rw [← hbit x hx y hy]
        exact cons_tail (τ x y)
      simpa only [he] using hc x (ha hx) y (hb hy)
    have emptyPrefix (x y : Fin n → Bool) : Prefix τ 0 (fun _ => false) x y := by
      intro u hu; omega
    rcases hp 0 (fun _ => false) with ha | hb
    · obtain ⟨y₀,hy₀⟩ := hB
      let A₀ := A.filter (fun x => τ x y₀ 0 = false)
      let A₁ := A.filter (fun x => τ x y₀ 0 = true)
      have sub0 : A₀ ⊆ A := Finset.filter_subset _ _
      have sub1 : A₁ ⊆ A := Finset.filter_subset _ _
      have cover : ∀ x ∈ A, x ∈ A₀ ∨ x ∈ A₁ := by
        intro x hx
        cases h : τ x y₀ 0 <;> simp [A₀,A₁,h,hx]
      have bit0 : ∀ x ∈ A₀, ∀ y ∈ B, τ x y 0 = false := by
        intro x hx y hy
        exact (ha x (sub0 hx) y hy y₀ hy₀ (emptyPrefix x y) (emptyPrefix x y₀)).trans (Finset.mem_filter.mp hx).2
      have bit1 : ∀ x ∈ A₁, ∀ y ∈ B, τ x y 0 = true := by
        intro x hx y hy
        exact (ha x (sub1 hx) y hy y₀ hy₀ (emptyPrefix x y) (emptyPrefix x y₀)).trans (Finset.mem_filter.mp hx).2
      by_cases h0 : A₀.Nonempty
      · obtain ⟨T₀,hd0,hl0,ht0,hf0⟩ := solve A₀ B sub0 (by rfl) h0 ⟨y₀,hy₀⟩ false bit0
        by_cases h1 : A₁.Nonempty
        · obtain ⟨T₁,hd1,hl1,ht1,hf1⟩ := solve A₁ B sub1 (by rfl) h1 ⟨y₀,hy₀⟩ true bit1
          have hsum := traces_split_le τ A A₀ A₁ B B B sub0 sub1 (by rfl) (by rfl) bit0 bit1
          refine ⟨.or T₀ T₁, ?_, ?_, ?_, ?_⟩
          · simp only [Tree.depth]; omega
          · simp only [Tree.leaves]; omega
          · intro x hx
            rcases cover x hx with h | h
            · simp [Tree.eval, ht0 x h]
            · simp [Tree.eval, ht1 x h]
          · intro y hy; simp [Tree.eval, hf0 y hy, hf1 y hy]
        · have hle := (traces_tail_le τ A₀ B).trans (Finset.card_le_card (traces_mono τ sub0 (by rfl)))
          refine ⟨T₀, by omega, hl0.trans hle, ?_, hf0⟩
          intro x hx
          rcases cover x hx with h | h
          · exact ht0 x h
          · exact False.elim (h1 ⟨x,h⟩)
      · have h1 : A₁.Nonempty := by
          obtain ⟨x,hx⟩ := hA
          rcases cover x hx with h | h
          · exact False.elim (h0 ⟨x,h⟩)
          · exact ⟨x,h⟩
        obtain ⟨T₁,hd1,hl1,ht1,hf1⟩ := solve A₁ B sub1 (by rfl) h1 ⟨y₀,hy₀⟩ true bit1
        have hle := (traces_tail_le τ A₁ B).trans (Finset.card_le_card (traces_mono τ sub1 (by rfl)))
        refine ⟨T₁, by omega, hl1.trans hle, ?_, hf1⟩
        intro x hx
        rcases cover x hx with h | h
        · exact False.elim (h0 ⟨x,h⟩)
        · exact ht1 x h
    · obtain ⟨x₀,hx₀⟩ := hA
      let B₀ := B.filter (fun y => τ x₀ y 0 = false)
      let B₁ := B.filter (fun y => τ x₀ y 0 = true)
      have sub0 : B₀ ⊆ B := Finset.filter_subset _ _
      have sub1 : B₁ ⊆ B := Finset.filter_subset _ _
      have cover : ∀ y ∈ B, y ∈ B₀ ∨ y ∈ B₁ := by
        intro y hy
        cases h : τ x₀ y 0 <;> simp [B₀,B₁,h,hy]
      have bit0 : ∀ x ∈ A, ∀ y ∈ B₀, τ x y 0 = false := by
        intro x hx y hy
        exact (hb x hx x₀ hx₀ y (sub0 hy) (emptyPrefix x y) (emptyPrefix x₀ y)).trans (Finset.mem_filter.mp hy).2
      have bit1 : ∀ x ∈ A, ∀ y ∈ B₁, τ x y 0 = true := by
        intro x hx y hy
        exact (hb x hx x₀ hx₀ y (sub1 hy) (emptyPrefix x y) (emptyPrefix x₀ y)).trans (Finset.mem_filter.mp hy).2
      by_cases h0 : B₀.Nonempty
      · obtain ⟨T₀,hd0,hl0,ht0,hf0⟩ := solve A B₀ (by rfl) sub0 ⟨x₀,hx₀⟩ h0 false bit0
        by_cases h1 : B₁.Nonempty
        · obtain ⟨T₁,hd1,hl1,ht1,hf1⟩ := solve A B₁ (by rfl) sub1 ⟨x₀,hx₀⟩ h1 true bit1
          have hsum := traces_split_le τ A A A B B₀ B₁ (by rfl) (by rfl) sub0 sub1 bit0 bit1
          refine ⟨.and T₀ T₁, ?_, ?_, ?_, ?_⟩
          · simp only [Tree.depth]; omega
          · simp only [Tree.leaves]; omega
          · intro x hx; simp [Tree.eval, ht0 x hx, ht1 x hx]
          · intro y hy
            rcases cover y hy with h | h
            · simp [Tree.eval, hf0 y h]
            · simp [Tree.eval, hf1 y h]
        · have hle := (traces_tail_le τ A B₀).trans (Finset.card_le_card (traces_mono τ (by rfl) sub0))
          refine ⟨T₀, by omega, hl0.trans hle, ht0, ?_⟩
          intro y hy
          rcases cover y hy with h | h
          · exact hf0 y h
          · exact False.elim (h1 ⟨y,h⟩)
      · have h1 : B₁.Nonempty := by
          obtain ⟨y,hy⟩ := hB
          rcases cover y hy with h | h
          · exact False.elim (h0 ⟨y,h⟩)
          · exact ⟨y,h⟩
        obtain ⟨T₁,hd1,hl1,ht1,hf1⟩ := solve A B₁ (by rfl) sub1 ⟨x₀,hx₀⟩ h1 true bit1
        have hle := (traces_tail_le τ A B₁).trans (Finset.card_le_card (traces_mono τ (by rfl) sub1))
        refine ⟨T₁, by omega, hl1.trans hle, ht1, ?_⟩
        intro y hy
        rcases cover y hy with h | h
        · exact False.elim (h0 ⟨y,h⟩)
        · exact hf1 y h

def TracePrefix {X Y : Type} (r : X → Y → List Bool) (t : ℕ) (w : ℕ → Bool) (x : X) (y : Y) : Prop :=
  ∀ u < t, (r x y).getD u false = w u

def TraceProtocol {X Y : Type} (r : X → Y → List Bool) : Prop :=
  ∀ t : ℕ, ∀ w : ℕ → Bool,
    (∀ x y y', TracePrefix r t w x y → TracePrefix r t w x y' → (r x y).getD t false = (r x y').getD t false) ∨
    (∀ x x' y, TracePrefix r t w x y → TracePrefix r t w x' y → (r x y).getD t false = (r x' y).getD t false)

def consTrace {X Y : Type} (h : X → Y → Bool) (r₀ r₁ : X → Y → List Bool) (x : X) (y : Y) : List Bool :=
  h x y :: if h x y then r₁ x y else r₀ x y

theorem cons_trace_protocol {X Y : Type} (h : X → Y → Bool) (r₀ r₁ : X → Y → List Bool)
    (hh : (∀ x y y', h x y = h x y') ∨ (∀ x x' y, h x y = h x' y))
    (hp₀ : TraceProtocol r₀) (hp₁ : TraceProtocol r₁) : TraceProtocol (consTrace h r₀ r₁) := by
  intro t w
  cases t with
  | zero =>
    rcases hh with ha | hb
    · left; intro x y y' _ _; simpa [consTrace] using ha x y y'
    · right; intro x x' y _ _; simpa [consTrace] using hb x x' y
  | succ t =>
    let r := fun x y => if w 0 then r₁ x y else r₀ x y
    have hr : TraceProtocol r := by
      cases hw : w 0
      · simpa [r,hw] using hp₀
      · simpa [r,hw] using hp₁
    have first {x : X} {y : Y} (hp : TracePrefix (consTrace h r₀ r₁) (t+1) w x y) : h x y = w 0 := by
      simpa [consTrace] using hp 0 (by omega)
    have rest {x : X} {y : Y} (hp : TracePrefix (consTrace h r₀ r₁) (t+1) w x y) :
        TracePrefix r t (fun u => w (u+1)) x y := by
      intro u hu
      have hh := hp (u+1) (by omega)
      simpa [consTrace, first hp, r] using hh
    rcases hr t (fun u => w (u+1)) with ha | hb
    · left
      intro x y y' hxy hxy'
      have he := ha x y y' (rest hxy) (rest hxy')
      simpa [consTrace,first hxy,first hxy',r] using he
    · right
      intro x x' y hxy hx'y
      have he := hb x x' y (rest hxy) (rest hx'y)
      simpa [consTrace,first hxy,first hx'y,r] using he

def Tree.trace {n : ℕ} : Tree n → (Fin n → Bool) → (Fin n → Bool) → List Bool
 | .leaf _,_,_ => []
 | .and a b,x,y => consTrace (fun _ y => a.eval y) a.trace b.trace x y
 | .or a b,x,y => consTrace (fun x _ => !a.eval x) a.trace b.trace x y

theorem Tree.trace_protocol {n : ℕ} (T : Tree n) : TraceProtocol T.trace := by
  induction T with
  | leaf i => intro t w; left; intro x y y' _ _; simp [Tree.trace]
  | and a b ha hb => exact cons_trace_protocol _ _ _ (Or.inr (by intros; rfl)) ha hb
  | or a b ha hb => exact cons_trace_protocol _ _ _ (Or.inl (by intros; rfl)) ha hb

theorem Tree.trace_length {n : ℕ} (T : Tree n) (x y : Fin n → Bool) : (T.trace x y).length ≤ T.depth := by
  induction T with
  | leaf i => simp [trace,depth]
  | and a b ha hb => simp only [trace,consTrace,List.length_cons,depth]; split <;> omega
  | or a b ha hb => simp only [trace,consTrace,List.length_cons,depth]; split <;> omega

def Tree.leafAt {n : ℕ} : Tree n → (Fin n → Bool) → (Fin n → Bool) → Fin n
 | .leaf i,_,_ => i
 | .and a b,x,y => if a.eval y then b.leafAt x y else a.leafAt x y
 | .or a b,x,y => if !a.eval x then b.leafAt x y else a.leafAt x y

theorem Tree.leafAt_correct {n : ℕ} (T : Tree n) (x y : Fin n → Bool)
    (hx : T.eval x = true) (hy : T.eval y = false) :
    x (T.leafAt x y) = true ∧ y (T.leafAt x y) = false := by
  induction T with
  | leaf i => exact ⟨hx,hy⟩
  | and a b ha hb =>
    have hax : a.eval x = true ∧ b.eval x = true := by simpa [eval] using hx
    cases he : a.eval y
    · simp only [leafAt, he, Bool.false_eq_true, if_false]
      exact ha hax.1 he
    · simp only [leafAt, he, if_true]
      apply hb hax.2
      simpa [eval,he] using hy
  | or a b ha hb =>
    cases he : a.eval x
    · simp only [leafAt, he, Bool.not_false, if_true]
      apply hb
      · simpa [eval,he] using hx
      · exact (Bool.or_eq_false_iff.mp hy).2
    · simp only [leafAt, he, Bool.not_true, Bool.false_eq_true, if_false]
      exact ha he (Bool.or_eq_false_iff.mp hy).1

def Tree.decode {n : ℕ} : Tree n → (ℕ → Bool) → Fin n
 | .leaf i,_ => i
 | .and a b,w => if w 0 then b.decode (fun t => w (t+1)) else a.decode (fun t => w (t+1))
 | .or a b,w => if w 0 then b.decode (fun t => w (t+1)) else a.decode (fun t => w (t+1))

theorem Tree.decode_trace {n : ℕ} (T : Tree n) (x y : Fin n → Bool) (w : ℕ → Bool)
    (hw : ∀ t, t < (T.trace x y).length → w t = (T.trace x y).getD t false) :
    T.decode w = T.leafAt x y := by
  induction T generalizing w with
  | leaf i => rfl
  | and a b ha hb =>
    have h0 : w 0 = a.eval y := by simpa [trace,consTrace] using hw 0 (by simp [trace,consTrace])
    cases he : a.eval y
    · simp only [decode,leafAt,h0,he,Bool.false_eq_true,if_false]
      apply ha
      intro t ht
      simpa [trace,consTrace,he] using hw (t+1) (by simp [trace,consTrace,he]; omega)
    · simp only [decode,leafAt,h0,he,if_true]
      apply hb
      intro t ht
      simpa [trace,consTrace,he] using hw (t+1) (by simp [trace,consTrace,he]; omega)
  | or a b ha hb =>
    have h0 : w 0 = !a.eval x := by simpa [trace,consTrace] using hw 0 (by simp [trace,consTrace])
    cases he : a.eval x
    · simp only [decode,leafAt,h0,he,Bool.not_false,if_true]
      apply hb
      intro t ht
      simpa [trace,consTrace,he] using hw (t+1) (by simp [trace,consTrace,he]; omega)
    · simp only [decode,leafAt,h0,he,Bool.not_true,Bool.false_eq_true,if_false]
      apply ha
      intro t ht
      simpa [trace,consTrace,he] using hw (t+1) (by simp [trace,consTrace,he]; omega)

def extend {d : ℕ} (w : Bits d) (t : ℕ) : Bool :=
  if h : t < d then w ⟨t,h⟩ else false

def Tree.pad {n : ℕ} (T : Tree n) (x y : Fin n → Bool) : Bits T.depth :=
  fun i => (T.trace x y).getD i false

def Tree.output {n : ℕ} (T : Tree n) (w : Bits T.depth) : Fin n := T.decode (extend w)

theorem Tree.pad_protocol {n : ℕ} (T : Tree n) : Protocol T.pad := by
  intro t w
  have liftPrefix {x y : Fin n → Bool} (h : Prefix T.pad t w x y) :
      TracePrefix T.trace t (extend w) x y := by
    intro u hu
    have hd : u < T.depth := by omega
    have hh := h ⟨u,hd⟩ hu
    simpa only [pad,extend,dif_pos hd] using hh
  rcases T.trace_protocol t (extend w) with ha | hb
  · left; intro x y y' h h'; exact ha x y y' (liftPrefix h) (liftPrefix h')
  · right; intro x x' y h h'; exact hb x x' y (liftPrefix h) (liftPrefix h')

theorem Tree.output_pad {n : ℕ} (T : Tree n) (x y : Fin n → Bool) : T.output (T.pad x y) = T.leafAt x y := by
  apply T.decode_trace
  intro t ht
  have hd : t < T.depth := lt_of_lt_of_le ht (T.trace_length x y)
  simp [extend, hd, pad]

def Tree.paths {n : ℕ} : Tree n → Finset (List Bool)
 | .leaf _ => {[]}
 | .and a b => (a.paths.image (false :: ·)) ∪ (b.paths.image (true :: ·))
 | .or a b => (a.paths.image (false :: ·)) ∪ (b.paths.image (true :: ·))

theorem Tree.paths_card {n : ℕ} (T : Tree n) : T.paths.card ≤ T.leaves := by
  induction T with
  | leaf i => simp [paths,leaves]
  | and a b ha hb =>
    have h := Finset.card_union_le (a.paths.image (false :: ·)) (b.paths.image (true :: ·))
    have h0 := Finset.card_image_le (s:=a.paths) (f:=(false :: ·))
    have h1 := Finset.card_image_le (s:=b.paths) (f:=(true :: ·))
    simp only [paths,leaves]; omega
  | or a b ha hb =>
    have h := Finset.card_union_le (a.paths.image (false :: ·)) (b.paths.image (true :: ·))
    have h0 := Finset.card_image_le (s:=a.paths) (f:=(false :: ·))
    have h1 := Finset.card_image_le (s:=b.paths) (f:=(true :: ·))
    simp only [paths,leaves]; omega

theorem Tree.trace_mem_paths {n : ℕ} (T : Tree n) (x y : Fin n → Bool) : T.trace x y ∈ T.paths := by
  induction T with
  | leaf i => simp [trace,paths]
  | and a b ha hb =>
    cases h : a.eval y
    · simp only [trace,consTrace,h,Bool.false_eq_true,if_false,paths]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,ha,rfl⟩)
    · simp only [trace,consTrace,h,if_true,paths]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hb,rfl⟩)
  | or a b ha hb =>
    cases h : a.eval x
    · simp only [trace,consTrace,h,Bool.not_false,if_true,paths]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hb,rfl⟩)
    · simp only [trace,consTrace,h,Bool.not_true,Bool.false_eq_true,if_false,paths]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,ha,rfl⟩)

theorem Tree.transcript_count {n : ℕ} (T : Tree n) (A B : Finset (Fin n → Bool)) :
    (traces T.pad A B).card ≤ T.leaves := by
  classical
  let codes := T.paths.image (fun r (i : Fin T.depth) => r.getD i false)
  have hs : traces T.pad A B ⊆ codes := by
    intro w hw
    obtain ⟨⟨x,y⟩,_,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image.mpr ⟨T.trace x y, T.trace_mem_paths x y, rfl⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans T.paths_card)

theorem tree_protocol {n : ℕ} (T : Tree n) (A B : Finset (Fin n → Bool))
    (ha : ∀ x ∈ A, T.eval x = true) (hb : ∀ y ∈ B, T.eval y = false) :
    ∃ (d : ℕ) (τ : (Fin n → Bool) → (Fin n → Bool) → Bits d) (o : Bits d → Fin n),
      d ≤ T.depth ∧ Protocol τ ∧
      (∀ x ∈ A, ∀ y ∈ B, x (o (τ x y)) = true ∧ y (o (τ x y)) = false) ∧
      (traces τ A B).card ≤ T.leaves := by
  refine ⟨T.depth,T.pad,T.output,le_rfl,T.pad_protocol,?_,T.transcript_count A B⟩
  intro x hx y hy
  rw [T.output_pad]
  exact T.leafAt_correct x y (ha x hx) (hb y hy)

open PEqualNP.CircuitLowerBounds

def Tree.nodes {n : ℕ} : Tree n → ℕ
 | .leaf _ => 0
 | .and a b => a.nodes+b.nodes+1
 | .or a b => a.nodes+b.nodes+1

def Tree.root {n : ℕ} : Tree n → ℕ → ℕ
 | .leaf i,_ => i.val
 | .and a b,off => off+a.nodes+b.nodes
 | .or a b,off => off+a.nodes+b.nodes

def Tree.gates {n : ℕ} : Tree n → ℕ → List Gate
 | .leaf _,_ => []
 | .and a b,off => a.gates off ++ b.gates (off+a.nodes) ++ [⟨.and,[a.root off,b.root (off+a.nodes)]⟩]
 | .or a b,off => a.gates off ++ b.gates (off+a.nodes) ++ [⟨.or,[a.root off,b.root (off+a.nodes)]⟩]

theorem Tree.gates_length {n : ℕ} (T : Tree n) (off : ℕ) : (T.gates off).length = T.nodes := by
  induction T generalizing off <;> simp_all [gates,nodes,Nat.add_assoc]

theorem Tree.nodes_leaves {n : ℕ} (T : Tree n) : T.nodes+1 = T.leaves := by
  induction T <;> simp_all [nodes,leaves] <;> omega

theorem Tree.root_lt {n off : ℕ} (T : Tree n) (h : n ≤ off) : T.root off < off+T.nodes := by
  cases T with
  | leaf i => simp only [root,nodes]; omega
  | and a b => simp only [root,nodes]; omega
  | or a b => simp only [root,nodes]; omega

def Valid (off : ℕ) : List Gate → Prop
 | [] => True
 | g::gs => (∀ v ∈ g.inputs, v < off) ∧ Valid (off+1) gs

theorem valid_append (a b : List Gate) (off : ℕ) :
    Valid off (a++b) ↔ Valid off a ∧ Valid (off+a.length) b := by
  induction a generalizing off with
  | nil => simp [Valid]
  | cons g gs ih => simp [Valid,ih,and_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem valid_index {gs : List Gate} {off : ℕ} (h : Valid off gs) :
    ∀ j : Fin gs.length, ∀ v ∈ (gs.get j).inputs, v < off+j.val := by
  induction gs generalizing off with
  | nil => intro j; exact Fin.elim0 j
  | cons g gs ih =>
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa using h.1
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih h.2 k

theorem Tree.gates_valid {n : ℕ} (T : Tree n) (off : ℕ) (h : n ≤ off) : Valid off (T.gates off) := by
  induction T generalizing off with
  | leaf i => trivial
  | and a b ha hb | or a b ha hb =>
    simp only [gates,valid_append,gates_length,List.length_append]
    refine ⟨⟨ha off h,hb _ (by omega)⟩,?_⟩
    simp only [Valid,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,true_and,and_true]
    have h0 := a.root_lt h
    have h1 := b.root_lt (show n ≤ off+a.nodes by omega)
    constructor <;> omega

theorem Tree.gates_binary {n : ℕ} (T : Tree n) (off : ℕ) :
    ∀ g ∈ T.gates off, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length=2 := by
  induction T generalizing off with
  | leaf i => simp [gates]
  | and a b ha hb | or a b ha hb =>
    intro g hg
    simp only [gates,List.mem_append,List.mem_singleton] at hg
    rcases hg with (h | h) | rfl
    · exact ha _ g h
    · exact hb _ g h
    · simp

def refs (gs : List Gate) (v : ℕ) : ℕ := (gs.map (fun g => g.inputs.count v)).sum

theorem refs_append (a b : List Gate) (v : ℕ) : refs (a++b) v = refs a v + refs b v := by
  simp [refs]

theorem refs_single (op : GateOp) (a b v : ℕ) :
    refs [⟨op,[a,b]⟩] v = (if a=v then 1 else 0)+(if b=v then 1 else 0) := by
  by_cases ha : a=v <;> by_cases hb : b=v <;> simp [refs,List.count_cons,ha,hb,eq_comm]

theorem Tree.internal_refs {n : ℕ} (T : Tree n) (off v : ℕ) (hn : n ≤ off) (hv : n ≤ v) :
    refs (T.gates off) v + (if T.root off=v then 1 else 0) =
      if off≤v ∧ v<off+T.nodes then 1 else 0 := by
  induction T generalizing off with
  | leaf i =>
    have hi : i.val ≠ v := by omega
    simp [gates,root,nodes,refs,hi]
  | and a b ha hb | or a b ha hb =>
    have h0 := ha off hn
    have h1 := hb (off+a.nodes) (by omega)
    simp only [gates,refs_append,refs_single]
    change refs (a.gates off) v + refs (b.gates (off+a.nodes)) v +
      ((if a.root off=v then 1 else 0)+(if b.root (off+a.nodes)=v then 1 else 0)) +
      (if off+a.nodes+b.nodes=v then 1 else 0) =
      if off≤v ∧ v<off+(a.nodes+b.nodes+1) then 1 else 0
    have part : (if off≤v ∧ v<off+a.nodes then 1 else 0) +
        (if off+a.nodes≤v ∧ v<off+a.nodes+b.nodes then 1 else 0) +
        (if off+a.nodes+b.nodes=v then 1 else 0) =
        if off≤v ∧ v<off+(a.nodes+b.nodes+1) then 1 else 0 := by
      split_ifs <;> omega
    omega

open PEqualNP.CircuitLowerBounds

def wireFold {α : Type} (sem : Gate → List α → α) (gs : List Gate) (w : List α) : List α :=
  gs.foldl (fun w g => w ++ [sem g w]) w

theorem wireFold_length {α : Type} (sem : Gate → List α → α) (gs : List Gate) (w : List α) :
    (wireFold sem gs w).length = w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [wireFold]
  | cons g gs ih => simp only [wireFold,List.foldl_cons]; exact (ih _).trans (by simp; omega)

theorem wireFold_old {α : Type} (sem : Gate → List α → α) (gs : List Gate) (w : List α)
    (i : ℕ) (df : α) (hi : i<w.length) : (wireFold sem gs w).getD i df = w.getD i df := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (wireFold sem gs (w++[sem g w])).getD i df = _
    rw [ih _ (by simp; omega), List.getD_append _ _ _ _ hi]

theorem wireFold_append {α : Type} (sem : Gate → List α → α) (gs hs : List Gate) (w : List α) :
    wireFold sem (gs++hs) w = wireFold sem hs (wireFold sem gs w) := by
  simp [wireFold,List.foldl_append]

def Tree.interp {n : ℕ} {α : Type} (aop bop : α → α → α) (inp : Fin n → α) : Tree n → α
 | .leaf i => inp i
 | .and a b => aop (a.interp aop bop inp) (b.interp aop bop inp)
 | .or a b => bop (a.interp aop bop inp) (b.interp aop bop inp)

theorem Tree.compiled_interp {n : ℕ} {α : Type} (T : Tree n)
    (sem : Gate → List α → α) (aop bop : α → α → α) (df : α)
    (hsemA : ∀ a b w, sem ⟨.and,[a,b]⟩ w = aop (w.getD a df) (w.getD b df))
    (hsemB : ∀ a b w, sem ⟨.or,[a,b]⟩ w = bop (w.getD a df) (w.getD b df))
    (inp : Fin n → α) (off : ℕ) (w : List α) (hn : n≤off) (hw : w.length=off)
    (hi : ∀ i : Fin n, w.getD i.val df = inp i) :
    (wireFold sem (T.gates off) w).getD (T.root off) df = T.interp aop bop inp := by
  induction T generalizing off w with
  | leaf i => exact hi i
  | and a b ha hb =>
    let wa := wireFold sem (a.gates off) w
    let wb := wireFold sem (b.gates (off+a.nodes)) wa
    have hwa : wa.length=off+a.nodes := by simp [wa,wireFold_length,hw,Tree.gates_length]
    have hwb : wb.length=off+a.nodes+b.nodes := by simp [wb,wireFold_length,hwa,Tree.gates_length]
    have hia : ∀ i : Fin n, wa.getD i.val df=inp i := by
      intro i; rw [wireFold_old sem _ _ _ df (by omega)]; exact hi i
    have hleft := ha off w hn hw hi
    have hright := hb (off+a.nodes) wa (by omega) hwa hia
    have hold : wb.getD (a.root off) df = wa.getD (a.root off) df :=
      wireFold_old sem _ _ _ df (by rw [hwa]; exact a.root_lt hn)
    simp only [gates,root,interp,wireFold_append]
    change (wb ++ [sem ⟨.and,[a.root off,b.root (off+a.nodes)]⟩ wb]).getD (off+a.nodes+b.nodes) df = _
    rw [← hwb,List.getD_append_right _ _ _ _ le_rfl]
    simp only [Nat.sub_self,List.getD_cons_zero]
    rw [hsemA,hold,hleft,hright]
  | or a b ha hb =>
    let wa := wireFold sem (a.gates off) w
    let wb := wireFold sem (b.gates (off+a.nodes)) wa
    have hwa : wa.length=off+a.nodes := by simp [wa,wireFold_length,hw,Tree.gates_length]
    have hwb : wb.length=off+a.nodes+b.nodes := by simp [wb,wireFold_length,hwa,Tree.gates_length]
    have hia : ∀ i : Fin n, wa.getD i.val df=inp i := by
      intro i; rw [wireFold_old sem _ _ _ df (by omega)]; exact hi i
    have hleft := ha off w hn hw hi
    have hright := hb (off+a.nodes) wa (by omega) hwa hia
    have hold : wb.getD (a.root off) df = wa.getD (a.root off) df :=
      wireFold_old sem _ _ _ df (by rw [hwa]; exact a.root_lt hn)
    simp only [gates,root,interp,wireFold_append]
    change (wb ++ [sem ⟨.or,[a.root off,b.root (off+a.nodes)]⟩ wb]).getD (off+a.nodes+b.nodes) df = _
    rw [← hwb,List.getD_append_right _ _ _ _ le_rfl]
    simp only [Nat.sub_self,List.getD_cons_zero]
    rw [hsemB,hold,hleft,hright]

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def Tree.compile {n : ℕ} (T : Tree n) : Circuit := ⟨T.gates n,T.root n⟩

theorem Tree.interp_eval {n : ℕ} (T : Tree n) (x : Fin n → Bool) :
    T.interp (· && ·) (· || ·) x = T.eval x := by induction T <;> simp_all [interp,eval]

theorem Tree.interp_depth {n : ℕ} (T : Tree n) :
    T.interp (fun a b => max a b+1) (fun a b => max a b+1) (fun _ => 0) = T.depth := by
  induction T <;> simp_all [interp,depth]

theorem Tree.compile_eval {n : ℕ} (T : Tree n) (x : Fin n → Bool) :
    T.compile.eval (List.ofFn x) = T.eval x := by
  have he := T.compiled_interp
    (fun g w => g.op.eval (g.inputs.map (fun i => w.getD i false)))
    (· && ·) (· || ·) false
    (by intros; simp [GateOp.eval]) (by intros; simp [GateOp.eval])
    x n (List.ofFn x) le_rfl (by simp) (by intro i; simp)
  simpa only [compile,Circuit.eval,Circuit.wires,wireFold,Tree.interp_eval] using he

theorem Tree.compile_depth {n : ℕ} (T : Tree n) : T.compile.depth n = T.depth := by
  have he := T.compiled_interp
    (fun g w => (g.inputs.map (fun i => w.getD i 0)).foldr max 0+1)
    (fun a b => max a b+1) (fun a b => max a b+1) 0
    (by intros; simp) (by intros; simp)
    (fun _ => 0) n (List.replicate n 0) le_rfl (by simp)
    (by intro i; exact List.getD_replicate 0 i.isLt)
  simpa only [compile,Circuit.depth,Circuit.depths,wireFold,Tree.interp_depth] using he

theorem Tree.compile_monotone {n : ℕ} (T : Tree n) : Monotone2 T.compile := by
  intro g hg
  have h := T.gates_binary n g hg
  exact ⟨by simpa using h.1, by omega⟩

theorem Tree.compile_zero {n : ℕ} (T : Tree n) (h : T.compile.gates.length=0) : T.compile.output<n := by
  have hr := T.root_lt (off:=n) le_rfl
  have hn : T.nodes=0 := by simpa [compile,gates_length] using h
  simpa [compile,hn] using hr

theorem Tree.compile_last {n : ℕ} (T : Tree n) (h : T.compile.gates.length≠0) :
    T.compile.output+1 = n+T.compile.gates.length := by
  cases T with
  | leaf i => simp [compile,gates] at h
  | and a b | or a b => simp [compile,gates_length,root,nodes]; omega

theorem Tree.compile_refs {n : ℕ} (T : Tree n) (v : ℕ) (hv : n≤v) :
    (T.compile.gates.map (fun g => g.inputs.count v)).sum ≤ 1 := by
  have he := T.internal_refs n v le_rfl hv
  change refs (T.gates n) v ≤ 1
  split_ifs at he <;> omega

theorem reverse_circuit : ∀ (n d : ℕ) (τ : (Fin n → Bool) → (Fin n → Bool) → Fin d → Bool) (o : (Fin d → Bool) → Fin n)
    (A B : Finset (Fin n → Bool)),
  A.Nonempty → B.Nonempty →
  (∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y' : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
      τ x y t = τ x y' t) ∨
    (∀ x x' y : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
      τ x y t = τ x' y t)) →
  (∀ x ∈ A, ∀ y ∈ B, x (o (τ x y)) = true ∧ y (o (τ x y)) = false) →
  ∃ ψ : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 ψ ∧
    (∀ g ∈ ψ.gates, g.inputs.length = 2) ∧
    (∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < n + (j : ℕ)) ∧
    (∀ v : ℕ, n ≤ v → (ψ.gates.map (fun g => g.inputs.count v)).sum ≤ 1) ∧
    (ψ.gates.length = 0 → ψ.output < n) ∧
    (ψ.gates.length ≠ 0 → ψ.output + 1 = n + ψ.gates.length) ∧
    ψ.gates.length + 1 ≤ ((A ×ˢ B).image (fun p => τ p.1 p.2)).card ∧
    ψ.depth n ≤ d ∧
    (∀ x ∈ A, ψ.eval (List.ofFn x) = true) ∧ (∀ y ∈ B, ψ.eval (List.ofFn y) = false) := by
  classical
  intro n d τ o A B hA hB hp hc
  have hr : Restricted τ A B := by
    intro t w
    rcases hp t w with ha | hb
    · left
      intro x hx y hy y' hy' h h'
      exact ha x y y' h h'
    · right
      intro x hx x' hx' y hy h h'
      exact hb x x' y h h'
  obtain ⟨T, hd, hl, ht, hf⟩ := build_tree d τ o A B hA hB hr hc
  refine ⟨T.compile, T.compile_monotone, ?_, ?_, ?_, T.compile_zero, T.compile_last, ?_, ?_, ?_, ?_⟩
  · intro g hg
    exact (T.gates_binary n g hg).2
  · exact valid_index (T.gates_valid n le_rfl)
  · exact T.compile_refs
  · simpa only [Tree.compile, Tree.gates_length, Tree.nodes_leaves, traces] using hl
  · simpa only [Tree.compile_depth] using hd
  · intro x hx; rw [T.compile_eval]; exact ht x hx
  · intro y hy; rw [T.compile_eval]; exact hf y hy

open PEqualNP.CircuitLowerBounds

def treeGate {n : ℕ} (df : Tree n) (g : Gate) (w : List (Tree n)) : Tree n :=
  match g.op with
  | .and => .and (w.getD (g.inputs.getD 0 0) df) (w.getD (g.inputs.getD 1 0) df)
  | .or => .or (w.getD (g.inputs.getD 0 0) df) (w.getD (g.inputs.getD 1 0) df)
  | _ => df

theorem map_getD_lt {α β : Type} (w : List α) (f : α → β) (i : ℕ) (da : α) (db : β)
    (hi : i<w.length) : (w.map f).getD i db = f (w.getD i da) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
  simp

theorem treeGate_interp {n : ℕ} {α : Type} (df : Tree n) (g : Gate) (w : List (Tree n))
    (hbin : (g.op=.and ∨ g.op=.or) ∧ g.inputs.length=2) (hvalid : ∀ v∈g.inputs,v<w.length)
    (sem : Gate → List α → α) (aop bop : α → α → α) (dα : α)
    (hsemA : ∀ a b w, sem ⟨.and,[a,b]⟩ w = aop (w.getD a dα) (w.getD b dα))
    (hsemB : ∀ a b w, sem ⟨.or,[a,b]⟩ w = bop (w.getD a dα) (w.getD b dα))
    (inp : Fin n → α) :
    (treeGate df g w).interp aop bop inp = sem g (w.map (Tree.interp aop bop inp)) := by
  obtain ⟨op,ins⟩ := g
  dsimp only at hbin hvalid
  obtain ⟨a,b,hi⟩ := List.length_eq_two.mp hbin.2
  subst ins
  have ha : a<w.length := hvalid a (by simp)
  have hb : b<w.length := hvalid b (by simp)
  rcases hbin.1 with ho | ho <;> subst op
  · rw [hsemA,map_getD_lt _ _ _ df dα ha,map_getD_lt _ _ _ df dα hb]
    rfl
  · rw [hsemB,map_getD_lt _ _ _ df dα ha,map_getD_lt _ _ _ df dα hb]
    rfl

theorem unroll_interp {n : ℕ} {α : Type} (df : Tree n) (gs : List Gate) (w : List (Tree n))
    (hbin : ∀ g∈gs,(g.op=.and ∨ g.op=.or) ∧ g.inputs.length=2)
    (hvalid : Valid w.length gs)
    (sem : Gate → List α → α) (aop bop : α → α → α) (dα : α)
    (hsemA : ∀ a b w, sem ⟨.and,[a,b]⟩ w = aop (w.getD a dα) (w.getD b dα))
    (hsemB : ∀ a b w, sem ⟨.or,[a,b]⟩ w = bop (w.getD a dα) (w.getD b dα))
    (inp : Fin n → α) :
    (wireFold (treeGate df) gs w).map (Tree.interp aop bop inp) =
      wireFold sem gs (w.map (Tree.interp aop bop inp)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hg := treeGate_interp df g w (hbin g (by simp)) hvalid.1 sem aop bop dα hsemA hsemB inp
    have htail : Valid (w++[treeGate df g w]).length gs := by simpa using hvalid.2
    have h := ih (w++[treeGate df g w]) (by intro g' hg'; exact hbin g' (by simp [hg'])) htail
    simpa only [wireFold,List.foldl_cons,List.map_append,List.map_cons,List.map_nil,hg] using h

theorem valid_of_index {off : ℕ} {gs : List Gate}
    (h : ∀ j : Fin gs.length, ∀ v∈(gs.get j).inputs,v<off+j.val) : Valid off gs := by
  induction gs generalizing off with
  | nil => trivial
  | cons g gs ih =>
    constructor
    · simpa using h 0
    · apply ih
      intro j
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h j.succ

def unroll {n : ℕ} (hn : 1≤n) (C : Circuit) : Tree n :=
  let df : Tree n := .leaf ⟨0,by omega⟩
  (wireFold (treeGate df) C.gates (List.ofFn (fun i : Fin n => Tree.leaf i))).getD C.output df

theorem unroll_semantics {n : ℕ} (hn : 1≤n) (C : Circuit)
    (hbin : ∀ g∈C.gates,(g.op=.and ∨ g.op=.or) ∧ g.inputs.length=2)
    (hv : Valid n C.gates) (ho : C.output<n+C.gates.length) :
    (∀ x : Fin n → Bool, (unroll hn C).eval x=C.eval (List.ofFn x)) ∧
      (unroll hn C).depth=C.depth n := by
  let df : Tree n := .leaf ⟨0,by omega⟩
  let init := List.ofFn (fun i : Fin n => Tree.leaf i)
  have hiv : Valid init.length C.gates := by simpa [init] using hv
  have hroot : C.output < (wireFold (treeGate df) C.gates init).length := by
    simpa [wireFold_length,init] using ho
  constructor
  · intro x
    have h := unroll_interp df C.gates init hbin hiv
      (fun g w => g.op.eval (g.inputs.map (fun i => w.getD i false)))
      (· && ·) (· || ·) false (by intros; simp [GateOp.eval]) (by intros; simp [GateOp.eval]) x
    have he := congrArg (fun w : List Bool => w.getD C.output false) h
    rw [map_getD_lt _ _ _ df false hroot] at he
    simpa [unroll,df,init,Tree.interp_eval,Tree.interp,List.map_ofFn,Function.comp_def,wireFold,Circuit.eval,Circuit.wires] using he
  · have h := unroll_interp df C.gates init hbin hiv
      (fun g w => (g.inputs.map (fun i => w.getD i 0)).foldr max 0+1)
      (fun a b => max a b+1) (fun a b => max a b+1) 0
      (by intros; simp) (by intros; simp) (fun _ => 0)
    have he := congrArg (fun w : List ℕ => w.getD C.output 0) h
    rw [map_getD_lt _ _ _ df 0 hroot] at he
    simpa [unroll,df,init,Tree.interp_depth,Tree.interp,List.map_ofFn,Function.comp_def,wireFold,Circuit.depth,Circuit.depths,List.ofFn_const] using he

open PEqualNP.CircuitLowerBounds

def costGate (g : Gate) (w : List ℕ) : ℕ := (g.inputs.map (fun i => w.getD i 0)).sum+1

theorem cost_balance (gs : List Gate) (w : List ℕ) (hv : Valid w.length gs) :
    (wireFold costGate gs w).sum = w.sum+gs.length+
      ((gs.flatMap Gate.inputs).map (fun i => (wireFold costGate gs w).getD i 0)).sum := by
  induction gs generalizing w with
  | nil => simp [wireFold]
  | cons g gs ih =>
    have ht : Valid (w++[costGate g w]).length gs := by simpa using hv.2
    have h := ih (w++[costGate g w]) ht
    have he : (g.inputs.map (fun i => (wireFold costGate (g::gs) w).getD i 0)).sum =
        (g.inputs.map (fun i => w.getD i 0)).sum := by
      congr 1
      apply List.map_congr_left
      intro i hi
      exact wireFold_old costGate _ _ _ 0 (hv.1 i hi)
    change (wireFold costGate (g::gs) w).sum = _ at h
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons]
    rw [he]
    simp only [List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at h
    change (wireFold costGate (g::gs) w).sum = w.sum+costGate g w+gs.length+
      ((gs.flatMap Gate.inputs).map (fun i => (wireFold costGate (g::gs) w).getD i 0)).sum at h
    have hc : costGate g w = (g.inputs.map (fun i => w.getD i 0)).sum+1 := rfl
    omega

theorem sum_getD_range (w : List ℕ) : (∑ i ∈ Finset.range w.length, w.getD i 0) = w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simpa [List.getD_cons_succ,List.getD_cons_zero,Nat.add_comm] using congrArg (· + a) ih

theorem filter_zero_sum (L : List ℕ) (p : ℕ → Bool) (c : ℕ → ℕ)
    (hz : ∀ v∈L,p v=false → c v=0) : ((L.filter p).map c).sum=(L.map c).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ht := ih (by intro v hv; exact hz v (by simp [hv]))
    cases hp : p a
    · have ha := hz a (by simp) hp
      simp [hp,ha,ht]
    · simp [hp,ht]

theorem valid_inputs_bound {n : ℕ} {gs : List Gate} (hv : Valid n gs) :
    ∀ v∈gs.flatMap Gate.inputs, v < n+gs.length-1 := by
  intro v h
  obtain ⟨g,hg,hv'⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hg
  subst g
  have hi := valid_index hv j v hv'
  omega

theorem cost_budget {n : ℕ} (gs : List Gate) (hv : Valid n gs)
    (href : ∀ v, n≤v → refs gs v≤1) (o : ℕ) (ho : o+1=n+gs.length) :
    (wireFold costGate gs (List.replicate n 0)).getD o 0 ≤ gs.length := by
  classical
  let w := wireFold costGate gs (List.replicate n 0)
  let L := (gs.flatMap Gate.inputs).filter (fun v => decide (n≤v))
  have hlen : w.length=n+gs.length := by simp [w,wireFold_length]
  have hzero : ∀ v, v<n → w.getD v 0=0 := by
    intro v hv
    rw [wireFold_old costGate _ _ _ 0 (by simpa using hv)]
    exact List.getD_replicate 0 hv
  have hsum : ((gs.flatMap Gate.inputs).map (fun v => w.getD v 0)).sum =
      (L.map (fun v => w.getD v 0)).sum := by
    symm
    apply filter_zero_sum
    intro v _ hv
    exact hzero v (by simpa using hv)
  have hbal := cost_balance gs (List.replicate n 0) (by simpa using hv)
  change w.sum = _ at hbal
  rw [hsum] at hbal
  simp only [List.sum_replicate,smul_zero,Nat.zero_add] at hbal
  have hnd : L.Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro v
    by_cases hnv : n≤v
    · have he : L.count v = refs gs v := by
        rw [List.count_filter (by simpa using hnv),List.count_flatMap]
        rfl
      rw [he]; exact href v hnv
    · have hnot : v∉L := by simp [L,hnv]
      simp [List.count_eq_zero.mpr hnot]
  have hsub : L.toFinset ⊆ Finset.range o := by
    intro v hvL
    have hvL' := (List.mem_filter.mp (List.mem_toFinset.mp hvL)).1
    have hb := valid_inputs_bound hv v hvL'
    exact Finset.mem_range.mpr (by omega)
  have hnot : o∉L.toFinset := by intro h; have := Finset.mem_range.mp (hsub h); omega
  have hsubset : insert o L.toFinset ⊆ Finset.range w.length := by
    intro v hh
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact Finset.mem_range.mpr (by omega)
    · have := Finset.mem_range.mp (hsub hh)
      exact Finset.mem_range.mpr (by omega)
  have hle := Finset.sum_le_sum_of_subset (f:=fun v => w.getD v 0) hsubset
  rw [Finset.sum_insert hnot,List.sum_toFinset _ hnd,sum_getD_range] at hle
  change w.getD o 0 ≤ gs.length
  omega

open PEqualNP.CircuitLowerBounds

theorem Tree.interp_nodes {n : ℕ} (T : Tree n) :
    T.interp (fun a b => a+b+1) (fun a b => a+b+1) (fun _ => 0) = T.nodes := by
  induction T <;> simp_all [Tree.interp,Tree.nodes]

theorem unroll_cost {n : ℕ} (hn : 1≤n) (C : Circuit)
    (hbin : ∀ g∈C.gates,(g.op=.and ∨ g.op=.or) ∧ g.inputs.length=2)
    (hv : Valid n C.gates) (ho : C.output<n+C.gates.length) :
    (unroll hn C).nodes = (wireFold costGate C.gates (List.replicate n 0)).getD C.output 0 := by
  let df : Tree n := .leaf ⟨0,by omega⟩
  let init := List.ofFn (fun i : Fin n => Tree.leaf i)
  have hiv : Valid init.length C.gates := by simpa [init] using hv
  have hroot : C.output < (wireFold (treeGate df) C.gates init).length := by
    simpa [wireFold_length,init] using ho
  have h := unroll_interp df C.gates init hbin hiv costGate
    (fun a b => a+b+1) (fun a b => a+b+1) 0
    (by intros; simp [costGate]) (by intros; simp [costGate]) (fun _ => 0)
  have he := congrArg (fun w : List ℕ => w.getD C.output 0) h
  rw [map_getD_lt _ _ _ df 0 hroot] at he
  simpa [unroll,df,init,Tree.interp_nodes,Tree.interp,List.map_ofFn,Function.comp_def,List.ofFn_const] using he

theorem circuit_positive {n : ℕ} (C : Circuit)
    (hbin : ∀ g∈C.gates,g.inputs.length=2) (hv : Valid n C.gates)
    (hz : C.gates.length=0 → C.output<n) : 1≤n := by
  by_cases h : C.gates.length=0
  · have := hz h; omega
  · let j : Fin C.gates.length := ⟨0,by omega⟩
    obtain ⟨a,b,hab⟩ := List.length_eq_two.mp (hbin (C.gates.get j) (List.get_mem _ _))
    have ha := valid_index hv j a (by change a ∈ (C.gates.get j).inputs; rw [hab]; simp)
    dsimp [j] at ha
    omega

theorem circuit_output {n : ℕ} (C : Circuit)
    (hz : C.gates.length=0 → C.output<n)
    (hl : C.gates.length≠0 → C.output+1=n+C.gates.length) : C.output<n+C.gates.length := by
  by_cases h : C.gates.length=0
  · have := hz h; omega
  · have := hl h; omega

theorem unroll_leaves {n : ℕ} (hn : 1≤n) (C : Circuit)
    (hbin : ∀ g∈C.gates,(g.op=.and ∨ g.op=.or) ∧ g.inputs.length=2)
    (hv : Valid n C.gates) (href : ∀ v, n≤v → refs C.gates v≤1)
    (hz : C.gates.length=0 → C.output<n)
    (hl : C.gates.length≠0 → C.output+1=n+C.gates.length) :
    (unroll hn C).leaves≤C.gates.length+1 := by
  have he := unroll_cost hn C hbin hv (circuit_output C hz hl)
  have hb : (unroll hn C).nodes≤C.gates.length := by
    rw [he]
    by_cases h : C.gates.length=0
    · have hg := List.eq_nil_of_length_eq_zero h
      simp [hg,wireFold,List.getD_replicate 0 (hz h)]
    · exact cost_budget C.gates hv href C.output (hl h)
  have := (unroll hn C).nodes_leaves
  omega

theorem forward_circuit : ∀ (n : ℕ) (ψ : PEqualNP.CircuitLowerBounds.Circuit) (A B : Finset (Fin n → Bool)),
  PEqualNP.MetaComplexity.Monotone2 ψ →
  (∀ g ∈ ψ.gates, g.inputs.length = 2) →
  (∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < n + (j : ℕ)) →
  (∀ v : ℕ, n ≤ v → (ψ.gates.map (fun g => g.inputs.count v)).sum ≤ 1) →
  (ψ.gates.length = 0 → ψ.output < n) →
  (ψ.gates.length ≠ 0 → ψ.output + 1 = n + ψ.gates.length) →
  (∀ x ∈ A, ψ.eval (List.ofFn x) = true) → (∀ y ∈ B, ψ.eval (List.ofFn y) = false) →
  ∃ (d : ℕ) (τ : (Fin n → Bool) → (Fin n → Bool) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ ψ.depth n ∧
  (∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y' : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
      τ x y t = τ x y' t) ∨
    (∀ x x' y : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
      τ x y t = τ x' y t)) ∧
    (∀ x ∈ A, ∀ y ∈ B, x (o (τ x y)) = true ∧ y (o (τ x y)) = false) ∧
    ((A ×ˢ B).image (fun p => τ p.1 p.2)).card ≤ ψ.gates.length + 1 := by
  classical
  intro n C A B hm hb hi hr hz hl ha hf
  have hbin : ∀ g∈C.gates,(g.op=.and ∨ g.op=.or) ∧ g.inputs.length=2 := by
    intro g hg
    exact ⟨by simpa using (hm g hg).1, hb g hg⟩
  have hv := valid_of_index hi
  have hn := circuit_positive C hb hv hz
  have hs := unroll_semantics hn C hbin hv (circuit_output C hz hl)
  obtain ⟨d,τ,o,hd,hp,hc,hcount⟩ := tree_protocol (unroll hn C) A B
    (by intro x hx; rw [hs.1]; exact ha x hx)
    (by intro y hy; rw [hs.1]; exact hf y hy)
  refine ⟨d,τ,o,?_,hp,hc,?_⟩
  · simpa [hs.2] using hd
  · exact hcount.trans (unroll_leaves hn C hbin hv hr hz hl)

def signed {n : ℕ} (x : Fin n → Bool) : Fin (n+n) → Bool := Fin.append x (fun i => !x i)
def unsign {n : ℕ} : Fin (n+n) → Fin n := Fin.append id id

theorem signed_correct {n : ℕ} (x y : Fin n → Bool) (j : Fin (n+n))
    (hx : signed x j=true) (hy : signed y j=false) : x (unsign j) ≠ y (unsign j) := by
  induction j using Fin.addCases with
  | left i =>
    simp only [signed,Fin.append_left] at hx hy
    simp [unsign,hx,hy]
  | right i =>
    simp only [signed,Fin.append_right] at hx hy
    simp only [unsign,Fin.append_right,id_eq]
    intro he
    rw [he,hy] at hx
    contradiction

theorem signed_circuit : ∀ (n : ℕ) (ψ : PEqualNP.CircuitLowerBounds.Circuit) (A B : Finset (Fin n → Bool)),
  PEqualNP.MetaComplexity.Monotone2 ψ →
  (∀ g ∈ ψ.gates, g.inputs.length = 2) →
  (∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < 2 * n + (j : ℕ)) →
  (∀ v : ℕ, 2 * n ≤ v → (ψ.gates.map (fun g => g.inputs.count v)).sum ≤ 1) →
  (ψ.gates.length = 0 → ψ.output < 2 * n) →
  (ψ.gates.length ≠ 0 → ψ.output + 1 = 2 * n + ψ.gates.length) →
  (∀ x ∈ A, ψ.eval (List.ofFn x ++ List.ofFn (fun i : Fin n => !x i)) = true) →
  (∀ y ∈ B, ψ.eval (List.ofFn y ++ List.ofFn (fun i : Fin n => !y i)) = false) →
  ∃ (d : ℕ) (τ : (Fin n → Bool) → (Fin n → Bool) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ ψ.depth (2 * n) ∧
  (∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y' : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
      τ x y t = τ x y' t) ∨
    (∀ x x' y : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
      τ x y t = τ x' y t)) ∧
    (∀ x ∈ A, ∀ y ∈ B, x (o (τ x y)) ≠ y (o (τ x y))) ∧
    ((A ×ˢ B).image (fun p => τ p.1 p.2)).card ≤ ψ.gates.length + 1 := by
  classical
  intro n C A B hm hb hi hr hz hl ha hf
  simp only [two_mul] at hi hr hz hl ⊢
  let A' := A.image signed
  let B' := B.image signed
  have ha' : ∀ x∈A',C.eval (List.ofFn x)=true := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    simpa [signed,List.ofFn_fin_append] using ha z hz
  have hf' : ∀ y∈B',C.eval (List.ofFn y)=false := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    simpa [signed,List.ofFn_fin_append] using hf z hz
  obtain ⟨d,τ,o,hd,hp,hc,hcount⟩ := forward_circuit (n+n) C A' B' hm hb hi hr hz hl ha' hf'
  let τ' := fun x y => τ (signed x) (signed y)
  refine ⟨d,τ',fun w => unsign (o w),hd,?_,?_,?_⟩
  · intro t w
    rcases hp t w with h | h
    · left
      intro x y y' h1 h2
      exact h (signed x) (signed y) (signed y') h1 h2
    · right
      intro x x' y h1 h2
      exact h (signed x) (signed x') (signed y) h1 h2
  · intro x hx y hy
    have h := hc (signed x) (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
      (signed y) (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
    exact signed_correct x y _ h.1 h.2
  · apply le_trans (Finset.card_le_card ?_) hcount
    intro w hw
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_image.mpr ⟨(signed x,signed y),?_,rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x,(Finset.mem_product.mp hxy).1,rfl⟩,
      Finset.mem_image.mpr ⟨y,(Finset.mem_product.mp hxy).2,rfl⟩⟩

end PEqualNP.Outside.L_clb_777

theorem PEqualNP.Outside.L_clb_777 : ((∀ (n : ℕ) (ψ : PEqualNP.CircuitLowerBounds.Circuit) (A B : Finset (Fin n → Bool)),
  PEqualNP.MetaComplexity.Monotone2 ψ →
  (∀ g ∈ ψ.gates, g.inputs.length = 2) →
  (∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < n + (j : ℕ)) →
  (∀ v : ℕ, n ≤ v → (ψ.gates.map (fun g => g.inputs.count v)).sum ≤ 1) →
  (ψ.gates.length = 0 → ψ.output < n) →
  (ψ.gates.length ≠ 0 → ψ.output + 1 = n + ψ.gates.length) →
  (∀ x ∈ A, ψ.eval (List.ofFn x) = true) → (∀ y ∈ B, ψ.eval (List.ofFn y) = false) →
  ∃ (d : ℕ) (τ : (Fin n → Bool) → (Fin n → Bool) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ ψ.depth n ∧
  (∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y' : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
      τ x y t = τ x y' t) ∨
    (∀ x x' y : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
      τ x y t = τ x' y t)) ∧
    (∀ x ∈ A, ∀ y ∈ B, x (o (τ x y)) = true ∧ y (o (τ x y)) = false) ∧
    ((A ×ˢ B).image (fun p => τ p.1 p.2)).card ≤ ψ.gates.length + 1) ∧
(∀ (n : ℕ) (ψ : PEqualNP.CircuitLowerBounds.Circuit) (A B : Finset (Fin n → Bool)),
  PEqualNP.MetaComplexity.Monotone2 ψ →
  (∀ g ∈ ψ.gates, g.inputs.length = 2) →
  (∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < 2 * n + (j : ℕ)) →
  (∀ v : ℕ, 2 * n ≤ v → (ψ.gates.map (fun g => g.inputs.count v)).sum ≤ 1) →
  (ψ.gates.length = 0 → ψ.output < 2 * n) →
  (ψ.gates.length ≠ 0 → ψ.output + 1 = 2 * n + ψ.gates.length) →
  (∀ x ∈ A, ψ.eval (List.ofFn x ++ List.ofFn (fun i : Fin n => !x i)) = true) →
  (∀ y ∈ B, ψ.eval (List.ofFn y ++ List.ofFn (fun i : Fin n => !y i)) = false) →
  ∃ (d : ℕ) (τ : (Fin n → Bool) → (Fin n → Bool) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ ψ.depth (2 * n) ∧
  (∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y' : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
      τ x y t = τ x y' t) ∨
    (∀ x x' y : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
      τ x y t = τ x' y t)) ∧
    (∀ x ∈ A, ∀ y ∈ B, x (o (τ x y)) ≠ y (o (τ x y))) ∧
    ((A ×ˢ B).image (fun p => τ p.1 p.2)).card ≤ ψ.gates.length + 1) ∧
(∀ (n d : ℕ) (τ : (Fin n → Bool) → (Fin n → Bool) → Fin d → Bool) (o : (Fin d → Bool) → Fin n)
    (A B : Finset (Fin n → Bool)),
  A.Nonempty → B.Nonempty →
  (∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y' : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
      τ x y t = τ x y' t) ∨
    (∀ x x' y : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
      τ x y t = τ x' y t)) →
  (∀ x ∈ A, ∀ y ∈ B, x (o (τ x y)) = true ∧ y (o (τ x y)) = false) →
  ∃ ψ : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 ψ ∧
    (∀ g ∈ ψ.gates, g.inputs.length = 2) ∧
    (∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < n + (j : ℕ)) ∧
    (∀ v : ℕ, n ≤ v → (ψ.gates.map (fun g => g.inputs.count v)).sum ≤ 1) ∧
    (ψ.gates.length = 0 → ψ.output < n) ∧
    (ψ.gates.length ≠ 0 → ψ.output + 1 = n + ψ.gates.length) ∧
    ψ.gates.length + 1 ≤ ((A ×ˢ B).image (fun p => τ p.1 p.2)).card ∧
    ψ.depth n ≤ d ∧
    (∀ x ∈ A, ψ.eval (List.ofFn x) = true) ∧ (∀ y ∈ B, ψ.eval (List.ofFn y) = false))) := by
  exact ⟨PEqualNP.Outside.L_clb_777.forward_circuit, PEqualNP.Outside.L_clb_777.signed_circuit, PEqualNP.Outside.L_clb_777.reverse_circuit⟩
