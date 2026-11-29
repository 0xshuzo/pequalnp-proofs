import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_69753.Lower
section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

end Live

abbrev Pt := Fin 5 × Fin 5
abbrev Wire := Set Pt
abbrev G := Wire × Wire × Bool

def init : Set Wire := {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨
    (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}
def step (A : Set Wire) (g : G) : Set Wire := A ∪
    {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
def target : Wire := {p | (26957187 : Nat).testBit (5*p.1.val+p.2.val) = true}
noncomputable def ops (a b : Wire) : Finset Wire := by
  classical
  exact {a ∩ b, a ∪ b}

theorem program {goal : Wire} (gs : List G) (A : Finset Wire)
    (h : goal ∈ gs.foldl step (A : Set Wire)) : build ops goal gs.length A := by
  classical
  induction gs generalizing A with
  | nil => exact h
  | cons g gs ih =>
    rcases g with ⟨a,b,op⟩
    let z : Wire := if op then a ∩ b else a ∪ b
    by_cases ready : a ∈ A ∧ b ∈ A
    · have eq : step (A : Set Wire) (a,b,op) = ((insert z A : Finset Wire) : Set Wire) := by
        ext w
        simp [step,z,ready.1,ready.2,or_comm]
      simp only [List.foldl_cons,eq] at h
      have tail := ih (insert z A) h
      by_cases old : z ∈ A
      · exact Or.inl (by simpa [Finset.insert_eq_of_mem old] using tail)
      · have ne : a ≠ b := by
          intro same
          subst b
          cases op <;> simp [z,ready.1] at old
        have mem : z ∈ ops a b := by cases op <;> simp [ops,z]
        exact Or.inr ⟨a,ready.1,b,ready.2,ne,z,mem,tail⟩
    · have eq : step (A : Set Wire) (a,b,op) = (A : Set Wire) := by
        ext w
        by_cases aa : a ∈ A
        · have hb : b ∉ A := fun hb => ready ⟨aa,hb⟩
          simp [step,hb]
        · simp [step,aa]
      exact Or.inl (ih A (by simpa only [List.foldl_cons,eq] using h))

theorem small_basis (gs : List G) (h : target ∈ gs.foldl step init) :
    ∃ s : Finset Wire, (∀ w ∈ s, w ∈ init) ∧ s.card ≤ gs.length + 1 ∧
      ∀ p ∈ target, ∀ q ∉ target, ∃ w ∈ s, p ∈ w ∧ q ∉ w := by
  classical
  let A := init.toFinset
  have hA : (↑A : Set Wire) = init := by simp [A]
  have hb := program gs A (by simpa only [hA] using h)
  obtain ⟨s,hs,run⟩ := compress hb
  refine ⟨s,fun w hw => by simpa [A] using hs hw,live_card run,?_⟩
  intro p hp q hq
  apply live_separates (fun w : Wire => p ∈ w ∧ q ∉ w) ⟨hp,hq⟩ _ run
  intro a b w hw h
  rcases (by simpa [ops] using hw : w = a ∩ b ∨ w = a ∪ b) with rfl | rfl
  · change (p ∈ a ∧ p ∈ b) ∧ ¬(q ∈ a ∧ q ∈ b) at h
    by_cases qa : q ∈ a
    · exact Or.inr ⟨h.1.2,fun qb => h.2 ⟨qa,qb⟩⟩
    · exact Or.inl ⟨h.1.1,qa⟩
  · change (p ∈ a ∨ p ∈ b) ∧ ¬(q ∈ a ∨ q ∈ b) at h
    exact h.1.elim (fun pa => Or.inl ⟨pa,fun qa => h.2 (Or.inl qa)⟩)
      (fun pb => Or.inr ⟨pb,fun qb => h.2 (Or.inr qb)⟩)

end PEqualNP.Outside.L_meta_69753.Lower
namespace PEqualNP.Outside.L_meta_69753.Lower
inductive Tree (α : Type)
  | atom (x : α)
  | pair (o : Bool) (a b : Tree α)

namespace Tree
variable {α : Type} [DecidableEq α]
def value (f : Bool → α → α → α) : Tree α → α
  | .atom x => x
  | .pair o a b => f o (value f a) (value f b)
def count (w : α) : Tree α → Nat
  | .atom x => if x = w then 1 else 0
  | .pair _ a b => count w a + count w b
def replace (z : α) (g : Tree α) : Tree α → Tree α
  | .atom x => if x = z then g else .atom x
  | .pair o a b => .pair o (replace z g a) (replace z g b)

end Tree
end PEqualNP.Outside.L_meta_69753.Lower
namespace PEqualNP.Outside.L_meta_69753.Spectrum
def fixed : Array Nat := #[3, 12, 21, 26]
def merge (o : Bool) (x y : Nat) := if o then x &&& y else x ||| y
inductive Form : Nat → Nat → (Fin 5 → Nat) → Prop
  | row (i : Fin 4) : Form (2^i.val) 0 (fun _ => fixed[i.val]!)
  | col (b : Fin 5 → Bool) : Form 0 1 (fun j => if b j then 31 else 0)
  | node {l c r d x y} (o : Bool) (disj : l &&& r = 0) (a : Form l c x) (b : Form r d y) :
      Form (l ||| r) (c+d) (fun j => merge o (x j) (y j))

end PEqualNP.Outside.L_meta_69753.Spectrum
namespace PEqualNP.Outside.L_meta_69753.Lower.Tree
open PEqualNP.Outside.L_meta_69753.Spectrum
variable {α : Type} [DecidableEq α]

def rowSet (label : α → Option (Fin 4)) : Tree α → Finset (Fin 4)
  | .atom x => (label x).toFinset
  | .pair _ a b => rowSet label a ∪ rowSet label b
def rowUse (label : α → Option (Fin 4)) (i : Fin 4) : Tree α → Nat
  | .atom x => if label x = some i then 1 else 0
  | .pair _ a b => rowUse label i a + rowUse label i b
def colsUsed (label : α → Option (Fin 4)) : Tree α → Nat
  | .atom x => if (label x).isSome then 0 else 1
  | .pair _ a b => colsUsed label a + colsUsed label b
def readTree (input : α → Fin 5 → Nat) : Tree α → Fin 5 → Nat
  | .atom x => input x
  | .pair o a b => fun j => merge o (readTree input a j) (readTree input b j)
def code (s : Finset (Fin 4)) : Nat := s.sum (fun i => 2^i.val)
theorem code_union : ∀ a b : Finset (Fin 4), code (a ∪ b) = code a ||| code b := by decide +kernel
theorem code_disjoint : ∀ a b : Finset (Fin 4), Disjoint a b → code a &&& code b = 0 := by decide +kernel

theorem rowSet_use (label : α → Option (Fin 4)) (i : Fin 4) (t : Tree α) :
    i ∈ rowSet label t ↔ 0 < rowUse label i t := by
  induction t with
  | atom x => cases h : label x with
    | none => simp [rowSet,rowUse,h]
    | some y => by_cases e : y = i <;> simp_all [rowSet,rowUse,eq_comm]
  | pair o a b ia ib =>
    simp only [rowSet,Finset.mem_union,ia,ib,rowUse]
    omega

theorem translate (label : α → Option (Fin 4)) (input : α → Fin 5 → Nat) (t : Tree α)
    (linear : ∀ i, rowUse label i t ≤ 1)
    (atom : ∀ x, 0 < count x t →
      Form (code ((label x).toFinset)) (if (label x).isSome then 0 else 1) (input x)) :
    Form (code (rowSet label t)) (colsUsed label t) (readTree input t) := by
  induction t with
  | atom w => exact atom w (by simp [count])
  | pair o a b ia ib =>
    have left (i) : rowUse label i a ≤ 1 := by have h := linear i; change _ + _ ≤ 1 at h; omega
    have right (i) : rowUse label i b ≤ 1 := by have h := linear i; change _ + _ ≤ 1 at h; omega
    have dl : Disjoint (rowSet label a) (rowSet label b) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have aPos := (rowSet_use label i a).mp hi
      have bPos := (rowSet_use label i b).mp hj
      have bound := linear i
      change _ + _ ≤ 1 at bound
      omega
    have la := ia left (fun x hx => atom x (by change 0 < _ + _; omega))
    have lb := ib right (fun x hx => atom x (by change 0 < _ + _; omega))
    simpa only [rowSet,code_union,colsUsed,readTree] using Form.node o (code_disjoint _ _ dl) la lb

theorem use_of_unique (label : α → Option (Fin 4)) (keys : Fin 4 → α)
    (codeEq : ∀ x i, label x = some i ↔ x = keys i) (t : Tree α) (i : Fin 4) :
    rowUse label i t = count (keys i) t := by
  induction t with
  | atom x => simp [rowUse,count,codeEq]
  | pair o a b ia ib => simp [rowUse,count,ia,ib]

end PEqualNP.Outside.L_meta_69753.Lower.Tree
