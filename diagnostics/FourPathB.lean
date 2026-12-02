import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8259_aux.FourPath

abbrev Board := Finset (Fin 4)
def path (x : Board) : Bool :=
  decide ((0 ∈ x ∧ 1 ∈ x) ∨ (1 ∈ x ∧ 2 ∈ x) ∨ (2 ∈ x ∧ 3 ∈ x))
def separates (S u v : Board) : Prop := ∃ t ∈ (Sᶜ).powerset, path (u ∪ t) ≠ path (v ∪ t)
def tripleAt (S : Board) : Prop := ∃ u ∈ S.powerset, ∃ v ∈ S.powerset, ∃ w ∈ S.powerset,
  separates S u v ∧ separates S u w ∧ separates S v w
instance (S u v : Board) : Decidable (separates S u v) := by unfold separates; infer_instance
instance (S : Board) : Decidable (tripleAt S) := by unfold tripleAt; infer_instance

lemma obstructionTable : ∀ S : Board, S.Nonempty → S ≠ Finset.univ → tripleAt S ∨ tripleAt Sᶜ := by
  decide +kernel

lemma collision (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> decide

lemma forbid (S : Board) (f g : Board → Bool) (h : Bool → Bool → Bool)
    (many : tripleAt S) (fac : ∀ x ⊆ S, ∀ y ⊆ Sᶜ, path (x ∪ y) = h (f x) (g y)) : False := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := many
  have ne (x y : Board) (xs : x ∈ S.powerset) (ys : y ∈ S.powerset)
      (sep : separates S x y) : f x ≠ f y := by
    obtain ⟨z,hz,sep⟩ := sep
    intro e
    apply sep
    rw [fac x (Finset.mem_powerset.mp xs) z (Finset.mem_powerset.mp hz),
        fac y (Finset.mem_powerset.mp ys) z (Finset.mem_powerset.mp hz),e]
  rcases collision (f a) (f b) (f c) with e|e|e
  · exact ne _ _ ha hb ab e
  · exact ne _ _ ha hc ac e
  · exact ne _ _ hb hc bc e

inductive Tree where
  | raw (i : Fin 4)
  | fixed (b : Bool)
  | gate (op : Bool → Bool → Bool) (l r : Tree)

def Tree.leaves : Tree → List (Fin 4)
  | .raw i => [i]
  | .fixed _ => []
  | .gate _ l r => l.leaves ++ r.leaves

def Tree.eval : Tree → Board → Bool
  | .raw i, v => decide (i ∈ v)
  | .fixed b, _ => b
  | .gate op l r, v => op (l.eval v) (r.eval v)

lemma Tree.congrEval (t : Tree) (x y : Board) (eq : ∀ i ∈ t.leaves, i ∈ x ↔ i ∈ y) :
    t.eval x = t.eval y := by
  induction t with
  | raw i => simp [Tree.eval,eq i (by simp [Tree.leaves])]
  | fixed => rfl
  | gate op l r hl hr =>
    have el := hl (fun i hi => eq i (List.mem_append_left _ hi))
    have er := hr (fun i hi => eq i (List.mem_append_right _ hi))
    simp only [Tree.eval,el,er]

private lemma existsMem {α : Type} (l : List α) (h : l ≠ []) : ∃ i, i ∈ l := by
  cases l with
  | nil => exact (h rfl).elim
  | cons a t => exact ⟨a,by simp⟩

/-- The graph function of an induced four-vertex path cannot be computed by
    a read-once formula over any binary Boolean basis, even with constants. -/
theorem notReadOnce (t : Tree) (all : ∀ i, i ∈ t.leaves) (once : t.leaves.Nodup)
    (post : Bool → Bool) : ¬ ∀ x, path x = post (t.eval x) := by
  induction t generalizing post with
  | raw i =>
    have a := all 0
    have b := all 1
    simp only [Tree.leaves,List.mem_singleton] at a b
    have contra : (0 : Fin 4) ≠ 1 := by decide
    exact (contra (a.trans b.symm)).elim
  | fixed b =>
    have a := all 0
    simp [Tree.leaves] at a
  | gate op l r hl hr =>
    change (l.leaves ++ r.leaves).Nodup at once
    obtain ⟨nl,nr,dj⟩ := List.nodup_append.mp once
    by_cases le : l.leaves = []
    · intro eq
      apply hr (by simpa [Tree.leaves,le] using all) nr (fun b => post (op (l.eval ∅) b))
      intro x
      have same := l.congrEval x ∅ (by simp [le])
      simpa [Tree.eval,same] using eq x
    by_cases re : r.leaves = []
    · intro eq
      apply hl (by simpa [Tree.leaves,re] using all) nl (fun b => post (op b (r.eval ∅)))
      intro x
      have same := r.congrEval x ∅ (by simp [re])
      simpa [Tree.eval,same] using eq x
    let S := l.leaves.toFinset
    have ln : S.Nonempty := by
      obtain ⟨i,hi⟩ := existsMem l.leaves le
      exact ⟨i,List.mem_toFinset.mpr hi⟩
    have right (i : Fin 4) (hi : i ∈ r.leaves) : i ∉ S := by
      intro il
      exact dj i (List.mem_toFinset.mp il) i hi rfl
    have proper : S ≠ Finset.univ := by
      obtain ⟨i,hi⟩ := existsMem r.leaves re
      intro e
      exact right i hi (e ▸ Finset.mem_univ i)
    intro eq
    let h (a b : Bool) := post (op a b)
    have fac (x : Board) (xs : x ⊆ S) (y : Board) (ys : y ⊆ Sᶜ) :
        path (x ∪ y) = h (l.eval x) (r.eval y) := by
      have a := l.congrEval (x ∪ y) x (by
        intro i il
        have ins : i ∈ S := List.mem_toFinset.mpr il
        have ny : i ∉ y := fun hx => Finset.mem_compl.mp (ys hx) ins
        simp [ny])
      have b := r.congrEval (x ∪ y) y (by
        intro i ir
        have nx : i ∉ x := fun hx => right i ir (xs hx)
        simp [nx])
      simpa [Tree.eval,h,a,b] using eq (x ∪ y)
    rcases obstructionTable S ln proper with m|m
    · exact forbid S l.eval r.eval h m fac
    · apply forbid Sᶜ r.eval l.eval (fun a b => h b a) m
      intro x hx y hy
      simpa [Finset.union_comm] using fac y (by simpa using hy) x hx
end PEqualNP.Outside.L_meta_8259_aux.FourPath
