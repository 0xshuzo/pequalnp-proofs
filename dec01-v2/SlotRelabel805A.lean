import Mathlib

namespace Choice805.SlotRelabel

inductive Tree (α : Type) where
  | leaf : α → Tree α
  | fork : Bool → Tree α → Tree α → Tree α

def Tree.leaves {α : Type} : Tree α → List α
  | .leaf a => [a]
  | .fork _ l r => l.leaves ++ r.leaves

def Tree.map {α β : Type} (f : α → β) : Tree α → Tree β
  | .leaf a => .leaf (f a)
  | .fork op l r => .fork op (l.map f) (r.map f)

def Tree.eval {α : Type} (f : α → Bool) : Tree α → Bool
  | .leaf a => f a
  | .fork op l r => if op then l.eval f && r.eval f else l.eval f || r.eval f

theorem Tree.eval_map {α β : Type} (g : β → Bool) (f : α → β) (t : Tree α) :
    (t.map f).eval g = t.eval (g ∘ f) := by
  induction t <;> simp_all [Tree.map,Tree.eval]

private theorem lift_perm {α β : Type} (f : β → α) {xs ys : List α}
    (p : xs.Perm ys) (l : List β) (h : l.map f=xs) :
    ∃ r : List β, l.Perm r ∧ r.map f=ys := by
  induction p generalizing l with
  | nil => exact ⟨l,List.Perm.refl _,h⟩
  | cons a perm ih =>
    cases l with
    | nil => simp at h
    | cons b bs =>
      obtain ⟨hb,hbs⟩ := List.cons.inj h
      obtain ⟨r,pr,hr⟩ := ih bs hbs
      exact ⟨b::r,pr.cons b,by simp [hb,hr]⟩
  | swap a b tail =>
    cases l with
    | nil => simp at h
    | cons c cs =>
      cases cs with
      | nil => simp at h
      | cons d ds =>
        obtain ⟨hc,hs⟩:=List.cons.inj h
        obtain ⟨hd,hds⟩:=List.cons.inj hs
        exact ⟨d::c::ds,List.Perm.swap _ _ _,by simp [hc,hd,hds]⟩
  | trans p q ih jq =>
    obtain ⟨s,ps,hs⟩:=ih l h
    obtain ⟨r,pr,hr⟩:=jq s hs
    exact ⟨r,ps.trans pr,hr⟩

private theorem split_prefix {α β : Type} (f : β → α) (t : Tree α) (l : List β)
    (rest : List α) (h : l.map f=t.leaves++rest) :
    ∃ (s : Tree β) (extra : List β), s.map f=t ∧ s.leaves++extra=l ∧ extra.map f=rest := by
  induction t generalizing l rest with
  | leaf a =>
    cases l with
    | nil => simp [Tree.leaves] at h
    | cons b bs =>
      obtain ⟨hb,hbs⟩ := List.cons.inj h
      exact ⟨.leaf b,bs,by simp [Tree.map,hb],rfl,hbs⟩
  | fork op a b ia ib =>
    have h' : l.map f=a.leaves++(b.leaves++rest) := by simpa [Tree.leaves,List.append_assoc] using h
    obtain ⟨sa,afterA,ma,la,ea⟩:=ia l (b.leaves++rest) h'
    obtain ⟨sb,afterB,mb,lb,eb⟩:=ib afterA rest ea
    exact ⟨.fork op sa sb,afterB,by simp [Tree.map,ma,mb],
      by simpa [Tree.leaves,List.append_assoc,lb] using la,eb⟩

/-- Every occurrence can be given its own physical name while preserving the
entire tree, including both opcodes and arbitrary repetitions of input literals. -/
theorem label_occurrences {α β : Type} (f : β → α) (bank : List β) (t : Tree α)
    (p : (bank.map f).Perm t.leaves) :
    ∃ s : Tree β, s.map f=t ∧ s.leaves.Perm bank := by
  obtain ⟨r,pr,hr⟩:=lift_perm f p bank rfl
  obtain ⟨s,tail,ms,ls,ht⟩:=split_prefix f t r [] (by simpa using hr)
  have te : tail=[] := by simpa using ht
  have eq : s.leaves=r := by simpa [te] using ls
  exact ⟨s,ms,eq ▸ pr.symm⟩

theorem physical_bank {α β : Type} (f : β → α) (bank : List β) (t : Tree α)
    (p : (bank.map f).Perm t.leaves) (distinct : bank.Nodup) :
    ∃ s : Tree β, s.leaves.Nodup ∧ s.leaves.Perm bank ∧
      ∀ x : α → Bool, s.eval (x ∘ f) = t.eval x := by
  obtain ⟨s,ms,pr⟩:=label_occurrences f bank t p
  exact ⟨s,pr.nodup_iff.mpr distinct,pr,fun x => by rw [←Tree.eval_map,ms]⟩

end Choice805.SlotRelabel
