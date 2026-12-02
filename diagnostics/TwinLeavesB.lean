import PEqualNP.Defs

namespace TwinLeaves18894
inductive Tree (α : Type) where
  | leaf (i : α)
  | either (a b : Tree α)
  | both (a b : Tree α)

namespace Tree
variable {α : Type} [DecidableEq α]
def vars : Tree α → Finset α
  | .leaf i => {i}
  | .either a b | .both a b => a.vars ∪ b.vars
def holds : Tree α → Finset α → Prop
  | .leaf i, s => i∈s
  | .either a b,s => a.holds s ∨ b.holds s
  | .both a b,s => a.holds s ∧ b.holds s
def Once : Tree α→Prop
  | .leaf _ => True
  | .either a b | .both a b => a.Once ∧ b.Once ∧ Disjoint a.vars b.vars

theorem off (e : Tree α) : ¬e.holds ∅ := by
  induction e with
  | leaf i => simp [holds]
  | either a b ha hb => simp [holds,ha,hb]
  | both a b ha hb => simp [holds,ha,hb]

theorem larger (e : Tree α) (s t : Finset α) (sub : s⊆t) : e.holds s → e.holds t := by
  induction e with
  | leaf i => exact fun hi=>sub hi
  | either a b ha hb => exact Or.imp ha hb
  | both a b ha hb => exact And.imp ha hb

theorem ignores (e : Tree α) (r : α) (s : Finset α) (hr : r∉e.vars) :
    e.holds (insert r s) ↔ e.holds s := by
  induction e with
  | leaf i =>
    have ne : i≠r := by simpa [vars,ne_comm] using hr
    simp [holds,ne]
  | either a b ia ib =>
    have z : r∉a.vars ∧ r∉b.vars := by simpa [vars] using hr
    exact or_congr (ia z.1) (ib z.2)
  | both a b ia ib =>
    have z : r∉a.vars ∧ r∉b.vars := by simpa [vars] using hr
    exact and_congr (ia z.1) (ib z.2)

theorem singleVar (e : Tree α) (r : α) (hr : e.holds {r}) : r∈e.vars := by
  by_contra no
  exact e.off ((e.ignores r ∅ no).mp (by simpa using hr))

def Witness (e : Tree α) (h p q : α) : Prop :=
  ¬e.holds {h} ∧ ¬e.holds {p} ∧ ¬e.holds {q} ∧ e.holds {h,p} ∧ e.holds {h,q}
def Twin (e : Tree α) (h p q : α) : Prop :=
  Witness e h p q → ∀s,e.holds (insert p s) ↔ e.holds (insert q s)

theorem needed {e : Tree α} {h p q : α} (w : Witness e h p q) : p∈e.vars ∧ q∈e.vars := by
  constructor
  · by_contra no
    exact w.1 ((e.ignores p {h} no).mp (by simpa [Finset.pair_comm] using w.2.2.2.1))
  · by_contra no
    exact w.1 ((e.ignores q {h} no).mp (by simpa [Finset.pair_comm] using w.2.2.2.2))

theorem or_step (a b : Tree α) (h p q : α) (apart : Disjoint a.vars b.vars) (away : h∉b.vars)
    (ih : Twin a h p q) : Twin (.either a b) h p q := by
  rintro ⟨zh,zp,zq,hp,hq⟩ s
  have bp : ¬b.holds {h,p} := fun yes=>zp (Or.inr ((b.ignores h {p} away).mp yes))
  have bq : ¬b.holds {h,q} := fun yes=>zq (Or.inr ((b.ignores h {q} away).mp yes))
  have wa : Witness a h p q := ⟨fun t=>zh (Or.inl t),fun t=>zp (Or.inl t),fun t=>zq (Or.inl t),
    Or.resolve_right hp bp,Or.resolve_right hq bq⟩
  obtain ⟨pa,qa⟩:=needed wa
  exact or_congr (ih wa s) ((b.ignores p s (Finset.disjoint_left.mp apart pa)).trans
    (b.ignores q s (Finset.disjoint_left.mp apart qa)).symm)

theorem and_step (a b : Tree α) (h p q : α) (apart : Disjoint a.vars b.vars) (away : h∉b.vars) :
    Twin (.both a b) h p q := by
  rintro ⟨_,_,_,hp,hq⟩ s
  have bp := (b.ignores h {p} away).mp hp.2
  have bq := (b.ignores h {q} away).mp hq.2
  have pa : p∉a.vars := fun yes=>Finset.disjoint_left.mp apart yes (b.singleVar p bp)
  have qa : q∉a.vars := fun yes=>Finset.disjoint_left.mp apart yes (b.singleVar q bq)
  have byp := b.larger {p} (insert p s) (by simp) bp
  have byq := b.larger {q} (insert q s) (by simp) bq
  exact and_congr ((a.ignores p s pa).trans (a.ignores q s qa).symm) (iff_of_true byp byq)

theorem twin (e : Tree α) (once : e.Once) (h p q : α) : Twin e h p q := by
  induction e with
  | leaf i =>
    rintro ⟨zh,zp,_,hp,_⟩
    change i∈({h,p} : Finset α) at hp
    rcases Finset.mem_insert.mp hp with hi|hi
    · exact False.elim (zh (Finset.mem_singleton.mpr hi))
    · exact False.elim (zp hi)
  | either a b ia ib =>
    obtain ⟨oa,ob,apart⟩:=once
    by_cases hb : h∈b.vars
    · have t:=or_step b a h p q apart.symm (fun ha=>Finset.disjoint_left.mp apart ha hb) (ib ob)
      simpa only [Twin,Witness,holds,or_comm] using t
    · exact or_step a b h p q apart hb (ia oa)
  | both a b ia ib =>
    obtain ⟨_,_,apart⟩:=once
    by_cases hb : h∈b.vars
    · have t:=and_step b a h p q apart.symm (fun ha=>Finset.disjoint_left.mp apart ha hb)
      simpa only [Twin,Witness,holds,and_comm] using t
    · exact and_step a b h p q apart hb
end Tree
end TwinLeaves18894

namespace CutGeometry18894
open PEqualNP.HeptadCover
abbrev I:=Fin 13
abbrev P:=Fin 9
def pt : P→I := ![2,4,5,6,7,8,10,11,12]
def nbr (p : P) := Finset.univ.filter (fun l : I=>l≠0 ∧ pt p∈singerLines3 l)
set_option maxHeartbeats 4000000 in
theorem surplus : ∀U : Finset P,U.Nonempty → U.card+3 ≤ (U.biUnion nbr).card := by decide +kernel
theorem distinct : ∀l : I,l≠0 → ∃p q : P,p≠q ∧ l∈nbr p ∧ l∈nbr q ∧ ∃a∈nbr p,a∉nbr q := by decide +kernel
end CutGeometry18894
