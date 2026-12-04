import PEqualNP.Defs

namespace PEqualNP.Outside.RowFork189
open PEqualNP.ProofComplexity
abbrev W := Fin 4 × Fin 3
abbrev Sign := W × Bool
abbrev Query := Option (Sign × Sign)

def board (i : Fin 4) (s : Fin 6) : ℕ :=
  (#[2184,1288,2128,784,1120,672,2177,1281,2114,770,1092,644,
     2065,1057,2058,546,1036,532,273,161,266,98,140,84] : Array ℕ)[6*i.val+s.val]!
def lit (i : Fin 4) (s : Fin 6) (l : Sign) : Bool :=
  decide ((board i s).testBit (3*l.1.1.val+l.1.2.val)=l.2)
def ask (q : Query) (i : Fin 4) (s : Fin 6) : Bool :=
  match q with
  | none => true
  | some (l,k) => lit i s l && lit i s k

theorem encode (T : KTerm W) (h : T.card ≤ 2) :
    ∃ q : Query, ∀ i s, (∀ l∈T,lit i s l=true) ↔ ask q i s=true := by
  by_cases z : T=∅
  · subst T; exact ⟨none,by simp [ask]⟩
  have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr z)
  by_cases k : T.card=1
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp k
    exact ⟨some (x,x),by simp [ask]⟩
  obtain ⟨x,y,_,rfl⟩ := Finset.card_eq_two.mp (show T.card=2 by omega)
  exact ⟨some (x,y),by simp [ask]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem noSep : ∀ (i j : Fin 4) (q : Query),
    (∀ s, ask q i s=true) → (∀ s,ask q j s=false) → False := by decide +kernel

inductive Tree where
  | leaf (row : Fin 4)
  | split (q : Query) (yes no : Tree)

def eval : Tree → Fin 4 → Fin 6 → Fin 4
  | .leaf k,_,_ => k
  | .split q a b,i,s => if ask q i s then eval a i s else eval b i s

def weight : Tree → Fin 4 → ℕ
  | .leaf k,i => if k=i then 1 else 0
  | .split _ a b,i => weight a i+weight b i

theorem hits (t : Tree) (i : Fin 4) (s : Fin 6) : 0 < weight t (eval t i s) := by
  induction t with
  | leaf k => simp [eval,weight]
  | split q a b ha hb =>
    cases h : ask q i s <;> simp only [eval,h,Bool.false_eq_true,if_false,if_true,weight] <;> omega

def accepts (t : Tree) (i : Fin 4) : Prop := ∀ s, eval t i s=i

theorem side (q : Query) (a b : Tree) (i : Fin 4)
    (w : weight (.split q a b) i ≤ 1) (h : accepts (.split q a b) i) :
    ((∀ s,ask q i s=true) ∧ accepts a i) ∨ ((∀ s,ask q i s=false) ∧ accepts b i) := by
  change weight a i+weight b i≤1 at w
  by_cases ht : 0 < weight a i
  · left
    have H (s : Fin 6) : ask q i s=true := by
      cases eq : ask q i s with
      | true => rfl
      | false =>
        have e : eval b i s=i := by simpa [eval,eq] using h s
        have p := hits b i s
        rw [e] at p
        omega
    exact ⟨H,fun s => by simpa [eval,H s] using h s⟩
  · right
    have H (s : Fin 6) : ask q i s=false := by
      cases eq : ask q i s with
      | false => rfl
      | true =>
        have e : eval a i s=i := by simpa [eval,eq] using h s
        have p := hits a i s
        rw [e] at p
        omega
    exact ⟨H,fun s => by simpa [eval,H s] using h s⟩

theorem uniqueRow (t : Tree) (i j : Fin 4) (wi : weight t i≤1) (wj : weight t j≤1)
    (hi : accepts t i) (hj : accepts t j) : i=j := by
  induction t with
  | leaf k => exact (hi 0).symm.trans (hj 0)
  | split q a b ha hb =>
    have w1 : weight a i+weight b i≤1 := wi
    have w2 : weight a j+weight b j≤1 := wj
    rcases side q a b i wi hi with ⟨it,ia⟩|⟨if',ib⟩ <;>
      rcases side q a b j wj hj with ⟨jt,ja⟩|⟨jf,jb⟩
    · exact ha (by omega) (by omega) ia ja
    · exact False.elim (noSep i j q it jf)
    · exact False.elim (noSep j i q jt if')
    · exact hb (by omega) (by omega) ib jb

end PEqualNP.Outside.RowFork189
