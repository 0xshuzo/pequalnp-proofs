import PEqualNP.Defs

namespace Branches18862
variable {U I : Type} [DecidableEq U]

inductive Tape (rule : U → U → U → ℕ → Prop) (S : Finset U) : ℕ → Finset U → Prop
  | nil : Tape rule S 0 S
  | snoc {n B a b w c} : Tape rule S n B → a∈B → b∈B → rule a b w c →
      Tape rule S (n+c) (insert w B)

def Hits (F : Finset U) (t : I → U → Prop) := ∀ i, ∃ v∈F, t i v

theorem backward {rule : U → U → U → ℕ → Prop} {S B : Finset U} {n}
    (chain : Tape rule S n B) (ok : U → Prop) (t : I → U → Prop)
    (pick : ∀ a b w c, rule a b w c → ok w →
       (ok a ∧ ∀ i, t i w → t i a) ∨ (ok b ∧ ∀ i, t i w → t i b) ∨
       (1≤c ∧ ok a ∧ ok b ∧ ∀ i, t i w → t i a ∨ t i b))
    (F : Finset U) (sub : F ⊆ B) (safe : ∀ w∈F, ok w) (hit : Hits F t) :
    ∃ E⊆S, (∀ w∈E, ok w) ∧ Hits E t ∧ E.card ≤ n+F.card := by
  classical
  induction chain generalizing F with
  | nil => exact ⟨F,sub,safe,hit,by simp⟩
  | @snoc n B a b w c chain ha hb op ih =>
    by_cases hw : w∈F
    · let R := F.erase w
      have rs : R ⊆ B := by
        intro u hu
        have h := Finset.mem_erase.mp hu
        exact (Finset.mem_insert.mp (sub h.2)).resolve_left h.1
      have ro : ∀ u∈R, ok u := fun u hu => safe u (Finset.mem_erase.mp hu).2
      have rr : R.card+1=F.card := Finset.card_erase_add_one hw
      have extend (V : Finset U) (sv : V ⊆ B) (ov : ∀ u∈V, ok u)
          (cover : ∀ i, t i w → ∃ u∈V, t i u) (small : V.card ≤ c+1) :
          ∃ E⊆S, (∀ w∈E, ok w) ∧ Hits E t ∧ E.card ≤ n+c+F.card := by
        have so : ∀ u∈V∪R, ok u := by
          intro u hu
          rcases Finset.mem_union.mp hu with h|h
          · exact ov u h
          · exact ro u h
        have sh : Hits (V∪R) t := by
          intro i
          obtain ⟨u,hu,tu⟩ := hit i
          by_cases h : u=w
          · subst u
            obtain ⟨v,hv,tv⟩ := cover i tu
            exact ⟨v,Finset.mem_union_left _ hv,tv⟩
          · exact ⟨u,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h,hu⟩),tu⟩
        obtain ⟨E,es,eo,eh,ec⟩ := ih (V∪R) (Finset.union_subset sv rs) so sh
        have le := Finset.card_union_le V R
        exact ⟨E,es,eo,eh,by omega⟩
      rcases pick a b w c op (safe w hw) with ⟨h,f⟩|⟨h,f⟩|⟨hc,oa,ob,f⟩
      · exact extend {a} (by simpa using ha) (by simpa using h)
          (fun i hi => ⟨a,by simp,f i hi⟩) (by simp)
      · exact extend {b} (by simpa using hb) (by simpa using h)
          (fun i hi => ⟨b,by simp,f i hi⟩) (by simp)
      · apply extend {a,b} (Finset.insert_subset ha (by simpa using hb))
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl|e
          · exact oa
          · simpa [Finset.mem_singleton.mp e] using ob
        · intro i hi
          rcases f i hi with h|h
          · exact ⟨a,by simp,h⟩
          · exact ⟨b,by simp,h⟩
        · have bound := Finset.card_insert_le a ({b}:Finset U)
          simp only [Finset.card_singleton] at bound
          omega
    · have sub' : F ⊆ B := fun u hu => (Finset.mem_insert.mp (sub hu)).resolve_left (fun e => hw (e ▸ hu))
      obtain ⟨E,es,eo,eh,ec⟩ := ih F sub' safe hit
      exact ⟨E,es,eo,eh,by omega⟩

variable {K : Type} [Fintype K] [DecidableEq K]
abbrev W (K : Type) := (K → Bool) → Bool
def point (i : K) : K → Bool := fun j => decide (i=j)
def sup (a : W K) (i : K) := a (point i)=true
def contains (a b : W K) : Prop := ∀ i, sup a i → sup b i

def Step (outside : K → Bool) (a b w : W K) (c : ℕ) : Prop :=
  (w=(fun x => a x && b x) ∧ c=0) ∨
  (w=(fun x => a x || b x) ∧ (w outside=false → ¬contains a b → ¬contains b a → 1≤c))

theorem pureBranch (outside : K → Bool) (a b w : W K) (c : ℕ)
    (op : Step outside a b w c) (safe : w outside=false) :
    (a outside=false ∧ ∀ i, sup w i → sup a i) ∨
    (b outside=false ∧ ∀ i, sup w i → sup b i) ∨
    (1≤c ∧ a outside=false ∧ b outside=false ∧ ∀ i, sup w i → sup a i ∨ sup b i) := by
  classical
  rcases op with ⟨rfl,_⟩|⟨rfl,hc⟩
  · rcases Bool.and_eq_false_iff.mp safe with ha|hb
    · exact Or.inl ⟨ha,fun i hi => (Bool.and_eq_true_iff.mp hi).1⟩
    · exact Or.inr (Or.inl ⟨hb,fun i hi => (Bool.and_eq_true_iff.mp hi).2⟩)
  · have o := Bool.or_eq_false_iff.mp safe
    by_cases h : contains a b
    · exact Or.inr (Or.inl ⟨o.2,fun i hi => (Bool.or_eq_true_iff.mp hi).elim (h i) id⟩)
    by_cases g : contains b a
    · exact Or.inl ⟨o.1,fun i hi => (Bool.or_eq_true_iff.mp hi).elim id (g i)⟩
    exact Or.inr (Or.inr ⟨hc safe h g,o.1,o.2,fun i hi => Bool.or_eq_true_iff.mp hi⟩)

theorem oneCenter [DecidableEq (W K)] {J : Type} {S B : Finset (W K)} {n}
    (outside : K → Bool) (chain : Tape (Step outside) S n B)
    (target : J → K) (F : Finset (W K)) (sub : F ⊆ B) (safe : ∀ w∈F, w outside=false)
    (hit : ∀ j, ∃ w∈F, sup w (target j)) :
    ∃ E⊆S, (∀ w∈E, w outside=false) ∧ (∀ j, ∃ w∈E, sup w (target j)) ∧ E.card ≤ n+F.card := by
  apply backward chain (fun w => w outside=false) (fun j w => sup w (target j)) _ F sub safe hit
  intro a b w c op hw
  rcases pureBranch outside a b w c op hw with ⟨h,f⟩|⟨h,f⟩|⟨hc,oa,ob,f⟩
  · exact Or.inl ⟨h,fun j => f (target j)⟩
  · exact Or.inr (Or.inl ⟨h,fun j => f (target j)⟩)
  · exact Or.inr (Or.inr ⟨hc,oa,ob,fun j => f (target j)⟩)
end Branches18862
