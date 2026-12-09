import Mathlib

namespace RingLayerTransport

abbrev Clause := Finset (Nat × Bool)

def res (a b : Clause) (x : Nat) := a.erase (x,true) ∪ b.erase (x,false)
def Clean (c : Clause) := ∀ x : Nat, (x,true) ∈ c → (x,false) ∉ c
def Fits (t c : Clause) (k : Nat) := (c \ t).card ≤ k

def Rule (a b : Clause) (x : Nat) (c : Clause) : Prop :=
  (x,true) ∈ a ∧ (x,false) ∈ b ∧ c = res a b x ∧ c.card ≤ 7 ∧ Clean c

def Tree (leaf : Clause → Prop) : Nat → Clause → Prop
  | 0,c => leaf c
  | d+1,c => Tree leaf d c ∨
      ∃ a b x, Tree leaf d a ∧ Tree leaf d b ∧ Rule a b x c

def Local (t : Clause) (bank : Clause → Prop) : Nat → Nat → Clause → Prop
  | 0,k,c => bank c ∧ Fits t c k
  | d+1,k,c => Fits t c k ∧ (Local t bank d (k+1) c ∨
      ∃ a b x, Local t bank d (k+1) a ∧ Local t bank d (k+1) b ∧ Rule a b x c)

private theorem fit_subset {t a b : Clause} {k} (s : a ⊆ b) (h : Fits t b k) : Fits t a k := by
  apply le_trans (Finset.card_le_card (show a \ t ⊆ b \ t from ?_)) h
  intro z hz
  exact Finset.mem_sdiff.mpr ⟨s (Finset.mem_sdiff.mp hz).1,(Finset.mem_sdiff.mp hz).2⟩

private theorem fit_parent {t a c : Clause} {k} {p : Nat × Bool}
    (s : a ⊆ insert p c) (h : Fits t c k) : Fits t a (k+1) := by
  have e : a \ t ⊆ insert p (c \ t) := by
    intro z hz
    obtain ⟨za,zt⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_insert.mp (s za) with zp|zc
    · exact Finset.mem_insert.mpr (Or.inl zp)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨zc,zt⟩))
  exact (Finset.card_le_card e).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right h 1))

private theorem parents (a b : Clause) (x : Nat) :
    a ⊆ insert (x,true) (res a b x) ∧ b ⊆ insert (x,false) (res a b x) := by
  constructor
  · intro z hz
    by_cases he : z = (x,true)
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨he,hz⟩)))
  · intro z hz
    by_cases he : z = (x,false)
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨he,hz⟩)))

private theorem skip {a c : Clause} {p : Nat × Bool} (h : a ⊆ insert p c) (no : p ∉ a) : a ⊆ c := by
  intro z hz
  rcases Finset.mem_insert.mp (h hz) with eq|cz
  · exact False.elim (no (eq ▸ hz))
  · exact cz

private theorem sub_res {a b a' b' : Clause} (x : Nat) (sa : a' ⊆ a) (sb : b' ⊆ b) :
    res a' b' x ⊆ res a b x := by
  intro z hz
  rcases Finset.mem_union.mp hz with l|r
  · obtain ⟨ne,zl⟩ := Finset.mem_erase.mp l
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,sa zl⟩)
  · obtain ⟨ne,zr⟩ := Finset.mem_erase.mp r
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,sb zr⟩)

/-- The projected, bounded-height search is complete even when each leaf is
given by an arbitrary width-six derivation and only a subsuming bank is known. -/
theorem local_complete {leaf bank : Clause → Prop}
    (covers : ∀ a, leaf a → ∃ a', a' ⊆ a ∧ bank a') (t : Clause) (d : Nat)
    {k : Nat} {c : Clause} (der : Tree leaf d c) (hc : Fits t c k) :
    ∃ c', c' ⊆ c ∧ Local t bank d k c' := by
  induction d generalizing k c with
  | zero =>
    obtain ⟨a,s,m⟩ := covers _ der
    exact ⟨a,s,m,fit_subset s hc⟩
  | succ d ih =>
    rcases der with old | ⟨a,b,x,ad,bd,_,_,rfl,small,clean⟩
    · obtain ⟨q,s,v⟩ := ih old (show Fits t c (k+1) from Nat.le_succ_of_le hc)
      exact ⟨q,s,fit_subset s hc,Or.inl v⟩
    · obtain ⟨al,bl⟩ := parents a b x
      obtain ⟨a',sa,va⟩ := ih ad (fit_parent al hc)
      obtain ⟨b',sb,vb⟩ := ih bd (fit_parent bl hc)
      by_cases pa : (x,true) ∈ a'
      · by_cases pb : (x,false) ∈ b'
        · have sub := sub_res x sa sb
          exact ⟨_,sub,fit_subset sub hc,Or.inr ⟨a',b',x,va,vb,pa,pb,rfl,
            (Finset.card_le_card sub).trans small,fun y yp yn => clean y (sub yp) (sub yn)⟩⟩
        · have sub := skip (Finset.Subset.trans sb bl) pb
          exact ⟨_,sub,fit_subset sub hc,Or.inl vb⟩
      · have sub := skip (Finset.Subset.trans sa al) pa
        exact ⟨_,sub,fit_subset sub hc,Or.inl va⟩

end RingLayerTransport
