import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18950
namespace PlaneOrdered
open PEqualNP.CircuitLowerBounds

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (wf gs x).getD o false := rfl

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

theorem wf_keep (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) i (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wf_prefix (pre post : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length + pre.length) :
    (wf (pre ++ post) w).getD i false = (wf pre w).getD i false := by
  have : wf (pre ++ post) w = wf post (wf pre w) := by simp [wf, List.foldl_append]
  rw [this]
  exact wf_keep post _ i (by rw [wf_len]; exact hi)

theorem getD_snoc_lt (L : List Bool) (a : Bool) (w : ℕ) (h : w < L.length) :
    (L ++ [a]).getD w false = L.getD w false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (L : List Bool) (a : Bool) : (L ++ [a]).getD L.length false = a := by
  simp [List.getD_eq_getElem?_getD]

end PlaneOrdered
end PEqualNP.Outside.L_meta_18950
namespace Bank18862
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_18950.PlaneOrdered
abbrev Row (n : ℕ) := Fin n → Bool
abbrev Term (n : ℕ) := Set (Row n)
def base (n : ℕ) : Set (Term n) := {∅,Set.univ} ∪ Set.range (fun i : Fin n => {x : Row n | x i=true})
noncomputable def avail {n} (L : List (Term n)) : Set (Term n) := by
  classical
  exact base n ∪ ↑L.toFinset
def legal {n} (L : List (Term n)) := ∀ i T, L[i]? = some T →
    ∃ A ∈ avail (L.take i), ∃ B ∈ avail (L.take i), T=A∩B ∨ T=A∪B
def rd {n} (gs : List Gate) (i : ℕ) (x : Row n) := (wf gs (List.ofFn x)).getD i false
def wire {n} (gs : List Gate) (A : Term n) := ∃ i, i<n+gs.length ∧ ∀ x, x∈A ↔ rd gs i x=true
def repr {n} (gs : List Gate) (A : Term n) := A=∅ ∨ A=Set.univ ∨ wire gs A
def good (gs : List Gate) := Monotone2 (⟨gs,0⟩ : Circuit)
theorem raw {n} {A : Term n} (h : A∈base n) : repr [] A := by
  rcases h with h|⟨i,rfl⟩
  · rcases h with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨i.val,by simpa using i.isLt,?_⟩)
    intro x
    change x i=true ↔ (List.ofFn x).getD i.val false=true
    simp [List.getD_eq_getElem?_getD]
theorem extend {n} {gs : List Gate} {A : Term n} (h : repr gs A) (g : Gate) : repr (gs++[g]) A := by
  rcases h with h|h|⟨i,hi,ok⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨i,by simp; omega,?_⟩)
    intro x
    apply (ok x).trans
    rw [rd,rd,wf_prefix gs [g] _ _ (by simpa using hi)]
theorem synth {n} {gs : List Gate} {A B T : Term n} (m : good gs)
    (a : repr gs A) (b : repr gs B) (op : T=A∩B ∨ T=A∪B) :
    ∃ gs', good gs' ∧ gs'.length≤gs.length+1 ∧
      (∀ S : Term n, repr gs S → repr gs' S) ∧ repr gs' T := by
  have keep (h : repr gs T) : ∃ gs', good gs' ∧ gs'.length≤gs.length+1 ∧
      (∀ S : Term n, repr gs S → repr gs' S) ∧ repr gs' T :=
    ⟨gs,m,by omega,fun _ v => v,h⟩
  rcases a with rfl|rfl|⟨i,hi,ai⟩
  · rcases op with rfl|rfl
    · exact keep (by simp [repr])
    · exact keep (by simpa using b)
  · rcases op with rfl|rfl
    · exact keep (by simpa using b)
    · exact keep (by simp [repr])
  rcases b with rfl|rfl|⟨j,hj,bj⟩
  · rcases op with rfl|rfl
    · exact keep (by simp [repr])
    · exact keep (by simpa [repr] using (show repr gs A from Or.inr (Or.inr ⟨i,hi,ai⟩)))
  · rcases op with rfl|rfl
    · exact keep (by simpa [repr] using (show repr gs A from Or.inr (Or.inr ⟨i,hi,ai⟩)))
    · exact keep (by simp [repr])
  have add (op : GateOp) (ao : op=.and ∨ op=.or)
      (ev : ∀ x, x∈T ↔ op.eval [rd gs i x,rd gs j x]=true) :
      ∃ gs', good gs' ∧ gs'.length≤gs.length+1 ∧
        (∀ S : Term n, repr gs S → repr gs' S) ∧ repr gs' T := by
    let g : Gate := ⟨op,[i,j]⟩
    refine ⟨gs++[g],?_,by simp,fun _ h => extend h g,Or.inr (Or.inr ⟨n+gs.length,by simp,?_⟩)⟩
    · intro t ht
      change t∈gs++[g] at ht
      rcases List.mem_append.mp ht with old|new
      · exact m t old
      · obtain rfl := List.mem_singleton.mp new
        exact ⟨ao,by simp [g]⟩
    · intro x
      apply (ev x).trans
      unfold rd
      rw [wf_snoc]
      have len : (wf gs (List.ofFn x)).length=n+gs.length := by simp [wf_len]
      rw [←len,getD_snoc_eq]
      rfl
  rcases op with rfl|rfl
  · apply add .and (Or.inl rfl)
    intro x
    simp [GateOp.eval,ai x,bj x]
  · apply add .or (Or.inr rfl)
    intro x
    simp [GateOp.eval,ai x,bj x]
end Bank18862
namespace Bank18862
open PEqualNP.CircuitLowerBounds
def splitAt2 {n} (x y : Row n) (A B : Term n) :=
  (x∈A ∧ x∉B ∧ y∉A ∧ y∈B) ∨ (y∈A ∧ y∉B ∧ x∉A ∧ x∈B)
def pairSafe {n} (x y z : Row n) (T : Term n) := z∈T → x∈T ∨ y∈T
theorem unionSafe {n} {x y z : Row n} {A B : Term n}
    (a : pairSafe x y z A) (b : pairSafe x y z B) : pairSafe x y z (A∪B) := by
  intro h
  rcases h with h|h
  · exact (a h).elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
  · exact (b h).elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (Or.inr h))
theorem interSafe {n} {x y z : Row n} {A B : Term n}
    (a : pairSafe x y z A) (b : pairSafe x y z B) (h : ¬splitAt2 x y A B) :
    pairSafe x y z (A∩B) := by
  classical
  rintro ⟨za,zb⟩
  have aa := a za
  have bb := b zb
  simp only [Set.mem_inter_iff]
  unfold splitAt2 at h
  tauto
theorem baseSafe {n} {x y z : Row n} (h : ∀i,z i=true → x i=true ∨ y i=true) {S : Term n}
    (hs : S∈base n) : pairSafe x y z S := by
  rcases hs with (rfl|hu)|⟨i,rfl⟩
  · intro h; exact False.elim h
  · have eq : S=Set.univ := hu
    subst S
    exact fun _ => Or.inl trivial
  · exact h i
-- Fixed physical source choices. The same H, A and B are used for every tested pair.
theorem noEscape {n} (L : List (Term n)) (H : Nat → Bool) (A B : Nat → Term n)
    (src : ∀i T,L[i]?=some T → A i∈avail (L.take i) ∧ B i∈avail (L.take i) ∧
       T=(if H i then A i∩B i else A i∪B i))
    (x y z : Row n) (join : ∀i,z i=true → x i=true ∨ y i=true)
    (same : ∀i<L.length,H i=true → ¬splitAt2 x y (A i) (B i)) :
    ∀ S∈avail L,pairSafe x y z S := by
  classical
  induction L using List.reverseRecOn with
  | nil =>
    intro S hs
    exact baseSafe join (by simpa [avail] using hs)
  | append_singleton L T ih =>
    have oldSrc : ∀i S,L[i]?=some S → A i∈avail (L.take i) ∧ B i∈avail (L.take i) ∧
       S=(if H i then A i∩B i else A i∪B i) := by
      intro i S hs
      have hi := (List.getElem?_eq_some_iff.mp hs).1
      have u := src i S ((List.getElem?_append_left hi).trans hs)
      rwa [List.take_append_of_le_length hi.le] at u
    have priorSafe := ih oldSrc (fun i hi => same i (by simp; omega))
    obtain ⟨ha,hb,eq⟩ := src L.length T (by simp)
    rw [List.take_append_length] at ha hb
    have last : pairSafe x y z T := by
      rw [eq]
      cases tag : H L.length with
      | false => exact unionSafe (priorSafe _ ha) (priorSafe _ hb)
      | true => exact interSafe (priorSafe _ ha) (priorSafe _ hb) (same L.length (by simp) tag)
    intro S hs
    rcases hs with hb|hl
    · exact baseSafe join hb
    · rcases List.mem_append.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hl)) with prev|endS
      · exact priorSafe S (Or.inr (by simpa using prev))
      · simpa only [List.mem_singleton.mp endS] using last
theorem separatingGate {n} (L : List (Term n)) (H : Nat→Bool) (A B : Nat→Term n)
    (src : ∀i T,L[i]?=some T → A i∈avail (L.take i) ∧ B i∈avail (L.take i) ∧
       T=(if H i then A i∩B i else A i∪B i))
    {a b : Term n} (ha : a∈avail L) (hb : b∈avail L)
    (x y z : Row n) (join : ∀i,z i=true → x i=true ∨ y i=true)
    (positive : z∈a∩b) (nx : x∉a∩b) (ny : y∉a∩b) :
    splitAt2 x y a b ∨ ∃i<L.length,H i=true ∧ splitAt2 x y (A i) (B i) := by
  classical
  by_contra! bad
  have s := noEscape L H A B src x y z join (fun i hi on h => bad.2 i hi on h)
  exact (interSafe (s _ ha) (s _ hb) bad.1 positive).elim nx ny
end Bank18862
