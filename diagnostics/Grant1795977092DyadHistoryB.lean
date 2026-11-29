import PEqualNP.Defs
namespace DyadNormalizer
variable {V : Type}
abbrev PairSet (V : Type) := Set (V × V)
def hit (a : Set V) : PairSet V := {x | x.1 ∈ a ∨ x.2 ∈ a}
def cross (a b : Set V) : PairSet V :=
  {x | (x.1 ∈ a ∧ x.2 ∈ b) ∨ (x.2 ∈ a ∧ x.1 ∈ b)}
theorem hit_mono {a b : Set V} (sub : a ⊆ b) : hit a ⊆ hit b := by
  intro x hx
  exact Or.imp (@sub _) (@sub _) hx
theorem hit_union (a b : Set V) : hit (a ∪ b) = hit a ∪ hit b := by
  ext x
  change ((x.1 ∈ a ∨ x.1 ∈ b) ∨ x.2 ∈ a ∨ x.2 ∈ b) ↔
    ((x.1 ∈ a ∨ x.2 ∈ a) ∨ x.1 ∈ b ∨ x.2 ∈ b)
  tauto
theorem split_hits {a b : Set V} (apart : ∀ x, x ∈ a → x ∈ b → False) :
    hit a ∩ hit b = cross a b := by
  ext x
  constructor
  · rintro ⟨(x1|x2),(y1|y2)⟩
    · exact False.elim (apart _ x1 y1)
    · exact Or.inl ⟨x1,y2⟩
    · exact Or.inr ⟨x2,y1⟩
    · exact False.elim (apart _ x2 y2)
  · rintro (⟨p,q⟩|⟨p,q⟩)
    · exact ⟨Or.inl p,Or.inr q⟩
    · exact ⟨Or.inr p,Or.inl q⟩

-- Old wires keep only singleton values and dyad values; their values on larger
-- inputs, chronology and fan-out are unrestricted by this representation.
structure Port (V : Type) where
  singles : Set V
  dyads : PairSet V
def leaf (v : V) : Port V := ⟨{v},hit {v}⟩
def join (p q : Port V) : Port V := ⟨p.singles ∪ q.singles,p.dyads ∪ q.dyads⟩
def meet (p q : Port V) : Port V := ⟨p.singles ∩ q.singles,p.dyads ∩ q.dyads⟩
def OrderedCut (E : PairSet V) (a b : Set V) : Prop :=
  a ⊆ b ∨ b ⊆ a ∨ ((∀ x, x ∈ a → x ∈ b → False) ∧ cross a b ⊆ E)

-- Normal executions buy one pure union, safe product, safe union or final
-- output join per step. An alias spends no physical gate.
inductive Normal (E : PairSet V) : Nat → Set (Set V) → Set (PairSet V) → PairSet V → Prop
| start : Normal E 0 (Set.range fun v : V => ({v} : Set V)) ∅ ∅
| skip {k P D F} : Normal E k P D F → Normal E (k+1) P D F
| rawOr {k P D F a b} : Normal E k P D F → a ∈ P → b ∈ P →
    Normal E (k+1) (insert (a ∪ b) P) D F
| product {k P D F a b} : Normal E k P D F → a ∈ P → b ∈ P →
    (∀ x, x ∈ a → x ∈ b → False) → cross a b ⊆ E →
    Normal E (k+1) P (insert (cross a b) D) F
| safeOr {k P D F a b} : Normal E k P D F → a ∈ D → b ∈ D →
    Normal E (k+1) P (insert (a ∪ b) D) F
| emit {k P D F a} : Normal E k P D F → a ∈ D → Normal E (k+1) P D (F ∪ a)

theorem safeOutputs {E : PairSet V} {k P D F} (n : Normal E k P D F) :
    F ⊆ E ∧ ∀ d ∈ D, d ⊆ E := by
  induction n with
  | start => simp
  | skip _ ih => exact ih
  | rawOr _ _ _ ih => exact ih
  | product _ _ _ _ legal ih =>
    exact ⟨ih.1,fun d hd => (Set.mem_insert_iff.mp hd).elim (fun eq => eq.symm ▸ legal) (ih.2 d)⟩
  | safeOr _ ha hb ih =>
    exact ⟨ih.1,fun d hd => (Set.mem_insert_iff.mp hd).elim
      (fun eq => eq.symm ▸ Set.union_subset (ih.2 _ ha) (ih.2 _ hb)) (ih.2 d)⟩
  | emit _ ha ih => exact ⟨Set.union_subset ih.1 (ih.2 _ ha),ih.2⟩
end DyadNormalizer

namespace DyadNormalizer
variable {V : Type}
def RawPort (P : Set (Set V)) (F : PairSet V) (p : Port V) : Prop :=
  p.singles.Nonempty ∧ p.singles ∈ P ∧ p.dyads ⊆ hit p.singles ∪ F
def SafePort (D : Set (PairSet V)) (F : PairSet V) (p : Port V) : Prop :=
  p.singles = ∅ ∧ ∃ d ∈ D, p.dyads ⊆ d ∪ F
def Kept (P : Set (Set V)) (D : Set (PairSet V)) (F : PairSet V) (p : Port V) :=
  RawPort P F p ∨ SafePort D F p

theorem weaken {P P' : Set (Set V)} {D D' : Set (PairSet V)} {F F' : PairSet V}
    {p : Port V} (a : P ⊆ P') (b : D ⊆ D') (c : F ⊆ F') :
    Kept P D F p → Kept P' D' F' p := by
  rintro (⟨ne,m,h⟩|⟨emp,d,m,h⟩)
  · exact Or.inl ⟨ne,a m,h.trans (Set.union_subset_union (by rfl) c)⟩
  · exact Or.inr ⟨emp,d,b m,h.trans (Set.union_subset_union (by rfl) c)⟩

def Next {E : PairSet V} {k P D F} (_ : Normal E k P D F) (p : Port V) :=
  ∃ P' D' F', Normal E (k+1) P' D' F' ∧ P ⊆ P' ∧ D ⊆ D' ∧ F ⊆ F' ∧ Kept P' D' F' p

theorem join_flip (p q : Port V) : join p q = join q p := by
  simp only [join,Set.union_comm]
theorem meet_flip (p q : Port V) : meet p q = meet q p := by
  simp only [meet,Set.inter_comm]

theorem mixed_or {E : PairSet V} {k P D F p q} (n : Normal E k P D F)
    (a : RawPort P F p) (b : SafePort D F q) : Next n (join p q) := by
  obtain ⟨ne,m,h⟩ := a
  obtain ⟨emp,d,dm,dh⟩ := b
  refine ⟨P,D,F ∪ d,n.emit dm,by rfl,by rfl,Set.subset_union_left,Or.inl ?_⟩
  have eq : (join p q).singles = p.singles := by simp [join,emp]
  refine ⟨eq.symm ▸ ne,eq.symm ▸ m,?_⟩
  rw [eq]
  intro x hx
  rcases hx with left|right
  · rcases h left with yes|yes
    · exact Or.inl yes
    · exact Or.inr (Or.inl yes)
  · rcases dh right with yes|yes
    · exact Or.inr (Or.inr yes)
    · exact Or.inr (Or.inl yes)

theorem join_step {E : PairSet V} {k P D F p q} (n : Normal E k P D F)
    (a : Kept P D F p) (b : Kept P D F q) : Next n (join p q) := by
  rcases a with a|a <;> rcases b with b|b
  · obtain ⟨ne,pm,ph⟩ := a
    obtain ⟨_,qm,qh⟩ := b
    refine ⟨_,D,F,n.rawOr pm qm,Set.subset_insert _ _,by rfl,by rfl,Or.inl ?_⟩
    refine ⟨ne.mono Set.subset_union_left,Set.mem_insert _ _,?_⟩
    change p.dyads ∪ q.dyads ⊆ hit (p.singles ∪ q.singles) ∪ F
    rw [hit_union]
    intro x hx
    rcases hx with l|r
    · rcases ph l with v|v
      · exact Or.inl (Or.inl v)
      · exact Or.inr v
    · rcases qh r with v|v
      · exact Or.inl (Or.inr v)
      · exact Or.inr v
  · exact mixed_or n a b
  · rw [join_flip]; exact mixed_or n b a
  · obtain ⟨pe,u,um,uh⟩ := a
    obtain ⟨qe,v,vm,vh⟩ := b
    refine ⟨P,_,F,n.safeOr um vm,by rfl,Set.subset_insert _ _,by rfl,Or.inr ?_⟩
    refine ⟨by simp [join,pe,qe],u ∪ v,Set.mem_insert _ _,?_⟩
    intro x hx
    rcases hx with l|r
    · rcases uh l with h|h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases vh r with h|h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

theorem stable_meet {E : PairSet V} {k P D F p q} (n : Normal E k P D F)
    (a : SafePort D F p) : Next n (meet p q) := by
  obtain ⟨pe,d,m,h⟩ := a
  exact ⟨P,D,F,n.skip,by rfl,by rfl,by rfl,Or.inr
    ⟨by simp [meet,pe],d,m,fun _ hx => h hx.1⟩⟩
theorem nested_meet {E : PairSet V} {k P D F p q} (n : Normal E k P D F)
    (a : RawPort P F p) (sub : p.singles ⊆ q.singles) : Next n (meet p q) := by
  obtain ⟨ne,m,h⟩ := a
  have eq : (meet p q).singles = p.singles := Set.inter_eq_left.mpr sub
  refine ⟨P,D,F,n.skip,by rfl,by rfl,by rfl,Or.inl ⟨eq.symm ▸ ne,eq.symm ▸ m,?_⟩⟩
  rw [eq]
  exact fun _ hx => h hx.1
theorem meet_step {E : PairSet V} {k P D F p q} (n : Normal E k P D F)
    (a : Kept P D F p) (b : Kept P D F q) (good : OrderedCut E p.singles q.singles) :
    Next n (meet p q) := by
  rcases a with a|a
  · rcases b with b|b
    · rcases good with pq|qp|⟨apart,legal⟩
      · exact nested_meet n a pq
      · rw [meet_flip]; exact nested_meet n b qp
      · obtain ⟨_,pm,ph⟩ := a
        obtain ⟨_,qm,qh⟩ := b
        refine ⟨P,_,F,n.product pm qm apart legal,by rfl,Set.subset_insert _ _,by rfl,Or.inr ?_⟩
        refine ⟨Set.eq_empty_iff_forall_notMem.mpr (fun x hx => apart x hx.1 hx.2),
          cross p.singles q.singles,Set.mem_insert _ _,?_⟩
        rw [←split_hits apart]
        intro x hx
        rcases ph hx.1 with px|err
        · rcases qh hx.2 with qx|err
          · exact Or.inl ⟨px,qx⟩
          · exact Or.inr err
        · exact Or.inr err
    · rw [meet_flip]; exact stable_meet n b
  · exact stable_meet n a
end DyadNormalizer

namespace DyadNormalizer
variable {V : Type}
inductive History (E : PairSet V) : Nat → Set (Port V) → Prop
| start : History E 0 (Set.range (leaf : V → Port V))
| buyOr {k live p q} : History E k live → p ∈ live → q ∈ live →
    History E (k+1) (insert (join p q) live)
| buyAnd {k live p q} : History E k live → p ∈ live → q ∈ live →
    OrderedCut E p.singles q.singles → History E (k+1) (insert (meet p q) live)

theorem append_valid {E : PairSet V} {k P D F} {live : Set (Port V)} {p : Port V} (n : Normal E k P D F)
    (agree : ∀ q ∈ live, Kept P D F q) (next : Next n p) :
    ∃ P' D' F', Normal E (k+1) P' D' F' ∧ ∀ q ∈ insert p live, Kept P' D' F' q := by
  obtain ⟨P',D',F',new,pi,di,fi,h⟩ := next
  refine ⟨P',D',F',new,?_⟩
  intro q mem
  rcases Set.mem_insert_iff.mp mem with eq|inLive
  · simpa [eq] using h
  · exact weaken pi di fi (agree q inLive)

theorem normalize {E : PairSet V} {k live} (h : History E k live) :
    ∃ P D F, Normal E k P D F ∧ ∀ q ∈ live, Kept P D F q := by
  induction h with
  | start =>
    refine ⟨_,_,_,Normal.start,?_⟩
    rintro q ⟨v,rfl⟩
    exact Or.inl ⟨Set.singleton_nonempty _,⟨v,rfl⟩,Set.subset_union_left⟩
  | buyOr _ l r ih =>
    obtain ⟨P,D,F,n,h⟩ := ih
    exact append_valid n h (join_step n (h _ l) (h _ r))
  | buyAnd _ l r good ih =>
    obtain ⟨P,D,F,n,h⟩ := ih
    exact append_valid n h (meet_step n (h _ l) (h _ r) good)

theorem root_normal {E : PairSet V} {k live r} (h : History E k live)
    (mem : r ∈ live) (singles : r.singles = ∅) (covers : E ⊆ r.dyads) :
    ∃ P D F d, Normal E k P D F ∧ d ∈ D ∧ d ∪ F = E := by
  obtain ⟨P,D,F,n,ports⟩ := normalize h
  rcases ports r mem with ⟨ne,_,_⟩|⟨_,d,m,on⟩
  · rw [singles] at ne
    exact (Set.not_nonempty_empty ne).elim
  · have safe := safeOutputs n
    exact ⟨P,D,F,d,n,m,Set.Subset.antisymm (Set.union_subset (safe.2 _ m) safe.1) (covers.trans on)⟩
end DyadNormalizer
