import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_32582.TreePorts

variable {V : Type} [DecidableEq V]
inductive Tree (V : Type)
  | root (v : V)
  | leaf (t : Tree V) (x a b : V)

open Tree

def verts : Tree V → Finset V
  | .root p => {p}
  | .leaf t _ a b => insert a (insert b (verts t))

def sound : Tree V → Prop
  | .root _ => True
  | .leaf t x a b => sound t ∧ x ∈ verts t ∧ a ∉ verts t ∧ b ∉ verts t ∧ a ≠ b


def support (v : V) (S : Finset (Finset V)) := insert v (S.biUnion id)

def rowSet : Tree V → Finset (Finset V)
  | .root _ => ∅
  | .leaf t x a b => insert {x,a,b} (rowSet t)

theorem support_insert (v : V) (S : Finset (Finset V)) (R : Finset V) :
    support v (insert R S) = R ∪ support v S := by
  ext q
  simp only [support,Finset.mem_insert,Finset.mem_biUnion,Finset.mem_union,id_eq]
  constructor
  · rintro (h | ⟨r,(rfl | hr),hq⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl hq
    · exact Or.inr (Or.inr ⟨r,hr,hq⟩)
  · rintro (h | h | ⟨r,hr,hq⟩)
    · exact Or.inr ⟨R,Or.inl rfl,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨r,Or.inr hr,hq⟩

inductive Grows (v : V) : Finset (Finset V) → Prop
  | nil : Grows v ∅
  | add {S : Finset (Finset V)} {R : Finset V} (prev : Grows v S)
      (newRow : R ∉ S) (three : R.card=3) (meet : (R ∩ support v S).Nonempty) :
      Grows v (insert R S)

/-- Connectedness stated as the existence of an intersecting next row at every
proper partial collection. Starting with no rows, the root point makes the
first step well-defined. The actual recursive depth is at most H.card. -/
theorem order (v : V) (H : Finset (Finset V)) (tri : ∀ r∈H, r.card=3)
    (connected : ∀ S⊆H, S≠H →
      ∃ r∈H, r∉S ∧ (r ∩ support v S).Nonempty) : Grows v H := by
  have finish (d : ℕ) : ∀ S⊆H, H.card-S.card=d → Grows v S → Grows v H := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro S sub eq grown
      by_cases last : S=H
      · exact last ▸ grown
      obtain ⟨r,hr,newR,meet⟩ := connected S sub last
      have sub' : insert r S ⊆ H := Finset.insert_subset hr sub
      have count := Finset.card_le_card sub'
      have add := Finset.card_insert_of_notMem newR
      have lt : H.card-(insert r S).card < d := by omega
      exact ih _ lt _ sub' rfl (.add grown newR (tri r hr) meet)
  exact finish _ ∅ (Finset.empty_subset H) rfl .nil

theorem tree_recognition (v : V) (S : Finset (Finset V)) (growth : Grows v S) :
    (support v S).card ≤ 2*S.card+1 ∧
    ((support v S).card = 2*S.card+1 →
       ∃ t : Tree V, sound t ∧ verts t = support v S ∧ rowSet t = S) := by
  induction growth with
  | nil => simp [support,verts,rowSet,sound]; exact ⟨.root v,trivial,rfl,rfl⟩
  | @add S R prev newRow three meet ih =>
    let U := support v S
    have joined := Finset.card_union_add_card_inter R U
    have interpos : 0<(R∩U).card := meet.card_pos
    rw [support_insert,Finset.card_insert_of_notMem newRow]
    change (R∪U).card ≤ 2*(S.card+1)+1 ∧
      ((R∪U).card = 2*(S.card+1)+1 → _)
    have low : U.card ≤ 2*S.card+1 := ih.1
    refine ⟨by omega,?_⟩
    intro full
    have old : U.card = 2*S.card+1 := by omega
    have only : (R∩U).card=1 := by omega
    have hdiff := Finset.card_sdiff_add_card_inter R U
    have fresh : (R\U).card=2 := by omega
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp only
    obtain ⟨a,b,ab,hpair⟩ := Finset.card_eq_two.mp fresh
    have xin : x∈R∩U := by rw [hx]; simp
    have ain : a∈R\U := by rw [hpair]; simp
    have bin : b∈R\U := by rw [hpair]; simp
    have xu := (Finset.mem_inter.mp xin).2
    have au := (Finset.mem_sdiff.mp ain).2
    have bu := (Finset.mem_sdiff.mp bin).2
    have triple : R={x,a,b} := by
      ext j
      constructor
      · intro hj
        by_cases inside : j∈U
        · have z : j∈R∩U := Finset.mem_inter.mpr ⟨hj,inside⟩
          rw [hx] at z
          simp_all
        · have z : j∈R\U := Finset.mem_sdiff.mpr ⟨hj,inside⟩
          rw [hpair] at z
          exact Finset.mem_insert_of_mem z
      · intro h
        simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl|rfl|rfl
        · exact (Finset.mem_inter.mp xin).1
        · exact (Finset.mem_sdiff.mp ain).1
        · exact (Finset.mem_sdiff.mp bin).1
    obtain ⟨t,wt,vt,rt⟩ := ih.2 old
    have vv : verts t=U := vt
    refine ⟨.leaf t x a b,⟨wt,by rwa [vv],by rwa [vv],by rwa [vv],ab⟩,?_,?_⟩
    · change insert a (insert b (verts t)) = R ∪ U
      rw [vv,triple]
      ext j
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      grind
    · change insert _ (rowSet t) = insert R S
      rw [triple,rt]

theorem full_component (v : V) (H : Finset (Finset V)) (tri : ∀r∈H,r.card=3)
    (connected : ∀ S⊆H, S≠H → ∃r∈H,r∉S ∧ (r∩support v S).Nonempty)
    (maximal : (support v H).card=2*H.card+1) :
    ∃ t : Tree V, sound t ∧ verts t=support v H ∧ rowSet t=H :=
  (tree_recognition v H (order v H tri connected)).2 maximal

end PEqualNP.Outside.L_meta_32582.TreePorts
