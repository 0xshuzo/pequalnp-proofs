import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33533.Star

abbrev Edge (n : Nat) := Fin n × Fin n
def ends {n} (e : Edge n) : Finset (Fin n) := {e.1,e.2}
def edgeRow {n : Nat} (E : Finset (Edge n)) (R : Finset (Fin n)) :=
  E.filter (fun e => ends e ⊆ R)
def rows {n : Nat} (E : Finset (Edge n)) (pos : List (Finset (Fin n))) :=
  pos.map (fun R => (edgeRow E R,true))
def Valid {n : Nat} (E M : Finset (Edge n)) := M⊆E ∧
  ∀ e∈M,∀ f∈M, e≠f → Disjoint (ends e) (ends f)
def signed {n : Nat} (data : List (Finset (Edge n) × Bool)) (Q : Finset (Edge n)) : Int :=
  ((data.filter (fun t => t.2 && decide (Q ⊆ t.1))).length : Int) -
    ((data.filter (fun t => !t.2 && decide (Q ⊆ t.1))).length : Int)
def together {n : Nat} (E : Finset (Edge n)) (p : List (Finset (Fin n))) (e f : Edge n) :=
  ∃ Q, Valid E Q ∧ e∈Q ∧ f∈Q ∧ signed (rows E p) Q≠0

theorem no_interaction {n : Nat} (E : Finset (Edge n)) (p : List (Finset (Fin n)))
    (ord : ∀ e∈E,e.1<e.2) (small : ∀ R∈p,R.card≤3)
    (e f : Edge n) (hne : e≠f) : ¬together E p e f := by
  rintro ⟨Q,hQ,he,hf,nonzero⟩
  have no (R : Finset (Fin n)) (hR : R∈p) : ¬Q⊆edgeRow E R := by
    intro inc
    have heR := (Finset.mem_filter.mp (inc he)).2
    have hfR := (Finset.mem_filter.mp (inc hf)).2
    have hh := Finset.card_le_card (Finset.union_subset heR hfR)
    rw [Finset.card_union_of_disjoint (hQ.2 e he f hf hne)] at hh
    have ce : (ends e).card=2 := Finset.card_pair (ne_of_lt (ord e (hQ.1 he)))
    have cf : (ends f).card=2 := Finset.card_pair (ne_of_lt (ord f (hQ.1 hf)))
    have := small R hR
    omega
  apply nonzero
  have l : (rows E p).filter (fun t => t.2 && decide (Q⊆t.1))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    obtain ⟨mem,yes⟩:=List.mem_filter.mp ht
    obtain ⟨R,hR,rfl⟩:=List.mem_map.mp mem
    simpa [no R hR] using yes
  have r : (rows E p).filter (fun t => !t.2 && decide (Q⊆t.1))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    obtain ⟨mem,yes⟩:=List.mem_filter.mp ht
    obtain ⟨R,hR,rfl⟩:=List.mem_map.mp mem
    simp at yes
  simp [signed,l,r]

def tag {n} (e : Edge n) := n+e.1.val*n+e.2.val
def nodes {n} (E : Finset (Edge n)) := Finset.range n ∪ E.image tag
def bag {n} (E : Finset (Edge n)) (i : Fin (n+n*n+1)) : Finset Nat :=
  Finset.range n ∪ ((nodes E).filter (fun v => n≤v ∧ v+1=i.val))

theorem star_decomposition {n : Nat} (E : Finset (Edge n)) (p : List (Finset (Fin n)))
    (ord : ∀ e∈E,e.1<e.2) (small : ∀ R∈p,R.card≤3) :
    let t:=n+n*n
    let par := fun _ : Fin (t+1) => (0 : Fin (t+1))
    let B := bag E
    par 0=0 ∧ (∀ i, i≠0 → par i<i) ∧
    (∀ i, B i ⊆ nodes E ∧ (B i).card≤n+1) ∧
    (∀ v∈nodes E, ∃ a, v∈B a ∧ ∀ i, v∈B i → i≠a → i≠0 ∧ v∈B (par i)) ∧
    (∀ e∈E, (∃ i, tag e∈B i ∧ e.1.val∈B i) ∧ (∃ i, tag e∈B i ∧ e.2.val∈B i)) ∧
    ∀ e∈E, ∀ f∈E, e≠f → together E p e f → ∃ i, tag e∈B i ∧ tag f∈B i := by
  dsimp only
  have leaf (e : Edge n) : tag e+1 < n+n*n+1 := by
    have h := Nat.mul_le_mul_right n (show e.1.val+1≤n by omega)
    have hj:=e.2.isLt
    simp only [Nat.add_mul,Nat.one_mul] at h
    unfold tag
    omega
  have raw {v : Nat} (h : v<n) (i) : v∈bag E i := Finset.mem_union_left _ (Finset.mem_range.mpr h)
  have tagged (e : Edge n) (he : e∈E) : tag e ∈ bag E ⟨tag e+1,leaf e⟩ := by
    apply Finset.mem_union_right
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem tag he),by dsimp [tag];omega,rfl⟩
  refine ⟨rfl,fun i hi => Fin.pos_iff_ne_zero.mpr hi,?_,?_,?_,?_⟩
  · intro i
    constructor
    · exact Finset.union_subset (fun _ h => Finset.mem_union_left _ h) (Finset.filter_subset _ _)
    · have single : ((nodes E).filter (fun v => n≤v ∧ v+1=i.val)).card≤1 := by
        apply Finset.card_le_one.mpr
        intro v hv w hw
        have a := (Finset.mem_filter.mp hv).2.2
        have b := (Finset.mem_filter.mp hw).2.2
        omega
      exact (Finset.card_union_le _ _).trans (by simpa using Nat.add_le_add_left single n)
  · intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · have smallv:=Finset.mem_range.mp h
      exact ⟨0,raw smallv _,fun i _ ne => ⟨ne,raw smallv 0⟩⟩
    · obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp h
      refine ⟨⟨tag e+1,leaf e⟩,tagged e he,?_⟩
      intro i mem ne
      rcases Finset.mem_union.mp mem with low|h
      · have bad:=Finset.mem_range.mp low
        unfold tag at bad;omega
      · exact (ne (Fin.ext (Finset.mem_filter.mp h).2.2.symm)).elim
  · intro e he
    exact ⟨⟨_,tagged e he,raw e.1.isLt _⟩,⟨_,tagged e he,raw e.2.isLt _⟩⟩
  · intro e he f hf hne hit
    exact (no_interaction E p ord small e f hne hit).elim

end PEqualNP.Outside.L_meta_33533.Star
