import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_167_aux.Boundary
open PEqualNP.ProofComplexity
abbrev P := Fin 5
abbrev H := Fin 4
abbrev V := P × H
abbrev C := Clause V
abbrev Graph := Finset (P × P)
def row (i : P) : C := Finset.univ.image fun h : H => ((i,h),true)
def crash (i j : P) (h : H) : C := {((i,h),false),((j,h),false)}
def family (E : Graph) : Set C :=
  {c | (∃ i, c=row i) ∨ ∃ i j h, i<j ∧ (h≠0 ∨ (i,j)∉E) ∧ c=crash i j h}
def exposed (S : Finset P) : C := S.image fun i : P => ((i,(0 : H)),true)
def hits (E : Graph) (S : Finset P) := ∀ i j : P, i<j → (i,j)∈E → i∈S ∨ j∈S
def valid (E : Graph) (b : V→Bool) := (∀ i : P, ∃ h : H, b (i,h)=true) ∧
  ∀ i j : P, ∀ h : H, i<j → b (i,h)=true → b (j,h)=true → h=0 ∧ (i,j)∈E

theorem row_iff (b : V→Bool) (i : P) : ClauseSat b (row i) ↔ ∃ h : H, b (i,h)=true := by
  constructor
  · rintro ⟨l,m,t⟩
    obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp m
    exact ⟨h,t⟩
  · rintro ⟨h,t⟩
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ h),t⟩
theorem crash_iff (b : V→Bool) (i j : P) (h : H) :
    ClauseSat b (crash i j h) ↔ b (i,h)=false ∨ b (j,h)=false := by
  simp [ClauseSat,crash]
theorem exposed_iff (b : V→Bool) (S : Finset P) :
    ClauseSat b (exposed S) ↔ ∃ i∈S,b (i,0)=true := by
  constructor
  · rintro ⟨l,m,t⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp m
    exact ⟨i,hi,t⟩
  · rintro ⟨i,hi,t⟩
    exact ⟨_,Finset.mem_image_of_mem _ hi,t⟩
theorem valid_iff (E : Graph) (b : V→Bool) : Satisfies b (family E) ↔ valid E b := by
  constructor
  · intro s
    refine ⟨fun i => (row_iff b i).mp (s _ (Or.inl ⟨i,rfl⟩)),?_⟩
    intro i j h ij hi hj
    by_contra bad
    have exc : h≠0 ∨ (i,j)∉E := by
      by_cases z : h=0
      · exact Or.inr (fun m => bad ⟨z,m⟩)
      · exact Or.inl z
    have c := (crash_iff b i j h).mp (s _ (Or.inr ⟨i,j,h,ij,exc,rfl⟩))
    simp [hi,hj] at c
  · rintro ⟨rows,cols⟩ c (⟨i,rfl⟩ | ⟨i,j,h,ij,exc,rfl⟩)
    · exact (row_iff b i).mpr (rows i)
    · apply (crash_iff b i j h).mpr
      by_cases hi : b (i,h)=true
      · by_cases hj : b (j,h)=true
        · obtain ⟨z,m⟩ := cols i j h ij hi hj
          exact (exc.elim (fun ne => ne z) (fun no => no m)).elim
        · exact Or.inr (by simpa using hj)
      · exact Or.inl (by simpa using hi)

theorem occupied {E : Graph} {b : V→Bool} (hb : valid E b) :
    ∃ i j : P, i<j ∧ (i,j)∈E ∧ b (i,0)=true ∧ b (j,0)=true := by
  classical
  choose f goods using hb.1
  have dup : ¬Function.Injective f := by
    intro h
    have lim := Fintype.card_le_of_injective f h
    simpa using lim
  simp only [Function.Injective,not_forall,not_imp] at dup
  obtain ⟨i,j,eq,ne⟩ := dup
  have one (p q : P) (pq : p<q) (e : f p=f q) : ∃ a b' : P, a<b' ∧ (a,b')∈E ∧ b (a,0)=true ∧ b (b',0)=true := by
    have x := goods p
    have y : b (q,f p)=true := e.symm ▸ goods q
    obtain ⟨z,m⟩ := hb.2 p q (f p) pq x y
    exact ⟨p,q,pq,m,z ▸ x,z ▸ y⟩
  rcases lt_or_gt_of_ne ne with h|h
  · exact one i j h eq
  · exact one j i h eq.symm

def sample (i j : P) : Nat := ![![0,541201,540961,529441,99361],
  ![541201,0,540946,529426,99346],
  ![540961,540946,0,528706,98626],
  ![529441,529426,528706,0,71746],
  ![99361,99346,98626,71746,0]] i j
def point (i j : P) (v : V) := (sample i j).testBit (4*v.1.val+v.2.val)
theorem realizations : ∀ i j : P, i<j →
    (∀ k : P, ∃ h : H, point i j (k,h)=true) ∧
    (∀ k l : P, ∀ h : H, k<l → point i j (k,h)=true → point i j (l,h)=true → h=0 ∧ k=i ∧ l=j) ∧
    (∀ k : P, point i j (k,0)=true ↔ k=i ∨ k=j) := by decide +kernel

/-- All positive consequences on the split column are precisely the vertex covers of the removed collisions. -/
theorem boundary (E : Graph) (S : Finset P) :
    (∀ b : V→Bool, Satisfies b (family E) → ClauseSat b (exposed S)) ↔ hits E S := by
  constructor
  · intro proof i j ij m
    obtain ⟨rows,cols,single⟩ := realizations i j ij
    have legal : valid E (point i j) := by
      refine ⟨rows,?_⟩
      intro k l h kl a b
      obtain ⟨eq,rfl,rfl⟩ := cols k l h kl a b
      exact ⟨eq,m⟩
    obtain ⟨k,ks,t⟩ := (exposed_iff _ _).mp (proof _ ((valid_iff _ _).mpr legal))
    rcases (single k).mp t with rfl|rfl
    · exact Or.inl ks
    · exact Or.inr ks
  · intro hit b legal
    obtain ⟨i,j,ij,m,hi,hj⟩ := occupied ((valid_iff _ _).mp legal)
    rcases hit i j ij m with si|sj
    · exact (exposed_iff _ _).mpr ⟨i,si,hi⟩
    · exact (exposed_iff _ _).mpr ⟨j,sj,hj⟩

def feasible (E : Graph) (X : Finset P) :=
  (∃ i j : P, i<j ∧ i∈X ∧ j∈X) ∧
  ∀ i j : P, i<j → i∈X → j∈X → (i,j)∈E

/-- An exact projection on all five marked bits, including signatures with extra occupants. -/
theorem projection (E : Graph) (X : Finset P) :
    (∃ b : V→Bool, Satisfies b (family E) ∧ ∀ i : P, b (i,0)=true ↔ i∈X) ↔ feasible E X := by
  constructor
  · rintro ⟨b,good,marks⟩
    have ok := (valid_iff _ _).mp good
    obtain ⟨i,j,lt,_,a,q⟩ := occupied ok
    refine ⟨⟨i,j,lt,(marks _).mp a,(marks _).mp q⟩,?_⟩
    intro k l kl mk ml
    exact (ok.2 k l 0 kl ((marks _).mpr mk) ((marks _).mpr ml)).2
  · rintro ⟨⟨i,j,ij,ix,jx⟩,clique⟩
    obtain ⟨rows,cols,marked⟩ := realizations i j ij
    let b : V→Bool := fun t => if t.2=0 then decide (t.1∈X) else point i j t
    have marks (k : P) : b (k,0)=true ↔ k∈X := by simp [b]
    refine ⟨b,(valid_iff _ _).mpr ⟨?_,?_⟩,marks⟩
    · intro k
      obtain ⟨h,kh⟩ := rows k
      refine ⟨h,?_⟩
      by_cases z : h=0
      · subst h
        rcases (marked _).mp kh with eq|eq
        · exact (marks _).mpr (eq.symm ▸ ix)
        · exact (marks _).mpr (eq.symm ▸ jx)
      · simpa [b,z] using kh
    · intro k l h kl ka la
      by_cases z : h=0
      · subst h
        exact ⟨rfl,clique k l kl ((marks _).mp ka) ((marks _).mp la)⟩
      · have x : point i j (k,h)=true := by simpa [b,z] using ka
        have y : point i j (l,h)=true := by simpa [b,z] using la
        exact (z (cols k l h kl x y).1).elim

def signed (S N : Finset P) : C := exposed S ∪ N.image (fun i : P => ((i,(0 : H)),false))
theorem signed_iff (b : V→Bool) (X S N : Finset P) (marks : ∀i : P,b (i,0)=true ↔ i∈X) :
    ClauseSat b (signed S N) ↔ (∃ i∈S,i∈X) ∨ ∃ i∈N,i∉X := by
  constructor
  · rintro ⟨l,m,t⟩
    rcases Finset.mem_union.mp m with pos|neg
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp pos
      exact Or.inl ⟨i,hi,(marks i).mp t⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp neg
      refine Or.inr ⟨i,hi,fun mem => ?_⟩
      have yes := (marks i).mpr mem
      change b (i,0)=false at t
      simp [yes] at t
  · rintro (⟨i,hs,hx⟩ | ⟨i,hn,no⟩)
    · exact ⟨_,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs),(marks i).mpr hx⟩
    · have off : b (i,0)=false := by cases h : b (i,0)
                                      · rfl
                                      · exact (no ((marks i).mp h)).elim
      exact ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn),off⟩

theorem signed_boundary (E : Graph) (S N : Finset P) :
    (∀ b : V→Bool, Satisfies b (family E) → ClauseSat b (signed S N)) ↔
      ∀ X : Finset P, feasible E X → (∃ i∈S,i∈X) ∨ ∃ i∈N,i∉X := by
  constructor
  · intro useful X feasibleX
    obtain ⟨b,hb,hx⟩ := (projection E X).mpr feasibleX
    exact (signed_iff b X S N hx).mp (useful b hb)
  · intro ok b hb
    let X : Finset P := Finset.univ.filter (fun i : P => b (i,0)=true)
    have hx (i : P) : b (i,0)=true ↔ i∈X := by simp [X]
    exact (signed_iff b X S N hx).mpr (ok X ((projection E X).mp ⟨b,hb,hx⟩))

end PEqualNP.Outside.L_pcx_167_aux.Boundary
