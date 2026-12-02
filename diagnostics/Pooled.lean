import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_33605.Reverse
abbrev V (k : ℕ) := Fin (k+k)
def L {k} (j : Fin k) : V k := finSumFinEquiv (Sum.inl j)
def R {k} (i : Fin k) : V k := finSumFinEquiv (Sum.inr i)
theorem left_right {k} (j i : Fin k) : L j < R i := by
  change j.val < k+i.val
  omega
@[simp] theorem left_ne_right {k} (j i : Fin k) : L j ≠ R i := (left_right j i).ne
@[simp] theorem right_ne_left {k} (i j : Fin k) : R i ≠ L j := (left_ne_right j i).symm
@[simp] theorem left_eq {k} (j j' : Fin k) : L j = L j' ↔ j=j' := by
  simp [L]
@[simp] theorem right_eq {k} (i i' : Fin k) : R i = R i' ↔ i=i' := by
  simp [R]
theorem vertex {k} (u : V k) : (∃ j, u=L j) ∨ ∃ i, u=R i := by
  obtain ⟨x,h⟩ := (finSumFinEquiv : (Fin k ⊕ Fin k) ≃ V k).surjective u
  cases x with
  | inl j => exact Or.inl ⟨j,h.symm⟩
  | inr i => exact Or.inr ⟨i,h.symm⟩

def rows {k : ℕ} : Finset (V k) := Finset.univ.image L
def cols {k : ℕ} : Finset (V k) := Finset.univ.image R
def window {k} (j : Fin k) := insert (L j) cols
def ban {k} (A : Matrix (Fin k) (Fin k) Bool) (j : Fin k) :=
  insert (L j) ((Finset.univ.filter (fun i=>A i j=false)).image R)
def positives (k : ℕ) := (List.finRange k).map window
def negatives {k} (A : Matrix (Fin k) (Fin k) Bool) : List (Finset (V k) × Finset (V k)) :=
  (rows,∅)::(cols,∅)::(List.finRange k).map (fun j=>(ban A j,∅))
@[simp] theorem mem_Lrows {k} (j : Fin k) : L j∈rows := by simp [rows]
@[simp] theorem not_Rrows {k} (i : Fin k) : R i∉rows := by simp [rows]
@[simp] theorem mem_Rcols {k} (i : Fin k) : R i∈cols := by simp [cols]
@[simp] theorem not_Lcols {k} (j : Fin k) : L j∉cols := by simp [cols]
@[simp] theorem mem_Lwin {k} (j v : Fin k) : L v∈window j ↔ v=j := by simp [window]
@[simp] theorem mem_Rwin {k} (j i : Fin k) : R i∈window j := by simp [window]
@[simp] theorem mem_Lban {k} (A : Matrix (Fin k) (Fin k) Bool) (j v : Fin k) :
    L v∈ban A j ↔ v=j := by simp [ban]
@[simp] theorem mem_Rban {k} (A : Matrix (Fin k) (Fin k) Bool) (j i : Fin k) :
    R i∈ban A j ↔ A i j=false := by simp [ban]

def admitted {k} (A : Matrix (Fin k) (Fin k) Bool) (u v : V k) : Prop :=
  u<v ∧ ∀ z∈negatives A, ¬({u,v}:Finset (V k))⊆z.1 ∧ ¬({u,v}:Finset (V k))⊆z.2
theorem admitted_iff {k} (A : Matrix (Fin k) (Fin k) Bool) (u v : V k) :
    admitted A u v ↔ ∃ j i, u=L j ∧ v=R i ∧ A i j=true := by
  constructor
  · rintro ⟨lt,ok⟩
    rcases vertex u with ⟨j,rfl⟩ | ⟨i,rfl⟩
    · rcases vertex v with ⟨j',rfl⟩ | ⟨i,rfl⟩
      · exact False.elim ((ok (rows,∅) (by simp [negatives])).1 (by simp))
      · refine ⟨j,i,rfl,rfl,?_⟩
        cases e:A i j with
        | true => rfl
        | false =>
          have hz : (ban A j,∅)∈negatives A := by simp [negatives,List.mem_map];exact ⟨j,rfl⟩
          exact False.elim ((ok _ hz).1 (by simp [e]))
    · rcases vertex v with ⟨j,rfl⟩ | ⟨i',rfl⟩
      · exact False.elim ((left_right j i).asymm lt)
      · exact False.elim ((ok (cols,∅) (by simp [negatives])).1 (by simp))
  · rintro ⟨j,i,rfl,rfl,edge⟩
    refine ⟨left_right j i,?_⟩
    intro z hz
    simp only [negatives,List.mem_cons,List.mem_map] at hz
    rcases hz with rfl | rfl | ⟨j',_,rfl⟩
    · simp
    · simp
    · by_cases eq : j=j'
      · subst j';simp [edge]
      · simp [eq]

theorem same_row {k} (A : Matrix (Fin k) (Fin k) Bool) (Q : Finset (V k)) (hQ : Q∈positives k)
    (u v w z : V k) (e : admitted A u v) (f : admitted A w z)
    (he : ({u,v}:Finset (V k))⊆Q) (hf : ({w,z}:Finset (V k))⊆Q) :
    ¬Disjoint ({u,v}:Finset (V k)) {w,z} := by
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hQ
  obtain ⟨i,t,rfl,rfl,_⟩:=(admitted_iff A u v).mp e
  obtain ⟨i',t',rfl,rfl,_⟩:=(admitted_iff A w z).mp f
  have eq : i=j := (mem_Lwin j i).mp (he (by simp))
  have eq' : i'=j := (mem_Lwin j i').mp (hf (by simp))
  subst i;subst i'
  exact fun d=>Finset.disjoint_left.mp d (a:=L j) (by simp) (by simp)
theorem residual_color {k} (A : Matrix (Fin k) (Fin k) Bool) (u v : V k) (e : admitted A u v) :
    decide (u∈cols)≠decide (v∈cols) := by
  obtain ⟨i,j,rfl,rfl,_⟩:=(admitted_iff A u v).mp e
  simp
theorem number_banks {k} (A : Matrix (Fin k) (Fin k) Bool) :
    (positives k).length=k ∧ (negatives A).length=k+2 := by simp [positives,negatives];omega
end PEqualNP.Outside.L_meta_33605.Reverse
