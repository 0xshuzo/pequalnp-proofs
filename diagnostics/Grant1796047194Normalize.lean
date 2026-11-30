import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9471.BoundedFamilies

abbrev V := Fin 6 × Fin 5
abbrev L := Literal V
abbrev C := Clause V
abbrev Xt := V → Bool
def Twin (x : Xt) (p : Fin 6) (h : Fin 5) : Prop :=
  ∃ q : Fin 6, q≠p ∧ x (q,h)=true
def Chart : Finset (Fin 6) → Finset (Fin 5) → List V → Prop
  | _,_,[] => True
  | P,H,(p,h)::rest => p∈P ∧ h∈H ∧ Chart (P.erase p) (H.erase h) rest

def Absent (x : Xt) (p : Fin 6) : Prop := ∀ h : Fin 5,x (p,h) ≠ true
def Both : List V → Xt → Prop
  | [],x => ∃ p, Absent x p
  | (p,h)::rest,x => Absent x p ∨ (x (p,h)=true ∧ (Twin x p h ∨ Both rest x))

def HoleChart : Finset (Fin 5) → List V → Prop
  | _, [] => True
  | H, (_,h)::ch => h ∈ H ∧ HoleChart (H.erase h) ch

def Thin (x : Xt) := ∀ p : Fin 6,∀ h k : Fin 5,x (p,h)=true → x (p,k)=true → h=k
def Occupied (P : Finset (Fin 6)) (H : Finset (Fin 5)) (x : Xt) :=
  ∀ p, p∉P → ∃ h, h∉H ∧ x (p,h)=true
def SameFirst (P : Finset (Fin 6)) (a b : List V) : Prop :=
  ∀ v t, a=v::t → v.1∈P → ∃ u, b=v::u

theorem normalize (a : List V) (P : Finset (Fin 6)) (H : Finset (Fin 5))
    (legal : HoleChart H a) (room : H.card ≤ P.card) :
    ∃ b : List V, b.length = a.length ∧ Chart P H b ∧ SameFirst P a b ∧
      ∀ x, Thin x → Occupied P H x → Both a x → Both b x := by
  classical
  induction a generalizing P H with
  | nil => exact ⟨[],rfl,trivial,by simp [SameFirst],fun _ _ _ h => h⟩
  | cons v t ih =>
    rcases v with ⟨p,h⟩
    obtain ⟨hh,lt⟩ := legal
    have cp := Finset.card_erase_of_mem hh
    have nonempty : P.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr ⟨h,hh⟩) room)
    obtain ⟨other,otherP⟩ := nonempty
    let q := if p∈P then p else other
    have hq : q∈P := by by_cases e : p∈P <;> simp [q,e,otherP]
    have cq := Finset.card_erase_of_mem hq
    obtain ⟨b,len,leg,_,owns⟩ := ih (P.erase q) (H.erase h) lt (by omega)
    refine ⟨(q,h)::b,by simp [len],⟨hq,hh,leg⟩,?_,?_⟩
    · intro v rest eq vp
      have e : (p,h) = v := (List.cons.inj eq).1
      subst v
      have hp : p∈P := vp
      exact ⟨b,by simp [q,hp]⟩
    · intro x thin occ hit
      by_cases hp : p∈P
      · have eq : q=p := if_pos hp
        rw [eq] at owns ⊢
        rcases hit with ab|⟨yes,tw|nxt⟩
        · exact Or.inl ab
        · exact Or.inr ⟨yes,Or.inl tw⟩
        · apply Or.inr
          refine ⟨yes,Or.inr (owns x thin ?_ nxt)⟩
          intro r hr
          by_cases e : r=p
          · subst r
            exact ⟨h,Finset.notMem_erase _ _,yes⟩
          · have out : r∉P := fun hrP => hr (Finset.mem_erase.mpr ⟨e,hrP⟩)
            obtain ⟨g,hg,on⟩ := occ r out
            exact ⟨g,fun z => hg (Finset.mem_erase.mp z).2,on⟩
      · obtain ⟨g,hg,on⟩ := occ p hp
        rcases hit with ab|⟨yes,_⟩
        · exact False.elim (ab g on)
        · have eq := thin p g h on yes
          exact False.elim (hg (eq.symm ▸ hh))

theorem firstNormalized (v : V) (t : List V) (legal : HoleChart Finset.univ (v::t)) :
    ∃ u, u.length=t.length ∧ Chart Finset.univ Finset.univ (v::u) ∧
      ∀ x,Thin x → Both (v::t) x → Both (v::u) x := by
  obtain ⟨b,len,ok,first,h⟩ := normalize (v::t) Finset.univ _ legal (by decide)
  obtain ⟨u,rfl⟩ := first v t rfl (Finset.mem_univ _)
  refine ⟨u,by simpa using len,ok,fun x thin hit => h x thin (by simp [Occupied]) hit⟩
end PEqualNP.Outside.L_meta_9471.BoundedFamilies
