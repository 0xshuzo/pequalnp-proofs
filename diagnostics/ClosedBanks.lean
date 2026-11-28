import PEqualNP.Defs
open PEqualNP.ProofComplexity PEqualNP.Search

namespace PEqualNP.Outside.L_meta_9471.ClosedBanks
variable {V : Type} [DecidableEq V]
abbrev C := Clause V
def db (F : Set (C (V:=V))) (s : Set (C (V:=V))) := F ∪ s
theorem forcesMono {F G : Set (C (V:=V))} (sub : F ⊆ G) {A u}
    (p : UPForces F A u) : UPForces G A u := by
  induction p with
  | hyp h => exact .hyp h
  | unit yes mem _ ih => exact .unit (sub yes) mem ih

theorem rupMono {F G : Set (C (V:=V))} (sub : F ⊆ G) {c} (p : IsRUP F c) : IsRUP G c := by
  obtain ⟨d,h,others⟩ := p
  exact ⟨d,sub h,fun l hl => forcesMono sub (others l hl)⟩

theorem stays {F S T : Set (C (V:=V))}
    (closed : ∀ c ∈ S, IsRUP (db F T) c → c ∈ T)
    {xs : List (C (V:=V))} (p : IsRUPRun F xs) (inside : ∀ c ∈ xs, c ∈ S) :
    ∀ c ∈ xs, c ∈ T := by
  induction p with
  | nil => simp
  | @learn xs c prev step ih =>
    have old := ih (fun d hd => inside d (List.mem_cons_of_mem _ hd))
    have sub : F ∪ {q | q∈xs} ⊆ db F T :=
      fun _ h => h.elim Or.inl (fun t => Or.inr (old _ t))
    intro d hd
    rcases List.mem_cons.mp hd with rfl|earlier
    · exact closed _ (inside _ List.mem_cons_self) (rupMono sub step)
    · exact old _ earlier

theorem mustLeave {F T : Set (C (V:=V))} {xs : List (C (V:=V))}
    (p : IsRUPRun F xs) {goal : C (V:=V)} (hit : goal ∈ xs) (no : goal ∉ T) :
    ∃ c ∈ xs, IsRUP (db F T) c ∧ c ∉ T := by
  classical
  by_contra absent
  apply no
  apply stays (S:={q | q∈xs}) (F:=F) ?_ p (fun _ h => h) goal hit
  intro c hc rup
  by_contra outside
  exact absent ⟨c,hc,rup,outside⟩

theorem completion (F : Set (C (V:=V))) (S : Finset (C (V:=V))) (goal : C (V:=V))
    (esc : ∀ T : Finset (C (V:=V)), T ⊆ S → ¬ IsRUP (db F (↑T)) goal →
      ∃ c ∈ S, c ∉ T ∧ IsRUP (db F (↑T)) c) :
    ∃ xs : List (C (V:=V)), IsRUPRun F xs ∧ goal ∈ xs ∧ xs.length ≤ S.card + 1 := by
  classical
  have go (left : Finset (C (V:=V))) (ys : List (C (V:=V))) (run : IsRUPRun F ys)
      (ins : ys.toFinset ⊆ S) (allHere : ∀ c ∈ S, c ∈ left ∨ c ∈ ys) :
      ∃ xs : List (C (V:=V)), IsRUPRun F xs ∧ goal ∈ xs ∧ xs.length ≤ left.card+ys.length+1 := by
    induction left using Finset.strongInductionOn generalizing ys with
    | H left ih =>
      have eq : db F (↑ys.toFinset) = F ∪ {c | c∈ys} := by ext; simp [db]
      by_cases done : IsRUP (db F (↑ys.toFinset)) goal
      · exact ⟨goal::ys,.learn run (eq ▸ done),List.mem_cons_self,by simp only [List.length_cons]; omega⟩
      obtain ⟨c,cs,fresh,valid⟩ := esc ys.toFinset ins done
      have nc : c ∉ ys := fun h => fresh (List.mem_toFinset.mpr h)
      have cl := (allHere c cs).resolve_right nc
      have add : (c::ys).toFinset ⊆ S := by
        intro d hd
        rcases List.mem_cons.mp (List.mem_toFinset.mp hd) with rfl|h
        · exact cs
        · exact ins (List.mem_toFinset.mpr h)
      have remains : ∀ d∈S, d∈left.erase c ∨ d∈c::ys := by
        intro d ds
        by_cases dc : d=c
        · exact Or.inr (List.mem_cons.mpr (Or.inl dc))
        rcases allHere d ds with hl|hy
        · exact Or.inl (Finset.mem_erase.mpr ⟨dc,hl⟩)
        · exact Or.inr (List.mem_cons_of_mem _ hy)
      obtain ⟨xs,xr,xg,len⟩ := ih _ (Finset.erase_ssubset cl) _ (.learn run (eq ▸ valid)) add remains
      have n := Finset.card_erase_add_one cl
      exact ⟨xs,xr,xg,by simp only [List.length_cons] at len; omega⟩
  simpa using go S [] .nil (by simp) (fun _ h => Or.inl h)

end PEqualNP.Outside.L_meta_9471.ClosedBanks
