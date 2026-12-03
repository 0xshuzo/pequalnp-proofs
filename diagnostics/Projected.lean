import PEqualNP.Defs
namespace CrownPrograms19222
variable {A B : Type} [DecidableEq A] [DecidableEq B]
def Free (L : List (Finset A)) (u : Finset A) := u.card ≤ 1 ∨ u ∈ L
inductive Program : List (Finset A) → Prop where
  | nil : Program []
  | add {L a b} : Program L → Free L a → Free L b → Program (L ++ [a ∪ b])

theorem Free.appendLeft {L K : List (Finset A)} {x} (h : Free L x) : Free (L ++ K) x :=
  h.imp_right List.mem_append_left
theorem Free.appendRight {L K : List (Finset A)} {x} (h : Free K x) : Free (L ++ K) x :=
  h.imp_right List.mem_append_right
theorem append {L K : List (Finset A)} (h : Program L) (k : Program K) : Program (L ++ K) := by
  induction k with
  | nil => simpa using h
  | add _ aa bb ih =>
    simpa only [List.append_assoc] using Program.add ih aa.appendRight bb.appendRight

structure View (A B : Type) [DecidableEq A] [DecidableEq B] where
  project : Finset A → Finset B
  join : ∀ a b, project (a ∪ b) = project a ∪ project b
  small : ∀ u, u.card ≤ 1 → (project u).card ≤ 1
  needed : Finset A → Prop
  down : ∀ u v, u ⊆ v → needed v → needed u
noncomputable def View.pay (v : View A B) (u : Finset A) : Bool := by
  classical
  exact decide (v.needed u ∧ 1 < (v.project u).card)
noncomputable def View.trace (v : View A B) (L : List (Finset A)) :=
  (L.filter v.pay).map v.project

theorem View.repr (v : View A B) {L : List (Finset A)} {u} (use : Free L u)
    (need : v.needed u) : Free (v.trace L) (v.project u) := by
  classical
  by_cases tiny : (v.project u).card ≤ 1
  · exact Or.inl tiny
  · obtain h|h := use
    · exact (tiny (v.small u h)).elim
    · exact Or.inr (List.mem_map_of_mem (List.mem_filter.mpr ⟨h,by simp [View.pay,need,Nat.lt_of_not_ge tiny]⟩))

theorem View.program (v : View A B) {L : List (Finset A)} (good : Program L) : Program (v.trace L) := by
  classical
  induction good with
  | nil => simpa [View.trace] using (@Program.nil B _)
  | @add L a b old aa bb ih =>
    by_cases h : v.pay (a ∪ b) = true
    · have take : v.needed (a∪b) := ((of_decide_eq_true h) : v.needed (a∪b) ∧ _).1
      have u := v.repr aa (v.down a (a∪b) Finset.subset_union_left take)
      have z := v.repr bb (v.down b (a∪b) Finset.subset_union_right take)
      have ok := Program.add ih u z
      simpa [View.trace,List.filter_append,h,v.join] using ok
    · simpa [View.trace,List.filter_append,h] using ih

theorem View.length (v : View A B) (L : List (Finset A)) : (v.trace L).length = L.countP v.pay := by
  classical
  simp [View.trace,List.length_filter]

theorem total (vs : Fin 4 → View A B) (L : List (Finset A))
    (unique : ∀ u ∈ L, ∀ i j, (vs i).pay u = true → (vs j).pay u = true → i = j) :
    ∑ i, ((vs i).trace L).length ≤ L.length := by
  classical
  simp only [View.length]
  induction L with
  | nil => simp
  | cons a L ih =>
    have rec := ih (fun u hu => unique u (List.mem_cons_of_mem _ hu))
    have head : ((Finset.univ : Finset (Fin 4)).filter (fun i => (vs i).pay a = true)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      exact unique a List.mem_cons_self i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have cost : (∑ i : Fin 4, if (vs i).pay a then 1 else 0) ≤ 1 := by
      simpa only [Finset.sum_boole] using head
    simp only [List.countP_cons,List.length_cons,Finset.sum_add_distrib]
    omega
end CrownPrograms19222
