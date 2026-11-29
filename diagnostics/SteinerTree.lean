import PEqualNP.Defs

namespace SteinerBank
abbrev V := Fin 21
abbrev Shape := Finset V
def bank : List Shape := [{0,4,11,17},{8,10,11,12,13,20},{1,5,9,13,14,20},{5,9,11,16,18},{0,3,8,14,18,19},{0,2,3,4,5,12},{4,6,7,8,9,16},{2,7,10,14,16,17},{6,7,13,18},{1,6,12,16,17,19},{2,3,9,11,13,15,19},{0,2,6,8,9,15,20},{1,3,4,10,15,18},{5,7,11,15,19,20}]
def formed (f : Shape → Bool) : List Shape → Shape
  | [] => Finset.univ
  | A::rest => if f A then formed f rest \ A else formed f rest
def opts : List Shape → List Shape
  | [] => [Finset.univ]
  | A::rest => let z := opts rest; z ++ z.map (fun X => X \ A)
theorem memOpts (f : Shape → Bool) (A : List Shape) : formed f A ∈ opts A := by
  induction A with
  | nil => simp [formed,opts]
  | cons a A ih =>
    by_cases h : f a = true
    · simp only [formed,h,ite_true,opts,List.mem_append,List.mem_map]
      exact Or.inr ⟨_,ih,rfl⟩
    · simp only [formed,h,ite_false,opts,List.mem_append]
      exact Or.inl ih
theorem memForm (f : Shape → Bool) (A : List Shape) (p : V) :
    p ∈ formed f A ↔ ∀ B ∈ A, f B = true → p ∉ B := by
  induction A with
  | nil => simp [formed]
  | cons a A ih =>
    by_cases h : f a = true <;> simp [formed,h,ih,List.forall_mem_cons,and_comm]
def Legal (L : Shape) := ∀ p : V, p ∉ L → ∃ A ∈ bank, p∈A ∧ Disjoint A L
def available (p q : V) := bank.filter (fun A => decide (p∉A ∧ q∉A))
def follow (prior : List Shape) (p q : V) :=
  (opts (available p q)).filter (fun A => decide (A.card=5) &&
    prior.all (fun B => decide ((A ∩ B).card≤1)))
theorem enumLine (L : Shape) (p q : V) (hp : p∈L) (hq : q∈L) (legal : Legal L) :
    L ∈ opts (available p q) := by
  let take : Shape → Bool := fun A => decide (Disjoint A L)
  have e : L = formed take (available p q) := by
    ext v
    rw [memForm]
    constructor
    · intro hv B _ hb hvB
      have d : Disjoint B L := of_decide_eq_true hb
      exact Finset.disjoint_left.mp d hvB hv
    · intro h
      by_contra hv
      obtain ⟨B,hB,vin,d⟩ := legal v hv
      have he : B∈available p q := by
        apply List.mem_filter.mpr
        refine ⟨hB,decide_eq_true ?_⟩
        exact ⟨fun m => Finset.disjoint_left.mp d m hp,fun m => Finset.disjoint_left.mp d m hq⟩
      exact h B he (decide_eq_true d) vin
  rw [e]
  exact memOpts _ _

structure Plane (F : Finset Shape) : Prop where
  area : ∀ L∈F, L.card = 5
  joins : ∀ p q : V, p≠q → ∃ L∈F, p∈L ∧ q∈L
  meet : ∀ L∈F, ∀ B∈F, L≠B → (L∩B).card≤1

theorem query {F : Finset Shape} (P : Plane F) (legal : ∀ L∈F,Legal L)
    (prior : List Shape) (known : ∀ B∈prior,B∈F) (p q : V) (pq : p≠q)
    (fresh : ∀ B∈prior, p∉B ∨ q∉B) :
    ∃ L∈F,L∈follow prior p q := by
  obtain ⟨L,hL,hp,hq⟩ := P.joins p q pq
  refine ⟨L,hL,List.mem_filter.mpr ⟨enumLine L p q hp hq (legal L hL),?_⟩⟩
  simp only [Bool.and_eq_true]
  refine ⟨decide_eq_true (P.area L hL),List.all_eq_true.mpr ?_⟩
  intro B hB
  apply decide_eq_true
  apply P.meet L hL B (known B hB)
  intro e
  rcases fresh B hB with h | h
  · exact h (e ▸ hp)
  · exact h (e ▸ hq)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
def prior0 : List Shape := []
def next0 : List Shape := [{0,3,13,15,20},{3,8,13,15,20}]
private theorem table0 : (follow prior0 3 20).all (fun L => decide (L∈next0)) = true := by decide +kernel
def prior1 : List Shape := [{0,3,13,15,20}]
def next1 : List Shape := [{0,2,7,8,11},{0,8,11,12,19}]
private theorem table1 : (follow prior1 0 11).all (fun L => decide (L∈next1)) = true := by decide +kernel
def prior2 : List Shape := [{0,3,13,15,20},{0,2,7,8,11}]
def next2 : List Shape := []
private theorem table2 : (follow prior2 4 8).all (fun L => decide (L∈next2)) = true := by decide +kernel
def prior3 : List Shape := [{0,3,13,15,20},{0,8,11,12,19}]
def next3 : List Shape := []
private theorem table3 : (follow prior3 0 10).all (fun L => decide (L∈next3)) = true := by decide +kernel
def prior4 : List Shape := [{3,8,13,15,20}]
def next4 : List Shape := []
private theorem table4 : (follow prior4 0 13).all (fun L => decide (L∈next4)) = true := by decide +kernel
private theorem bad4 {F : Finset Shape} (P : Plane F) (leg : ∀ L∈F,Legal L) (k : ∀ B∈prior4,B∈F) : False := by
  obtain ⟨L,hL,mem⟩ := query P leg prior4 k 0 13 (by decide) (by decide +kernel)
  have h : L∈next4 := of_decide_eq_true (List.all_eq_true.mp table4 L mem)
  exact List.not_mem_nil h
private theorem bad3 {F : Finset Shape} (P : Plane F) (leg : ∀ L∈F,Legal L) (k : ∀ B∈prior3,B∈F) : False := by
  obtain ⟨L,hL,mem⟩ := query P leg prior3 k 0 10 (by decide) (by decide +kernel)
  have h : L∈next3 := of_decide_eq_true (List.all_eq_true.mp table3 L mem)
  exact List.not_mem_nil h
private theorem bad2 {F : Finset Shape} (P : Plane F) (leg : ∀ L∈F,Legal L) (k : ∀ B∈prior2,B∈F) : False := by
  obtain ⟨L,hL,mem⟩ := query P leg prior2 k 4 8 (by decide) (by decide +kernel)
  have h : L∈next2 := of_decide_eq_true (List.all_eq_true.mp table2 L mem)
  exact List.not_mem_nil h
private theorem bad1 {F : Finset Shape} (P : Plane F) (leg : ∀ L∈F,Legal L) (k : ∀ B∈prior1,B∈F) : False := by
  obtain ⟨L,hL,mem⟩ := query P leg prior1 k 0 11 (by decide) (by decide +kernel)
  have h : L∈next1 := of_decide_eq_true (List.all_eq_true.mp table1 L mem)
  simp only [next1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h
  · subst L; apply bad2 P leg; intro B hB
    change B ∈ prior1 ++ [_] at hB
    rcases List.mem_append.mp hB with a | a
    · exact k B a
    · simpa only [List.mem_singleton] at a; exact a.symm ▸ hL
  · subst L; apply bad3 P leg; intro B hB
    change B ∈ prior1 ++ [_] at hB
    rcases List.mem_append.mp hB with a | a
    · exact k B a
    · simpa only [List.mem_singleton] at a; exact a.symm ▸ hL
private theorem bad0 {F : Finset Shape} (P : Plane F) (leg : ∀ L∈F,Legal L) (k : ∀ B∈prior0,B∈F) : False := by
  obtain ⟨L,hL,mem⟩ := query P leg prior0 k 3 20 (by decide) (by decide +kernel)
  have h : L∈next0 := of_decide_eq_true (List.all_eq_true.mp table0 L mem)
  simp only [next0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h
  · subst L; apply bad1 P leg; intro B hB
    change B ∈ prior0 ++ [_] at hB
    rcases List.mem_append.mp hB with a | a
    · exact k B a
    · simpa only [List.mem_singleton] at a; exact a.symm ▸ hL
  · subst L; apply bad4 P leg; intro B hB
    change B ∈ prior0 ++ [_] at hB
    rcases List.mem_append.mp hB with a | a
    · exact k B a
    · simpa only [List.mem_singleton] at a; exact a.symm ▸ hL
theorem impossible {F : Finset Shape} (P : Plane F) : ¬ (∀ L∈F,Legal L) := by
  intro h
  exact bad0 P h (by simp [prior0])
end SteinerBank
