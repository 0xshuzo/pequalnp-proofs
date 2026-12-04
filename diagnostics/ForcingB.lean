import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_3410_aux.Force
variable {E : Type} [DecidableEq E]

def ok (A : E → Prop) (C : E → E → Prop) (S : Finset E) :=
  (∀ e ∈ S, A e) ∧ (∀ e ∈ S, ∀ z ∈ S, e ≠ z → C e z)
def has (A : E → Prop) (C : E → E → Prop) (w : E → ℕ) (t h : ℕ) :=
  ∃ S : Finset E, ok A C S ∧ S.card=t ∧ h ≤ S.sum w
def rest (A : E → Prop) (C : E → E → Prop) (on off : Finset E) (e : E) :=
  A e ∧ e ∉ on ∧ e ∉ off ∧ ∀ z ∈ on, C e z

theorem residual (A : E → Prop) (C : E → E → Prop) (sym : ∀ a b, C a b → C b a)
    (w : E → ℕ) (t h : ℕ) (on off : Finset E) :
    (∃ S, ok A C S ∧ S.card=t ∧ h ≤ S.sum w ∧ on ⊆ S ∧ Disjoint S off) ↔
    ok A C on ∧ Disjoint on off ∧ on.card ≤ t ∧
      has (rest A C on off) C w (t-on.card) (h-on.sum w) := by
  classical
  constructor
  · rintro ⟨S,good,card,cost,sub,dis⟩
    let T := S \ on
    have d : Disjoint on T := Finset.disjoint_left.mpr fun e he ht => (Finset.mem_sdiff.mp ht).2 he
    have eq : on ∪ T = S := by
      ext e
      simp only [T,Finset.mem_union,Finset.mem_sdiff]
      constructor
      · intro v; exact v.elim (fun a => sub a) And.left
      · intro v; by_cases q : e ∈ on
        · exact Or.inl q
        · exact Or.inr ⟨v,q⟩
    have sc := congrArg Finset.card eq
    rw [Finset.card_union_of_disjoint d] at sc
    have sw := congrArg (fun M : Finset E => M.sum w) eq
    change (on ∪ T).sum w = S.sum w at sw
    rw [Finset.sum_union d] at sw
    change on.sum w + T.sum w = S.sum w at sw
    refine ⟨⟨fun e he => good.1 e (sub he),fun e he z hz ne => good.2 e (sub he) z (sub hz) ne⟩,
      Finset.disjoint_left.mpr (fun _ he hz => Finset.disjoint_left.mp dis (sub he) hz),by omega,T,?_,by omega,by omega⟩
    constructor
    · intro e he
      obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp he
      refine ⟨good.1 e hs,hn,fun hz => Finset.disjoint_left.mp dis hs hz,?_⟩
      intro z hz
      exact good.2 e hs z (sub hz) (fun ez => hn (ez ▸ hz))
    · intro e he z hz ne
      exact good.2 e (Finset.mem_sdiff.mp he).1 z (Finset.mem_sdiff.mp hz).1 ne
  · rintro ⟨fo,dis,le,T,gt,ct,wt⟩
    have d : Disjoint on T := Finset.disjoint_left.mpr fun e he ht => (gt.1 e ht).2.1 he
    refine ⟨on ∪ T,?_,?_,?_,Finset.subset_union_left,?_⟩
    · constructor
      · intro e he; rcases Finset.mem_union.mp he with q | q
        · exact fo.1 _ q
        · exact (gt.1 _ q).1
      · intro e he z hz ne
        rcases Finset.mem_union.mp he with p | p <;> rcases Finset.mem_union.mp hz with q | q
        · exact fo.2 _ p _ q ne
        · exact sym _ _ ((gt.1 _ q).2.2.2 _ p)
        · exact (gt.1 _ p).2.2.2 _ q
        · exact gt.2 _ p _ q ne
    · rw [Finset.card_union_of_disjoint d]; omega
    · rw [Finset.sum_union d]
      change h ≤ on.sum w + T.sum w
      omega
    · apply Finset.disjoint_left.mpr
      intro e he href
      rcases Finset.mem_union.mp he with p | p
      · exact Finset.disjoint_left.mp dis p href
      · exact (gt.1 _ p).2.2.1 href

def demands : List E → List Bool → Finset E × Finset E
  | e::es,b::bs =>
    let q := demands es bs
    if b then (insert e q.1,q.2) else (q.1,insert e q.2)
  | _,_ => (∅,∅)

theorem prefixDemand (es : List E) (p : List Bool) (S : Finset E) :
    (∃ q, es.map (fun e => decide (e∈S)) = p++q) ↔
    p.length ≤ es.length ∧ (demands es p).1 ⊆ S ∧ Disjoint S (demands es p).2 := by
  classical
  induction es generalizing p with
  | nil => cases p <;> simp [demands]
  | cons e es ih =>
    cases p with
    | nil => simp [demands]
    | cons b bs =>
      cases b
      · simp only [List.map_cons,List.cons_append,List.cons.injEq,decide_eq_false_iff_not,
          exists_and_left,List.length_cons,Nat.succ_le_succ_iff,demands,Bool.false_eq_true,if_false]
        rw [ih]
        simp only [Finset.disjoint_insert_right]
        tauto
      · simp only [List.map_cons,List.cons_append,List.cons.injEq,decide_eq_true_eq,
          exists_and_left,List.length_cons,Nat.succ_le_succ_iff,demands,if_true]
        rw [ih]
        simp only [Finset.insert_subset_iff]
        tauto

end PEqualNP.Outside.L_lib_3410_aux.Force
