import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18187
namespace Paid17719

inductive Reach {α : Type} (op : Bool → α → α → α) (goal : α) : Nat → Set α → Prop
  | out {k S} (h : goal ∈ S) : Reach op goal k S
  | gate {k S a b} (d : Bool) (ha : a ∈ S) (hb : b ∈ S)
      (h : Reach op goal k (insert (op d a b) S)) : Reach op goal (k+1) S

end Paid17719
end PEqualNP.Outside.L_meta_18187
namespace PEqualNP.Outside.L_meta_18187.Flow
open Paid17719

variable {α : Type} [DecidableEq α]
variable (op : Bool → α → α → α) (fire : Bool → α → α → Bool) (g : α)

inductive Seen : Bool → Nat → Set α → Prop
  | done {k S} : g∈S → Seen true k S
  | gate {seen k S a b} (d : Bool) : a∈S → b∈S →
      Seen (seen || fire d a b) k (insert (op d a b) S) → Seen seen (k+1) S

inductive Uses : Bool → Nat → Finset α → Prop
  | done : Uses true 0 {g}
  | gate {seen k a b r} (d : Bool) (hn : op d a b ∉ insert a (insert b r)) :
      Uses (seen || fire d a b) k (insert (op d a b) r) →
      Uses seen (k+1) (insert a (insert b r))

variable {op fire g}

theorem unroll {seen k s} (h : Uses op fire g seen k s) {S : Set α} (hs : ∀ x∈s, x∈S) :
    Reach op g k S := by
  induction h generalizing S with
  | done => exact .out (hs g (by simp))
  | @gate seen k a b r d hn tail ih =>
    refine .gate d (hs a (by simp)) (hs b (by simp)) (ih ?_)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|old
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hs _ (by simp [old]))

theorem cardinal {seen k s} (h : Uses op fire g seen k s) : s.card≤k+1 := by
  induction h with
  | done => simp
  | @gate seen k a b r d hn tail ih =>
    have hn' : op d a b ∉ r := fun h => hn (by simp [h])
    rw [Finset.card_insert_of_notMem hn'] at ih
    have h1 := Finset.card_insert_le a (insert b r)
    have h2 := Finset.card_insert_le b r
    omega

theorem extract {seen k S} (h : Seen op fire g seen k S) :
    (∃ u<k, Reach op g u S) ∨ (∃ s : Finset α, (∀ x∈s, x∈S) ∧ Uses op fire g seen k s) := by
  classical
  induction h with
  | @done k S hg =>
    cases k with
    | zero => exact Or.inr ⟨{g},by simpa,.done⟩
    | succ k => exact Or.inl ⟨0,by omega,.out hg⟩
  | @gate seen k S a b d ha hb tail ih =>
    rcases ih with ⟨u,hu,run⟩|⟨t,ht,cont⟩
    · exact Or.inl ⟨u+1,by omega,.gate d ha hb run⟩
    · by_cases sub : ∀ x∈t, x∈S
      · exact Or.inl ⟨k,by omega,unroll cont sub⟩
      · let z := op d a b
        have hz : z∈t := by
          by_contra miss
          apply sub
          intro x hx
          rcases Set.mem_insert_iff.mp (ht x hx) with eq | old
          · change x=z at eq
            exact False.elim (miss (eq ▸ hx))
          · exact old
        have hout : z∉S := by
          intro x
          apply sub
          intro w hw
          exact (Set.mem_insert_iff.mp (ht _ hw)).elim (fun e => e.symm ▸ x) id
        let r := t.erase z
        have hr : ∀ x∈r, x∈S := by
          intro x hx
          obtain ⟨neq,hm⟩ := Finset.mem_erase.mp hx
          exact (Set.mem_insert_iff.mp (ht _ hm)).resolve_left neq
        have source : ∀ x∈insert a (insert b r), x∈S := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl|hx
          · exact ha
          rcases Finset.mem_insert.mp hx with rfl|hx
          · exact hb
          · exact hr _ hx
        refine Or.inr ⟨_, source,Uses.gate d (fun h => hout (source _ h)) ?_⟩
        change Uses op fire g (seen || fire d a b) k (insert z (t.erase z))
        rw [Finset.insert_erase hz]
        exact cont

end PEqualNP.Outside.L_meta_18187.Flow
namespace PEqualNP.Outside.L_meta_18187.Prefix
open Flow Paid17719
def produce (d a b : Nat) := if d=0 then a &&& b else a ||| b
def execute (start : List Nat) (cs : List Nat) := cs.foldl (fun B c =>
  B ++ [produce (c/1024) (B.getD (c%32) 0) (B.getD (c/32%32) 0)]) start
def supply : List Nat → Nat → List Nat
  | [],_ => []
  | w::ws,m => if m%2=1 then w::supply ws (m/2) else supply ws (m/2)

def conj (d : Bool) (a b : Nat) := if d then a &&& b else a ||| b
def stock (full : Nat) (bank : List Nat) : Set Nat := {w|w=0 ∨ w=full ∨ w∈bank}
theorem get_stock (full : Nat) (ws : List Nat) (j : Nat) : ws.getD j 0∈stock full ws := by
  by_cases hi : j<ws.length
  · exact Or.inr (Or.inr (by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] using List.getElem_mem hi))
  · exact Or.inl (List.getD_eq_default _ _ (by omega))
theorem stock_step (f : Nat) (w : List Nat) (z : Nat) : stock f (w++[z])=insert z (stock f w) := by
  ext x
  simp [stock]
  tauto
theorem produce_conj (d a b : Nat) : produce d a b=conj (decide (d=0)) a b := by
  by_cases e : d=0 <;> simp [produce,conj,e]
theorem prepend (full : Nat) {g} (codes : List Nat) (ws : List Nat) {k}
    (tail : Reach conj g k (stock full (execute ws codes))) :
    Reach conj g (codes.length+k) (stock full ws) := by
  induction codes generalizing ws with
  | nil => simpa [execute] using tail
  | cons c cs ih =>
    let a := ws.getD (c%32) 0
    let b := ws.getD (c/32%32) 0
    let z := produce (c/1024) a b
    have rr := ih (ws++[z]) tail
    rw [stock_step] at rr
    have zz : z=conj (decide (c/1024=0)) a b := produce_conj _ _ _
    rw [zz] at rr
    have more := Reach.gate (decide (c/1024=0)) (get_stock full ws (c%32)) (get_stock full ws (c/32%32)) rr
    simpa only [List.length_cons,Nat.succ_add] using more
theorem supplied_mem {ws : List Nat} {m x : Nat} (hx : x∈supply ws m) : x∈ws := by
  induction ws generalizing m with
  | nil => simp [supply] at hx
  | cons a tail ih =>
    by_cases e : m%2=1
    · simp only [supply,e,if_true,List.mem_cons] at hx
      exact hx.imp_right (fun h => List.mem_cons_of_mem a (ih h)) |> fun h => h.elim (fun eq => List.mem_cons.mpr (Or.inl eq)) id
    · exact List.mem_cons_of_mem _ (ih (by simpa [supply,e] using hx))

theorem old {full g budget n k : Nat} {code raws child : List Nat}
    (floor : ∀ u, Reach conj g u (stock full raws) → budget≤u)
    (len : n+code.length=budget) (left : k+1=n) {seen fire}
    (h : Uses conj fire g seen k child.toFinset)
    (all : ∀ v∈child, v∈stock full (execute raws code)) : False := by
  have rr := unroll h (S:=stock full (execute raws code)) (fun v hv => all _ (List.mem_toFinset.mp hv))
  have result := floor _ (prepend full code raws rr)
  omega

theorem get_map (img : Nat → Nat) (zero : img 0=0) (ws : List Nat) (i : Nat) :
    (ws.map img).getD i 0=img (ws.getD i 0) := by
  induction ws generalizing i with
  | nil => simp [zero]
  | cons x xs ih => cases i <;> simp [ih,zero]

theorem exec_map (img : Nat → Nat) (zero : img 0=0)
    (comm : ∀ d a b, img (produce d a b)=produce d (img a) (img b)) (cs xs : List Nat) :
    (execute xs cs).map img=execute (xs.map img) cs := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih =>
    change (execute (xs++[_]) cs).map img=execute ((xs.map img)++[_]) cs
    rw [ih]
    simp only [List.map_append,List.map_cons,List.map_nil,comm,get_map img zero]
theorem supply_map (img : Nat → Nat) (ws : List Nat) (m : Nat) :
    (supply ws m).map img=supply (ws.map img) m := by
  induction ws generalizing m with
  | nil => rfl
  | cons x xs ih => by_cases e : m%2=1 <;> simp [supply,e,ih]

theorem uses_map {α β : Type} [DecidableEq α] [DecidableEq β]
    {op : Bool → α → α → α} {mix : Bool → β → β → β}
    {fa : Bool → α → α → Bool} {fb : Bool → β → β → Bool}
    {g s k seen} (img : α → β) (inj : Function.Injective img)
    (opmap : ∀ d a b, img (op d a b)=mix d (img a) (img b))
    (event : ∀ d a b, fa d a b=fb d (img a) (img b))
    (h : Uses op fa g seen k s) : Uses mix fb (img g) seen k (s.image img) := by
  induction h with
  | done => simpa only [Finset.image_singleton] using (Uses.done (op:=mix) (fire:=fb) (g:=img g))
  | @gate v k a b r d fresh tail ih =>
    simp only [Finset.image_insert] at ih ⊢
    apply Uses.gate d
    · rw [← opmap]
      intro m
      rcases Finset.mem_insert.mp m with eq|m
      · exact fresh (Finset.mem_insert.mpr (Or.inl (inj eq)))
      rcases Finset.mem_insert.mp m with eq|m
      · exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (inj eq))))
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp m
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (inj eq ▸ hx)))
    · simpa only [opmap,event] using ih
end PEqualNP.Outside.L_meta_18187.Prefix
