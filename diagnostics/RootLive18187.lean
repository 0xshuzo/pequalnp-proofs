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
namespace PEqualNP.Outside.L_meta_18187.Window
open Flow Paid17719
def wd (ds : List Nat) : Nat := ds.foldl (fun x y => (x <<< 60) ||| y) 0
def raws : List Nat := [(wd [43690,768614336404564650,768614336404564650,768614336404564650,768614336404564650]),(wd [52428,922337203685477580,922337203685477580,922337203685477580,922337203685477580]),(wd [61680,1085102592571150095,67818912035696880,1085102592571150095,67818912035696880]),(wd [65280,1148435428713435120,71777214294589695,4486075893411855,1081144290312257280]),(wd [65535,17591917613055,1080865010063769855,1148417973697904655,1152640033925038080]),(wd [65535,1152903912420806655,1152920405095219455,1152921435887370255,1152921500311879680]),(wd [65535,1152921504606842880,255,1152921504606846960,0]),(wd [65535,1152921504606846975,1152921504606846720,0,0])]
def goal : Nat := (wd [65534,1152903912152363007,1080858412725545727,1148417836258951119,1080576916272840704])
def full : Nat := (wd [65535,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975])
def positive : List Nat := [17,18,33,36,66,68,72,129,136]
def negative : List Nat := [15,28,42,56,65,134,148,162,240]
def edgeProbes : List (Nat × Nat × Nat) := [(17,1,16),(18,2,16),(33,1,32),(36,4,32),(66,2,64),(68,4,64),(72,8,64),(129,1,128),(136,8,128)]

def collision (a b : Nat) := edgeProbes.any fun (e,u,v) =>
  a.testBit e && b.testBit e && ((!a.testBit u && !b.testBit u) || (!a.testBit v && !b.testBit v))
def produce (d a b : Nat) := if d=0 then a &&& b else a ||| b
def execute (start : List Nat) (cs : List Nat) := cs.foldl (fun B c =>
  B ++ [produce (c/1024) (B.getD (c%32) 0) (B.getD (c/32%32) 0)]) start
def supply : List Nat → Nat → List Nat
  | [],_ => []
  | w::ws,m => if m%2=1 then w::supply ws (m/2) else supply ws (m/2)
def conj (d : Bool) (a b : Nat) := if d then a &&& b else a ||| b
def fire (d : Bool) (a b : Nat) := d && collision a b
theorem commute (d : Bool) (a b : Nat) : conj d a b=conj d b a := by cases d <;> simp [conj,Nat.and_comm,Nat.or_comm]
theorem event_swap (d : Bool) (a b : Nat) : fire d a b=fire d b a := by
  unfold fire collision
  congr 1
  apply congrArg (List.any edgeProbes)
  funext t
  rcases t with ⟨e,u,v⟩
  simp only [Bool.and_comm,Bool.and_left_comm,Bool.and_assoc]
theorem no_zero {g k seen s} (h : Uses conj fire g seen k s) (ng : g≠0) : 0∉s := by
  induction h with
  | done => simpa [eq_comm] using ng
  | @gate seen k a b r d fresh tail ih =>
    intro hm
    rcases Finset.mem_insert.mp hm with za|hm
    · subst a; cases d <;> simp [conj] at fresh
    rcases Finset.mem_insert.mp hm with zb|hm
    · subst b; cases d <;> simp [conj] at fresh
    · exact ih (Finset.mem_insert_of_mem hm)

theorem sep_gate (p n : Nat) {d : Bool} {a b : Nat}
    (h : (conj d a b).testBit p=true ∧ (conj d a b).testBit n=false) :
    (a.testBit p=true ∧ a.testBit n=false) ∨ (b.testBit p=true ∧ b.testBit n=false) := by
  cases d <;> cases ap : a.testBit p <;> cases an : a.testBit n <;>
    cases bp : b.testBit p <;> cases bn : b.testBit n <;> simp_all [conj]
theorem sep_necessary {g seen k s} (h : Uses conj fire g seen k s) (p n : Nat)
    (hp : g.testBit p=true) (hn : g.testBit n=false) :
    ∃ a∈s, a.testBit p=true ∧ a.testBit n=false := by
  induction h with
  | done => exact ⟨g,by simp,hp,hn⟩
  | @gate seen k a b r d fresh tail ih =>
    obtain ⟨z,hz,sep⟩ := ih
    rcases Finset.mem_insert.mp hz with rfl|already
    · rcases sep_gate p n sep with A|B
      · exact ⟨a,by simp,A⟩
      · exact ⟨b,by simp,B⟩
    · exact ⟨z,by simp [already],sep⟩

def sep (ws : List Nat) := positive.all (fun p => negative.all (fun n =>
    ws.any (fun w => w.testBit p && !w.testBit n)))
theorem goal_polarity : (∀ p∈positive,goal.testBit p=true) ∧ (∀ n∈negative,goal.testBit n=false) := by decide
theorem cover {seen k ws} (h : Uses conj fire goal seen k (List.toFinset ws)) : sep ws=true := by
  apply List.all_eq_true.mpr
  intro p hp
  apply List.all_eq_true.mpr
  intro n hn
  obtain ⟨a,ha,yes,no⟩ := sep_necessary h p n (goal_polarity.1 p hp) (goal_polarity.2 n hn)
  exact List.any_eq_true.mpr ⟨a,List.mem_toFinset.mp ha,by simp [yes,no]⟩
set_option maxRecDepth 8192 in
theorem root_unique : ∀ ws∈raws.sublists, sep ws=true → ws=raws := by decide +kernel
theorem root_live {k} (h : Seen conj fire goal false k {v | v=0 ∨ v∈raws})
    (minimal : ∀ n<k, ¬ Reach conj goal n {v | v=0 ∨ v∈raws}) : Uses conj fire goal false k raws.toFinset := by
  rcases Flow.extract h with ⟨n,small,bad⟩ | ⟨s,sub,live⟩
  · exact False.elim (minimal n small bad)
  have nz := no_zero live (by decide)
  let ws := raws.filter (fun w => decide (w∈s))
  have eq : ws.toFinset=s := by
    ext v
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    constructor
    · exact And.right
    · intro hv
      rcases sub _ hv with z|old
      · subst v; exact False.elim (nz hv)
      · exact ⟨old,hv⟩
  have live' : Uses conj fire goal false k ws.toFinset := eq.symm ▸ live
  have allw := root_unique ws (List.mem_sublists.mpr List.filter_sublist) (cover live')
  exact allw ▸ live'
end PEqualNP.Outside.L_meta_18187.Window
