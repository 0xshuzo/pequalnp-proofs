import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9246.Hybrid

abbrev V := Fin 5 × Fin 4
abbrev L := Literal V
abbrev C := Clause V
abbrev Val := V → Option Bool
def Holds (s : Val) (l : L) := s l.1 = some l.2
def Safe (s : Val) (c : C) : Prop :=
  (∃ l ∈ c, Holds s l) ∨
  ∃ a ∈ c, ∃ b ∈ c, a ≠ b ∧ s a.1 = none ∧ s b.1 = none
def Single (s : Val) (c : C) : Prop :=
  ∃ a ∈ c, s a.1 = none ∧ ∀ b ∈ c, b ≠ a → Holds s (negLit b)
def Ext (s t : Val) := ∀ v b, s v = some b → t v = some b
def BaseSafe (s : Val) := ∀ c ∈ PHP 5 4, Safe s c

theorem clash_holds {s : Val} {l : L} (a : Holds s l) (b : Holds s (negLit l)) : False := by
  simp only [Holds,negLit] at a b
  cases l.2 <;> simp_all

theorem unknown_of_neither {s : Val} {l : L} (a : ¬ Holds s l) (b : ¬ Holds s (negLit l)) :
    s l.1 = none := by
  simp only [Holds,negLit] at a b
  cases e : s l.1 with
  | none => rfl
  | some v => cases v <;> cases l.2 <;> simp_all

theorem safe_forces {s : Val} {G : Set C} {A : Set L}
    (gs : ∀ c ∈ G, Safe s c) (hs : ∀ l ∈ A, Holds s l) {l : L} (h : UPForces G A l) : Holds s l := by
  induction h with
  | hyp a => exact hs _ a
  | @unit d l hd hl others ih =>
    rcases gs d hd with ⟨v,hv,yes⟩ | ⟨a,ha,b,hb,ne,ua,ub⟩
    · by_cases eq : v = l
      · exact eq ▸ yes
      · exact (clash_holds yes (ih v hv eq)).elim
    · by_cases eq : a = l
      · have hit := ih b hb (by simpa [← eq] using Ne.symm ne)
        simp [Holds,negLit,ub] at hit
      · have hit := ih a ha eq
        simp [Holds,negLit,ua] at hit

theorem rup_not_dead {s : Val} {G : Set C} (gs : ∀ c ∈ G, Safe s c) {c : C} (r : IsRUP G c) :
    ¬ (∀ l ∈ c, Holds s (negLit l)) := by
  intro dead
  obtain ⟨d,hd,forces⟩ := r
  have prem : ∀ l ∈ negLit '' (↑c : Set L), Holds s l := by
    rintro l ⟨v,hv,rfl⟩
    exact dead v hv
  rcases gs d hd with ⟨v,hv,yes⟩ | ⟨v,hv,_,_,_,uv,_⟩
  · exact clash_holds yes (safe_forces gs prem (forces v hv))
  · have hit := safe_forces gs prem (forces v hv)
    simp [Holds,negLit,uv] at hit


def make (i : Nat) : L :=
  ((Fin.ofNat 5 (i / 2 / 4), Fin.ofNat 4 (i / 2)), decide (i % 2 = 0))

def clause (is : List Nat) : C := (is.map make).toFinset
abbrev Word := Nat × Nat

def board (w : Word) (z : V) : Option Bool :=
  if w.1.testBit (4*z.1.val + z.2.val) then some true else
  if w.2.testBit (4*z.1.val + z.2.val) then some false else none

def raw (s : Val) : Prop :=
  (∀ p : Fin 5, Safe s (Finset.univ.image (fun h : Fin 4 => ((p,h),true)))) ∧
  ∀ (p q : Fin 5) (h : Fin 4), p ≠ q → Safe s {((p,h),false),((q,h),false)}

instance (s : Val) (l : L) : Decidable (Holds s l) := by unfold Holds; infer_instance
instance (s : Val) (c : C) : Decidable (Safe s c) := by unfold Safe; infer_instance
instance (s : Val) : Decidable (raw s) := by unfold raw; infer_instance

theorem rawSound {s : Val} (hs : raw s) : BaseSafe s := by
  intro c hc
  rcases hc with ⟨p,rfl⟩ | ⟨p,q,h,ne,rfl⟩
  · exact hs.1 p
  · exact hs.2 p q h ne

def Ready (ds : List C) (b : C × Word) : Prop :=
  raw (board b.2) ∧ (∀ d ∈ ds, Safe (board b.2) d) ∧
    ∀ l ∈ b.1, Holds (board b.2) (negLit l)

instance (ds : List C) (b : C × Word) : Decidable (Ready ds b) := by
  unfold Ready; infer_instance

def Accept (menu ds : List C) (k : C) (ws : List (C × Word)) : Prop :=
  (∅ : C) ∉ ds ∧ (∀ b ∈ ws, Ready ds b) ∧
    ∀ c ∈ menu, c = k ∨ c ∈ ds ∨ c ∈ ws.map Prod.fst

def tiny (v : Val) (ls : List L) :=
  ls.any (fun l => v l.1 == some l.2) ||
  ls.any (fun a => ls.any (fun b => a != b && (v a.1).isNone && (v b.1).isNone))
theorem tinySound {v : Val} {ls : List L} (ok : tiny v ls=true) : Safe v ls.toFinset := by
  rcases Bool.or_eq_true_iff.mp ok with yes|wide
  · obtain ⟨l,m,t⟩ := List.any_eq_true.mp yes
    exact Or.inl ⟨l,List.mem_toFinset.mpr m,beq_iff_eq.mp t⟩
  · obtain ⟨a,ma,rest⟩ := List.any_eq_true.mp wide
    obtain ⟨b,mb,info⟩ := List.any_eq_true.mp rest
    have facts : a≠b ∧ v a.1=none ∧ v b.1=none := by
      simpa [Bool.and_eq_true,and_assoc] using info
    exact Or.inr ⟨a,List.mem_toFinset.mpr ma,b,List.mem_toFinset.mpr mb,facts⟩
def rawRow (p : Fin 5) : List L := (List.finRange 4).map (fun h => ((p,h),true))
def rawTest (v : Val) := (List.finRange 5).all (fun p => tiny v (rawRow p)) &&
  (List.finRange 5).all (fun p => (List.finRange 5).all (fun q => (List.finRange 4).all (fun h =>
    p == q || tiny v [((p,h),false),((q,h),false)])))
theorem tinyRawSound {v : Val} (test : rawTest v=true) : BaseSafe v := by
  have all := Bool.and_eq_true_iff.mp test
  rintro d (⟨p,rfl⟩|⟨p,q,h,ne,rfl⟩)
  · have eq : (rawRow p).toFinset=Finset.univ.image (fun h : Fin 4 => ((p,h),true)) := by ext l; simp [rawRow]
    rw [← eq]
    exact tinySound (List.all_eq_true.mp all.1 p (by simp))
  · have a := List.all_eq_true.mp all.2 p (by simp)
    have b := List.all_eq_true.mp a q (by simp)
    have c := List.all_eq_true.mp b h (by simp)
    have hit := (Bool.or_eq_true_iff.mp c).resolve_left (fun eq => ne (beq_iff_eq.mp eq))
    simpa using tinySound hit

theorem rawFromBase {s : Val} (hs : BaseSafe s) : raw s :=
  ⟨fun p => hs _ (Or.inl ⟨p,rfl⟩),
   fun p q h ne => hs _ (Or.inr ⟨p,q,h,ne,rfl⟩)⟩

def readyTest (ds : List C) (b : C × Word) : Bool :=
  rawTest (board b.2) && (ds.all (fun d => decide (Safe (board b.2) d)) &&
    decide (∀ l ∈ b.1, Holds (board b.2) (negLit l)))

theorem readyTest_sound {ds : List C} {b : C × Word} (h : readyTest ds b = true) : Ready ds b := by
  obtain ⟨r,h'⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨d,l⟩ := Bool.and_eq_true_iff.mp h'
  exact ⟨rawFromBase (tinyRawSound r),fun c hc => of_decide_eq_true (List.all_eq_true.mp d c hc),
    of_decide_eq_true l⟩

def check (menu ds : List C) (k : C) (ws : List (C × Word)) : Bool :=
  decide ((∅ : C) ∉ ds) &&
    (ws.all (readyTest ds) &&
     menu.all (fun c => decide (c = k ∨ c ∈ ds ∨ c ∈ ws.map Prod.fst)))

theorem check_sound {menu ds : List C} {k : C} {ws : List (C × Word)}
    (h : check menu ds k ws = true) : Accept menu ds k ws := by
  obtain ⟨e,rest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨w,m⟩ := Bool.and_eq_true_iff.mp rest
  refine ⟨of_decide_eq_true e,?_,?_⟩
  · intro b hb
    exact readyTest_sound (List.all_eq_true.mp w b hb)
  · intro c hc
    exact of_decide_eq_true (List.all_eq_true.mp m c hc)

theorem required {menu ds : List C} {k : C} {ws : List (C × Word)}
    (ok : Accept menu ds k ws) {ρ : List C} (run : IsRUPRun (PHP 5 4) ρ)
    (allowed : ∀ c ∈ ρ, c ∈ menu) (empty : (∅ : C) ∈ ρ) : k ∈ ρ := by
  by_contra absent
  have preserve : ∀ {xs : List C}, IsRUPRun (PHP 5 4) xs →
      (∀ c ∈ xs, c ∈ menu) → k ∉ xs → ∀ c ∈ xs, c ∈ ds := by
    intro xs hx
    induction hx with
    | nil => simp
    | @learn prev c older paid ih =>
      intro menuok miss d hd
      have sub : ∀ x ∈ prev, x ∈ ds := ih
        (fun x hx => menuok x (List.mem_cons_of_mem _ hx))
        (fun hk => miss (List.mem_cons_of_mem _ hk))
      rcases List.mem_cons.mp hd with hdc | earlier
      · subst d
        by_contra outside
        have ne : c ≠ k := fun h => miss (List.mem_cons.mpr (Or.inl h.symm))
        have member := ((ok.2.2 c (menuok c (by simp))).resolve_left ne).resolve_left outside
        obtain ⟨b,hb,eq⟩ := List.mem_map.mp member
        have facts := ok.2.1 b hb
        have safeDB : ∀ v ∈ PHP 5 4 ∪ {u | u ∈ prev}, Safe (board b.2) v := by
          intro v hv
          rcases hv with a|a
          · exact rawSound facts.1 _ a
          · exact facts.2.1 _ (sub _ a)
        exact rup_not_dead safeDB paid (eq ▸ facts.2.2)
      · exact sub _ earlier
  exact ok.1 (preserve run allowed absent ∅ empty)

def entry : Nat → C
  | 0 => clause []
  | 1 => clause [0,2,18,39]
  | 2 => clause [8,12,14,28,30]
  | 3 => clause [12,14,28,30]
  | 4 => clause [12,14,17]
  | 5 => clause [10,24,26,21]
  | 6 => clause [20,22,24,28,30]
  | 7 => clause [22,30,13]
  | 8 => clause [7]
  | 9 => clause [20,28,15]
  | 10 => clause [5]
  | 11 => clause [39]
  | 12 => clause [37]
  | 13 => clause [1]
  | 14 => clause [10,1,21]
  | 15 => clause [1,27]
  | 16 => clause [1,35]
  | 17 => clause [28,1]
  | 18 => clause [8,3,21]
  | 19 => clause [3,25]
  | 20 => clause [3,33]
  | 21 => clause [28,3]
  | 22 => clause [3]
  | 23 => clause [8,5,19]
  | 24 => clause [5,25]
  | 25 => clause [5,33]
  | 26 => clause [26,5]
  | 27 => clause [8,7,19]
  | 28 => clause [7,25]
  | 29 => clause [7,33]
  | 30 => clause [26,7]
  | _ => ∅

def menu : List C := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,23,24,26,27,29,30].map entry

def live : Nat → List C
  | 1 => [5,14,15,20,23,24,27,29,2].map entry
  | 2 => [1,4,5,6,7,9,14,15,20,23,24,26,27,29,10].map entry
  | 3 => [1,2,4,5,6,7,9,14,15,20,23,24,26,27,29,10].map entry
  | 4 => [1,2,3,5,6,7,9,14,15,20,23,24,27,29,30,8].map entry
  | 5 => [1,2,3,4,6,7,8,9,10,11,12,14,15,17,19,23,24,26,27,29,30,13].map entry
  | 6 => [1,2,3,4,5,14,15,20,23,24,26,27,29,10].map entry
  | 7 => [1,2,3,4,5,6,9,10,12,14,15,17,19,20,23,24,26,27,29].map entry
  | 8 => [1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,19,20,23,24,26,27,29,30].map entry
  | 9 => [1,2,3,4,5,6,7,8,11,14,15,19,20,23,24,26,27,29,30,10].map entry
  | 10 => [1,2,3,4,5,6,7,8,9,11,12,13,14,15,17,19,20,23,24,26,27,29,30].map entry
  | 11 => [1,2,3,4,5,6,7,8,9,10,12,14,15,17,19,20,23,24,26,27,29,30].map entry
  | 12 => [1,2,3,4,5,6,7,8,9,10,11,14,15,19,20,23,24,26,27,29,30].map entry
  | 13 => [1,2,3,4,5,6,7,8,9,10,11,12,14,15,17,19,20,23,24,26,27,29,30].map entry
  | _ => []

def boards : Nat → List (C × Word)
  | 1 => [(entry 0,(0,0)),(entry 3,(8208,250851)),(entry 4,(288,209619)),(entry 6,(8448,253491)),(entry 7,(64,314372)),(entry 8,(8,624768)),(entry 9,(128,576520)),(entry 10,(4,283712)),(entry 11,(524288,34952)),(entry 12,(262144,17476)),(entry 13,(1,78096)),(entry 17,(32769,620952)),(entry 19,(4098,205621)),(entry 26,(32772,818376)),(entry 30,(8,632960))]
  | 2 => [(entry 0,(0,4)),(entry 3,(0,49604)),(entry 8,(8,625092)),(entry 11,(524288,35276)),(entry 12,(262144,17860)),(entry 13,(1,78100)),(entry 17,(32769,620956)),(entry 19,(4098,205621)),(entry 30,(8,633284))]
  | 3 => [(entry 0,(0,4)),(entry 8,(8,625092)),(entry 11,(524288,35276)),(entry 12,(262144,17860)),(entry 13,(1,78100)),(entry 17,(32769,620956)),(entry 19,(4098,205621)),(entry 30,(8,633284))]
  | 4 => [(entry 0,(0,8)),(entry 10,(32772,810184)),(entry 11,(540672,298188)),(entry 12,(294912,543948)),(entry 13,(1,78104)),(entry 17,(32769,620952)),(entry 19,(4098,205629)),(entry 26,(32772,818376))]
  | 5 => [(entry 0,(65538,930621)),(entry 20,(65538,930621))]
  | 6 => [(entry 0,(0,4)),(entry 7,(64,314372)),(entry 8,(8,624772)),(entry 9,(128,576524)),(entry 11,(524288,34956)),(entry 12,(262144,17476)),(entry 13,(1,78100)),(entry 17,(32769,620956)),(entry 19,(4098,205621)),(entry 30,(8,632964))]
  | 7 => [(entry 0,(0,262148)),(entry 8,(131080,895654)),(entry 11,(524288,297100)),(entry 13,(16385,341332)),(entry 30,(131080,895654))]
  | 8 => [(entry 0,(0,786437))]
  | 9 => [(entry 0,(0,524300)),(entry 12,(262144,541772)),(entry 13,(1,602396)),(entry 17,(32769,620956))]
  | 10 => [(entry 0,(0,786441))]
  | 11 => [(entry 0,(0,262156)),(entry 13,(16385,341340))]
  | 12 => [(entry 0,(0,524300)),(entry 13,(1,602396)),(entry 17,(32769,620956))]
  | 13 => [(entry 0,(0,786444))]
  | _ => []

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem cut1 : Accept menu (live 1) (entry 1) (boards 1) := check_sound (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem cut2 : Accept menu (live 2) (entry 2) (boards 2) := check_sound (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem cut3 : Accept menu (live 3) (entry 3) (boards 3) := check_sound (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem cut4 : Accept menu (live 4) (entry 4) (boards 4) := check_sound (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem cut5 : Accept menu (live 5) (entry 5) (boards 5) := check_sound (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem cut6 : Accept menu (live 6) (entry 6) (boards 6) := check_sound (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem cut7 : Accept menu (live 7) (entry 7) (boards 7) := check_sound (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem cut8 : Accept menu (live 8) (entry 8) (boards 8) := check_sound (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem cut9 : Accept menu (live 9) (entry 9) (boards 9) := check_sound (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem cut10 : Accept menu (live 10) (entry 10) (boards 10) := check_sound (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem cut11 : Accept menu (live 11) (entry 11) (boards 11) := check_sound (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem cut12 : Accept menu (live 12) (entry 12) (boards 12) := check_sound (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem cut13 : Accept menu (live 13) (entry 13) (boards 13) := check_sound (by decide +kernel)

def ticket (i : Fin 13) : C := entry (i.val+1)
def tickets : Finset C := insert ∅ (Finset.univ.image ticket)

theorem cost {ρ : List C} (run : IsRUPRun (PHP 5 4) ρ)
    (allowed : ∀ c ∈ ρ, c ∈ menu) (empty : (∅ : C) ∈ ρ) : 14 ≤ ρ.length := by
  have hits (i : Fin 13) : ticket i ∈ ρ := by
    fin_cases i
    · exact required cut1 run allowed empty
    · exact required cut2 run allowed empty
    · exact required cut3 run allowed empty
    · exact required cut4 run allowed empty
    · exact required cut5 run allowed empty
    · exact required cut6 run allowed empty
    · exact required cut7 run allowed empty
    · exact required cut8 run allowed empty
    · exact required cut9 run allowed empty
    · exact required cut10 run allowed empty
    · exact required cut11 run allowed empty
    · exact required cut12 run allowed empty
    · exact required cut13 run allowed empty

  have sub : tickets ⊆ ρ.toFinset := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | h
    · exact List.mem_toFinset.mpr empty
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact List.mem_toFinset.mpr (hits i)
  have size : tickets.card = 14 := by decide
  calc
    14 = tickets.card := size.symm
    _ ≤ ρ.toFinset.card := Finset.card_le_card sub
    _ ≤ ρ.length := List.toFinset_card_le ρ
end PEqualNP.Outside.L_meta_9246.Hybrid
