import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9246.StableOrder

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

theorem single_of_not_safe {s : Val} {c : C} (ns : ¬ Safe s c) (nd : ¬ ∀ l ∈ c, Holds s (negLit l)) :
    Single s c := by
  classical
  push Not at nd
  obtain ⟨a,ha,hna⟩ := nd
  have noyes : ∀ l ∈ c, ¬ Holds s l := fun l hl yes => ns (Or.inl ⟨l,hl,yes⟩)
  have ua := unknown_of_neither (noyes a ha) hna
  refine ⟨a,ha,ua,?_⟩
  intro b hb ne
  by_contra nb
  exact ns (Or.inr ⟨a,ha,b,hb,Ne.symm ne,ua,unknown_of_neither (noyes b hb) nb⟩)

def Proper (c : C) : Prop := ∀ l∈c, negLit l∉c
def Dead (s : Val) (c : C) : Prop := ∀ l∈c, Holds s (negLit l)

theorem negneg (l : L) : negLit (negLit l)=l := by
  obtain ⟨v,b⟩ := l
  cases b <;> rfl

theorem capture {G : Set C} {c : C} (ok : Proper c) (bad : ¬ IsRUP G c) :
    ∃ s : Val, (∀ d∈G, Safe s d) ∧ Dead s c := by
  classical
  let A := negLit '' (↑c : Set L)
  let F := UPForces G A
  have fromAssum {l : L} (hl : F l) (hn : F (negLit l)) : l∈A := by
    cases hl with
    | hyp a => exact a
    | @unit d p hd hp other =>
      exfalso
      apply bad
      refine ⟨d,hd,?_⟩
      intro u hu
      by_cases e : u=l
      · subst u
        exact hn
      · exact other u hu e
  have noPair {l : L} (hl : F l) (hn : F (negLit l)) : False := by
    obtain ⟨a,ha,ra⟩ := fromAssum hl hn
    obtain ⟨b,hb,rb⟩ := fromAssum hn (by simpa only [negneg] using hl)
    have eq : b=l := by simpa only [negneg] using congrArg negLit rb
    exact ok a ha ((ra.trans eq.symm).symm ▸ hb)
  let s : Val := fun i => if F (i,true) then some true else if F (i,false) then some false else none
  have same (l : L) : Holds s l ↔ F l := by
    rcases l with ⟨v,b⟩
    have imp : F (v,true) → ¬ F (v,false) := fun x y => noPair x y
    cases b <;> by_cases ht : F (v,true) <;> by_cases hf : F (v,false) <;>
      simp_all [Holds,s]
  refine ⟨s,?_,?_⟩
  · intro d hd
    have live : ¬Dead s d := fun dead => bad ⟨d,hd,fun l hl => (same _).1 (dead l hl)⟩
    by_contra ns
    obtain ⟨l,hl,unknown,rest⟩ := single_of_not_safe ns live
    have h : Holds s l := (same l).2 (.unit hd hl (fun k hk ne => (same _).1 (rest k hk ne)))
    simp [Holds,unknown] at h
  · intro l hl
    exact (same _).2 (.hyp ⟨l,hl,rfl⟩)

/-- A purchase escapes the family when it makes progress on at least one
board without killing another board that has not seen a prior unit. -/
def Escapes (B : List Val) (c : C) : Prop :=
  (∃ s ∈ B, Single s c) ∧ ∀ s ∈ B, ¬Dead s c

theorem all_safe_of_no_escape {F : Set C} {xs : List C} (run : IsRUPRun F xs)
    (B : List Val) (stable : ∀ s ∈ B, ∀ c ∈ F, Safe s c)
    (none : ∀ c ∈ xs, ¬Escapes B c) : ∀ s ∈ B, ∀ c ∈ xs, Safe s c := by
  induction run with
  | nil => simp
  | @learn xs c old pay ih =>
    have prev := ih (fun d hd => none d (List.mem_cons_of_mem _ hd))
    have live : ∀ s ∈ B, ¬Dead s c := by
      intro s hs
      exact rup_not_dead (G := F ∪ {d | d ∈ xs}) (fun d hd => hd.elim (stable s hs d) (prev s hs d)) pay
    intro s hs d hd
    rcases List.mem_cons.mp hd with eq|mem
    · subst d
      by_contra ns
      exact none c (by simp) ⟨⟨s,hs,single_of_not_safe ns (live s hs)⟩,live⟩
    · exact prev s hs d mem

/-- Each refuting tape must hit the escape set of every nonempty finite
family of initially stable boards. The empty purchase cannot do so. -/
theorem must_escape {F : Set C} {xs : List C} (run : IsRUPRun F xs)
    (empty : (∅ : C) ∈ xs) {B : List Val} (hne : B ≠ [])
    (stable : ∀ s ∈ B, ∀ c ∈ F, Safe s c) :
    ∃ c ∈ xs, c ≠ ∅ ∧ Escapes B c := by
  classical
  by_contra no
  have hnone : ∀ c ∈ xs, ¬Escapes B c := by
    intro c hc esc
    by_cases e : c = ∅
    · obtain ⟨⟨s,hs,lit,hl,_⟩,_⟩ := esc
      simp [e] at hl
    · exact no ⟨c,hc,e,esc⟩
  cases B with
  | nil => exact hne rfl
  | cons s ss =>
    have h := all_safe_of_no_escape run (s::ss) stable hnone s (by simp) ∅ empty
    simpa [Safe] using h

/-- Every failed saturation yields a small separating board family. The
original axioms and the already purchased clauses may be arbitrary. -/
theorem trapped_menu {F : Set C} (bought left : List C)
    (proper : ∀ c ∈ left, Proper c)
    (stuck : ∀ c ∈ left, ¬IsRUP (F ∪ {d | d ∈ bought}) c)
    (unfinished : ¬IsRUP (F ∪ {d | d ∈ bought}) (∅ : C)) :
    ∃ B : List Val, B ≠ [] ∧ B.length = left.length + 1 ∧
      (∀ s ∈ B, ∀ c ∈ F, Safe s c) ∧
      ∀ c ∈ bought ++ left, ¬Escapes B c := by
  classical
  let G : Set C := F ∪ {d | d ∈ bought}
  obtain ⟨s0,h0,_⟩ := capture (G:=G) (c:=(∅:C)) (by simp [Proper]) unfinished
  have blocked (c : {c // c ∈ left}) :
      ∃ s : Val, (∀ d ∈ G, Safe s d) ∧ Dead s c.val :=
    capture (proper c.val c.property) (stuck c.val c.property)
  let board := fun (c : {c // c ∈ left}) => Classical.choose (blocked c)
  have spec (c : {c // c ∈ left}) : (∀ d ∈ G, Safe (board c) d) ∧ Dead (board c) c.val :=
    Classical.choose_spec (blocked c)
  let B := s0 :: left.attach.map board
  have allstable : ∀ s ∈ B, ∀ c ∈ G, Safe s c := by
    intro s hs
    rcases List.mem_cons.mp hs with eq | ht
    · subst s; exact h0
    · obtain ⟨a,_,eq⟩ := List.mem_map.mp ht
      exact eq ▸ (spec a).1
  refine ⟨B,by simp [B],by simp [B],fun s hs d hd => allstable s hs d (Or.inl hd),?_⟩
  intro c hc esc
  rcases List.mem_append.mp hc with mem | mem
  · obtain ⟨⟨s,hs,l,hl,unknown,rest⟩,_⟩ := esc
    rcases allstable s hs c (Or.inr mem) with ⟨a,ha,holds⟩ | ⟨a,ha,b,hb,ab,ua,ub⟩
    · by_cases eq : a = l
      · subst a; simp [Holds,unknown] at holds
      · exact clash_holds holds (rest a ha eq)
    · by_cases eq : a = l
      · have x := rest b hb (fun e => ab (eq.trans e.symm))
        simp [Holds,negLit,ub] at x
      · have x := rest a ha eq
        simp [Holds,negLit,ua] at x
  · let a : {d // d ∈ left} := ⟨c,mem⟩
    have occurs : board a ∈ B := List.mem_cons_of_mem s0 (List.mem_map.mpr ⟨a,by simp,rfl⟩)
    exact esc.2 (board a) occurs (spec a).2


theorem escape_proper {B : List Val} {c : C} (esc : Escapes B c) : Proper c := by
  obtain ⟨⟨s,_,a,_,unk,others⟩,_⟩ := esc
  intro l hl hn
  have neq (u : L) : negLit u ≠ u := by
    obtain ⟨i,b⟩ := u
    cases b <;> simp [negLit]
  by_cases ea : l = a
  · subst l
    have h := others (negLit a) hn (neq a)
    rw [negneg] at h
    simpa [Holds,unk] using h
  by_cases eb : negLit l = a
  · have h := others l hl ea
    rw [eb] at h
    simpa [Holds,unk] using h
  exact clash_holds (others l hl ea) (others (negLit l) hn eb)

theorem menu_forces_run {F : Set C} (menu : Finset C) (k : ℕ)
    (cap : menu.card ≤ k) (proper : ∀ c ∈ menu, Proper c)
    (hits : ∀ B : List Val, B ≠ [] → B.length ≤ k+1 →
      (∀ s ∈ B, ∀ d ∈ F, Safe s d) → ∃ c ∈ menu, Escapes B c) :
    ∃ xs : List C, IsRUPRun F xs ∧ (∅ : C) ∈ xs ∧ xs.length ≤ k+1 := by
  classical
  have aux : ∀ n (left : Finset C) (xs : List C), left.card = n →
      IsRUPRun F xs → xs.length + n ≤ k →
      (∀ c ∈ left, c ∈ menu) → (∀ c ∈ menu, c ∈ xs ∨ c ∈ left) →
      ∃ ys : List C, IsRUPRun F ys ∧ (∅ : C) ∈ ys ∧ ys.length ≤ k+1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro left xs hcard run budget subset cover
      let G : Set C := F ∪ {d | d ∈ xs}
      by_cases done : IsRUP G (∅ : C)
      · exact ⟨∅ :: xs,.learn run done,by simp,by simp; omega⟩
      by_cases learnable : ∃ c ∈ left, IsRUP G c
      · obtain ⟨c,hc,paid⟩ := learnable
        have small : (left.erase c).card < n := by
          have hpos := Finset.card_pos.mpr ⟨c,hc⟩
          rw [Finset.card_erase_of_mem hc]
          omega
        refine ih _ small (left.erase c) (c::xs) rfl (.learn run paid) ?_ ?_ ?_
        · rw [Finset.card_erase_of_mem hc,List.length_cons]
          omega
        · exact fun d hd => subset d (Finset.mem_erase.mp hd).2
        · intro d hd
          rcases cover d hd with old | pending
          · exact Or.inl (List.mem_cons_of_mem _ old)
          · by_cases e : d = c
            · exact Or.inl (by simp [e])
            · exact Or.inr (Finset.mem_erase.mpr ⟨e,pending⟩)
      · obtain ⟨B,nonempty,len,stable,blocked⟩ := trapped_menu xs left.toList
          (fun c h => proper c (subset c (Finset.mem_toList.mp h)))
          (fun c h pay => learnable ⟨c,Finset.mem_toList.mp h,pay⟩) done
        have short : B.length ≤ k+1 := by rw [len]; simp only [Finset.length_toList,hcard]; omega
        obtain ⟨c,hc,esc⟩ := hits B nonempty short stable
        apply False.elim
        exact blocked c (List.mem_append.mpr ((cover c hc).imp id Finset.mem_toList.mpr)) esc
  exact aux menu.card menu [] rfl .nil (by simpa using cap) (fun _ h => h) (fun _ h => Or.inr h)

/-- The exact unrestricted physical decision is a hitting-set problem. It
suffices to test families with at most as many boards as the total budget. -/
theorem minimax {F : Set C} (k : ℕ) :
    (∃ xs : List C, IsRUPRun F xs ∧ (∅ : C) ∈ xs ∧ xs.length ≤ k+1) ↔
    ∃ menu : Finset C, menu.card ≤ k ∧ (∀ c ∈ menu, Proper c) ∧
      ∀ B : List Val, B ≠ [] → B.length ≤ k+1 →
        (∀ s ∈ B, ∀ d ∈ F, Safe s d) → ∃ c ∈ menu, Escapes B c := by
  classical
  constructor
  · rintro ⟨xs,run,empty,size⟩
    let menu := (xs.toFinset.erase (∅ : C)).filter Proper
    have em : (∅ : C) ∈ xs.toFinset := List.mem_toFinset.mpr empty
    have base := List.toFinset_card_le xs
    have bound : (xs.toFinset.erase (∅ : C)).card ≤ k := by
      rw [Finset.card_erase_of_mem em]
      omega
    refine ⟨menu,(Finset.card_filter_le _ _).trans bound,fun _ mc => (Finset.mem_filter.mp mc).2,?_⟩
    intro B hn _ safe
    obtain ⟨c,hc,nz,esc⟩ := must_escape run empty hn safe
    exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨nz,List.mem_toFinset.mpr hc⟩,
      escape_proper esc⟩,esc⟩
  · rintro ⟨menu,cap,proper,hits⟩
    exact menu_forces_run menu k cap proper hits

theorem php12 :
    (∃ xs : List C, IsRUPRun (PHP 5 4) xs ∧ (∅ : C) ∈ xs ∧ xs.length ≤ 12) ↔
    ∃ menu : Finset C, menu.card ≤ 11 ∧ (∀ c ∈ menu, Proper c) ∧
      ∀ B : List Val, B ≠ [] → B.length ≤ 12 →
        (∀ s ∈ B, ∀ d ∈ PHP 5 4, Safe s d) → ∃ c ∈ menu, Escapes B c :=
  minimax (F := PHP 5 4) 11

end PEqualNP.Outside.L_meta_9246.StableOrder
