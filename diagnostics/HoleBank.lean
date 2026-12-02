import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_121.HoleBank
open PEqualNP.ProofComplexity

def ext {V : Type} [DecidableEq V] (a : V → Bool) (v : V) (b : Bool) : V → Bool :=
  fun w => if w = v then b else a w

def allA {V : Type} [DecidableEq V] : List V → List (V → Bool)
  | [] => [fun _ => false]
  | v :: vs => (allA vs).flatMap (fun a => [ext a v false, ext a v true])

theorem allA_cover {V : Type} [DecidableEq V] :
    ∀ (vs : List V) (a : V → Bool), ∃ b ∈ allA vs, ∀ v ∈ vs, b v = a v
  | [], a => ⟨fun _ => false, by simp [allA], by simp⟩
  | v :: vs, a => by
    obtain ⟨b, hb, hba⟩ := allA_cover vs a
    refine ⟨ext b v (a v), ?_, ?_⟩
    · simp only [allA, List.mem_flatMap]
      exact ⟨b, hb, by cases a v <;> simp⟩
    · intro w hw
      simp only [ext]
      split_ifs with hwv
      · rw [hwv]
      · exact hba w (by simpa [hwv] using hw)

def satB {V : Type} (a : V → Bool) (C : LinClause V) : Bool :=
  decide (∃ q ∈ C, decide (Odd (q.1.filter (fun v => a v = true)).card) = q.2)

theorem satB_iff {V : Type} (a : V → Bool) (C : LinClause V) :
    satB a C = true ↔ LinClauseSat a C := by
  unfold satB LinClauseSat LinEqSat
  simp only [decide_eq_true_eq]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  rcases q with ⟨f, b⟩
  cases b <;> simp

theorem sat_congr {V : Type} (a b : V → Bool) (C : LinClause V) (vs : List V)
    (hv : ∀ q ∈ C, ∀ v ∈ q.1, v ∈ vs) (hab : ∀ v ∈ vs, b v = a v) :
    LinClauseSat b C ↔ LinClauseSat a C := by
  unfold LinClauseSat LinEqSat
  refine exists_congr fun q => and_congr_right fun hq => ?_
  rw [Finset.filter_congr (fun v hv' => by rw [hab v (hv q hq v hv')])]

def wkB {V : Type} [DecidableEq V] (vs : List V) (C D : LinClause V) : Bool :=
  decide (∀ q ∈ C, ∀ v ∈ q.1, v ∈ vs) && decide (∀ q ∈ D, ∀ v ∈ q.1, v ∈ vs) &&
    (allA vs).all (fun a => !satB a C || satB a D)

theorem wkB_sound {V : Type} [DecidableEq V] (vs : List V) (C D : LinClause V)
    (h : wkB vs C D = true) : ∀ a : V → Bool, LinClauseSat a C → LinClauseSat a D := by
  simp only [wkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hC, hD⟩, hall⟩ := h
  intro a ha
  obtain ⟨b, hb, hba⟩ := allA_cover vs a
  have hh := hall b hb
  rw [← sat_congr a b D vs hD hba]
  rw [← sat_congr a b C vs hC hba, ← satB_iff] at ha
  rw [← satB_iff]
  simpa [ha] using hh


abbrev V := Fin 4 × Fin 3
abbrev C := LinClause V
def total : Finset V := {(0,0),(1,0),(2,0),(3,0)}
def guard (i : Fin 4) : C := {({(i,0)},false),(total,true)}
def c0 : C := {(({(0,0)} : Finset V),false),(({(1,0)} : Finset V),false)}
def c1 : C := {(({(0,0)} : Finset V),false),(({(2,0)} : Finset V),false)}
def c2 : C := {(({(0,0)} : Finset V),false),(({(3,0)} : Finset V),false)}
def c3 : C := {(({(1,0)} : Finset V),false),(({(2,0)} : Finset V),false)}
def c4 : C := {(({(1,0)} : Finset V),false),(({(3,0)} : Finset V),false)}
def c5 : C := {(({(2,0)} : Finset V),false),(({(3,0)} : Finset V),false)}
def c6 : C := {(({(0,0)} : Finset V),false),(({(1,0)} : Finset V),true),(({(3,0)} : Finset V),true),(({(0,0),(1,0),(2,0),(3,0)} : Finset V),true)}
def c7 : C := {(({(0,0)} : Finset V),false),(({(3,0)} : Finset V),true),(({(0,0),(1,0),(2,0),(3,0)} : Finset V),true)}
def c8 : C := {(({(0,0)} : Finset V),false),(({(0,0),(1,0),(2,0),(3,0)} : Finset V),true)}
def c9 : C := {(({(0,0)} : Finset V),true),(({(1,0)} : Finset V),false),(({(2,0)} : Finset V),true),(({(0,0),(1,0),(2,0),(3,0)} : Finset V),true)}
def c10 : C := {(({(0,0)} : Finset V),true),(({(1,0)} : Finset V),false),(({(0,0),(1,0),(2,0),(3,0)} : Finset V),true)}
def c11 : C := {(({(1,0)} : Finset V),false),(({(0,0),(1,0),(2,0),(3,0)} : Finset V),true)}
def c12 : C := {(({(0,0)} : Finset V),true),(({(1,0)} : Finset V),true),(({(3,0)} : Finset V),false),(({(0,0),(1,0),(2,0),(3,0)} : Finset V),true)}
def c13 : C := {(({(0,0)} : Finset V),true),(({(1,0)} : Finset V),true),(({(2,0)} : Finset V),false),(({(0,0),(1,0),(2,0),(3,0)} : Finset V),true)}
def c14 : C := {(({(0,0)} : Finset V),true),(({(2,0)} : Finset V),false),(({(0,0),(1,0),(2,0),(3,0)} : Finset V),true)}
def c15 : C := {(({(2,0)} : Finset V),false),(({(0,0),(1,0),(2,0),(3,0)} : Finset V),true)}
def c16 : C := {(({(1,0)} : Finset V),true),(({(3,0)} : Finset V),false),(({(0,0),(1,0),(2,0),(3,0)} : Finset V),true)}
def c17 : C := {(({(3,0)} : Finset V),false),(({(0,0),(1,0),(2,0),(3,0)} : Finset V),true)}
def starts : List C := [c0,c1,c2,c3,c4,c5]
def paid : List C := [c17,c16,c15,c14,c13,c12,c11,c10,c9,c8,c7,c6]
theorem covers : ∀ i : Fin 4,guard i∈paid := by decide +kernel
theorem price : paid.length=12 := rfl
theorem produces {F : Set C} {t : List C} (d : IsLinDerivation F t) (listed : ∀ c∈starts,c∈t) : IsLinDerivation F (paid++t) := by
  let p6 := c6::t
  have d6 : IsLinDerivation F p6 := IsLinDerivation.weak d (listed c1 (by decide)) (wkB_sound [(0,0),(1,0),(2,0),(3,0)] c1 c6 (by decide +kernel))
  let p7 := c7::p6
  have d7 : IsLinDerivation F p7 := IsLinDerivation.res d6 (List.mem_cons_of_mem _ (listed c0 (by decide))) (List.mem_cons_self ..) (show IsLinResolvent c0 c6 c7 from ⟨({(1,0)} : Finset V),by decide,by decide,by decide⟩)
  let p8 := c8::p7
  have d8 : IsLinDerivation F p8 := IsLinDerivation.res d7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (listed c2 (by decide)))) (List.mem_cons_self ..) (show IsLinResolvent c2 c7 c8 from ⟨({(3,0)} : Finset V),by decide,by decide,by decide⟩)
  let p9 := c9::p8
  have d9 : IsLinDerivation F p9 := IsLinDerivation.weak d8 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (listed c4 (by decide))))) (wkB_sound [(0,0),(1,0),(2,0),(3,0)] c4 c9 (by decide +kernel))
  let p10 := c10::p9
  have d10 : IsLinDerivation F p10 := IsLinDerivation.res d9 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (listed c3 (by decide)))))) (List.mem_cons_self ..) (show IsLinResolvent c3 c9 c10 from ⟨({(2,0)} : Finset V),by decide,by decide,by decide⟩)
  let p11 := c11::p10
  have d11 : IsLinDerivation F p11 := IsLinDerivation.res d10 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (listed c0 (by decide))))))) (List.mem_cons_self ..) (show IsLinResolvent c0 c10 c11 from ⟨({(0,0)} : Finset V),by decide,by decide,by decide⟩)
  let p12 := c12::p11
  have d12 : IsLinDerivation F p12 := IsLinDerivation.weak d11 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (listed c5 (by decide)))))))) (wkB_sound [(0,0),(1,0),(2,0),(3,0)] c5 c12 (by decide +kernel))
  let p13 := c13::p12
  have d13 : IsLinDerivation F p13 := IsLinDerivation.weak d12 (List.mem_cons_self ..) (wkB_sound [(0,0),(1,0),(2,0),(3,0)] c12 c13 (by decide +kernel))
  let p14 := c14::p13
  have d14 : IsLinDerivation F p14 := IsLinDerivation.res d13 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (listed c3 (by decide)))))))))) (List.mem_cons_self ..) (show IsLinResolvent c3 c13 c14 from ⟨({(1,0)} : Finset V),by decide,by decide,by decide⟩)
  let p15 := c15::p14
  have d15 : IsLinDerivation F p15 := IsLinDerivation.res d14 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (listed c1 (by decide))))))))))) (List.mem_cons_self ..) (show IsLinResolvent c1 c14 c15 from ⟨({(0,0)} : Finset V),by decide,by decide,by decide⟩)
  let p16 := c16::p15
  have d16 : IsLinDerivation F p16 := IsLinDerivation.res d15 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (listed c2 (by decide)))))))))))) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (show IsLinResolvent c2 c12 c16 from ⟨({(0,0)} : Finset V),by decide,by decide,by decide⟩)
  let p17 := c17::p16
  have d17 : IsLinDerivation F p17 := IsLinDerivation.res d16 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (listed c4 (by decide))))))))))))) (List.mem_cons_self ..) (show IsLinResolvent c4 c16 c17 from ⟨({(1,0)} : Finset V),by decide,by decide,by decide⟩)
  exact d17
end PEqualNP.Outside.L_pcx_121.HoleBank
