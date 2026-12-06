import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26219_aux

def edges : List (ℕ × ℕ) := [(0, 2), (0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 7), (1, 8), (2, 3), (2, 4), (3, 7), (4, 8), (5, 6), (5, 7), (6, 8)]


abbrev Ctx := List (ℕ × Fin 3)

def Fits (A : ℕ → Fin 3) (P : Ctx) : Prop :=
  ∀ v c, P.lookup v = some c → A v = c

theorem extend_fits {A : ℕ → Fin 3} {P : Ctx} {v : ℕ} {c : Fin 3}
    (h : Fits A P) (hc : A v = c) : Fits A ((v,c)::P) := by
  intro x b ht
  by_cases he : x = v
  · subst x
    have e : c = b := by simpa [List.lookup] using ht
    exact hc.trans e
  · exact h x b (by simpa [List.lookup, beq_eq_false_iff_ne.mpr he] using ht)

def bad_edge (P : Ctx) (e : ℕ × ℕ) : Bool :=
  match P.lookup e.1, P.lookup e.2 with
  | some a, some b => a == b
  | _, _ => false

theorem bad_sound {A : ℕ → Fin 3} {P : Ctx} (h : Fits A P) (e : ℕ × ℕ)
    (he : bad_edge P e = true) : A e.1 = A e.2 := by
  unfold bad_edge at he
  cases hf : P.lookup e.1 <;> cases ht : P.lookup e.2 <;>
    simp only [hf, ht, beq_iff_eq, Bool.false_eq_true] at he
  exact (h _ _ hf).trans (he.trans ((h _ _ ht).symm))

def check (E : List (ℕ × ℕ)) : List (Bool × ℕ) → List Ctx → Bool
  | [], S => S.isEmpty
  | _ :: _, [] => false
  | (true,v) :: rest, P :: S =>
    check E rest (((v,0)::P)::((v,1)::P)::((v,2)::P)::S)
  | (false,i) :: rest, P :: S =>
    decide (i < E.length) && bad_edge P (E.getD i (0,0)) && check E rest S

theorem contradict {E : List (ℕ × ℕ)} (A : ℕ → Fin 3)
    (hA : ∀ e ∈ E, A e.1 ≠ A e.2) (tape : List (Bool × ℕ))
    (stack : List Ctx) (h : check E tape stack = true) (hs : ∃ P∈stack, Fits A P) : False := by
  induction tape generalizing stack with
  | nil => cases stack <;> simp_all [check]
  | cons i tail ih =>
    cases stack with
    | nil => simp at hs
    | cons P stack =>
      obtain ⟨Q, hQ, hfit⟩ := hs
      obtain ⟨b,v⟩ := i
      cases b
      · simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases List.mem_cons.mp hQ with rfl | hh
        · have found : E.getD v (0,0) ∈ E := by
            change E[v]?.getD (0,0) ∈ E
            rw [List.getElem?_eq_getElem h.1.1]
            exact List.getElem_mem h.1.1
          exact hA _ found (bad_sound hfit _ h.1.2)
        · exact ih stack h.2 ⟨Q,hh,hfit⟩
      · apply ih _ h
        rcases List.mem_cons.mp hQ with rfl | hQ
        · generalize he : A v = c
          fin_cases c
          · exact ⟨_, by simp, extend_fits hfit he⟩
          · exact ⟨_, by simp, extend_fits hfit he⟩
          · exact ⟨_, by simp, extend_fits hfit he⟩
        · exact ⟨Q, by simp [hQ], hfit⟩

theorem no_coloring (E : List (ℕ × ℕ)) (tape : List (Bool × ℕ))
    (h : check E tape [[]] = true) : ¬ ∃ A : ℕ → Fin 3, ∀ e ∈ E, A e.1 ≠ A e.2 := by
  rintro ⟨A,hA⟩
  exact contradict A hA tape [[]] h ⟨[], by simp, by simp [Fits, List.lookup]⟩


set_option maxRecDepth 8192 in
def tape : List (Bool × ℕ) := [(true, 0), (true, 7), (false, 3), (true, 5), (false, 1), (false, 14), (true, 6), (false, 2), (true, 8), (false, 4), (false, 15), (true, 1), (true, 3), (false, 5), (false, 11), (true, 2), (false, 0), (true, 4), (false, 6), (false, 10), (false, 12), (false, 9), (false, 7), (false, 8), (false, 13), (true, 5), (false, 1), (true, 6), (false, 2), (false, 13), (true, 8), (false, 4), (true, 1), (true, 3), (false, 5), (true, 2), (false, 0), (false, 9), (true, 4), (false, 6), (false, 12), (false, 10), (false, 11), (false, 8), (false, 7), (false, 15), (false, 14), (true, 7), (true, 5), (false, 14), (false, 1), (true, 6), (true, 8), (false, 15), (false, 4), (true, 1), (false, 7), (true, 3), (false, 11), (false, 5), (true, 2), (true, 4), (false, 10), (false, 6), (false, 12), (false, 0), (false, 9), (false, 8), (false, 2), (false, 13), (false, 3), (true, 5), (true, 6), (false, 13), (false, 2), (true, 8), (true, 1), (false, 8), (true, 3), (true, 2), (false, 9), (false, 0), (true, 4), (false, 12), (false, 6), (false, 10), (false, 5), (false, 11), (false, 7), (false, 4), (false, 15), (false, 1), (false, 14), (true, 7), (true, 5), (false, 14), (true, 6), (true, 8), (false, 15), (true, 1), (false, 7), (false, 8), (true, 3), (false, 11), (true, 2), (true, 4), (false, 10), (false, 12), (false, 6), (false, 9), (false, 0), (false, 5), (false, 4), (false, 13), (false, 2), (false, 1), (true, 5), (true, 6), (false, 13), (true, 8), (true, 1), (false, 8), (false, 7), (true, 3), (true, 2), (false, 9), (true, 4), (false, 12), (false, 10), (false, 6), (false, 0), (false, 11), (false, 5), (false, 15), (false, 4), (false, 2), (false, 14), (false, 1), (false, 3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checked : check edges tape [[]] = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_26219_aux

theorem PEqualNP.Outside.L_lib_26219 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 7), (1, 8), (2, 3), (2, 4), (3, 7), (4, 8), (5, 6), (5, 7), (6, 8)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  exact PEqualNP.Outside.L_lib_26219_aux.no_coloring PEqualNP.Outside.L_lib_26219_aux.edges PEqualNP.Outside.L_lib_26219_aux.tape PEqualNP.Outside.L_lib_26219_aux.checked
