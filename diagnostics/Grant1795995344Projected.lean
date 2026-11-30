import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59711
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
section
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
end
inductive Steps (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {S} : T ∈ S → Steps m T 0 0 S
  | un {q u S a} : a ∈ S → Steps m T q u (insert (a ^^^ m) S) → Steps m T (q+1) (u+1) S
  | bi {q u S d a b} : a ∈ S → b ∈ S → Steps m T q u (insert (op d a b) S) → Steps m T (q+1) u S

open scoped Classical in
noncomputable def countNot : List Gate → ℕ
  | [] => 0
  | g :: gs => (if g.op = GateOp.not then 1 else 0) + countNot gs

open scoped Classical in
noncomputable def freshFee (m : ℕ) (w : List ℕ) (g : Gate) : ℕ :=
  if g.op = GateOp.not ∨ gv m w g ∈ 0 :: m :: w then 0 else 1

noncomputable def freshTrace (m : ℕ) : List Gate → List ℕ → ℕ
  | [], _ => 0
  | g :: gs, w => freshFee m w g + freshTrace m gs (w ++ [gv m w g])

lemma exFresh (m T : ℕ) (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ),
    (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) →
    ∃ k u, k ≤ freshTrace m gs w + u ∧ u ≤ countNot gs ∧ Steps m T k u S := by
  classical
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i,rfl⟩
    exact ⟨0,0,le_rfl,le_rfl,.done (getD_mem hw h0 i)⟩
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → ∃ k u, k ≤ freshTrace m (g::gs) w + u ∧
        u ≤ countNot (g::gs) ∧ Steps m T k u S := by
      intro h
      obtain ⟨k,u,hk,hu,st⟩ := ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append,List.mem_singleton] at hx
        exact hx.elim (hw x) (fun e => e ▸ h)) h0 hm hgs hT
      exact ⟨k,u,by simp only [freshTrace]; omega,by simp only [countNot]; omega,st⟩
    by_cases old : gv m w g ∈ 0 :: m :: w
    · apply stay
      simp only [List.mem_cons] at old
      rcases old with he | he | he
      · exact (congrArg (fun x : ℕ => x ∈ S) he).mpr h0
      · exact (congrArg (fun x : ℕ => x ∈ S) he).mpr hm
      · exact hw _ he
    have fee (hn : g.op ≠ GateOp.not) : freshFee m w g = 1 :=
      if_neg (fun h => h.elim hn old)
    obtain ⟨k,u,hk,hu,go⟩ := ih (w ++ [gv m w g]) (insert (gv m w g) S) (fun x hx => by
      simp only [List.mem_append,List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Or.inr (hw x hx)
      · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop,_⟩ := hg g List.mem_cons_self
    obtain ⟨o,l⟩ := g
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · have ff := fee (by intro h; cases h)
      match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact ⟨k+1,u,by simp only [freshTrace,ff]; omega,
          by simpa [countNot] using hu,.bi (d := false) (rd i) (rd j) go⟩
    · have ff := fee (by intro h; cases h)
      match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact ⟨k+1,u,by simp only [freshTrace,ff]; omega,
          by simpa [countNot] using hu,.bi (d := true) (rd i) (rd j) go⟩
    · match l with
      | [] => exact stay hm
      | i :: _ => exact ⟨k+1,u+1,by simp only [freshTrace]; omega,
          by simp [countNot]; omega,.un (rd i) go⟩

end PEqualNP.Outside.L_meta_59711
