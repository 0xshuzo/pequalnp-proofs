import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_3410.Decision
open Classical
variable {E : Type*} [DecidableEq E]

/-- With a fixed weight cutoff, the only query is whether some witness is contained in the live edges. -/
def can (P : Finset E → Prop) (U : Finset E) : Prop := ∃ S ⊆ U, P S

noncomputable def trim (P : Finset E → Prop) : List E → Finset E → Finset E := by
  classical
  exact fun L U => L.foldl (fun V e => if can P (V.erase e) then V.erase e else V) U

lemma trim_nil (P : Finset E → Prop) (U : Finset E) : trim P [] U = U := rfl
lemma trim_cons (P : Finset E → Prop) (U : Finset E) (e : E) (l : List E) :
    trim P (e::l) U = trim P l (if can P (U.erase e) then U.erase e else U) := by
  classical
  simp only [trim,List.foldl_cons]

theorem trim_spec (P : Finset E → Prop) (U : Finset E) (L : List E)
    (live : can P U) :
    let T := trim P L U
    T ⊆ U ∧ can P T ∧ ∀ S ⊆ T, P S → ∀ e ∈ L, e ∈ T → e ∈ S := by
  classical
  induction L generalizing U with
  | nil => exact ⟨Finset.Subset.rfl,live,by simp⟩
  | cons e L ih =>
    dsimp only
    rw [trim_cons]
    by_cases h : can P (U.erase e)
    · rw [if_pos h]
      obtain ⟨sub,feas,crit⟩ := ih (U.erase e) h
      refine ⟨sub.trans (Finset.erase_subset _ _),feas,?_⟩
      intro S ss good f hf ft
      rcases List.mem_cons.mp hf with rfl|hf
      · exact ((Finset.mem_erase.mp (sub ft)).1 rfl).elim
      · exact crit S ss good f hf ft
    · rw [if_neg h]
      obtain ⟨sub,feas,crit⟩ := ih U live
      refine ⟨sub,feas,?_⟩
      intro S ss good f hf ft
      rcases List.mem_cons.mp hf with rfl|hf
      · by_contra miss
        apply h
        refine ⟨S,?_,good⟩
        intro z hz
        exact Finset.mem_erase.mpr ⟨fun eq => miss (eq ▸ hz),sub (ss hz)⟩
      · exact crit S ss good f hf ft

theorem recover (P : Finset E → Prop) (U : Finset E) (L : List E)
    (covers : ∀ e ∈ U, e ∈ L) (live : can P U) : P (trim P L U) := by
  obtain ⟨sub,⟨S,ss,good⟩,crit⟩ := trim_spec P U L live
  have eq : trim P L U = S := Finset.Subset.antisymm
    (fun e he => crit S ss good e (covers e (sub he)) he) ss
  rwa [eq]

theorem top_level (legal : Finset E → Prop) (w : E → Nat) (U : Finset E)
    (L : List E) (covers : ∀ e ∈ U, e ∈ L) (k : Nat)
    (yes : can (fun S => legal S ∧ k ≤ S.sum w) U)
    (no : ¬ can (fun S => legal S ∧ k+1 ≤ S.sum w) U) :
    let T := trim (fun S => legal S ∧ k ≤ S.sum w) L U
    T ⊆ U ∧ legal T ∧ T.sum w = k ∧ ∀ S ⊆ U, legal S → S.sum w ≤ T.sum w := by
  dsimp only
  have sub := (trim_spec _ U L yes).1
  obtain ⟨lg,lb⟩ := recover _ U L covers yes
  have upper (S : Finset E) (su : S ⊆ U) (ok : legal S) : S.sum w ≤ k := by
    by_contra! h
    exact no ⟨S,su,ok,by omega⟩
  have fit := upper _ sub lg
  exact ⟨sub,lg,by omega,fun S su ok => (upper S su ok).trans lb⟩

end PEqualNP.Outside.L_lib_3410.Decision
