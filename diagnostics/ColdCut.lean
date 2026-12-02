import PEqualNP.Defs

namespace Residual18862
variable {U I : Type} [DecidableEq U]
inductive Tape (step : U → U → U → Prop) (S : Finset U) : Nat → Finset U → Prop where
  | nil : Tape step S 0 S
  | snoc {n B a b w} : Tape step S n B → a ∈ B → b ∈ B → step a b w →
      Tape step S (n+1) (insert w B)

def Hits (sep : I → U → Prop) (F : Finset U) := ∀ i, ∃ v ∈ F, sep i v

theorem back {step : U → U → U → Prop} {S B : Finset U} {n : Nat}
    (t : Tape step S n B) (cold : U → Bool) (sep : I → U → Prop)
    (push : ∀ a b w, step a b w → ∀ i, sep i w → sep i a ∨ sep i b)
    (hot : ∀ a b w, step a b w → cold w = false → cold a = false ∨ cold b = false)
    (F : Finset U) (sub : F ⊆ B) (hit : Hits sep F) :
    ∃ E ⊆ S, Hits sep E ∧ (E.filter (fun v => cold v = true)).card ≤
      n + (F.filter (fun v => cold v = true)).card := by
  classical
  induction t generalizing F with
  | nil => exact ⟨F,sub,hit,by simp⟩
  | @snoc n B a b w tail ha hb hs ih =>
    by_cases hw : w ∈ F
    · let R := F.erase w
      let T := insert a (insert b R)
      have tr : R ⊆ B := by
        intro x hx
        have xx := Finset.mem_erase.mp hx
        exact (Finset.mem_insert.mp (sub xx.2)).resolve_left xx.1
      have ts : T ⊆ B := Finset.insert_subset ha (Finset.insert_subset hb tr)
      have th : Hits sep T := by
        intro i
        obtain ⟨v,hv,sv⟩ := hit i
        by_cases eq : v = w
        · subst v
          rcases push a b w hs i sv with sa|sb
          · exact ⟨a,by simp [T],sa⟩
          · exact ⟨b,by simp [T],sb⟩
        · exact ⟨v,by simp [T,R,eq,hv],sv⟩
      obtain ⟨E,hE,eH,cE⟩ := ih T ts th
      refine ⟨E,hE,eH,?_⟩
      let C := fun x : U => cold x = true
      have delta : (T.filter C).card ≤ (F.filter C).card + 1 := by
        have er : insert w R = F := Finset.insert_erase hw
        have absent : w ∉ R.filter C := by simp [R]
        have ca (x : U) (V : Finset U) : (insert x V).card ≤ V.card + 1 := Finset.card_insert_le _ _
        by_cases c : C w
        · have re : (F.filter C).card = (R.filter C).card + 1 := by
            rw [← er,Finset.filter_insert,if_pos c,Finset.card_insert_of_notMem absent]
          have a1 := ca a (insert b (R.filter C))
          have a2 := ca b (R.filter C)
          have a3 := ca a (R.filter C)
          by_cases ax : C a <;> by_cases bx : C b <;> simp [T,Finset.filter_insert,ax,bx] <;> omega
        · have re : (F.filter C).card = (R.filter C).card := by
            rw [← er,Finset.filter_insert,if_neg c]
          have cw : cold w = false := by simpa [C] using c
          rcases hot a b w hs cw with a0|b0
          · have ax : ¬ C a := by simp [C,a0]
            have a1 := ca b (R.filter C)
            by_cases bx : C b <;> simp [T,Finset.filter_insert,ax,bx] <;> omega
          · have bx : ¬ C b := by simp [C,b0]
            have a1 := ca a (R.filter C)
            by_cases ax : C a <;> simp [T,Finset.filter_insert,ax,bx] <;> omega
      change (E.filter C).card ≤ n + (T.filter C).card at cE
      change (E.filter C).card ≤ n + 1 + (F.filter C).card
      omega
    · have sub' : F ⊆ B := by
        intro v hv
        exact (Finset.mem_insert.mp (sub hv)).resolve_left (fun e => hw (e ▸ hv))
      obtain ⟨E,hE,eH,cE⟩ := ih F sub' hit
      exact ⟨E,hE,eH,by omega⟩

theorem price [Fintype I] {step : U → U → U → Prop} {S B : Finset U} {n : Nat}
    (t : Tape step S n B) (cold : U → Bool) (sep : I → U → Prop)
    (push : ∀ a b w, step a b w → ∀ i, sep i w → sep i a ∨ sep i b)
    (hot : ∀ a b w, step a b w → cold w = false → cold a = false ∨ cold b = false)
    (idW : I → U) (inj : Function.Injective idW)
    (idCold : ∀ i, cold (idW i) = true)
    (force : ∀ i w, w ∈ S → sep i w → w = idW i)
    (F : Finset U) (sub : F ⊆ B) (hit : Hits sep F) (lit : ∀ w ∈ F, cold w = false) :
    Fintype.card I ≤ n := by
  classical
  obtain ⟨E,es,eh,bound⟩ := back t cold sep push hot F sub hit
  have ez : F.filter (fun v => cold v = true) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have m := Finset.mem_filter.mp hv
    simp [lit v m.1] at m
  rw [ez] at bound
  simp only [Finset.card_empty,Nat.add_zero] at bound
  have contained : Finset.univ.image idW ⊆ E.filter (fun v => cold v = true) := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨v,he,hs⟩ := eh i
    have eq := force i v (es he) hs
    exact Finset.mem_filter.mpr ⟨eq ▸ he,idCold i⟩
  have le := Finset.card_le_card contained
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ] at le
  exact le.trans bound
end Residual18862
