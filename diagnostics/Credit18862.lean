import PEqualNP.Defs

namespace Residual18862
variable {U I : Type} [DecidableEq U]
inductive Tape (step : U → U → U → Prop) (S : Finset U) : Nat → Finset U → Prop where
  | nil : Tape step S 0 S
  | snoc {n B a b w} : Tape step S n B → a ∈ B → b ∈ B → step a b w →
      Tape step S (n+1) (insert w B)

def Hits (sep : I → U → Prop) (F : Finset U) := ∀ i, ∃ v ∈ F, sep i v


variable {V : Type} [DecidableEq V]
def novel (p : U → V) (S B : Finset U) : ℕ := (B.image p \ S.image p).card

theorem novel_insert_le (p : U → V) (S B : Finset U) (w : U) :
    novel p S (insert w B) ≤ novel p S B + 1 := by
  classical
  unfold novel
  rw [Finset.image_insert]
  apply le_trans _ (Finset.card_insert_le (p w) _)
  apply Finset.card_le_card
  intro t ht
  rcases Finset.mem_sdiff.mp ht with ⟨hu,hn⟩
  rcases Finset.mem_insert.mp hu with e|m
  · exact Finset.mem_insert.mpr (Or.inl e)
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨m,hn⟩))

theorem novel_old (p : U → V) (S B : Finset U) (w : U)
    (h : p w ∈ B.image p ∨ p w ∈ S.image p) : novel p S (insert w B) = novel p S B := by
  classical
  unfold novel
  congr 1
  ext t
  rw [Finset.image_insert]
  simp only [Finset.mem_sdiff,Finset.mem_insert]
  rcases h with h|h <;> aesop

theorem credit_back {step : U → U → U → Prop} {S B : Finset U} {n : Nat}
    (t : Tape step S n B) (cold : U → Bool) (sep : I → U → Prop)
    (push : ∀ a b w, step a b w → ∀ i, sep i w → sep i a ∨ sep i b)
    (hot : ∀ a b w, step a b w → cold w = false → cold a = false ∨ cold b = false)
    (p : U → V)
    (absorbs : ∀ a b w, step a b w → (cold a=true ∨ cold b=true) →
      p w=p a ∨ p w=p b ∨ p w∈S.image p)
    (F : Finset U) (sub : F ⊆ B) (hit : Hits sep F) :
    ∃ E ⊆ S, Hits sep E ∧ (E.filter (fun v => cold v = true)).card + novel p S B ≤
      n + (F.filter (fun v => cold v = true)).card := by
  classical
  induction t generalizing F with
  | nil => exact ⟨F,sub,hit,by simp [novel]⟩
  | @snoc n B a b w tail ha hb hs ih =>
    have rise := novel_insert_le p S B w
    have old (hc : cold a = true ∨ cold b = true) : novel p S (insert w B) = novel p S B := by
      apply novel_old
      rcases absorbs a b w hs hc with e|e|h
      · exact Or.inl (e ▸ Finset.mem_image_of_mem p ha)
      · exact Or.inl (e ▸ Finset.mem_image_of_mem p hb)
      · exact Or.inr h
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
      change (E.filter C).card + novel p S B ≤ n + (T.filter C).card at cE
      change (E.filter C).card + novel p S (insert w B) ≤ n + 1 + (F.filter C).card
      by_cases ca : C a
      · have eq := old (Or.inl ca)
        omega
      by_cases cb : C b
      · have eq := old (Or.inr cb)
        omega
      have nt : T.filter C = R.filter C := by simp [T,Finset.filter_insert,ca,cb]
      have rf : R.filter C ⊆ F.filter C :=
        Finset.filter_subset_filter _ (Finset.erase_subset _ _)
      have bound := Finset.card_le_card rf
      rw [nt] at cE
      omega
    · have sub' : F ⊆ B := by
        intro v hv
        exact (Finset.mem_insert.mp (sub hv)).resolve_left (fun e => hw (e ▸ hv))
      obtain ⟨E,hE,eH,cE⟩ := ih F sub' hit
      exact ⟨E,hE,eH,by omega⟩

end Residual18862
