import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18296_aux.Projection
structure Word (r d : Nat) where
  view : Fin r → Bool
  earlier : Fin d → Bool
  points : Fin d → Bool
variable {r d : Nat}
def binary (o x y : Bool) := if o then x || y else x && y
def gate (o : Bool) (x y : Word r d) : Word r d :=
  ⟨fun i=>binary o (x.view i) (y.view i),fun j=>binary o (x.earlier j) (y.earlier j),fun j=>binary o (x.points j) (y.points j)⟩
def dark (w : Word r d) := ∀i,w.view i=false
instance (w : Word r d) : Decidable (dark w) := by unfold dark;infer_instance
def cap (w : Word r d) : Nat := if dark w then 1 else 0
def diff (w : Word r d) : Finset (Fin d) := Finset.univ.filter fun h=>w.earlier h=true ∧ w.points h=false
theorem binaryGain (o x y a b : Bool) : binary o x y=true → binary o a b=false →
    x=true ∧ a=false ∨ y=true ∧ b=false := by
  cases o <;> cases x <;> cases y <;> cases a <;> cases b <;> decide
theorem diffGate (o : Bool) (x y : Word r d) : diff (gate o x y)⊆diff x∪diff y := by
  intro i hi
  obtain ⟨on,off⟩:=(Finset.mem_filter.mp hi).2
  rcases binaryGain o _ _ _ _ on off with h|h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
theorem capGate (o : Bool) (x y : Word r d) :
    cap x+cap y ≤ cap (gate o x y)+(if dark x ∨ dark y then 1 else 0) := by
  by_cases a : dark x <;> by_cases b : dark y
  · have c : dark (gate o x y) := fun i=>by change binary o (x.view i) (y.view i)=false;rw [a i,b i];cases o <;>rfl
    simp [cap,a,b,c]
  · simp [cap,a,b]
  · simp [cap,a,b]
  · simp [cap,a,b]
def Built (w : Nat→Word r d) (D : Finset Nat) (N : Nat) := ∀i<N,
    (diff (w i)).card≤cap (w i) ∨ ∃ a < i, ∃ b < i, ∃o : Bool,
      w i=gate o (w a) (w b) ∧ ((dark (w a) ∨ dark (w b)) → i∈D)
private theorem trim {α : Type} [DecidableEq α] (s r : Finset α) (x : α) :
    s \ insert x r = (s \ r).erase x := by
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
  exact ⟨fun h=>⟨h.2.1,h.1,h.2.2⟩,fun h=>⟨h.2.1,h.1,h.2.2⟩⟩
set_option maxHeartbeats 1000000 in
theorem thin (w : Nat→Word r d) (D : Finset Nat) (N : Nat) (built : Built w D N) :
    ∃R : Finset (Fin d), R.card≤(D.filter (·<N)).card ∧
      ∀i<N, (diff (w i) \ R).card≤cap (w i) := by
  classical
  induction N with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨R,hr,past⟩:=ih (fun i hi=>built i (by omega))
    have grow : (D.filter (·<n)).card≤(D.filter (·<n+1)).card :=
      Finset.card_le_card (by intro i hi;obtain ⟨m,l⟩:=Finset.mem_filter.mp hi;exact Finset.mem_filter.mpr ⟨m,by omega⟩)
    by_cases small : (diff (w n) \ R).card≤cap (w n)
    · refine ⟨R,hr.trans grow,?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
      · exact past _ l
      · exact small
    rcases built n (by omega) with base|⟨a,ha,b,hb,o,eq,pay⟩
    · exact False.elim (small ((Finset.card_le_card Finset.sdiff_subset).trans base))
    have sub : diff (w n) \ R ⊆ (diff (w a) \ R)∪(diff (w b) \ R) := by
      intro z hz
      obtain ⟨az,out⟩:=Finset.mem_sdiff.mp hz
      rw [eq] at az
      rcases Finset.mem_union.mp (diffGate o _ _ az) with hx|hy
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,out⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy,out⟩)
    have one:= (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add (past _ ha) (past _ hb)))
    have bill:=capGate o (w a) (w b)
    rw [←eq] at bill
    by_cases cold : dark (w a) ∨ dark (w b)
    case neg => simp [cold] at bill;omega
    simp [cold] at bill
    obtain ⟨x,hx⟩:=Finset.card_pos.mp (show 0<(diff (w n) \ R).card by omega)
    have ed : D.filter (·<n+1)=insert n (D.filter (·<n)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨m,l⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with q|q
        · exact Or.inr ⟨m,q⟩
        · exact Or.inl q
      · rintro (rfl|⟨m,l⟩)
        · exact ⟨pay cold,by omega⟩
        · exact ⟨m,by omega⟩
    have c : (D.filter (·<n+1)).card=(D.filter (·<n)).card+1 := by rw [ed];simp
    refine ⟨insert x R,(Finset.card_insert_le ..).trans (by omega),?_⟩
    intro i hi
    rw [trim]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
    · exact (Finset.card_le_card (Finset.erase_subset ..)).trans (past _ l)
    · rw [Finset.card_erase_of_mem hx];omega

theorem paid (w : Nat → Word r d) (D : Finset Nat) (N root : Nat)
    (built : Built w D N) (hr : root<N) (changes : ∀i, i∈diff (w root))
    (live : ∃i, (w root).view i=true) : d≤D.card := by
  classical
  obtain ⟨R,cost,small⟩ := thin w D N built
  have empty : diff (w root) \ R = ∅ := by
    apply Finset.card_eq_zero.mp
    obtain ⟨i,hi⟩:=live
    have lit : ¬dark (w root) := fun h=>by have bad:=h i; rw [hi] at bad; contradiction
    have le:=small root hr
    simpa [cap,lit] using le
  have all : (Finset.univ : Finset (Fin d)) ⊆ R := by
    intro i _
    by_contra no
    have mem:= Finset.mem_sdiff.mpr ⟨changes i,no⟩
    rw [empty] at mem
    exact Finset.notMem_empty _ mem
  have le:=Finset.card_le_card all
  simp only [Finset.card_univ,Fintype.card_fin] at le
  exact le.trans (cost.trans (Finset.card_filter_le ..))
end PEqualNP.Outside.L_meta_18296_aux.Projection
