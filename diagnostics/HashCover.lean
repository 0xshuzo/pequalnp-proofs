import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_554_aux.HashCover
variable {P H : Type} [DecidableEq P] [DecidableEq H]

def cover (ok : P→H→Bool) (R : Finset P) (h : H) := R.filter (fun p=>ok p h=true)
def wins (ok : P→H→Bool) (D : Finset H) (p : P) := D.filter (fun h=>ok p h=true)

theorem choice (ok : P→H→Bool) (D : Finset H) (nonempty : D.Nonempty) (b : Nat)
    (R : Finset P) (density : ∀ p∈R,D.card≤b*(wins ok D p).card) :
    ∃h∈D,R.card≤b*(cover ok R h).card := by
  classical
  obtain ⟨h,hh,top⟩:=Finset.exists_max_image D (fun h=>(cover ok R h).card) nonempty
  refine ⟨h,hh,?_⟩
  have tally : ∑p∈R,(wins ok D p).card=∑h∈D,(cover ok R h).card := by
    simp only [wins,cover,Finset.card_filter]
    exact Finset.sum_comm
  have lt:=Finset.sum_le_sum density
  simp only [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,tally] at lt
  have le:=Finset.sum_le_sum (fun j hj=>top j hj)
  simp only [Finset.sum_const,nsmul_eq_mul] at le
  have p:=Finset.card_pos.mpr nonempty
  refine Nat.le_of_mul_le_mul_right (show R.card*D.card≤(b*(cover ok R h).card)*D.card from ?_) p
  exact lt.trans (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left b le)

def Done (ok : P→H→Bool) (R U : Finset P) (A : Finset H) :=
  U⊆R ∧ ∀p∈R,p∉U → ∃h∈A,ok p h=true

theorem join {ok : P→H→Bool} {R U V : Finset P} {A B : Finset H}
    (a : Done ok R U A) (b : Done ok U V B) : Done ok R V (A∪B) := by
  refine ⟨b.1.trans a.1,?_⟩
  intro p hp nv
  by_cases hu : p∈U
  · obtain ⟨h,hh,yes⟩:=b.2 p hu nv
    exact ⟨h,Finset.mem_union_right _ hh,yes⟩
  · obtain ⟨h,hh,yes⟩:=a.2 p hp hu
    exact ⟨h,Finset.mem_union_left _ hh,yes⟩

theorem advance (ok : P→H→Bool) (R : Finset P) (b t : Nat)
    (choose : ∀U⊆R,∃h,U.card≤b*(cover ok U h).card) :
    ∃U A, Done ok R U A ∧ A.card≤t ∧ t*U.card≤b*(R.card-U.card) := by
  induction t with
  | zero => exact ⟨R,∅,⟨Finset.Subset.rfl,by simp⟩,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨U,A,done,sz,price⟩:=ih
    obtain ⟨h,r⟩:=choose U done.1
    let V:=U\cover ok U h
    have sub : V⊆U := Finset.sdiff_subset
    have eq : V.card+(cover ok U h).card=U.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have co : Done ok U V {h} := by
      refine ⟨sub,?_⟩
      intro p hp no
      have pyes : p∈cover ok U h := by by_contra bad;exact no (Finset.mem_sdiff.mpr ⟨hp,bad⟩)
      exact ⟨h,Finset.mem_singleton_self _,(Finset.mem_filter.mp pyes).2⟩
    refine ⟨V,A∪{h},join done co,?_,?_⟩
    · have z:=Finset.card_union_le A {h}
      simp only [Finset.card_singleton] at z
      omega
    · have a:=Finset.card_le_card done.1
      have z:=Finset.card_le_card sub
      have diff : R.card-V.card=(R.card-U.card)+(cover ok U h).card := by omega
      rw [diff,Nat.mul_add,Nat.succ_mul]
      exact Nat.add_le_add ((Nat.mul_le_mul_left t z).trans price) (z.trans r)

theorem rounds (ok : P→H→Bool) (R : Finset P) (b j : Nat) (pos : 0<b)
    (choose : ∀U⊆R,∃h,U.card≤b*(cover ok U h).card) :
    ∃U A, Done ok R U A ∧ A.card≤j*b ∧ 2^j*U.card≤R.card := by
  induction j with
  | zero => exact ⟨R,∅,⟨Finset.Subset.rfl,by simp⟩,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨U,A,done,sz,price⟩:=ih
    obtain ⟨V,B,co,sz',pay⟩:=advance ok U b b (fun T h=>choose T (h.trans done.1))
    have small : V.card ≤ U.card-V.card := Nat.le_of_mul_le_mul_left pay pos
    have sub:=Finset.card_le_card co.1
    have hh : 2*V.card≤U.card := by omega
    refine ⟨V,A∪B,join done co,?_,?_⟩
    · have z:=Finset.card_union_le A B
      rw [Nat.succ_mul]
      omega
    · rw [pow_succ,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ hh).trans price

theorem small_family (ok : P→H→Bool) (R : Finset P) (D : Finset H) (nonempty : D.Nonempty)
    (b n : Nat) (pos : 0<b) (total : R.card≤2^n)
    (density : ∀p∈R,D.card≤b*(wins ok D p).card) :
    ∃A : Finset H,A.card≤(n+1)*b ∧ ∀p∈R,∃h∈A,ok p h=true := by
  have pick (U : Finset P) (sub : U⊆R) : ∃h,U.card≤b*(cover ok U h).card := by
    obtain ⟨h,_,ok⟩:=choice ok D nonempty b U (fun p hp=>density p (sub hp))
    exact ⟨h,ok⟩
  obtain ⟨U,A,done,sz,pay⟩:=rounds ok R b (n+1) pos pick
  refine ⟨A,sz,?_⟩
  intro p hp
  apply done.2 p hp
  intro hu
  have non:=Finset.card_pos.mpr ⟨p,hu⟩
  have lim:=Nat.mul_le_mul_left (2^(n+1)) non
  have power : 0<2^n := by positivity
  rw [pow_succ] at pay lim
  omega

end PEqualNP.Outside.L_clb_554_aux.HashCover
