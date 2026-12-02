import PEqualNP.Outside.L_meta_9752

namespace PEqualNP.Outside.L_meta_9750_aux.FaceOrder
open PEqualNP.Outside.L_meta_9752.Engine

def Fits {R : Type} (target : Wire R) (a : Wire (Bool × R)) : Prop :=
  ∀ r, a (false,r) = target r → a (true,r) = target r

theorem fits_comb {R : Type} {T : Wire R} {a b : Wire (Bool × R)}
    (op : Nat) (allow : allowed false op) (ha : Fits T a) (hb : Fits T b) :
    Fits T (comb op a b) := by
  have hop : op = 0 ∨ op = 1 := by
    rcases allow with h | h
    · omega
    · exact Bool.noConfusion h.1
  intro r
  have pa := ha r
  have pb := hb r
  rcases hop with rfl | rfl <;>
    cases ht : T r <;> cases a₀ : a (false,r) <;> cases b₀ : b (false,r) <;>
    cases a₁ : a (true,r) <;> cases b₁ : b (true,r) <;> simp_all [comb,combine]

theorem fits_run {R : Type} {T : Wire R} {out : Wire (Bool × R)} {s ws}
    (h : Run false out s ws) (inputs : ∀ a ∈ ws, Fits T a) : Fits T out := by
  induction h using Run.ind with
  | stop => exact inputs _ (by simp)
  | perm p _ ih => exact ih (fun a ha => inputs a (p.mem_iff.mp ha))
  | @two s a b rest op allow ka kb _ ih =>
    apply ih
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact fits_comb op allow (inputs _ (by simp)) (inputs _ (by simp))
    · rcases mem_kept hv with rfl | hv
      · exact inputs _ (by simp)
      · rcases mem_kept hv with rfl | hv
        · exact inputs _ (by simp)
        · exact inputs _ (by simp [hv])

/-- A monotone residual on the original rows can be priced on repaired rows. Each live wire
may be increased on positive rows and decreased on negative rows, independently. -/
theorem repaired_price {R : Type} {T : Wire R} {out : Wire (Bool × R)} {s ws}
    (h : Run false out s ws) (original : ∀ r, out (false,r) = T r)
    (fits : ∀ a ∈ ws, Fits T a) (nc : ¬Constant T)
    (roots : List (Wire R)) {p bank L}
    (built : Reach false roots p bank)
    (provided : supply false bank (ws.map (restrictRows fun r : R => (true,r))))
    (lower : ∀ q bs, Reach false roots q bs → Available false bs T → L ≤ q) :
    L + mass (ws.map (restrictRows fun r : R => (true,r))) ≤ p+s := by
  have fit := fits_run h fits
  have eq : restrictRows (fun r : R => (true,r)) out = T := funext (fun r => fit r (original r))
  apply projected_bound (fun r : R => (true,r)) h _ built provided
  · rwa [eq]
  · rwa [eq]
end PEqualNP.Outside.L_meta_9750_aux.FaceOrder
