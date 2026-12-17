import SignPriceBook

/-!
# Every saved ticket is an observed route

A saved route to p may be reused at a later query of p without
retaining any intervening edges. No such reuse crosses before T.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price

open Bilateral Bilateral.Active

variable {s z : State} {P T a b i j m n t K : Nat} {xs : List Nat}
  {u : Nat → Nat} {p q : Point}

variable {d : Desk} {r w : Ticket}

structure Reaches (s : State) (T b i : Nat) (p : Point) (r : Ticket) : Prop where
  left : T≤r.root
  right : r.root≤b
  trace : ∀ j, i≤j+1 → site s j=p → Trace s r.root j r.kept

def Sound (s : State) (T b i : Nat) :=
  ∀ p r, book s T b i p=some r → Reaches s T b i p r

theorem Reaches.later (h : Reaches s T b i p r) (he : i≤j) : Reaches s T b j p r :=
  ⟨h.left,h.right,fun k hk => h.trace k (Nat.le_trans he hk)⟩

theorem save (hl : T≤r.root) (hr : r.root≤b) (h : Trace s r.root i r.kept) :
    Reaches s T b (i+1) (site s i) r := by
  refine ⟨hl,hr,?_⟩
  intro j hj he
  have hx := h.append (jump (show i≤j by omega) he.symm)
  rwa [List.append_nil] at hx

theorem proposed (hb : T≤b) (hi : T≤i) (h : Sound s T b i) :
    Reaches s T b (i+1) (site s i) (proposal s b i (book s T b i)) := by
  by_cases he : i≤b
  · rw [proposal,ite_eq_left he]
    exact save hi he (jump (Nat.le_refl _) rfl)
  cases i with
  | zero => omega
  | succ i =>
    have hv : T≤i := by omega
    have hx := h _ _ (posted hv s b)
    rw [advance (by omega : b<i+1)]
    refine save hx.left hx.right ?_
    rw [Ticket.kept_step]
    exact (hx.trace i (Nat.le_refl _) rfl).append (single s i)

theorem sound (s : State) (hb : T≤b) (i : Nat) : Sound s T b i := by
  induction i with
  | zero => intro p r hr;cases hr
  | succ i ih =>
    intro p r hr
    by_cases hi : T≤i
    · rw [update hi,put] at hr
      by_cases he : p=site s i
      · rw [ite_eq_left he] at hr
        have hs := Option.some.inj hr
        subst r
        subst p
        rcases picked (proposal s b i (book s T b i)) (book s T b i (site s i)) with hu|hu
        · rw [hu]
          exact proposed hb hi ih
        exact (ih _ _ hu).later (by omega)
      rw [ite_eq_right he] at hr
      exact (ih _ _ hr).later (by omega)
    have he : book s T b (i+1)=book s T b i := by
      rw [book];simp only [ite_eq_left (by omega : i<T)]
    rw [he] at hr
    exact (ih _ _ hr).later (by omega)

theorem route (s : State) (hb : T≤b) (hi : T≤i) :
    T≤(ticket s T b i).root ∧ (ticket s T b i).root≤b ∧
      Trace s (ticket s T b i).root i (ticket s T b i).kept := by
  have hx := sound s hb _ _ _ (posted hi s b)
  exact ⟨hx.left,hx.right,hx.trace i (Nat.le_refl _) rfl⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price
