import SignPricePattern

/-!
# Exact horizon for equality of reset route books

A reset window of n moves sees coincidences of gaps <n. At all
sufficiently late starts this is equivalent to transport of each
chronological optimizing ticket through offsets <n, including the
choice of its start. One zero-cost test per pair suffices in reverse.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price

open Bilateral Bilateral.Active

variable {s z : State} {P T a b i j m n t K : Nat} {xs : List Nat}
  {u : Nat → Nat} {p q : Point}

theorem reset (s : State) (a d : Nat) : bill s a a (a+d)=0 ↔ Hit s a d := by
  rw [empty_iff (Nat.le_refl _) (by omega),Hit,Delta.Same]
  constructor
  · rintro ⟨p,hp,hp',he⟩
    have hq : p=a := by omega
    subst p
    exact he.symm
  exact fun he => ⟨a,Nat.le_refl _,Nat.le_refl _,he.symm⟩

def Books (s : State) (P n T : Nat) :=
  ∀ a b t, T≤a → a≤b → b≤t → t<a+n →
    (ticket s a b t).shift P=ticket s (a+P) (b+P) (t+P)

def Zeros (s : State) (P n T : Nat) :=
  ∀ a d, T≤a → d<n →
    (bill s a a (a+d)=0 ↔ bill s (a+P) (a+P) (a+P+d)=0)

theorem ordered_pattern (h : Ordered s P n T) (ha : T≤a) (ht : t<a+n) :
    Pattern s s a t P := by
  intro i j hi hj he
  have hh := h i (j-i) (by omega) (by omega)
  rw [Hit,Hit,Delta.Same,Delta.Same,show i+(j-i)=j by omega,
    show i+P+(j-i)=j+P by omega] at hh
  exact ⟨fun e => (hh.mp e.symm).symm,fun e => (hh.mpr e.symm).symm⟩

theorem ordered_books (h : Ordered s P n T) : Books s P n T := by
  intro a b t ha hb ht he
  exact (ordered_pattern h ha he).ticket_eq hb (by omega) (Nat.le_refl _)

theorem Books.zeros (h : Books s P n T) : Zeros s P n T := by
  intro a d ha hd
  have he := h a a (a+d) ha (Nat.le_refl _) (by omega) (by omega)
  rw [show a+d+P=a+P+d by omega] at he
  rw [bill,bill,←he,Ticket.shift_cost]

theorem Zeros.ordered (h : Zeros s P n T) : Ordered s P n T := by
  intro a d ha hd
  exact (reset s a d).symm.trans ((h a d ha hd).trans (reset s (a+P) d))

theorem horizon : Strip s s T (T+P) n ↔ Books s P n T :=
  at_start.trans ⟨ordered_books,fun h => h.zeros.ordered⟩

theorem stable : Stable s P ↔ ∀ n, ∃ T, Books s P n T :=
  forall_congr' fun _ => exists_congr fun _ => horizon

theorem fixed_zero : Stable s P ↔ ∀ d, ∃ T, ∀ a, T≤a →
    (bill s a a (a+d)=0 ↔ bill s (a+P) (a+P) (a+P+d)=0) := by
  simp only [reset]
  exact finite

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price
