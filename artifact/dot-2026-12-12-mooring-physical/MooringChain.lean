import MooringGap

/-!
# Chain together the exact prices of clear gaps

Splits are specified by positive integer lengths; each open
gap must contain no initially black site queried before N.
The two observations of opposite endpoints need not occur
in a specified temporal order.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def Chain (s : State) (N : Nat) (U : Int) : List Nat → Prop
  | [] => True
  | n::ds => 0<n ∧ Clear s N U (U+n) ∧ Chain s N (U+n) ds

theorem Chain.positive {ds : List Nat} (g : Chain s N U ds) :
    ∀ n∈ds, 0<n := by
  induction ds generalizing U with
  | nil => simp
  | cons n ds ih =>
    rw [Chain] at g
    exact List.forall_mem_cons.mpr ⟨g.1,ih g.2.2⟩

theorem Chain.charge (a : FreshBill) {ds : List Nat} (g : Chain s N U ds)
    (h : Hit s U i) (t : i≤N) (m : j≤N) (v : U+ds.sum≤x s j) :
    flux s s.pos.1 i+(ds.map fee).sum≤flux s s.pos.1 N := by
  induction ds generalizing U i with
  | nil => exact longer _ _ t
  | cons n ds ih =>
    rw [Chain] at g
    rw [List.sum_cons,Int.natCast_add,←Int.add_assoc] at v
    have h₀ := h.home
    have n₀ := g.1
    obtain ⟨k,_,l,e,w⟩ := first (s:=s) (U:=U+n) (by omega) (N:=j) (by omega)
    have y : Hit s (U+n) k := ⟨e,w⟩
    have p := g.2.1.charge a (by omega) h y (by omega)
    rw [show (U+n-U).toNat=n by omega] at p
    have r := ih g.2.2 y (by omega) v
    rw [List.map_cons,List.sum_cons]
    omega

theorem Chain.from_head (a : FreshBill) {ds : List Nat} (g : Chain s N s.pos.1 ds)
    (m : i≤N) (v : ds.sum≤gain s i) : (ds.map fee).sum≤flux s s.pos.1 N := by
  by_cases h : s.pos.1≤x s i
  · have e := g.charge a (start s) (Nat.zero_le _) m (by unfold gain at v;omega)
    rw [flux,Nat.zero_add] at e
    exact e
  have l := length_le _ g.positive
  rw [List.eq_nil_of_length_eq_zero (by unfold gain at v;omega : ds.length=0)]
  exact Nat.zero_le _

theorem two_sides (a : FreshBill) {es ws : List Nat}
    (e : Chain s N s.pos.1 es) (w : Chain (back s) N (back s).pos.1 ws)
    (m : i≤N) (n : j≤N) (v : es.sum≤gain s i) (u : ws.sum≤gain (back s) j) :
    4*((es.map fee).sum+(ws.map fee).sum)+phase s≤
      N+2*(x s N-s.pos.1).natAbs+phase (run s N) := by
  rw [←joint]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
    (e.from_head a m v) (w.from_head a n u))) (Nat.le_refl _)

#print axioms Chain.positive
#print axioms Chain.charge
#print axioms Chain.from_head
#print axioms two_sides
end LangtonsAnt.Foreland.Mooring
