import MooringAudit

/-!
# When the two oriented minimum demands use the entire cap

The demands are measured against one common allowance c.
If their sum equals c, the two actual interior projections
are forced and leave no credit for other active sites.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

variable {c : Nat}

def Lock (a b g z : Int) (N c : Nat) :=
  let r := (b-a).toNat
  let l := (a-g).toNat
  let f := purse N (z-a).natAbs
  demand r l f c + demand l r f c = c

def WindowLock (s : State) (i j N c : Nat) :=
  Lock s.pos.1 (x s i) (x s j) (x s N) N c

theorem lock_eq (p : i≤N) (q : j≤N) (v : (active s N).length≤c)
    (w : WindowLock s i j N c) :
    let r := gain s i
    let l := gain (back s) j
    let f := purse N (x s N-s.pos.1).natAbs
    demand r l f c=cuts s N r ∧ demand l r f c=cuts (back s) N l ∧
      cuts s N r+cuts (back s) N l=c ∧ (active s N).length=c := by
  have h := oriented_minima p q v
  have z := shared (s:=s) p q
  dsimp only at h ⊢
  unfold WindowLock Lock at w
  dsimp only at w
  rw [←signs] at w
  change demand (gain s i) _ _ _ + demand _ (gain s i) _ _ = c at w
  omega

def Inner (s : State) (i j : Nat) (a : Int) :=
  (s.pos.1<a ∧ a<x s i) ∨ (x s j<a ∧ a<s.pos.1)

def ListsColumns (s : State) (i j N : Nat) (ps : List Point) :=
  ∀ p∈active s N, Inner s i j p.1 → ∃ q∈ps, q.1=p.1

theorem covers_right {ps : List Point} (h : ListsColumns s i j N ps) :
    cuts s N (gain s i)≤(Capstan.right s.pos.1 ps).length := by
  have y : Chain s N s.pos.1 (gaps s N (gain s i)) := scanned _ _ _ _
  rw [←List.length_map (f:=Prod.fst)]
  apply y.nodup.length_le_of_subset
  intro A e
  obtain ⟨⟨p,z,rfl⟩,l,u⟩ := lateral.mp e
  obtain ⟨q,w,v⟩ := h p z (.inl ⟨l,by unfold gain at u;omega⟩)
  exact List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨w,decide_eq_true (by rw [v];exact l)⟩,v⟩

theorem covers_left {ps : List Point} (h : ListsColumns s i j N ps) :
    cuts (back s) N (gain (back s) j)≤(Capstan.left s.pos.1 ps).length := by
  have y : Chain (back s) N (back s).pos.1 (gaps (back s) N (gain (back s) j)) :=
    scanned _ _ _ _
  rw [←List.length_map (f:=fun p : Point => -p.1)]
  apply y.nodup.length_le_of_subset
  intro A e
  obtain ⟨⟨p,z,rfl⟩,l,u⟩ := lateral.mp e
  obtain ⟨o,xo,rfl⟩ := List.mem_map.mp (transported .south s N z)
  change -s.pos.1 < -o.1 at l
  change -o.1 < -s.pos.1 + (gain (back s) j : Int) at u
  rw [signs] at u
  have a : o.1<s.pos.1 := by omega
  obtain ⟨q,w,v⟩ := h o xo (.inr ⟨by omega,a⟩)
  exact List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨w,decide_eq_true (by rw [v];exact a)⟩,
    congrArg Neg.neg v⟩

theorem lock_cost {ps : List Point} (p : i≤N) (q : j≤N)
    (v : (active s N).length≤c) (w : WindowLock s i j N c) (h : ListsColumns s i j N ps) :
    c≤ps.length := by
  have a := (lock_eq p q v w).2.2.1
  rw [←a]
  exact Nat.le_trans (Nat.add_le_add (covers_right h) (covers_left h)) (partition _ _)

#print axioms lock_eq
#print axioms covers_right
#print axioms covers_left
#print axioms lock_cost
end LangtonsAnt.Foreland.Mooring
