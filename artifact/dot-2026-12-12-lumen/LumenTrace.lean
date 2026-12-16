import LumenShape

/-!
# Local test for the exact template stream

The closed forward side is held fixed. With one more bit fixed
(the first south neighbor), only 53 reads must be compared.
This certifies this particular stream, not all possible highways.
-/
namespace LangtonsAnt.Pigment.Lumen
set_option maxHeartbeats 760000
variable {b : Board} {p : Point} {s : State}

def Receipt (b : Board) := ∀ p∈rear, b p=starter.toState.board p
def Echo (s : State) := ∀ k, Fuse.Same s starter.toState k

structure Framed (s : State) : Prop where
  origin : s.pos=(0,0)
  east : s.dir=.east
  front : ∀ p, 0≤weight p → s.board p=starter.toState.board p

theorem below (h : p∈rear) : weight p<0 := by
  have e : rear.all (fun q => decide (weight q<0))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp e p h)

theorem clear (h : 0≤weight p) : starter.toState.board p=decide (p=(0,0)) := by
  apply decide_eq_decide.mpr
  rw [starter,List.mem_cons]
  apply or_iff_left_of_imp
  intro m
  exact (Int.not_lt_of_ge h (below (List.mem_append_left white m))).elim

theorem Framed.reads_iff (q : Probe) (h : Framed s) : Echo s ↔ Receipt s.board := by
  have a (n : Nat) := Fuse.cylinder (s:=s) (t:=starter.toState) (n:=n) h.origin h.east
  constructor
  · intro e p m
    rcases q.contacts m with ⟨k,_,w⟩|⟨_,w⟩
    · rw [←w];exact (a _).mp (e (k+1)) k (by omega)
    rw [←w];exact (a _).mp (e 58) 57 (by omega)
  intro r n
  apply (a _).mpr
  intro i _
  exact (q.safe i).elim (h.front _) (r _)

theorem Framed.short (q : Probe) (h : Framed s) (z : s.board (0,-1)=false) :
    Echo s ↔ Fuse.Same s starter.toState 53 := by
  constructor
  · exact fun e => e 53
  intro u
  apply (h.reads_iff q).mpr
  intro p m
  rcases q.contacts m with ⟨k,l,w⟩|⟨w,_⟩
  · rw [←w]
    exact (Fuse.cylinder (s:=s) (t:=starter.toState) h.origin h.east).mp u k l
  rw [w];exact z

theorem Echo.signal (q : Probe) (u : Echo s) : Fuse.Signal (run s 247) 0 := by
  intro k
  have a := Keel.latched q.2.1 k
  have h := u (247+k+1) (247+k) (by omega)
  unfold readColor at h a ⊢
  rw [←run_add] at a ⊢
  exact h.trans a

#print axioms below
#print axioms clear
#print axioms Framed.reads_iff
#print axioms Framed.short
#print axioms Echo.signal
end LangtonsAnt.Pigment.Lumen
