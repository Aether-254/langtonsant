import ChronicleSync

/-!
# From compatible finite tapes to one physical board

No budget is required. Use the union of the normalized visible
prefix boards. Although this particular union is defined by a
classical predicate, all finite legality checks are executable.
-/
namespace LangtonsAnt.Pigment.Chronicle
open Strata Ledger Fuse
set_option maxHeartbeats 0
variable {s : State} {x y : Stream} {m n : Nat} {p : Point}

def Physical : Family := fun x => ∃ s : State, readColor s=x

def Valid (x : Stream) (n : Nat) := Near (trace (board x n)) x n

theorem normalized (a : s.pos=(0,0)) (b : s.dir=.north) (n : Nat) :
    Valid (readColor s) n := by
  let t := (model (tape s n)).toState
  have memo (p : Point) : t.board p=true ↔ Query s n p ∧ s.board p=true := by
    change decide (p∈collect (0,0) .north (tape s n))=true ↔ _
    rw [decide_eq_true_eq,←a,←b,collected]
  change Same t s n
  apply (cylinder (s:=t) (t:=s) a.symm b.symm).mpr
  intro k h
  exact Bool.eq_iff_iff.mpr ((memo _).trans (and_iff_right ⟨k,h,rfl⟩))

theorem actual (s : State) (n : Nat) : Valid (readColor s) n := by
  obtain ⟨r,v,a,b⟩ := align s blank
  have e : readColor (translate v (rotateState r s))=readColor s := by
    funext i
    rw [translate_readColor,rotate_readColor]
  rw [←e]
  exact normalized a b _

theorem legal_iff : Gloss.legal (word x n)=true ↔ Valid x n := by
  unfold Gloss.legal
  rw [beq_iff_eq,show (word x n).length=n by simp [word]]
  exact word_eq

theorem valid_of_near (h : Near (readColor s) x n) : Valid x n := by
  have a := actual s n
  unfold Valid board at a ⊢
  rw [word_eq.mpr h] at a
  exact a.trans h

theorem nested (h : Valid x m) (l : n≤m) : (board x n).black ⊆ (board x m).black := by
  intro p u
  have e : tape (board x m).toState n=word x n := word_eq.mpr (h.short l)
  unfold board at u
  rw [←e] at u
  exact ((on_frame (g:=board x m) ⟨rfl,rfl⟩ n p).mp u).2

noncomputable def source (x : Stream) : State := by
  classical
  exact ⟨fun p => decide (∃ n, p∈(board x n).black),(0,0),.north⟩

theorem ink (x : Stream) (p : Point) :
    (source x).board p=true ↔ ∃ n, p∈(board x n).black := by
  classical
  simp only [source,decide_eq_true_eq]

theorem agreement (a : ∀ n, Valid x n) (n : Nat) :
    Same (source x) (board x n).toState n := by
  apply (cylinder (s:=source x) (t:=(board x n).toState) rfl rfl).mpr
  intro i l
  apply Bool.eq_iff_iff.mpr
  rw [ink]
  constructor
  · rintro ⟨m,u⟩
    have z := nested (a (n+m)) (Nat.le_add_left m n) u
    have e : Same (board x (n+m)).toState (board x n).toState n :=
      ((a (n+m)).short (Nat.le_add_right n m)).trans (a n).symm
    have g := (cylinder (s:=(board x (n+m)).toState) (t:=(board x n).toState)
      rfl rfl).mp e i l
    exact g.symm.trans (decide_eq_true z)
  exact fun u => ⟨n,of_decide_eq_true u⟩

theorem realize (a : ∀ n, Valid x n) : readColor (source x)=x := by
  funext i
  exact (agreement a (i+1) i (Nat.lt_succ_self _)).trans (a _ i (Nat.lt_succ_self _))

theorem physical_iff : Physical x ↔ ∀ n, Valid x n := by
  constructor
  · rintro ⟨s,rfl⟩
    exact actual s
  exact fun a => ⟨source x,realize a⟩

theorem closed : Closed Physical := by
  funext x
  apply propext
  refine ⟨fun h => physical_iff.mpr ?_,self⟩
  intro n
  obtain ⟨_,⟨s,rfl⟩,a⟩ := h n
  exact valid_of_near a

#print axioms actual
#print axioms legal_iff
#print axioms nested
#print axioms realize
#print axioms physical_iff
#print axioms closed
end LangtonsAnt.Pigment.Chronicle
