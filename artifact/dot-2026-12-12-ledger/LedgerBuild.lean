import LedgerCover

/-!
# Reconstruct the least initial ink from a prefix

The reconstruction is made in a fixed frame, with the ant at the
origin facing north. No pose is supplied. At each queried site it
keeps the first read, since this is the initial color. Theorems here
concern genuine samples; an arbitrary string need not be realizable.
-/
namespace LangtonsAnt.Pigment.Ledger
open Fuse
set_option maxHeartbeats 0
variable {n : Nat} {s t : State} {p : Point}

def tape (s : State) (n : Nat) := (List.range n).map (readColor s)

theorem tape_eq : tape t n=tape s n ↔ Same t s n := by
  simp only [tape,List.map_inj_left,List.mem_range,Same]

theorem tape_step (s : State) (n : Nat) :
    tape s (n+1) = s.board s.pos :: tape (step s) n := by
  unfold tape
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  change readColor s (k+1)=readColor (run s 1) k
  unfold readColor
  rw [←run_add,Nat.add_comm]

def collect (p : Point) (d : Direction) : List Bool → List Point
  | [] => []
  | b::bs =>
    let e := turn b d
    Fuse.replace p b (collect (move p e) e bs)

theorem collect_distinct (p : Point) (d : Direction) (w : List Bool) :
    (collect p d w).Nodup := by
  induction w generalizing p d with
  | nil => exact List.nodup_nil
  | cons b bs ih =>
    rw [collect,Fuse.replace]
    split
    · exact List.nodup_cons.mpr ⟨by simp,(ih _ _).filter _⟩
    exact (ih _ _).filter _

def Query (s : State) (n : Nat) (p : Point) := ∃ k<n, (run s k).pos=p

theorem pop : Query s (n+1) p ↔ p=s.pos ∨ Query (step s) n p := by
  constructor
  · rintro ⟨_|k,l,e⟩
    · exact Or.inl e.symm
    right
    rw [Nat.add_comm,run_add] at e
    exact ⟨k,by omega,e⟩
  rintro (rfl|⟨k,l,e⟩)
  · exact ⟨0,by omega,rfl⟩
  exact ⟨1+k,by omega,by rw [run_add];exact e⟩

theorem collected :
    p∈collect s.pos s.dir (tape s n) ↔ Query s n p ∧ s.board p=true := by
  induction n generalizing s with
  | zero => simp [tape,collect,Query]
  | succ k ih =>
    rw [tape_step,collect,Fuse.replace_mem,pop]
    change (if p=s.pos then s.board s.pos=true
      else p∈collect (step s).pos (step s).dir (tape (step s) k)) ↔ _
    rw [ih]
    by_cases e : p=s.pos
    · simp [e]
    rw [ite_eq_right e,or_iff_right e]
    change (_ ∧ flip s.board s.pos p=true) ↔ _
    rw [flip_other _ e]

#print axioms tape_step
#print axioms collect_distinct
#print axioms collected
end LangtonsAnt.Pigment.Ledger
