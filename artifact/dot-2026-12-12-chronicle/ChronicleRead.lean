import ChronicleEmit

/-!
# Inversion by finite scan

The ith discovery can be recovered exactly when more than i
sites have been queried. The bounded scan has no classical step;
an unbounded choice is used only for the abstract total inverse
before a uniform horizon is supplied.
-/
namespace LangtonsAnt.Pigment.Chronicle
open Strata Ledger Fuse
set_option maxHeartbeats 0
variable {s : State} {x y z : Stream} {i j n : Nat}

def size (x : Stream) (n : Nat) := total (board x n).toState n

def start (x : Stream) (n : Nat) := fresh (board x n).toState n

theorem size_actual (s : State) (n : Nat) : size (readColor s) n=total s n :=
  count_eq (s:=(board (readColor s) n).toState) (t:=s) (actual s n)

theorem start_actual : start (readColor s) n=true ↔ First s n :=
  fresh_iff.trans (synced (s:=(board (readColor s) n).toState) (t:=s) (actual s n))

def Match (x : Stream) (i j : Nat) := start x j=true ∧ size x j=i

theorem match_actual : Match (readColor s) i j ↔ First s j ∧ total s j=i := by
  rw [Match,start_actual,size_actual]

theorem found (a : Physical x) (i : Nat) : ∃ j, Match x i j := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨j,m⟩ := occurs s i
  exact ⟨j,match_actual.mpr m⟩

noncomputable def unpack (x : Stream) : Stream := by
  classical
  exact fun i => if h : ∃ j, Match x i j then x h.choose else false

theorem picks (a : Physical x) (h : Match x i j) : unpack x i=x j := by
  classical
  obtain ⟨s,rfl⟩ := a
  unfold unpack
  rw [dite_eq_left (found ⟨s,rfl⟩ i)]
  obtain ⟨u,b⟩ := match_actual.mp h
  obtain ⟨v,c⟩ := match_actual.mp (found (x:=readColor s) ⟨s,rfl⟩ i).choose_spec
  exact congrArg (readColor s) (unique v u (c.trans b.symm))

theorem reads (s : State) : Follows s (unpack (readColor s)) :=
  fun _ a => (picks ⟨s,rfl⟩ (match_actual.mpr ⟨a,rfl⟩)).symm

theorem reassemble (a : Physical x) : expand (unpack x)=x := by
  obtain ⟨s,rfl⟩ := a
  exact (represents.mpr (reads s)).symm

theorem split (z : Stream) : unpack (expand z)=z :=
  injective (reassemble (physical z))

def scan (x : Stream) (i : Nat) : Nat → Option Bool
  | 0 => none
  | n+1 =>
    if start x n && size x n == i then some (x n) else scan x i n

theorem scan_yes (a : Physical x) (l : i<size x n) :
    scan x i n=some (unpack x i) := by
  obtain ⟨s,rfl⟩ := a
  rw [size_actual] at l
  induction n with
  | zero => exact (Nat.not_lt_zero _ l).elim
  | succ n ih =>
    rw [scan]
    split
    · rename_i flag
      have f : Match (readColor s) i n := by
        simpa only [Match,Bool.and_eq_true,beq_iff_eq] using flag
      exact congrArg some (picks ⟨s,rfl⟩ f).symm
    rename_i flag
    apply ih
    rw [advance] at l
    split at l
    · rename_i r
      have u := start_actual.mpr (fresh_iff.mp r)
      rw [u,size_actual] at flag
      simp at flag
      omega
    omega

theorem scan_no (s : State) (l : total s n≤i) :
    scan (readColor s) i n=none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan]
    split
    · rename_i flag
      have f : Match (readColor s) i n := by
        simpa only [Match,Bool.and_eq_true,beq_iff_eq] using flag
      obtain ⟨a,b⟩ := match_actual.mp f
      rw [advance,ite_eq_left (fresh_iff.mpr a),b] at l
      omega
    exact ih (Nat.le_trans (mono s (Nat.le_succ _)) l)

#print axioms found
#print axioms picks
#print axioms reads
#print axioms reassemble
#print axioms split
#print axioms scan_yes
#print axioms scan_no
end LangtonsAnt.Pigment.Chronicle
