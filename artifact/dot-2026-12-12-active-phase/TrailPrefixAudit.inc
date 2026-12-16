import RecoveryPackedProof

/-!
A segmented replay of the strip-safe 52,421-step prefix. The guard is
definitionally the release's TrailSafe predicate in the unframed coordinates.
The endpoints are rechecked literals from the Phase49K2 family, not assumptions.
-/
namespace LangtonsAnt.RecoveryMask.Trail

def permit (fp : Point) : Bool :=
  let p := subPoint (rotatePoint .south fp) (8,16)
  decide (weight p ≤ 0 ∨ ¬(-2 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ 8))

def rotor := (highwaySeed.translate (8,16)).rotate .south

def initial : PackedState :=
  match packedRun 1401 rotor.toPacked with
  | none => rotor.toPacked
  | some p => canonical (flipped p)

def same (p t : PackedState) : Bool :=
  (p.bits == t.bits) && (p.pos == t.pos) && (p.dir == t.dir)

theorem same_ok {p t : PackedState} (h : same p t = true) : p = t := by
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  cases p; cases t; simp only at h
  rcases h with ⟨⟨rfl,rfl⟩,rfl⟩
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem start : afterFlip rotor 1401 (fun p => same p initial) = true := by
  decide +kernel

def check (guard : Point → Bool) (last : PackedState → Bool) : Nat → PackedState → Bool
  | 0,p => last p
  | n+1,p => decide (InBox p.pos) && guard p.pos && check guard last n p.step

theorem joinAt (N : Nat) {guard : Point → Bool} {last : PackedState → Bool}
    {p t : PackedState} {m n : Nat} (h : check guard (fun s => same s t) m p = true)
    (e : check guard last n t = true) (hn : m+n=N) :
    check guard last N p = true := by
  subst N
  induction m generalizing p with
  | zero =>
    have hpt : p = t := same_ok h
    rw [Nat.zero_add,hpt]; exact e
  | succ m ih =>
    rw [check,Bool.and_eq_true] at h
    rw [Nat.succ_add,check,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

def target (p : PackedState) : Bool :=
  quickAgreement (-26) p (highwaySeed.translate (-47,21))

end LangtonsAnt.RecoveryMask.Trail
