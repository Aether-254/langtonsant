import LoomWord

/-!
# Actual crossings, not just the landing subsequence

The cut indexed by Z separates rows Z-1 and Z. Both directions
count, and both endpoint positions must lie in the strip.
-/
namespace LangtonsAnt.Loom

def Across (Z : Int) (s : State) :=
  (s.pos.2 < Z ∧ Z ≤ (step s).pos.2) ∨ ((step s).pos.2 < Z ∧ Z ≤ s.pos.2)

instance (Z : Int) (s : State) : Decidable (Across Z s) := by
  unfold Across
  infer_instance

def trace (L Z : Int) (s : State) : Nat → Bits
  | 0 => []
  | n+1 => if Across Z s then outer L (step s).pos.1 :: trace L Z (step s) n
           else trace L Z (step s) n

def crossings (Z : Int) (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => (if Across Z s then 1 else 0) + crossings Z (step s) n

theorem trace_length (L Z : Int) (s : State) (n : Nat) :
    (trace L Z s n).length = crossings Z s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [trace,crossings]
    split <;> simp [ih,Nat.add_comm]

theorem no_cross {s : State} (hv : Vertical s) (Z : Int) : ¬ Across Z s := by
  unfold Across
  rw [mid hv]
  omega

theorem cross_raw {s : State} (hh : s.dir.horizontal = true) (Z : Int) :
    Across Z s ↔ raw (step s) = Z := by
  have h := (land hh).2
  cases hd : down (step s) <;> simp [Across,raw,hd] at h ⊢ <;> omega

theorem trace_cons {s : State} (hh : s.dir.horizontal = true) (L Z n)
    {xs : List State} (h : trace L Z (step s) n = word L Z xs) :
    trace L Z s (n+1) = word L Z (step s::xs) := by
  rw [trace,word,h]
  simp only [cross_raw hh]

theorem trace_vert {s : State} (hv : Vertical s) (L Z n) :
    trace L Z s n = word L Z (landings s (n/2)) := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 =>
      rw [trace,ite_eq_right (no_cross hv Z)]
      rfl
    | n+2 =>
      rw [trace,ite_eq_right (no_cross hv Z),show (n+2)/2=n/2+1 by omega,landings]
      exact trace_cons (s:=step s) (by simp [axis,show s.dir.horizontal=false from hv])
        L Z n (ih n (by omega) (vert_two hv))

theorem trace_clean {s : State} {L : Int} {n : Nat} (hw : Strip L s n) (Z : Int) :
    ¬ Bad banned (trace L Z s n) := by
  cases hd : s.dir.horizontal
  · have hv : Vertical s := hd
    rw [trace_vert hv]
    intro h
    apply clean (n:=n/2) hv (hw.trim (by omega)) Z
    rw [word]
    split
    · obtain ⟨u,hu,hf⟩ := h
      exact ⟨u,hu,List.infix_cons hf⟩
    · exact h
  · cases n with
    | zero => exact empty_clean (L:=L) (Z:=Z)
    | succ n =>
      have hv := vert_step hd
      rw [trace_cons hd L Z n (trace_vert hv L Z n)]
      exact clean hv (hw.tail 1 (by omega)) Z

/-- Every finite window inside four consecutive columns has at
most 21 vertical crossings of any given horizontal cut. -/
theorem twenty_one {s : State} {L : Int} {n : Nat} (hw : Strip L s n) (Z : Int) :
    crossings Z s n ≤ 21 := by
  rw [← trace_length L]
  exact Nat.le_of_lt_succ (cover_bound cover_checked (trace_clean hw Z))

end LangtonsAnt.Loom
