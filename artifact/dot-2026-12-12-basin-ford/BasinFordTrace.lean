import BasinFordWeave

/-! Sharpness, exact colors, and motion for prescribed choices. -/
namespace LangtonsAnt.Basin.Ford.Weave
open Ripple.Fibre Spray

theorem infinite (b : Nat → Bool) : ¬FiniteSupport (seed b).board := by
  intro hf
  obtain ⟨X,_,hc⟩ := DiagonalStrip.fresh_east_cut hf
  have hh : ink b ((X.toNat:Int),dot b X.toNat)=false :=
    hc ((X.toNat:Int),dot b X.toNat) (by dsimp;omega)
  rw [marker] at hh
  contradiction

theorem advance (b : Nat → Bool) : Forward (seed b) 0 := by
  intro k
  rw [Nat.zero_add]
  exact ⟨(entry b k).heading,by rw [(entry b k).pos];simp [seed]⟩

theorem each (b : Nat → Bool) (i : Nat) : Fresh (seed b) i :=
  Straight.fresh (s:=seed b) (fun _ => (advance b).stride (Nat.zero_le _)) i

theorem range (b : Nat → Bool) (n : Nat) : volume (seed b) n=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [(counted _ _).mpr (each _ _),ih]

theorem reaches (b : Nat → Bool) (P : Nat) : Grows (volume (seed b)) P P :=
  ⟨0,fun n _ => by rw [range,range]⟩

theorem black_pairs (b : Nat → Bool) (k : Nat) : initiallyBlack (seed b) (2*k)=k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he (i : Nat) : blackTest (seed b) i=readColor (seed b) i := by
      apply Bool.eq_iff_iff.mpr
      rw [test]
      exact ⟨And.right,fun h => ⟨each b _,h⟩⟩
    rw [Nat.mul_succ,count_step,count_step,ih,he,he,(colors b k).1,(colors b k).2]
    cases b k <;> simp

def Repeats (b : Nat → Bool) (m : Nat) := ∀ k, b (k+m)=b k

variable {b : Nat → Bool} {m : Nat} {v : Point}

theorem Repeats.height (h : Repeats b m) (k : Nat) : level b (k+m)=level b k+level b m := by
  induction k with
  | zero => simp [level]
  | succ k ih =>
    rw [show k.succ+m=k+m+1 by omega,level,h,ih,level]
    omega

theorem Repeats.moves (h : Repeats b m) : HighwayFrom (seed b) 0 (2*m) ((m:Int),level b m) := by
  intro n _
  obtain ⟨k,hk⟩ : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
  rcases hk with rfl|rfl
  · rw [←Nat.mul_add,(entry _ _).pos,(entry _ _).heading,(entry _ _).pos,(entry _ _).heading,
      h.height,Int.natCast_add]
    exact ⟨rfl,rfl⟩
  · rw [show 2*k+1+2*m=2*(k+m)+1 by omega,(odd _ _).1,(odd _ _).2,(odd _ _).1,
      (odd _ _).2,h,show k+m+1=k+1+m by omega,h.height,Int.natCast_add]
    exact ⟨rfl,rfl⟩

theorem moves_iff : HighwayFrom (seed b) 0 (2*m) v ↔
    Repeats b m ∧ v=((m:Int),level b m) := by
  constructor
  · intro h
    constructor
    · intro k
      have hh := h.reads_periodic (Nat.zero_le (2*k))
      rwa [←Nat.mul_add,(colors _ _).1,(colors _ _).1] at hh
    · have hh := (h 0 (Nat.zero_le _)).1
      rw [Nat.zero_add,(entry _ _).pos,run_zero] at hh
      simpa only [seed,Int.zero_add] using hh.symm
  · rintro ⟨h,rfl⟩
    exact h.moves

end LangtonsAnt.Basin.Ford.Weave
