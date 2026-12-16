import SpindleUnique

/-!
# A bounded one-edge-at-a-time first return with early stopping
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run

/-- Feed each defined edge once along this walk. A missing edge or
    exhausted fuel is a miss; stop at the first return to z. -/
def chase (f : Nat → Option Nat) (z : Nat) : Nat → Nat → Option Nat
  | 0,_ => none
  | n+1,y =>
    match f y with
    | none => none
    | some w =>
      if w=z then some 1 else (chase f z n w).map Nat.succ

def Arrive (f : Nat → Option Nat) (z y k : Nat) :=
  0<k ∧ walk f y k=some z ∧ ∀ j, 0<j → walk f y j=some z → k≤j

variable {f : Nat → Option Nat} {n k z y w : Nat}

theorem direct (he : f y=some z) : Arrive f z y k ↔ k=1 := by
  have hh : walk f y 1=some z := he
  constructor
  · rintro ⟨hk,_,hm⟩
    have := hm 1 (by decide) hh
    omega
  rintro rfl
  exact ⟨by decide,hh,fun _ h _ => h⟩

theorem indirect (he : f y=some w) (hn : w≠z) :
    Arrive f z y (k+1) ↔ Arrive f z w k := by
  constructor
  · rintro ⟨_,hh,hm⟩
    rw [walk_next,he,Option.bind_some] at hh
    refine ⟨?_,hh,fun j _ hj => ?_⟩
    · cases k with
      | zero => exact (hn (Option.some.inj hh)).elim
      | succ => omega
    have := hm (j+1) (by omega) (by rw [walk_next,he,Option.bind_some,hj])
    omega
  rintro ⟨hk,hh,hm⟩
  refine ⟨by omega,by rw [walk_next,he,Option.bind_some,hh],?_⟩
  rintro (_|j) hj hx
  · omega
  rw [walk_next,he,Option.bind_some] at hx
  have hp : 0<j := by
    cases j with
    | zero => exact (hn (Option.some.inj hx)).elim
    | succ => omega
  have := hm j hp hx
  omega

theorem chase_iff : chase f z n y=some k ↔ k≤n ∧ Arrive f z y k := by
  induction n generalizing y k with
  | zero =>
    constructor
    · intro h;contradiction
    rintro ⟨h,hh,_⟩;omega
  | succ n ih =>
    rw [chase]
    cases he : f y with
    | none =>
      constructor
      · intro h;contradiction
      rintro ⟨_,hp,hk,_⟩
      cases k with
      | zero => omega
      | succ k => rw [walk_next,he] at hk;contradiction
    | some w =>
      by_cases hn : w=z
      · subst w
        rw [direct he]
        simp [eq_comm]
        omega
      simp only [ite_eq_right hn]
      cases k with
      | zero => simp [Arrive]
      | succ k =>
        rw [indirect he hn,Option.map_eq_some_iff]
        simp [ih]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.direct
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.indirect
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.chase_iff
