import SignTraceRunway

/-!
# The finite admissibility check

This Boolean test implements only the two proved necessary
conditions on a row of consecutive-return bits. It does not
pretend to recognize realizable ant histories.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t A B C D : Nat}
  {u v : Nat → Bool} {f g : Nat → Prop} {p : Point}

def every (n : Nat) (u : Nat → Bool) := (List.range (n+1)).all u

theorem every_iff : every n u=true ↔ ∀ i, i≤n → u i=true := by
  simp only [every,List.all_eq_true,List.mem_range,Nat.lt_succ_iff]

def forbidden (d i : Nat) (u : Nat → Bool) :=
  every (blocks d) (fun k => u (i+4*k) && u (i+4*k+1))

def test (d : Nat) (u : Nat → Bool) :=
  every (look d-2) (fun i => !(u i && u (i+2))) &&
  every 1 (fun i => !(forbidden d i u))

def On (u : Nat → Bool) (i : Nat) := u i=true

theorem forbidden_iff : forbidden d i u=true ↔
    ∀ k, k≤blocks d → On u (i+4*k) ∧ On u (i+4*k+1) := by
  simp only [forbidden,every_iff,Bool.and_eq_true,On]

theorem negated (c : Bool) : (!c)=true ↔ ¬c=true := by cases c <;> simp

theorem test_iff : test d u=true ↔ Permitted (On u) d := by
  have hl : 2≤look d := by unfold look;omega
  simp only [test,Bool.and_eq_true,every_iff,negated,forbidden_iff]
  constructor
  · rintro ⟨ha,hb⟩
    constructor
    · exact fun i hi hx hy => ha i (by omega) ⟨hx,hy⟩
    exact hb
  intro h
  exact ⟨fun i hi ⟨hx,hy⟩ => h.two i (by omega) hx hy,h.ban⟩

theorem transfer (h : Permitted f d) (he : ∀ i, i≤look d → (f i ↔ g i)) :
    Permitted g d := by
  constructor
  · intro i hi ha hb
    exact h.two i hi ((he i (by omega)).mpr ha) ((he (i+2) hi).mpr hb)
  intro i hi hh
  apply h.ban i hi
  intro k hk
  obtain ⟨h₀,h₁⟩ := hh k hk
  exact ⟨(he _ (by unfold look;omega)).mpr h₀,(he _ (by unfold look;omega)).mpr h₁⟩

theorem test_eq (h : ∀ i, i≤look d → u i=v i) : test d u=test d v := by
  have he : ∀ i, i≤look d → (On u i ↔ On v i) :=
    fun i hi => by unfold On;rw [h i hi]
  apply Bool.eq_iff_iff.mpr
  rw [test_iff,test_iff]
  exact ⟨fun hh => transfer hh he,fun hh => transfer hh (fun i hi => (he i hi).symm)⟩

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader
