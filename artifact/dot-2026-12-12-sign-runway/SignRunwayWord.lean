import SignRunwayPad

/-!
# A local condition rules out a complementary pair of bit strings

The constraints below read indices 0 through look d inclusive.
They do not need to recognize all physically realizable strings.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def look (d : Nat) := 4*blocks d+2

structure Permitted (f : Nat → Prop) (d : Nat) : Prop where
  two : ∀ i, i+2≤look d → f i → ¬f (i+2)
  ban : ∀ i, i≤1 → ¬∀ k, k≤blocks d → f (i+4*k) ∧ f (i+4*k+1)

def Opposes (f g : Nat → Prop) (d : Nat) :=
  ∀ i, i≤look d → ¬(f i ↔ g i)

theorem permitted (s : State) (T d : Nat) : Permitted (Jump s T d) d := by
  constructor
  · exact fun _ _ he => he.apart
  intro i _ hh
  apply impossible (s:=s) (i:=T+i) (d:=d)
  intro k hk
  obtain ⟨h₀,h₁⟩ := hh k hk
  unfold Jump at h₀ h₁
  rw [←Nat.add_assoc] at h₀
  rw [←Nat.add_assoc,←Nat.add_assoc] at h₁
  exact ⟨h₀,h₁⟩

theorem Opposes.symm (h : Opposes f g d) : Opposes g f d :=
  fun _ hi he => h _ hi he.symm

theorem Opposes.other (h : Opposes f g d) (hi : i≤look d) (he : ¬f i) : g i :=
  Classical.byContradiction (fun hn => h i hi (iff_of_false he hn))

theorem Opposes.turn (h : Opposes f g d) (hf : Permitted f d)
    (hi : i+2≤look d) (he : f i) : g (i+2) :=
  h.other hi (hf.two i hi he)

theorem Opposes.move (h : Opposes f g d) (hf : Permitted f d) (hg : Permitted g d)
    (hi : i≤2) (he : f i) (hk : k≤blocks d) : f (i+4*k) := by
  induction k with
  | zero => exact he
  | succ k ih =>
    have hx := ih (by omega)
    have hp : i+4*k+2+2≤look d := by unfold look;omega
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact h.symm.turn hg hp (h.turn hf (by omega) hx)

theorem Opposes.no_pair (h : Opposes f g d) (hf : Permitted f d) (hg : Permitted g d)
    (hi : i≤1) (he : f i) (hu : f (i+1)) : False := by
  apply hf.ban i hi
  intro k hk
  rw [show i+4*k+1=i+1+4*k by omega]
  exact ⟨h.move hf hg (by omega) he hk,h.move hf hg (by omega) hu hk⟩

theorem Opposes.no_initial (h : Opposes f g d) (hf : Permitted f d)
    (hg : Permitted g d) (he : f 0) : False := by
  by_cases hx : f 1
  · exact h.no_pair hf hg (by omega) he hx
  have hv : 2≤look d := by unfold look;omega
  exact h.symm.no_pair (i:=1) hg hf (by omega)
    (h.other (by omega) hx) (h.turn hf hv he)

theorem compatible (hf : Permitted f d) (hg : Permitted g d) :
    ∃ i, i≤look d ∧ (f i ↔ g i) := by
  apply Classical.byContradiction
  intro hn
  have h : Opposes f g d := fun i hi he => hn ⟨i,hi,he⟩
  exact h.symm.no_initial hg hf
    (h.other (Nat.zero_le _) (h.no_initial hf hg))

theorem nearby (s z : State) (T U d : Nat) :
    ∃ i, i≤look d ∧ (Jump s T d i ↔ Jump z U d i) :=
  compatible (permitted s T d) (permitted z U d)

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway
