import QuietSlabArea

/-!
# A quadratic area bound in the K stripes immediately behind a head

Assume the K stripes at depths 1,…,K were initially white and
strictly between the start and current coordinates. The area of
the newly black set in these stripes, summed from n−(2K+4) to
n+2K+5 inclusive, is at least 4K(K+3).
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Tubes
open Loans (Fresh Cross axis sign)
open BoardTrace (coord)

def back (C : Int) (up : Bool) (d : Nat) :=
  if up then C-(d:Int) else C+(d:Int)

def trail (C : Int) (up : Bool) : Nat → List Int
  | 0 => []
  | K+1 => back C up (K+1)::trail C up K

def lanes (s : State) (b up : Bool) (n K : Nat) :=
  trail (coord b (run s n).pos) up K

def Clear (s : State) (b up : Bool) (n K : Nat) :=
  axis s b up 0+(K:Int)<axis s b up n ∧ ∀ X∈lanes s b up n K, Fresh s b X

def mass (s : State) (b up : Bool) (n K : Nat) :=
  area (slab s b (lanes s b up n K)) (n-(2*K+4)) (n+2*K+6)

variable {s : State} {b up : Bool} {C X : Int} {n d K : Nat}

theorem mem_trail : X∈trail C up K ↔ ∃ d, 0<d ∧ d≤K ∧ X=back C up d := by
  induction K with
  | zero => simp [trail];omega
  | succ K ih =>
    rw [trail,List.mem_cons,ih]
    constructor
    · rintro (h|⟨d,hd,hk,h⟩)
      · exact ⟨K+1,by omega,Nat.le_refl _,h⟩
      exact ⟨d,hd,by omega,h⟩
    · rintro ⟨d,hd,hk,h⟩
      by_cases he : d=K+1
      · exact Or.inl (by rwa [←he])
      exact Or.inr ⟨d,hd,by omega,h⟩

theorem distinct (C : Int) (up : Bool) (K : Nat) : (trail C up K).Nodup := by
  induction K with
  | zero => exact List.nodup_nil
  | succ K ih =>
    rw [trail,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro h
    obtain ⟨d,_,hd,he⟩ := mem_trail.mp h
    unfold back at he
    split at he <;> omega

theorem depth_back (s : State) (b up : Bool) (n d : Nat) :
    Loans.depth s b (back (coord b (run s n).pos) up d) n=d := by
  unfold Loans.depth back
  split <;> omega

theorem signed_back (s : State) (b up : Bool) (n d : Nat) :
    sign up (back (coord b (run s n).pos) up d)=axis s b up n-(d:Int) := by
  unfold axis sign back
  cases up <;> simp <;> omega

theorem eligible (hc : Clear s b up n K) :
    ∀ X∈lanes s b up n K, Fresh s b X ∧ Cross s b X n ∧ Loans.depth s b X n≤K := by
  intro X hx
  refine ⟨hc.2 _ hx,?_⟩
  obtain ⟨d,hd,hk,rfl⟩ := mem_trail.mp hx
  have := hc.1
  have := signed_back s b up n d
  rw [depth_back]
  exact ⟨Loans.crossed (up:=up) (by omega) (by omega),hk⟩

theorem series (s : State) (b up : Bool) (n K : Nat) :
    weight s b n (lanes s b up n K)=4*K*(K+3) := by
  unfold lanes weight
  induction K with
  | zero => simp [trail]
  | succ K ih =>
    rw [trail,List.map_cons,List.sum_cons,depth_back,ih]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega

theorem quadratic (hc : Clear s b up n K) : 4*K*(K+3)≤mass s b up n K := by
  rw [←series s b up n K]
  exact window (distinct _ _ _) (eligible hc)

theorem population (f : FiniteState) (hc : Clear f.toState b up n K) :
    4*K*(K+3)≤area (fun m => (f.run m).black.length) (n-(2*K+4)) (n+2*K+6) := by
  rw [←series f.toState b up n K]
  exact finite f (distinct _ _ _) (eligible hc)

end LangtonsAnt.BlackCountBound.Sluice.Tubes
