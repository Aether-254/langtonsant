import SignReaderTest

/-!
# Recovering an entire bit row from change indicators

Trial with initial true produces one candidate. The only other
candidate is complementary to it. The local test accepts the true
candidate exactly when the actual initial event is true.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t A B C D : Nat}
  {u v : Nat → Bool} {f g : Nat → Prop} {p : Point}

def trial (u : Nat → Bool) (b₀ : Bool) : Nat → Bool
  | 0 => b₀
  | i+1 => if u i then !(trial u b₀ i) else trial u b₀ i

def seedBit (d : Nat) (u : Nat → Bool) := test d (trial u true)

def readRow (d : Nat) (u : Nat → Bool) := trial u (seedBit d u)

def Relays (f : Nat → Prop) (u : Nat → Bool) :=
  ∀ i, f (i+1) ↔ (if u i then ¬f i else f i)

theorem relay_trial (u : Nat → Bool) (b₀ : Bool) : Relays (On (trial u b₀)) u := by
  intro i
  unfold On
  rw [trial]
  cases h : u i <;> simp

theorem Relays.same (h : Relays f u) (g' : Relays g u) (he : f i ↔ g i)
    (j : Nat) : f j ↔ g j := by
  have hu (k : Nat) : (f k ↔ g k) ↔ (f (k+1) ↔ g (k+1)) := by
    rw [h k,g' k]
    cases hx : u k <;> by_cases hf : f k <;> by_cases hg : g k <;> simp [hf,hg]
  exact spread (q:=fun k => f k ↔ g k) hu he j

theorem seed_iff (h : Relays f u) (hp : Permitted f d) :
    seedBit d u=true ↔ f 0 := by
  unfold seedBit
  rw [test_iff]
  have ht := relay_trial u true
  have hv : On (trial u true) 0 := rfl
  constructor
  · intro hh
    obtain ⟨i,_,he⟩ := compatible hp hh
    exact (h.same ht he 0).mpr hv
  intro he
  exact transfer hp (fun i _ => h.same ht (iff_of_true he hv) i)

theorem row_iff (h : Relays f u) (hp : Permitted f d) (i : Nat) :
    readRow d u i=true ↔ f i :=
  (relay_trial u (seedBit d u)).same h (i:=0) (seed_iff h hp) i

theorem trial_eq {b₀ b₁ : Bool} (hb : b₀=b₁)
    (h : ∀ k, k<i → u k=v k) : trial u b₀ i=trial v b₁ i := by
  induction i with
  | zero => exact hb
  | succ i ih => rw [trial,trial,h i (by omega),ih (fun k hk => h k (by omega))]

theorem row_eq (h : ∀ k, k<max i (look d) → u k=v k) :
    readRow d u i=readRow d v i := by
  have hb : seedBit d u=seedBit d v :=
    test_eq (fun a ha => trial_eq rfl (fun k hk => h k (by omega)))
  exact trial_eq hb (fun k hk => h k (by omega))

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader
