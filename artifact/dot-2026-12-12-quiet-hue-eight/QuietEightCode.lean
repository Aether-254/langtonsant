import QuietEightInfer

/-!
# A fixed-length auxiliary message

Pack the first z−a−4 query flags, with natural subtraction;
set unrequested fields to false. The code lies in [0,2^k)
for k=max(0,z−a−4), and is reused at every snapshot.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueEight
open RangePower.Root.Phase (Hue)
open RankUnion (origin)
open HueDecode (Clock Counts counts first hit channel)
open XorArea (support)

def pack : Nat → (Nat → Bool) → Nat
  | 0,_ => 0
  | k+1,f => 2*pack k (fun i => f (i+1))+(if f 0 then 1 else 0)

def digit (v j : Nat) : Bool :=
  match j with
  | 0 => decide (v%2=1)
  | k+1 => digit (v/2) k

def unpack (o : Clock) (a v : Nat) : Flags :=
  fun C => digit v (first o a C-a)

def decode (o : Clock) (A B : Counts) (a z v i : Nat) :=
  answer o A B a z i (unpack o a v)

def Capacity (a z K : Nat) :=
  ∃ d : Clock → Counts → Counts → Nat → Nat → Nat,
    ∀ f : FiniteState, ∃ v<K, ∀ i, a≤i → i≤z →
      d (origin f.toState) (counts f.toState a) (counts f.toState z) v i=
        (support f.toState i).length

variable {o : Clock} {A B : Counts} {a z i j k : Nat}

theorem limit (k : Nat) (f : Nat → Bool) : pack k f<2^k := by
  induction k generalizing f with
  | zero => simp [pack]
  | succ k ih =>
    have := ih (fun i => f (i+1))
    rw [pack,Nat.pow_succ]
    split <;> omega

theorem extract (f : Nat → Bool) (hj : j<k) : digit (pack k f) j=f j := by
  induction k generalizing f j with
  | zero => omega
  | succ k ih =>
    rw [pack]
    cases j with
    | zero =>
      rw [digit]
      cases hh : f 0 <;> simp <;> omega
    | succ j =>
      rw [digit]
      have he : (2*pack k (fun i => f (i+1))+(if f 0 then 1 else 0))/2=
          pack k (fun i => f (i+1)) := by split <;> omega
      rw [he]
      exact ih (fun i => f (i+1)) (by omega)

noncomputable section

def payload (s : State) (a z i : Nat) :=
  if request (origin s) (counts s a) (counts s z) a z (channel (origin s) (a+i))
    then hit s (a+i) else false

def encode (s : State) (a z : Nat) := pack (z-a-4) (payload s a z)

theorem recovers (s : State) (a z : Nat) :
    Same (origin s) (counts s a) (counts s z) a z (unpack (origin s) a (encode s a z))
      (flags s a) := by
  intro C hc
  have ht := (HueDecode.range (origin s) a C).1
  have hr := (asked.mp hc).1
  rw [unpack,encode,extract _ (by omega),payload,Nat.add_sub_of_le ht,first_channel,
    ite_eq_left hc]
  rfl

theorem exact_code (s : State) (ha : a≤i) (hz : i≤z) (hg : z≤a+8) :
    decode (origin s) (counts s a) (counts s z) a z (encode s a z) i=(support s i).length :=
  ((equivalent.mpr (recovers s a z)) i ha hz).trans (correct s ha hz hg)

theorem upper (hg : z≤a+8) : Capacity a z (2^(z-a-4)) := by
  refine ⟨fun o A B => decode o A B a z,?_⟩
  intro f
  exact ⟨encode f.toState a z,limit _ _,fun i ha hz => exact_code f.toState ha hz hg⟩

end
end LangtonsAnt.BlackCountBound.Sluice.HueEight
