import SignTraceReader

/-!
# Cached finite rows and a single candidate return string

The default outside an array is immaterial to the proofs on its
valid indices. The candidate vector is built by successive pushes,
using the last cached bit to advance by one change indicator.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader.Buffer

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t A B C D : Nat}
  {u v : Nat → Bool} {f g : Nat → Prop} {p : Point}
  {F G : Film} {α : Type}

def get [Inhabited α] (xs : Array α) (i : Nat) :=
  if h : i<xs.size then xs[i] else default

def tab (n : Nat) (f : Nat → α) : Array α :=
  Array.ofFn (fun i : Fin n => f i.val)

theorem size_tab (n : Nat) (f : Nat → α) : (tab n f).size=n := by
  simp [tab]

theorem get_tab [Inhabited α] {f : Nat → α} (hi : i<n) :
    get (tab n f) i=f i := by
  simp [get,tab,hi]

theorem get_push [Inhabited α] (xs : Array α) (x : α) (hi : i<xs.size) :
    get (xs.push x) i=get xs i := by
  simp [get,hi,show i<xs.size+1 by omega,Array.getElem_push_lt hi]

theorem get_last [Inhabited α] (xs : Array α) (x : α) :
    get (xs.push x) xs.size=x := by
  simp [get]

def pass (u : Nat → Bool) : Nat → Array Bool
  | 0 => #[true]
  | n+1 =>
    let xs := pass u n
    let last := get xs n
    xs.push (if u n then !last else last)

theorem pass_size (u : Nat → Bool) (n : Nat) : (pass u n).size=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pass,Array.size_push,ih]

theorem pass_get (u : Nat → Bool) (hi : i≤n) :
    get (pass u n) i=trial u true i := by
  induction n generalizing i with
  | zero => rw [show i=0 by omega];rfl
  | succ n ih =>
    rw [pass]
    have hs := pass_size u n
    by_cases h : i≤n
    · rw [get_push _ _ (by omega : i<(pass u n).size)]
      exact ih h
    rw [show i=(pass u n).size by omega,get_last,hs,trial,ih (Nat.le_refl _)]

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader.Buffer
