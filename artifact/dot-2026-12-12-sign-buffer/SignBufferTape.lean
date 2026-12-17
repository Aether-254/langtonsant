import SignBufferStage

/-!
# Packing the finite observation tape

Column j>0 contains the parity of every (4j+2)-query window
in a box of length L. The decoder only asks for positive columns
through floor((n−1)/4). Arrays out of range have an arbitrary default.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader.Buffer

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t A B C D : Nat}
  {u v : Nat → Bool} {f g : Nat → Prop} {p : Point}
  {F G : Film} {α : Type}

abbrev Tape := Array (Array Bool)

def col (F : Film) (L k : Nat) :=
  tab (L+1-(4*k+2)) (fun i => F i k)

def pack (F : Film) (L : Nat) : Nat → Tape
  | 0 => #[]
  | k+1 => (pack F L k).push (col F L (k+1))

def unpack (xs : Tape) : Film :=
  fun i k => if k=0 then false else get (get xs (k-1)) i

def fields (xs : Tape) := (xs.toList.map Array.size).sum

theorem slots (F : Film) (L k : Nat) : (pack F L k).size=k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pack,Array.size_push,ih]

theorem col_size (F : Film) (L k : Nat) :
    (col F L k).size=L+1-(4*k+2) := size_tab _ _

theorem row_at (F : Film) (L : Nat) (hj : 0<j) (hk : j≤k) :
    get (pack F L k) (j-1)=col F L j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [pack]
    have hr := slots F L k
    by_cases h : j≤k
    · rw [get_push _ _ (by omega : j-1<(pack F L k).size)]
      exact ih h
    rw [show j-1=(pack F L k).size by omega,get_last,show j=k+1 by omega]

theorem covered (F : Film) (L n : Nat) : Know (unpack (pack F L ((n-1)/4))) F L n := by
  intro i k hk hn hl
  unfold unpack
  rw [ite_eq_right (by omega : k≠0),row_at _ _ hk (by omega)]
  exact get_tab (by omega : i<L+1-(4*k+2))

theorem fields_push (xs : Tape) (x : Array Bool) :
    fields (xs.push x)=fields xs+x.size := by
  simp [fields]

theorem count_fields (F : Film) (h : 0<k → 4*k+1≤L) :
    fields (pack F L k) + 2*k*k+3*k = k*L := by
  induction k with
  | zero => simp [fields,pack]
  | succ k ih =>
    have hx := h (by omega)
    have hy := ih (by omega)
    rw [pack,fields_push,col_size]
    simp only [Nat.succ_mul,Nat.mul_succ,Nat.add_mul,Nat.zero_mul] at hy ⊢
    omega

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader.Buffer
