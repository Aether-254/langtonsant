import TriadProject
import TriadMass
import RankedPeek

/-!
# Three-lane signatures for the two-ended scan

A signature stores six near/far port counts. Its evolution is determined
by the lengths of the three lane words, independent of all matrix entries.
-/
namespace LangtonsAnt.RankPorts.Triad

structure Shape where
  i : Nat
  j : Nat
  k : Nat
  u : Nat
  v : Nat
  z : Nat
  deriving BEq, DecidableEq, Repr

def shape (f : Ports α) : Shape :=
  ⟨(f true .red).length, (f true .blue).length, (f true .gold).length,
    (f false .red).length, (f false .blue).length, (f false .gold).length⟩

def rotate (r : Rail) (x : Shape) : Shape :=
  match r with
  | .red => x
  | .blue => ⟨x.j,x.k,x.i,x.v,x.z,x.u⟩
  | .gold => ⟨x.k,x.i,x.j,x.z,x.u,x.v⟩

def total (x : Shape) := x.i + x.j + x.k
def valid (x : Shape) := x.i + x.j + x.k = x.u + x.v + x.z

theorem Models.lengths {f : Frontier} {u : Ports Int} (h : Models f u) (a : Bool) (b : Rail) :
    (f a b).length = (u a b).length := by
  obtain ⟨_, ht⟩ := h
  simpa using congrArg List.length (ht a b).exacts

theorem Models.shape_eq {f : Frontier} {u : Ports Int} (h : Models f u) :
    shape f = shape u := by simp [shape, h.lengths]

def triple (x y z : Nat) : Rail → Nat
  | .red => x
  | .blue => y
  | .gold => z

def nextSize (f : Frontier) (x y z : Nat) (s p a : Bool) (b : Rail) :=
  let c := previous s p a b
  triple x y z c - (f (!a) c).length

def nextShape (f : Frontier) (x y z : Nat) (s p : Bool) : Shape :=
  ⟨nextSize f x y z s p true .red, nextSize f x y z s p true .blue,
   nextSize f x y z s p true .gold, nextSize f x y z s p false .red,
   nextSize f x y z s p false .blue, nextSize f x y z s p false .gold⟩

theorem Placed.next_size {ts : List Int} {r : Proposal} {v : Row Int} {f : Frontier}
    (h : Placed ts r v) (hf : Models f (ports true v)) (s p a : Bool) (b : Rail) :
    nextSize f (r .red).length (r .blue).length (r .gold).length s p a b =
      (send s p (ports false v) a b).length := by
  simp only [nextSize, send, List.length_map, hf.lengths, ports]
  have he := port_sum (v (previous s p a b)) (!a)
  generalize previous s p a b = k at he ⊢
  cases k <;> simp only [triple, (h.lanesEq .red).size, (h.lanesEq .blue).size,
    (h.lanesEq .gold).size] <;> omega

theorem Placed.next_shape {ts : List Int} {r : Proposal} {v : Row Int} {f : Frontier}
    (h : Placed ts r v) (hf : Models f (ports true v)) (s p : Bool) :
    nextShape f (r .red).length (r .blue).length (r .gold).length s p =
      shape (send s p (ports false v)) := by
  simp only [nextShape, shape, h.next_size hf]

def compatible (p : Bool) (x y : Shape) : Bool :=
  laneOK p x.i x.u y.i y.u && laneOK p x.j x.v y.j y.v && laneOK p x.k x.z y.k y.z

theorem compatible_ok {v : Row Int} {p : Bool} (h : Legal p v) :
    compatible p (shape (ports true v)) (shape (ports false v)) = true := by
  have hx (r : Rail) := (Bool.and_eq_true_iff.mp
    (RankPorts.compatible_ok (v:=fun _ => v r) (p:=p) (fun _ => h r))).1
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hx .red,hx .blue⟩,hx .gold⟩

def shiftShape (s p : Bool) (x : Shape) : Shape :=
  if p then
    if s then ⟨x.v,x.z,x.u,x.i,x.j,x.k⟩ else ⟨x.z,x.u,x.v,x.i,x.j,x.k⟩
  else
    if s then ⟨x.u,x.v,x.z,x.j,x.k,x.i⟩ else ⟨x.u,x.v,x.z,x.k,x.i,x.j⟩

theorem shape_send (s p : Bool) (f : Ports Int) :
    shape (send s p f) = shiftShape s p (shape f) := by
  cases s <;> cases p <;>
    simp [shape, send, shiftShape, previous, jump, Rail.prev, Rail.next]

theorem shift_total (s p : Bool) (x : Shape) (h : valid x) : total (shiftShape s p x) = total x := by
  unfold valid at h
  cases s <;> cases p <;> simp [shiftShape, total] <;> omega

theorem shift_valid (s p : Bool) (x : Shape) (h : valid x) : valid (shiftShape s p x) := by
  unfold valid at h
  cases s <;> cases p <;> simp [shiftShape, valid] <;> omega

end LangtonsAnt.RankPorts.Triad
