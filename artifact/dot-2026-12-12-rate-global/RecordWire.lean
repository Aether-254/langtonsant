import RecordRigidity

/-!
# Inverting the lagged XOR code

Store the first P bits followed by n successive lag-P differences.
A FIFO of P bits suffices to read out the original n-bit window.
Trying P=1,…,L multiplies the number of candidates by just L.
-/
namespace LangtonsAnt.FinitePassage.Span.Signal
open Code

def window (f : Nat → Bool) (T n : Nat) : List Bool :=
  (List.range n).map (fun i => f (T+i))

theorem window_length (f : Nat → Bool) (T n : Nat) : (window f T n).length=n := by
  simp [window]

theorem window_count (f : Nat → Bool) (T n : Nat) :
    ((window f T n).filter id).length=count f T n := by
  rw [window,List.filter_map,List.length_map]
  rfl

theorem window_tail (f : Nat → Bool) (T n : Nat) :
    window f T (n+1)=f T::window f (T+1) n := by
  rw [window,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero,window]
  congr 2
  funext i
  simp only [Function.comp_apply]
  rw [show T+i.succ=T+1+i by omega]

theorem window_last (f : Nat → Bool) (T n : Nat) :
    window f T (n+1)=window f T n ++ [f (T+n)] := by
  rw [window,List.range_succ,List.map_append,window]
  rfl

def wire (f : Nat → Bool) (P T n : Nat) : List Bool :=
  window f T P ++ window (change f P) T n

theorem wire_length (f : Nat → Bool) (P T n : Nat) :
    (wire f P T n).length=n+P := by
  rw [wire,List.length_append,window_length,window_length,Nat.add_comm]

theorem wire_weight (f : Nat → Bool) (P T n : Nat) :
    ((wire f P T n).filter id).length≤P+count (change f P) T n := by
  rw [wire,List.filter_append,List.length_append,window_count,window_count]
  exact Nat.add_le_add_right (count_le _ _ _) _

def unwind : List Bool → List Bool → List Bool
  | [],_ => []
  | _::_,[] => []
  | bit::bs,x::xs => x::unwind bs (xs++[x ^^ bit])

def restore (P : Nat) (xs : List Bool) : List Bool := unwind (xs.drop P) (xs.take P)

theorem unwind_window (f : Nat → Bool) {P : Nat} (hp : 0<P) (T n : Nat) :
    unwind (window (change f P) T n) (window f T P)=window f T n := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    obtain _|P := P
    · omega
    rw [window_tail,window_tail f T P,unwind,change,←Bool.xor_assoc,Bool.xor_self,
      Bool.false_xor,show T+(P+1)=T+1+P by omega,←window_last,ih,window_tail]

theorem restore_wire (f : Nat → Bool) {P : Nat} (hp : 0<P) (T n : Nat) :
    restore P (wire f P T n)=window f T n := by
  rw [wire,restore,List.drop_left' (window_length _ _ _),List.take_left' (window_length _ _ _)]
  exact unwind_window f hp T n

def dictionary (L q n D : Nat) : List (List Bool) :=
  (List.range L).flatMap fun i => (catalogue q (n+(i+1)) D).map (restore (i+1))

theorem dictionary_length (L q n D : Nat) :
    (dictionary L q n D).length=L*2^D := by
  induction L with
  | zero => simp [dictionary]
  | succ L ih =>
    unfold dictionary at *
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.length_map,catalogue_length,Nat.succ_mul]

theorem dictionary_has {L q n D P T : Nat} {f : Nat → Bool} (hp : 0<P) (hl : P≤L)
    (hb : (n+P)/(2^q)+(q+1)*(P+count (change f P) T n)≤D) :
    window f T n∈dictionary L q n D := by
  obtain _|P := P
  · omega
  refine List.mem_flatMap.mpr ⟨P,List.mem_range.mpr hl,List.mem_map.mpr
    ⟨wire f (P+1) T n,?_,restore_wire f hp T n⟩⟩
  apply catalogue_has (wire_length _ _ _ _)
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (wire_weight _ _ _ _)) _) hb

end LangtonsAnt.FinitePassage.Span.Signal

#print axioms LangtonsAnt.FinitePassage.Span.Signal.restore_wire
#print axioms LangtonsAnt.FinitePassage.Span.Signal.dictionary_length
#print axioms LangtonsAnt.FinitePassage.Span.Signal.dictionary_has
