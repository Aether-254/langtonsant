import MeridianDouble
import PeriodicWordRealization

/-!
# An executable prefilter for periodic words

The alternate shoulder is compared in the full two-sided quotient,
using the unique candidate integer period shift. Merely having some
other occurrence at the adjacent rank is insufficient.
-/
namespace LangtonsAnt.Oblique.Meridian
variable {w : Nat → Bool} {P a b i t j : Nat} {d : Direction}

def side (d : Direction) (p : Point) : Point := move (move p d.right) d

def prior (v p q : Point) (i j : Nat) : Bool :=
  decide (j<i ∧ p=q) ||
    (decide (0<priorShift v p q) &&
      decide (p=addPoint q (scalePoint v (priorShift v p q))))

def hasEarlier (P : Nat) (w : Nat → Bool) (i : Nat) (d : Direction) : Bool :=
  (List.range P).any fun j => prior (wordDrift P w) (wordPos w j) (side d (wordPos w i)) i j

private theorem heading (hc : ConsistentWord P w) (k i : Nat) (hi : i<P) :
    (wordTrace (repeatWord P w) (P*k+i)).2=(wordTrace w i).2 := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add,repeatWord_trace w (Nat.le_of_lt hi)]
  | succ k ih =>
    rw [show P*(k+1)+i=P*k+i+P by rw [Nat.mul_succ];omega,repeatWord_trace_period hc.1]
    exact ih

theorem coordinates (hc : ConsistentWord P w) (hp : 0<P) (t : Nat) :
    (run (wordRealization P w) t).pos =
      addPoint (scalePoint (wordDrift P w) (↑(2*P+t/P : Nat))) (wordPos w (t%P)) ∧
    (run (wordRealization P w) t).dir = (wordTrace w (t%P)).2 := by
  have hi := Nat.mod_lt t hp
  have ht : P*(2*P)+t=P*(2*P+t/P)+t%P := by
    rw [Nat.mul_add]
    have := Nat.div_add_mod t P
    omega
  rw [hc.realization_run hp,ht]
  refine ⟨?_,heading hc _ _ hi⟩
  change wordPos (repeatWord P w) (P*(2*P+t/P)+t%P)=_
  have hf : wordPos (repeatWord P w) (t%P)=wordPos w (t%P) :=
    congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt hi))
  rw [repeatWord_pos_blocks hc.1,hf]
  apply Prod.ext <;> simp only [addPoint] <;> omega

theorem rank (hc : ConsistentWord P w) (hp : 0<P)
    (hv : linear a b (wordDrift P w)=0) (t : Nat) :
    linear a b (run (wordRealization P w) t).pos=linear a b (wordPos w (t%P)) := by
  rw [(coordinates hc hp t).1]
  let k : Int := ↑(2*P+t/P : Nat)
  have hz : k*linear a b (wordDrift P w)=0 := by rw [hv,Int.mul_zero]
  change linear a b (addPoint (scalePoint _ k) _)=_
  simp only [linear,addPoint,scalePoint,Int.mul_add,Int.mul_left_comm (a:Int) k,
    Int.mul_left_comm (b:Int) k] at hz ⊢
  omega

theorem earlier (hc : ConsistentWord P w) (hp : 0<P) (hj : j<t)
    (he : (run (wordRealization P w) j).pos=side d (run (wordRealization P w) t).pos) :
    hasEarlier P w (t%P) d=true := by
  apply List.any_eq_true.mpr
  refine ⟨j%P,List.mem_range.mpr (Nat.mod_lt _ hp),?_⟩
  rw [(coordinates hc hp j).1,(coordinates hc hp t).1,side,move_addPoint,move_addPoint] at he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  have hq := Nat.div_le_div_right (Nat.le_of_lt hj) (c := P)
  simp only [prior,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  by_cases hh : j/P=t/P
  · left
    have hj' := Nat.div_add_mod j P
    have ht' := Nat.div_add_mod t P
    rw [hh] at hj'
    refine ⟨by omega,?_⟩
    rw [hh] at hx hy
    apply Prod.ext <;> simp only [side,addPoint] at hx hy ⊢ <;> omega
  · right
    let m := t/P-j/P
    have h₀ : (m:Int) = ↑(2*P+t/P : Nat) - ↑(2*P+j/P : Nat) := by unfold m;omega
    have hs : wordPos w (j%P) =
        addPoint (side d (wordPos w (t%P))) (scalePoint (wordDrift P w) m) := by
      apply Prod.ext <;> simp only [side,addPoint,scalePoint,h₀,Int.sub_mul] at hx hy ⊢ <;> omega
    rw [priorShift_eq hc.2.1 hs]
    exact ⟨by unfold m;omega,hs⟩

#print axioms coordinates
#print axioms earlier
end LangtonsAnt.Oblique.Meridian

namespace LangtonsAnt.Oblique.Meridian
variable {w : Nat → Bool} {P a b i t j W : Nat} {B : Int} {d : Direction}

def bit (P : Nat) (w : Nat → Bool) (i offset : Nat) : Bool :=
  w ((P*2+i+offset-2)%P)

/-- Either BWWWWB or a white start with an earlier south-east
(north-west on the lower edge) neighbouring apex. -/
def turnOK (P : Nat) (w : Nat → Bool) (i : Nat) (d : Direction) : Bool :=
  decide ((wordTrace w i).2=d ∧ bit P w i 1=false ∧ bit P w i 2=false ∧
    bit P w i 3=false ∧
      ((bit P w i 0=true ∧ bit P w i 4=false ∧ bit P w i 5=true) ∨
       (bit P w i 0=false ∧ hasEarlier P w i d=true)))

def inspect (P : Nat) (w : Nat → Bool) (a b : Nat) (B : Int) (W : Nat) : Bool :=
  (List.range P).all fun i =>
    let z := linear a b (wordPos w i)
    decide ((B+W+(max a b : Nat)<z+2*(min a b : Nat) → turnOK P w i .east=true) ∧
      (z+(max a b : Nat)<B+2*(min a b : Nat) → turnOK P w i .west=true))

private theorem roll (hi : i<P) (k : Nat) :
    (P*k+(P*2+i)) % P=i := by
  rw [Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod,
    Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hi]

private theorem rolled (hc : ConsistentWord P w) (hp : 0<P) (k i off : Nat) :
    readColor (wordRealization P w) (P*k+(P*2+i)+off-2)=bit P w i off := by
  rw [hc.realization_reads hp,bit,show P*k+(P*2+i)+off-2=P*k+(P*2+i+off-2) by omega,
      Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]

private theorem turn_check (hc : ConsistentWord P w) (hp : 0<P) (hi : i<P) (k : Nat)
    (h : Choice (wordRealization P w) (P*k+(P*2+i)) d) : turnOK P w i d=true := by
  let t := P*k+(P*2+i)
  have ht : t%P=i := roll hi k
  have hr (off : Nat) : readColor (wordRealization P w) (t+off-2)=bit P w i off :=
    rolled hc hp k i off
  have hd := h.1.enter
  rw [(coordinates hc hp t).2,ht] at hd
  unfold turnOK
  apply decide_eq_true
  rw [←hr 0,←hr 1,←hr 2,←hr 3,←hr 4,←hr 5,
    show t+0-2=t-2 by omega, show t+1-2=t-1 by omega,show t+2-2=t by omega,
    show t+3-2=t+1 by omega,show t+4-2=t+2 by omega,show t+5-2=t+3 by omega]
  refine ⟨hd,h.1.pre,h.1.atSite,h.1.post,?_⟩
  cases hb : readColor (wordRealization P w) (t-2) with
  | true =>
    have hh := h.1.double hb
    exact .inl ⟨rfl,hh.second.post,hh.finish⟩
  | false =>
    refine .inr ⟨rfl,?_⟩
    rcases h.2 with hh | ⟨j,hj,he⟩
    · have := hh.start
      change readColor _ (t-2)=true at this
      rw [hb] at this
      contradiction
    rw [←ht]
    exact earlier hc hp (show j<t by unfold t; omega) he

/-- An inexpensive, finite necessary condition on the period itself.
The phase scanner compares the earlier neighbouring vertex modulo
the full drift vector, and respects the chronological order. -/
theorem inspect_of_consistent (ha : 0<a) (hb : 0<b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w)=0)
    (hs : ∀ i, i<P → B≤linear a b (wordPos w i) ∧ linear a b (wordPos w i)≤B+W) :
    inspect P w a b B W=true := by
  have hp : 0<P := by
    cases P with
    | zero => exact (hc.2.1 rfl).elim
    | succ n => omega
  have ht : Tube (wordRealization P w) 0 a b B W := by
    intro i _
    rw [rank hc hp hv]
    exact hs _ (Nat.mod_lt _ hp)
  obtain ⟨N,hN⟩ := ht.rim_options ha hb (wordRealization_finite P w)
  unfold inspect
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  have hn := hN (P*N+(P*2+i)) (by have := Nat.le_mul_of_pos_left N hp;omega)
  rw [rank hc hp hv,roll hi' N] at hn
  apply decide_eq_true
  exact ⟨fun h => turn_check hc hp hi' N (hn.1 h),fun h => turn_check hc hp hi' N (hn.2 h)⟩

#print axioms inspect_of_consistent
end LangtonsAnt.Oblique.Meridian

/-!
# Interlocking square factors at both recurrent extremes

No primitivity condition on the normal, no width estimate and no period
assumption are needed. First trim a strip to the exact, recurring late
range of its rank; then use the local corner theorem on that range.
-/
namespace LangtonsAnt.Oblique
open Meridian

variable {s : State} {a b W T : Nat} {B : Int}

def Meridian.Recurs (s : State) (a b : Nat) (z : Int) : Prop :=
  ∀ M, ∃ t, M≤t ∧ linear a b (run s t).pos=z

theorem Tube.recurrent_levels (h : Tube s T a b B W) :
    ∃ (S : Nat) (L : Int) (V : Nat), T≤S ∧ B≤L ∧ L+V≤B+W ∧ Tube s S a b L V ∧
      Recurs s a b L ∧ Recurs s a b (L+V) := by
  induction W generalizing T B with
  | zero =>
    have he : Recurs s a b B := by
      intro M
      refine ⟨T+M,by omega,?_⟩
      have := h (T+M) (by omega)
      omega
    exact ⟨T,B,0,by omega,by omega,by omega,h,he,by simpa using he⟩
  | succ W ih =>
    by_cases hl : Recurs s a b B
    · by_cases hu : Recurs s a b (B+(W+1 : Nat))
      · exact ⟨T,B,W+1,by omega,by omega,by omega,h,hl,hu⟩
      simp only [Recurs,Classical.not_forall,not_exists,not_and] at hu
      obtain ⟨M,hM⟩ := hu
      have h' : Tube s (T+M) a b B W := by
        intro i hi
        have := h i (by omega)
        have hh := hM i (by omega)
        omega
      obtain ⟨S,L,V,h₁,h₂,h₃,hs,h₄,h₅⟩ := ih h'
      exact ⟨S,L,V,by omega,h₂,by omega,hs,h₄,h₅⟩
    simp only [Recurs,Classical.not_forall,not_exists,not_and] at hl
    obtain ⟨M,hM⟩ := hl
    have h' : Tube s (T+M) a b (B+1) W := by
      intro i hi
      have := h i (by omega)
      have hh := hM i (by omega)
      omega
    obtain ⟨S,L,V,h₁,h₂,h₃,hs,h₄,h₅⟩ := ih h'
    exact ⟨S,L,V,by omega,by omega,by omega,hs,h₄,h₅⟩

/-- The upper and lower extremes have arbitrarily late overlapping
square tours, with opposite headings. In particular the six-letter
factor BWWWWB is forced in both directions. -/
theorem Tube.recurrent_double (h : Tube s T a b B W) (hb : 0<b) (hab : b<a)
    (ha : a<2*b) (hf : FiniteSupport s.board) :
    ∃ (S : Nat) (L : Int) (V : Nat), T≤S ∧ B≤L ∧ L+V≤B+W ∧ Tube s S a b L V ∧
      ∀ M, ∃ i j, M≤i ∧ i+6≤j ∧
        linear a b (run s i).pos=L+V ∧ Double s i .east ∧
        linear a b (run s j).pos=L ∧ Double s j .west := by
  obtain ⟨S,L,V,h₁,h₂,h₃,hs,hl,hu⟩ := h.recurrent_levels
  obtain ⟨N,hN⟩ := hs.double_corners hb hab ha hf
  refine ⟨S,L,V,h₁,h₂,h₃,hs,fun M => ?_⟩
  obtain ⟨i,hi,hei⟩ := hu (N+M)
  obtain ⟨j,hj,hej⟩ := hl (i+6)
  exact ⟨i,j,by omega,hj,hei,(hN i (by omega)).1 hei,hej,(hN j (by omega)).2 hej⟩

theorem Tube.recurrent_choices (h : Tube s T a b B W) (ha : 0<a) (hb : 0<b)
    (hc : max a b<2*min a b) (hf : FiniteSupport s.board) :
    ∃ (S : Nat) (L : Int) (V : Nat), T≤S ∧ B≤L ∧ L+V≤B+W ∧ Tube s S a b L V ∧
      ∀ M, ∃ i j, M≤i ∧ i+6≤j ∧
        linear a b (run s i).pos=L+V ∧ Choice s i .east ∧
        linear a b (run s j).pos=L ∧ Choice s j .west := by
  obtain ⟨S,L,V,h₁,h₂,h₃,hs,hl,hu⟩ := h.recurrent_levels
  obtain ⟨N,hN⟩ := hs.rim_options ha hb hf
  refine ⟨S,L,V,h₁,h₂,h₃,hs,fun M => ?_⟩
  obtain ⟨i,hi,hei⟩ := hu (N+M)
  obtain ⟨j,hj,hej⟩ := hl (i+6)
  exact ⟨i,j,by omega,hj,hei,(hN i (by omega)).1 (by omega),hej,
    (hN j (by omega)).2 (by omega)⟩

#print axioms Tube.recurrent_levels
#print axioms Tube.recurrent_double
#print axioms Tube.recurrent_choices
end LangtonsAnt.Oblique
