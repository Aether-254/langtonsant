import FoldHorizon

/-!
# Executable detection on a single deterministic graph

The only parameters used by graph traversal are the horizon B, the
initial list, and the number of edges. On closure one reads off the
actual rise and period. Every reported result is sound, even if the
input horizon is small. Completeness at a specified (v,P) holds when
P ≤ B+2(m−1).
-/

namespace LangtonsAnt.FreshPieces.Fold

structure ColumnCursor where
  mark : List Int
  height : Int
  time : Nat
  valid : Bool

def track (B : Nat) (l : List Int) : Nat → ColumnCursor
  | 0 => ⟨l,0,0,true⟩
  | n+1 =>
    let c := track B l n
    ⟨advance B c.mark,c.height+rise B c.mark,c.time+delay B c.mark,
      c.valid && live B c.mark⟩

def circuit (B : Nat) (l : List Int) (n : Nat) : Option (Point × Nat) :=
  let c := track B l n
  if 0<n ∧ c.valid=true ∧ c.mark=l then some ((n,c.height),c.time) else none

variable {v : Point} {P B n : Nat} {l : List Int}

theorem track_spec (B : Nat) (l : List Int) (n : Nat) :
    (track B l n).mark=climb B l n ∧
    (track B l n).height=winding B l n ∧ (track B l n).time=elapsed B l n ∧
    ((track B l n).valid=true ↔ ∀ j, j<n → live B (climb B l j)=true) := by
  induction n with
  | zero => simp [track,climb,winding,elapsed]
  | succ n ih =>
    obtain ⟨ha,hy,ht,hv⟩ := ih
    simp only [track,climb,winding,elapsed,ha,hy,ht,Bool.and_eq_true,hv,true_and]
    constructor
    · rintro ⟨hg,hl⟩ j hj
      by_cases he : j=n
      · rwa [he]
      exact hg _ (by omega)
    exact fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩

theorem circuit_iff : circuit B l n=some (v,P) ↔
    0<n ∧ (∀ j, j<n → live B (climb B l j)=true) ∧ climb B l n=l ∧
    ((n:Int),winding B l n)=v ∧ elapsed B l n=P := by
  obtain ⟨ha,hy,ht,hv⟩ := track_spec B l n
  simp only [circuit,ha,hy,ht,hv]
  split
  · next h =>
      obtain ⟨hn,hg,hc⟩ := h
      rw [Option.some.injEq,Prod.mk.injEq]
      exact ⟨fun x => ⟨hn,hg,hc,x⟩,fun x => x.2.2.2⟩
  · next h =>
      exact ⟨fun x => by contradiction,
        fun x => (h ⟨x.1,x.2.1,x.2.2.1⟩).elim⟩

theorem live_chain (h : ∀ j, j≤n → live B (climb B l j)=true) :
    Prospects B n l (climb B l n) (winding B l n) (elapsed B l n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    have hc : settled B (advance B (climb B l n))=true :=
      settled_iff.mpr (live_iff.mp (h _ (Nat.le_refl _))).1
    exact .snoc (ih (fun j hj => h j (by omega))) (live_prospect (h n (by omega)) hc)

theorem circuit_sound (h : circuit B l n=some (v,P)) : test v P l=true := by
  obtain ⟨hn,hv,ha,rfl,rfl⟩ := circuit_iff.mp h
  have hh : ∀ j, j≤n → live B (climb B l j)=true := by
    intro j hj
    by_cases he : j=n
    · rw [he,ha]
      exact hv 0 hn
    exact hv j (by omega)
  have hp := live_chain hh
  rw [ha] at hp
  exact hp.to_test hn

theorem test_circuit (ht : test v P l=true) (hb : P≤B+2*(v.1.toNat-1)) :
    circuit B l v.1.toNat=some (v,P) := by
  have hm := (test_positive ht).1
  obtain ⟨ha,hy,he⟩ := test_horizon_cycle ht hb
  exact circuit_iff.mpr ⟨by omega,fun j _ => test_horizon_live ht hb j,ha,
    Prod.ext (Int.toNat_of_nonneg (Int.le_of_lt hm)) hy,he⟩

theorem test_iff_circuit (hb : P≤B+2*(v.1.toNat-1)) :
    test v P l=true ↔ circuit B l v.1.toNat=some (v,P) :=
  ⟨fun ht => test_circuit ht hb,circuit_sound⟩

#print axioms track_spec
#print axioms circuit_iff
#print axioms circuit_sound
#print axioms test_iff_circuit

end LangtonsAnt.FreshPieces.Fold
