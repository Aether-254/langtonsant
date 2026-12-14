import FoldBitScan

/-!
# Executable graph traversal with early rejection

Use one bit-backed observation per column. A dead vertex rejects the
walk immediately. The result agrees with the natural-list graph at
all horizons and lengths, including zero.
-/

namespace LangtonsAnt.FreshPieces.Fold.Code

def route (B : Nat) (l : List Int) : Nat → Option ColumnCursor
  | 0 => some ⟨l,0,0,true⟩
  | n+1 =>
    match route B l n with
    | none => none
    | some c =>
      let z := observe B c.mark
      if z.valid then some ⟨z.mark,c.height+z.height,c.time+z.time,true⟩ else none

def find (B : Nat) (l : List Int) (n : Nat) : Option (Point × Nat) :=
  match route B l n with
  | none => none
  | some c => if 0<n ∧ c.mark=l then some ((n,c.height),c.time) else none

theorem route_eq (B : Nat) (l : List Int) (n : Nat) :
    route B l n=if (track B l n).valid then some (track B l n) else none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [route,ih,track]
    generalize track B l n=c
    cases hc : c.valid
    · simp
    simp only [ite_true,observe_eq,Bool.true_and]
    cases hv : live B c.mark <;> rfl

theorem find_eq (B : Nat) (l : List Int) (n : Nat) :
    find B l n=circuit B l n := by
  rw [find,circuit,route_eq]
  cases h : (track B l n).valid <;> simp

theorem find_exact {B P : Nat} {l : List Int} {v : Point} :
    find B l v.1.toNat=some (v,P) ↔ check v P l=true ∧ horizon v P l≤B := by
  rw [find_eq,check_eq,circuit_exact]

theorem find_sound {B P n : Nat} {l : List Int} {v : Point}
    (h : find B l n=some (v,P)) :
    FiniteSupport (seed B l).board ∧ HighwayFrom (seed B l) 0 P v := by
  rw [find_eq] at h
  have ht := circuit_sound h
  have hn := (circuit_iff.mp h).1
  have hs : Settled B l := (circuit_fits h (show 0<n from hn)).1
  have he := (hs.unique (test_settled ht (F:=P) (by omega))).1
  rw [he]
  exact ⟨seed_finite _ _,test_highway ht⟩

#print axioms route_eq
#print axioms find_eq
#print axioms find_exact
#print axioms find_sound

end LangtonsAnt.FreshPieces.Fold.Code
