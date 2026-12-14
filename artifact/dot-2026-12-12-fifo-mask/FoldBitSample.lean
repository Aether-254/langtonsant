import FoldPrimitiveAll

/-!
# A sharp horizon-102 family

The first row is the nine-height input at displacement (2,2) and
period 104. The other row has sixteen additional heights. Their
successive one-column delays are 2 and 102, despite equal rises.
The same horizon is exact for every positive multiple of this
period and for both choices of the marked phase.
-/

namespace LangtonsAnt.FreshPieces.Fold.Sample

def early : List Int := [4,0,0,2,4,4,8,2,4]

def late : List Int := [0,2,4,4,6,4,2,4,2,2,6,4,6,8,6,2]

private def verify (l r : List Int) (q : Nat) :=
  Code.check (2,2) 104 l &&
    decide ((Code.observe 104 l).mark=r ∧ (Code.observe 104 l).height=1 ∧
      (Code.observe 104 l).time=q)

private theorem decode {l r : List Int} {q : Nat} (h : verify l r q=true) :
    test (2,2) 104 l=true ∧ advance 104 l=r ∧ rise 104 l=1 ∧ delay 104 l=q := by
  simp only [verify,Code.check_eq,Code.observe_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h

theorem first : test (2,2) 104 early=true ∧
    advance 104 early=late ∧ rise 104 early=1 ∧ delay 104 early=2 :=
  decode (by decide +kernel)

theorem second : test (2,2) 104 late=true ∧
    advance 104 late=early ∧ rise 104 late=1 ∧ delay 104 late=102 :=
  decode (by decide +kernel)

theorem sharp : horizon (2,2) 104 early=102 ∧ horizon (2,2) 104 late=102 := by
  obtain ⟨ht,ha,_,_⟩ := first
  have hh := (horizon_iff ht).mp (Nat.le_refl _) 1 (by decide)
  change Fits (horizon (2,2) 104 early) 104 (advance 104 early) at hh
  have hlo := hh.2
  rw [ha,second.2.2.2] at hlo
  have hhi : horizon (2,2) 104 early≤104-2*(2-1) := test_cutoff_bound ht
  have hu : horizon (2,2) 104 (advance 104 early)=horizon (2,2) 104 early :=
    horizon_phase ht 1
  rw [ha] at hu
  omega

variable {l : List Int} {v : Point} {P T n B : Nat}

theorem data (hl : l=early ∨ l=late) :
    test (2,2) 104 l=true ∧ NoShorter (seed 104 l) 104 ∧ horizon (2,2) 104 l=102 := by
  have ht : test (2,2) 104 l=true := by
    rcases hl with rfl|rfl
    · exact first.1
    exact second.1
  refine ⟨ht,?_,?_⟩
  · intro t q u hq h
    apply Nat.le_of_not_lt
    intro hu
    obtain ⟨i,hi,hb,hc⟩ := (test_shorter_iff ht).mp ⟨t,q,u,hq,hu,h⟩
    change i<2 at hb
    rw [show i=1 by omega] at hc
    change advance 104 l=l at hc
    rcases hl with rfl|rfl
    · rw [first.2.1] at hc
      exact (by decide : late≠early) hc
    rw [second.2.1] at hc
    exact (by decide : early≠late) hc
  rcases hl with rfl|rfl
  · exact sharp.1
  exact sharp.2

theorem translations (hl : l=early ∨ l=late) (hp : 0<P) :
    HighwayFrom (seed 104 l) T P v ↔ Multiple (2,2) 104 v P :=
  primitive_translations (data hl).1 (data hl).2.1 hp

theorem exact (hl : l=early ∨ l=late) :
    Code.find B l n=some (v,P) ↔
      102≤B ∧ ∃ k : Nat, 0<k ∧ n=2*k ∧ v=scalePoint (2,2) k ∧ P=104*k := by
  obtain ⟨ht,hm,hh⟩ := data hl
  rw [primitive_find ht hm,hh]
  have hw (k : Nat) : (scalePoint (2,2) k).1.toNat=2*k := by
    change ((k:Int)*2).toNat=2*k
    rw [Int.toNat_mul,Int.toNat_natCast,Nat.mul_comm]
    · rfl
    · omega
    decide
  constructor
  · rintro ⟨hn,hb,k,hk,rfl,rfl⟩
    exact ⟨hb,k,hk,hn.trans (hw k),rfl,rfl⟩
  rintro ⟨hb,k,hk,rfl,rfl,rfl⟩
  exact ⟨(hw k).symm,hb,k,hk,rfl,rfl⟩

theorem powers (hl : l=early ∨ l=late) (B : Nat) {k : Nat}
    (hk : 0<k) : Code.find B l (2*k)=
      if 102≤B then some (scalePoint (2,2) k,104*k) else none := by
  split
  · next h => exact (exact hl).mpr ⟨h,k,hk,rfl,rfl,rfl⟩
  · next h =>
      cases ha : Code.find B l (2*k) with
      | none => rfl
      | some result =>
        obtain ⟨v,P⟩ := result
        exact (h ((exact hl).mp ha).1).elim

theorem odd (hl : l=early ∨ l=late) (B k : Nat) :
    Code.find B l (2*k+1)=none := by
  cases h : Code.find B l (2*k+1) with
  | none => rfl
  | some result =>
    obtain ⟨v,P⟩ := result
    obtain ⟨_,j,_,he,_⟩ := (exact hl).mp h
    omega

#print axioms first
#print axioms second
#print axioms sharp
#print axioms translations
#print axioms exact
#print axioms powers
#print axioms odd

end LangtonsAnt.FreshPieces.Fold.Sample
