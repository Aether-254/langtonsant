import FoldGraphAll

/-!
# The primitive generator of a successful signature

For a primitive input, every success (including a different queried
drift) is a positive power. For an arbitrary successful input, a
primitive generator exists and is unique. The same criterion describes
all positive translations from any later starting time, and all
positive lengths accepted by the bit-backed graph traversal.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

def Multiple (v : Point) (P : Nat) (w : Point) (Q : Nat) :=
  ∃ k : Nat, 0<k ∧ w=scalePoint v k ∧ Q=P*k

variable {v w : Point} {P Q T B n : Nat} {l : List Int}

theorem test_full_turns (ht : test v P l=true) (k : Nat) :
    climb P l (v.1.toNat*k)=l ∧ winding P l (v.1.toNat*k)=k*v.2 ∧
      elapsed P l (v.1.toNat*k)=P*k := by
  obtain ⟨ha,hy⟩ := test_winding ht
  have he := test_elapsed ht
  induction k with
  | zero => simp [climb,winding,elapsed]
  | succ k ih =>
    obtain ⟨hac,hyc,hec⟩ := ih
    rw [Nat.mul_succ,climb_add,winding_add,elapsed_add,hac,hyc,hec,ha,hy,he,
      Int.natCast_succ,Int.add_mul,Int.one_mul,Nat.mul_succ]
    exact ⟨rfl,rfl,rfl⟩

theorem primitive_tests (ht : test v P l=true) (hmin : NoShorter (seed P l) P) :
    test w Q l=true ↔ Multiple v P w Q := by
  constructor
  · intro hg
    obtain ⟨hm,_⟩ := test_positive ht
    obtain ⟨hw,hq⟩ := test_positive hg
    have hs := (test_all_translations (T:=0) ht hq).mpr hg
    obtain ⟨_,ha,he,hy⟩ := (test_shift_iff ht).mp hs
    let k := w.1.toNat/v.1.toNat
    let r := w.1.toNat%v.1.toNat
    have hd : v.1.toNat*k+r=w.1.toNat := Nat.div_add_mod _ _
    have hr : r<v.1.toNat := Nat.mod_lt _ (by omega)
    obtain ⟨hca,hcy,hce⟩ := test_full_turns ht k
    rw [←hd,climb_add,hca] at ha
    have hz : r=0 := by
      by_cases hu : r=0
      · exact hu
      obtain ⟨ha',hb',hh⟩ := test_partial_shift ht (by omega) hr ha
      have := hmin 0 _ _ ha' hh
      omega
    rw [hz,Nat.add_zero] at hd
    have hk : 0<k := by
      by_cases hu : k=0
      · rw [hu,Nat.mul_zero] at hd
        omega
      exact Nat.pos_of_ne_zero hu
    rw [←hd,hce] at he
    rw [←hd,hcy] at hy
    refine ⟨k,hk,Prod.ext ?_ hy.symm,he.symm⟩
    have hx := congrArg Int.ofNat hd
    change ((v.1.toNat*k:Nat):Int)=((w.1.toNat:Nat):Int) at hx
    rw [Int.natCast_mul,Int.toNat_of_nonneg (Int.le_of_lt hm),
      Int.toNat_of_nonneg (Int.le_of_lt hw),Int.mul_comm] at hx
    exact hx.symm
  rintro ⟨k,hk,rfl,rfl⟩
  exact test_power ht hk

theorem primitive_translations (ht : test v P l=true) (hmin : NoShorter (seed P l) P)
    (hq : 0<Q) :
    HighwayFrom (seed P l) T Q w ↔ Multiple v P w Q :=
  (test_all_translations ht hq).trans (primitive_tests ht hmin)

theorem primitive_find (ht : test v P l=true) (hmin : NoShorter (seed P l) P) :
    Code.find B l n=some (w,Q) ↔
      n=w.1.toNat ∧ horizon v P l≤B ∧ Multiple v P w Q := by
  rw [Code.find_eq]
  constructor
  · intro h
    have hn : n=w.1.toNat := by
      have he := congrArg Prod.fst (circuit_iff.mp h).2.2.2.1
      simp only at he
      omega
    rw [hn] at h
    obtain ⟨hg,hb⟩ := circuit_exact.mp h
    rw [←same_test_horizon ht hg] at hb
    exact ⟨hn,hb,(primitive_tests ht hmin).mp hg⟩
  rintro ⟨rfl,hb,h⟩
  have hg := (primitive_tests ht hmin).mpr h
  exact circuit_exact.mpr ⟨hg,by rwa [←same_test_horizon ht hg]⟩

theorem primitive_generator (ht : test v P l=true) :
    ∃ w Q, test w Q l=true ∧ NoShorter (seed Q l) Q ∧ Multiple w Q v P := by
  obtain ⟨Q,_,⟨w,hg⟩,hl⟩ :=
    least_witness (fun q => ∃ u, test u q l=true) P ⟨v,ht⟩
  have hmin : NoShorter (seed Q l) Q := by
    intro T R u hr hh
    exact Nat.le_of_not_lt (fun h => hl R h ⟨u,(test_all_translations hg hr).mp hh⟩)
  exact ⟨w,Q,hg,hmin,(primitive_tests hg hmin).mp ht⟩

theorem primitive_unique (ht : test v P l=true) (hmin : NoShorter (seed P l) P)
    (hg : test w Q l=true) (hmin' : NoShorter (seed Q l) Q) : v=w ∧ P=Q := by
  have he := same_test_seed ht hg
  have hp := (test_positive ht).2
  have hq := (test_positive hg).2
  have hpq := hmin 0 Q w hq (by rw [he];exact test_highway hg)
  have hqp := hmin' 0 P v hp (by rw [←he];exact test_highway ht)
  have hh : P=Q := by omega
  subst Q
  obtain ⟨k,_,rfl,hk⟩ := (primitive_tests ht hmin).mp hg
  have h₁ : k=1 := Nat.eq_of_mul_eq_mul_left hp (by rwa [Nat.mul_one,eq_comm])
  simp [h₁,scalePoint]

#print axioms primitive_tests
#print axioms primitive_translations
#print axioms primitive_find
#print axioms primitive_generator
#print axioms primitive_unique

end LangtonsAnt.FreshPieces.Fold
