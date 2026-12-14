import ProfileWhite
import ProfileQuota
import ProfileAdmit

/-!
# From a verified profile and its matching lower witnesses to exact deadlines

The endpoint n is allowed. The deadline for the first failing prefix is
therefore horizon + 1. The threshold 11/100 itself is not included.
-/

namespace LangtonsAnt.RangePower.Root.Profile

def Examples := ∀ j ≤ 15, Admits j (grade j)

variable {c L n m : Nat} {s : State} {p : Point}

theorem upper (hc : scan m 0 0 0 white=true) (hd : 11*L < 100*c)
    (h : Through s p c L n) :
    visits s n p ≤ quota c L ∧ n ≤ horizon c L := by
  have he := uniform_bounds hc hd h
  have hu := quota_max he.1 he.2.2
  refine ⟨hu,?_⟩
  apply (Nat.le_div_iff_mul_le (by omega : 0 < c)).mpr
  rw [Nat.mul_comm]
  exact Nat.le_trans (h _ (Nat.le_refl _)) (Nat.mul_le_mul_left L hu)

theorem lower (hw : Examples) (hd : 11*L < 100*c) (hn : n ≤ horizon c L) :
    ∃ s, Canonical s ∧ FiniteSupport s.board ∧ Through s O c L n := by
  obtain ⟨hj,hg⟩ := quota_ok c L
  obtain ⟨s,hp,hf,he⟩ := hw _ hj
  have hu := (Nat.le_div_iff_mul_le (by omega : 0 < c)).mp hn
  rw [Nat.mul_comm] at hu
  exact ⟨s,hp,hf,he _ _ _ hg hu⟩

theorem exact_of (hc : scan m 0 0 0 white=true) (hw : Examples)
    (hd : 11*L < 100*c) :
    (∃ s p, Through s p c L n) ↔ n ≤ horizon c L := by
  constructor
  · rintro ⟨s,p,h⟩
    exact (upper hc hd h).2
  · intro hn
    obtain ⟨s,_,_,hh⟩ := lower hw hd hn
    exact ⟨s,O,hh⟩

theorem test_of (hc : scan m 0 0 0 white=true) (hw : Examples)
    (hd : 11*L < 100*c) :
    test c L n=true ↔ n ≤ horizon c L := by
  rw [test_iff]
  constructor
  · rintro ⟨s,_,h⟩
    exact (upper hc hd h).2
  · intro hn
    obtain ⟨s,hp,_,hh⟩ := lower hw hd hn
    exact ⟨s,hp,hh⟩

theorem quota_attained (hc : scan m 0 0 0 white=true) (hw : Examples)
    (hd : 11*L < 100*c) (he : c ≤ L) :
    ∃ s, Canonical s ∧ FiniteSupport s.board ∧ Through s O c L (horizon c L) ∧
      visits s (horizon c L) O=quota c L := by
  obtain ⟨s,hp,hf,ht⟩ := lower hw hd (Nat.le_refl _)
  refine ⟨s,hp,hf,ht,Nat.le_antisymm (upper hc hd ht).1 ?_⟩
  apply Nat.le_of_not_gt
  intro hh
  have hv := Nat.mul_le_mul_left L
    (show visits s (horizon c L) O+1 ≤ quota c L from hh)
  rw [Nat.mul_add,Nat.mul_one] at hv
  have hu := ht _ (Nat.le_refl _)
  have hm : horizon c L+1 ≤ horizon c L := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < c)).mpr
    rw [Nat.mul_comm,Nat.mul_add,Nat.mul_one]
    omega
  omega

end LangtonsAnt.RangePower.Root.Profile
