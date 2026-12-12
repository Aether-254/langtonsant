import StripFourInkBlack
import StripFourInkWhite

namespace LangtonsAnt.StripFour.Tariff.Ink

variable {p d x : Bool} {l u : List Bool} {m : Nat} {r : Row}

theorem verified (p : Bool) (r : Row) : signs p r=true := by
  cases p
  · exact checked_false r.a r.b r.c r.d
  · exact checked_true r.a r.b r.c r.d

def score (p : Bool) (l : List Bool) : Nat := (rate.walk l).fee p.toNat

private theorem shift_next (p : Bool) (k : Nat) (a : Rate) (x : Bool) :
    (shift p k a).next x = shift p k (a.next x) := by
  cases a <;> cases x <;> rfl

private theorem shift_walk (p : Bool) (k : Nat) (a : Rate) (l : List Bool) :
    (shift p k a).walk l = shift p k (a.walk l) := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => rw [Rate.walk,shift_next,ih,Rate.walk]

private theorem bank_live (p : Bool) (k : Nat) (h : (rate.walk l).live=true) :
    ((bank p k).walk l).live=true := by
  unfold bank
  rw [shift_walk]
  cases he : rate.walk l with
  | dead => rw [he] at h; contradiction
  | node => rfl

private theorem bank_score (p : Bool) (k : Nat) (h : (rate.walk l).live=true) :
    ((bank p k).walk l).fee 0=score p l+k := by
  unfold bank score
  rw [shift_walk]
  cases he : rate.walk l with
  | dead => rw [he] at h; contradiction
  | node => rfl

theorem row (p : Bool) (hp : Path r .below l u m)
    (ha : (rate.walk l).live=true) (hb : (rate.walk u).live=true) :
    score p l + m ≤ score (!p) u + 30*count p r := by
  have h := verified p r
  simp only [signs,Bool.and_eq_true] at h
  have hid : swap false=id := rfl
  have he := hp.sound h.1.1 (by rw [hid,List.map_id]; exact bank_live _ _ ha)
    (bank_live _ _ hb)
  rw [hid,List.map_id,Nat.zero_add] at he
  have ht : ((bank p 34).walk l).fee 0 + m ≤
      ((bank (!p) (30*count p r)).walk u).fee 0 + 34 :=
    read_test he (i:=0) (by decide)
  rw [bank_score _ _ ha,bank_score _ _ hb] at ht
  omega

private theorem center_cost {k : Nat}
    (ht : test true ((bank p 58).walk l) ((bank (!p) k).walk u) m=true)
    (ha : (rate.walk l).live=true) (hb : (rate.walk u).live=true) :
    59+m ≤ score p l + score (!p) u + k := by
  have h : 117+m ≤ ((bank p 58).walk l).fee 0 + ((bank (!p) k).walk u).fee 12 :=
    read_test ht (i:=0) (by decide)
  have h₁ : ((bank (!p) k).walk u).fee 12=score (!p) u+k := by
    unfold bank score
    rw [shift_walk]
    cases he : rate.walk u with
    | dead => rw [he] at hb; contradiction
    | node => rfl
  rw [bank_score _ _ ha,h₁] at h
  omega

theorem center (p : Bool) (hp : Path r (.here d x) l u m)
    (ha : (rate.walk (l.map Bool.not)).live=true) (hb : (rate.walk u).live=true) :
    59+m ≤ score p (l.map Bool.not) + score (!p) u + 30*count p r := by
  have h := verified p r
  simp only [signs,Bool.and_eq_true] at h
  have hs : scan true 48 (bank p 58) (bank (!p) (30*count p r)) r (.here d x) 0=true := by
    cases d <;> cases x
    · exact h.1.2.2.1
    · exact h.1.2.2.2
    · exact h.1.2.1.1
    · exact h.1.2.1.2
  apply center_cost _ ha hb
  rw [←Nat.zero_add m]
  exact hp.sound hs (bank_live _ _ ha) (bank_live _ _ hb)

theorem depart_low (p : Bool) (hp : Path r .below l u m)
    (ha : (rate.walk ((x::l).map Bool.not)).live=true) (hb : (rate.walk u).live=true) :
    59+(m+1) ≤ score p ((x::l).map Bool.not) + score (!p) u := by
  have h := verified p r
  simp only [signs,Bool.and_eq_true] at h
  have hs : scan true 48 ((bank p 58).next (!x)) (bank (!p) 0) r .below 1=true := by
    cases x
    · exact h.2.1.2
    · exact h.2.1.1
  apply center_cost (k:=0) _ ha hb
  rw [Nat.add_comm m 1]
  exact hp.sound hs (bank_live p 58 ha) (bank_live _ _ hb)

theorem depart_high (p : Bool) (hp : Path r .above l u m)
    (ha : (rate.walk (l.map Bool.not)).live=true) (hb : (rate.walk (x::u)).live=true) :
    59+(m+1) ≤ score p (l.map Bool.not) + score (!p) (x::u) := by
  have h := verified p r
  simp only [signs,Bool.and_eq_true] at h
  have hs : scan true 48 (bank p 58) ((bank (!p) 0).next x) r .above 1=true := by
    cases x
    · exact h.2.2.1
    · exact h.2.2.2
  apply center_cost (k:=0) _ ha hb
  rw [Nat.add_comm m 1]
  exact hp.sound hs (bank_live _ _ ha) (bank_live (!p) 0 hb)

end LangtonsAnt.StripFour.Tariff.Ink
