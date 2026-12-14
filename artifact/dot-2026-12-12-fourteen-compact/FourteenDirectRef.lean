import FourteenDirect
namespace LangtonsAnt.Fourteen.Table
set_option maxHeartbeats 0

def fastLead (m : Nat) : Nat :=
  let j := bif Nat.blt m 256 then 0 else 8
  Nat.add j (Nat.land (Nat.shiftRight 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6b6db6db6db6db6db6db6db6d9249249249246db6db492240
    (Nat.mul 3 (Nat.shiftRight m j))) 7)

theorem fastLead_eq (m : Nat) : fastLead m=lead m := by
  have e : (bif Nat.blt m 256 then 0 else 8)=(if m<256 then 0 else 8 : Nat) := by
    by_cases h : m<256 <;> simp [h]
  unfold fastLead
  rw [e]
  rfl

def fastRefs (test : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, m, _ => Nat.beq m 0
  | k+1, m, z =>
    bif Nat.beq m 0 then true else
      let f := fastLead m
      test f (Nat.land z 0x3ffffff) &&
        fastRefs test k (Nat.xor m (Nat.shiftLeft 1 f)) (Nat.shiftRight z 26)

theorem fastRefs_eq (f : Nat → Nat → Bool) (k m z : Nat) :
    fastRefs f k m z=eachRef f k m z := by
  induction k generalizing m z with
  | zero => rfl
  | succ k ih =>
    rw [fastRefs,eachRef]
    by_cases e : m=0
    · subst m
      rfl
    have h : Nat.beq m 0=false := by
      change (m==0)=false
      simp [e]
    rw [h,ite_eq_right e]
    simp only [Bool.cond_false,fastLead_eq,ih]
    rfl

def fastAllow (a h d : Nat) : Nat :=
  bif Nat.beq d 0 then
    bif Nat.beq a (Nat.add h 1) then Nat.shiftLeft 1 h
    else bif Nat.beq a h then 0x5554 else Nat.lor 0x5554 (Nat.shiftLeft 1 h)
  else 0x5554

theorem fastAllow_eq (a h d : Nat) : fastAllow a h d=allowed a h d := by
  change (bif d==0 then
    bif a==h+1 then 1<<<h else bif a==h then regular else regular ||| (1<<<h)
    else regular)=_
  by_cases hd : d=0
  · by_cases he : a=h+1
    · simp [hd,he,allowed,Nat.shiftLeft_eq]
    by_cases ha : a=h <;> simp [hd,he,ha,allowed,Nat.shiftLeft_eq]
  simp [allowed,hd,show 0<d by omega]

def Graph.shortEdge (G : Graph) (a l r q z h d i j refs : Nat) : Bool :=
  Nat.blt d q && G.low.directChoose false l d z h i && G.high.directChoose true r d z h j &&
    let L := Nat.shiftRight (G.low.move i) 35
    let R := Nat.shiftRight (G.high.move j) 35
    fastRefs (G.directAck (Nat.shiftRight z (Nat.mul 15 d)) (Nat.sub q d) L R) 14
      (Nat.land (Nat.land (G.lowMask L) (G.highMask R)) (fastAllow a h d)) refs

theorem Graph.shortEdge_eq (G : Graph) : G.shortEdge=G.directEdge := by
  funext a l r q z h d i j refs
  simp only [shortEdge,directEdge,fastRefs_eq,fastAllow_eq]

def Graph.compact (G : Graph) (k : Nat) : Bool :=
  let t := G.header k
  let x := G.detail k
  let i := Nat.land x 1048575
  let p := G.pattern i
  let b := Nat.shiftRight t 42
  let a := Nat.land t 15
  let q := Nat.land (Nat.shiftRight t 36) 63
  Nat.blt i G.count && Nat.ble 1 p.kind && Nat.ble p.kind 13 &&
    directFits p b a q &&
    G.shortEdge a (Nat.land (Nat.shiftRight t 4) 65535) (Nat.land (Nat.shiftRight t 20) 65535)
      q (Nat.xor b p.flips) p.kind (Nat.land (Nat.shiftRight x 52) 7)
      (Nat.land (Nat.shiftRight x 20) 65535) (Nat.land (Nat.shiftRight x 36) 65535)
      (Nat.shiftRight x 55)

theorem Graph.compact_eq (G : Graph) : G.compact=G.quickCheck := by
  rw [←Graph.direct_eq]
  funext k
  simp only [compact,direct,shortEdge_eq]

theorem Covered.of_compact {G : Graph} {i j : Nat} {D : Nat → Nat}
    (h : Range (G.withStream D).compact i j) :
    Covered G i j := by
  rw [Graph.compact_eq] at h
  exact Covered.of_quick h

#print axioms Graph.compact_eq
#print axioms Covered.of_compact
end LangtonsAnt.Fourteen.Table
