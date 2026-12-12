import TwelveGate
import TenBits

/-!
# Constant-cost western-column gate vectors

Bit a of a gate vector states exactly the scalar value of a K4 gate on
the column a with suffix z. For the four row residues, the relevant
bits in z are fourteen places apart. Masking those bits and reducing
modulo 16385 computes their alternating sum, since 2^14 is minus one
modulo 16385. An offset of 16 makes that short signed sum unambiguous.
An eight-bit tail signature selects one 32-bit word, which is repeated
to cover all 8192 possible leading columns.
-/

namespace LangtonsAnt.Twelve
open RimMask

private def spine : Nat → Nat
  | 0 => 0
  | n+1 => 2^(14*n) ||| spine n

private theorem spine_lt (n : Nat) : spine n < 2^(14*n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [spine,Nat.mul_succ,Nat.pow_add]
    apply Nat.lt_of_le_of_lt Nat.or_le_add
    omega

private theorem single (v i : Nat) :
    v &&& 2^i = 2^i * (if v.testBit i then 1 else 0) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases he : i=j
  · subst j; cases h : v.testBit i <;> simp [h]
  · cases h : v.testBit i <;> simp [he]

private theorem split_spine (v n : Nat) :
    v &&& spine (n+1) =
      2^(14*n) * (if v.testBit (14*n) then 1 else 0) + (v &&& spine n) := by
  have hl := Nat.lt_of_le_of_lt (show v &&& spine n ≤ spine n from Nat.and_le_right) (spine_lt n)
  rw [spine,Nat.and_or_distrib_left,single,←Nat.two_pow_add_eq_or_of_lt hl]

private theorem power_alt (k : Nat) (hk : k < 12) :
    ((2^(14*k) : Nat):Int) % 16385 = if k%2=0 then 1 else 16384 := by
  have valid : ∀ i : Fin 12, ((2^(14*i.val):Nat):Int) % 16385 =
      if i.val%2=0 then 1 else 16384 := by decide +kernel
  exact valid ⟨k,hk⟩

private def partialSum (b j n : Nat) : Int :=
  alt n (fun h => if j ≤ h then b.testBit (13*(h-j)+h) else false)

private def sparse (z j n : Nat) : Nat :=
  (z >>> (j+1)) &&& spine (n-(j+1))

private def head (a j n : Nat) : Int :=
  if j < n then charge j (a.testBit j) else 0

private def orient (j : Nat) (s : Int) : Int :=
  if j%2=0 then -s else s

private theorem partial_succ (b j n : Nat) :
    partialSum b j (n+1) =
      partialSum b j n + charge n (if j ≤ n then b.testBit (13*(n-j)+n) else false) := by
  simp [partialSum,alt,List.range_succ]

private theorem sparse_partial {a : Nat} (ha : a < 8192) (z j n : Nat) (hn : n ≤ 13) :
    let e := partialSum (2^13*z+a) j n - head a j n;
    -(n:Int) ≤ e ∧ e ≤ n ∧ orient j e % 16385 = (sparse z j n:Int) % 16385 := by
  induction n with
  | zero => simp [sparse,spine,partialSum,alt,head,orient]
  | succ n ih =>
    specialize ih (by omega)
    dsimp only at ih ⊢
    rw [partial_succ]
    by_cases hlt : n < j
    · have hs : sparse z j (n+1) = sparse z j n := by
        rw [sparse,sparse,show n+1-(j+1)=n-(j+1) by omega]
      have hh : head a j (n+1) = head a j n := by simp [head,show ¬j<n+1 by omega,show ¬j<n by omega]
      rw [hs,hh,ite_eq_right (by omega : ¬ j ≤ n),show charge n false=0 by rfl,Int.add_zero]
      omega
    rw [ite_eq_left (by omega : j ≤ n),Nat.testBit_two_pow_mul_add (i:=13) z ha]
    by_cases hnj : n=j
    · subst n
      have hs : sparse z j (j+1) = sparse z j j := by
        rw [sparse,sparse,show j+1-(j+1)=j-(j+1) by omega]
      simp only [Nat.sub_self,Nat.mul_zero,Nat.zero_add,ite_eq_left (by omega : j<13),
        hs,head,Nat.lt_succ_self,↓reduceIte,Int.add_sub_cancel,Int.sub_zero,
        Nat.lt_irrefl] at ih ⊢
      omega
    have hi : 13*(n-j)+n-13 = (j+1)+14*(n-(j+1)) := by omega
    rw [ite_eq_right (by omega : ¬13*(n-j)+n<13),hi,←Nat.testBit_shiftRight]
    have hs : sparse z j (n+1) =
        2^(14*(n-(j+1))) * (if (z >>> (j+1)).testBit (14*(n-(j+1))) then 1 else 0) +
          sparse z j n := by
      rw [sparse,sparse,show n+1-(j+1)=n-(j+1)+1 by omega,split_spine]
    have hh : head a j (n+1) = head a j n := by simp [head,show j<n by omega,show j<n+1 by omega]
    rw [hs,hh]
    have hp := power_alt (n-(j+1)) (by omega)
    unfold orient at ih ⊢
    cases h : (z >>> (j+1)).testBit (14*(n-(j+1))) <;>
      simp only [charge,Bool.false_eq_true,↓reduceIte,Nat.mul_zero,Nat.zero_add,
        Nat.mul_one,Int.natCast_add] <;> repeat' first | omega | split at hp | split at ih | split

/-- Residue due to the columns strictly east of the leading column. -/
private def lane (z j : Nat) : Nat :=
  let q := (sparse z j 13 + 16) % 16385
  if j%2=0 then (32-q)%4 else q%4

private theorem lane_lt (z j : Nat) : lane z j < 4 := by
  unfold lane
  dsimp only
  split <;> omega

private theorem wire_decode {u : Int} {q : Nat} (hl : -13 ≤ u) (hu : u ≤ 13)
    (hm : u%16385 = (q:Int)%16385) : (((q+16)%16385:Nat):Int) = u+16 := by
  have he : ((q:Int)+16)%16385 = (u+16)%16385 := by
    rw [Int.add_emod,←hm,←Int.add_emod]
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ u+16) (by omega : u+16 < 16385)] at he
  omega

private theorem lane_eq {a : Nat} (ha : a < 8192) (z j : Nat) (hj : j ≤ 4) :
    (lane z j + (if a.testBit j then (if j%2=0 then 1 else 3) else 0))%4 =
      (eastSum (2^13*z+a) j % 4).toNat := by
  have hs := sparse_partial ha z j 13 (by decide)
  dsimp only at hs
  rw [head,ite_eq_left (by omega : j<13)] at hs
  change _ = (partialSum (2^13*z+a) j 13 % 4).toNat
  have hh := wire_decode (u:=orient j (partialSum (2^13*z+a) j 13 - charge j (a.testBit j)))
    (by unfold orient; split <;> omega) (by unfold orient; split <;> omega) hs.2.2
  simp only [lane,orient,charge] at hs hh ⊢
  cases h : a.testBit j <;> rw [h] at hs hh <;>
    simp only [Bool.false_eq_true,↓reduceIte] at hs hh ⊢ <;>
    by_cases hp : j%2=0 <;> simp only [hp,↓reduceIte] at hs hh ⊢ <;> omega

def tailSig (z : Nat) : Nat :=
  lane z 1 + 4*lane z 2 + 16*lane z 3 + 64*lane z 4

theorem tailSig_lt (z : Nat) : tailSig z < 256 := by
  unfold tailSig
  have := lane_lt z 1
  have := lane_lt z 2
  have := lane_lt z 3
  have := lane_lt z 4
  omega

private def bump (s a : Nat) : Nat :=
  (s%4 + (if a.testBit 1 then 3 else 0))%4 +
  4*((s/4%4 + (if a.testBit 2 then 1 else 0))%4) +
  16*((s/16%4 + (if a.testBit 3 then 3 else 0))%4) +
  64*((s/64%4 + (if a.testBit 4 then 1 else 0))%4)

private theorem bump_eq {a : Nat} (ha : a < 8192) (z : Nat) :
    bump (tailSig z) (a%32) = fingerprint (eastSum (2^13*z+a)) := by
  have h1 := lane_lt z 1
  have h2 := lane_lt z 2
  have h3 := lane_lt z 3
  have h4 := lane_lt z 4
  have hm (j : Nat) (hj : j < 5) : (a%32).testBit j = a.testBit j := by
    rw [show 32 = 2^5 by decide,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and]
  rw [bump,hm 1 (by decide),hm 2 (by decide),hm 3 (by decide),hm 4 (by decide),
    show tailSig z%4 = lane z 1 by unfold tailSig; omega,
    show tailSig z/4%4 = lane z 2 by unfold tailSig; omega,
    show tailSig z/16%4 = lane z 3 by unfold tailSig; omega,
    show tailSig z/64%4 = lane z 4 by unfold tailSig; omega]
  rw [fingerprint,←lane_eq ha z 1 (by decide),←lane_eq ha z 2 (by decide),
    ←lane_eq ha z 3 (by decide),←lane_eq ha z 4 (by decide)]
  rfl

/-- The three tables are checked bit for bit below. Each 32-bit row
is indexed by the leading-column residue modulo 32. -/
private def lookup (h : Nat) : Nat :=
  if h = 2 then 0x3030303000000000c000c000f0c0f0c00300000000000000000000000c000000330003000000000000000000cc000c0033033303000000000c000c00cf0ccf0c3030303000000000c0c0c0c0f0f0f0f00303030000000000000000000c0c0c00333333030000000000000000cccccc0c33333333000000000c0c0c0ccfcfcfcf003030300000000000c0c0c000f0f0f00303030300000000000000000c0c0c0c333333330000000000000000cccccccc3033333300000000000c0c0cc0cfcfcf3000303000000000000000c0c000c0f0000300030000000000000000000c000c00330033000000000000000000cc00cc03300333000000000000000c0cc00ccf3030303000000000c000c000f0c0f0c000000300000000000000000000000c000300330000000000000000000c00cc0033033303000000000c000c00cf0ccf0c3030303000000000c0c0c0c0f0f0f0f00300030300000000000000000c000c0c330333330000000000000000cc0ccccc33333333000000000c0c0c0ccfcfcfcf3030303000000000c0c0c0c0f0f0f0f00303030300000000000000000c0c0c0c333333330000000000000000cccccccc33333333000000000c0c0c0ccfcfcfcf303030300000000000c000c0c0f0c0f0000300030000000000000000000c000c00330033000000000000000000cc00cc0333033300000000000c000c0ccf0ccf3030303000000000c000c000f0c0f0c00300030000000000000000000c000c00330033000000000000000000cc00cc0033033303000000000c000c00cf0ccf0c3030303000000000c0c0c0c0f0f0f0f00303030300000000000000000c0c0c0c333333330000000000000000cccccccc33333333000000000c0c0c0ccfcfcfcf3030303000000000c0c000c0f0f0c0f00303030300000000000000000c0c0c0c333333330000000000000000cccccccc33333333000000000c0c000ccfcfcccf303030300000000000c00000c0f0c0c0000300030000000000000000000c000c00330033000000000000000000cc00cc0333033300000000000c00000ccf0ccc3030303000000000c000c000f0c0f0c00300030000000000000000000c000c00330033000000000000000000cc00cc0033033303000000000c000c00cf0ccf0c3030303000000000c0c0c0c0f0f0f0f00303030300000000000000000c0c0c0c333333330000000000000000cccccccc33333333000000000c0c0c0ccfcfcfcf303000300000000000c000c0c0f000f00303030300000000000000000c0c0c0c333333330000000000000000cccccccc3333303300000000000c000ccccfc0cf303030000000000000000000c0c0c000000300030000000000000000000c000c00330033000000000000000000cc00cc0333033000000000000000000ccc0cc0
  else if h = 4 then 0x3333333300000000ccccccccffffffff3030303000000000c0c0c0c0f0f0f0f00303030300000000000000000c0c0c0c33333333000000000c0c0c0ccfcfcfcf033303330000000000cc00cc0cff0cff303030300000000000c000c0c0f0c0f0000300030000000000000000000c000c0033003300000000000c000c00cf00cf3303330300000000cc00cc00ff0cff0c3030303000000000c000c000f0c0f0c00300030000000000000000000c000c0033003300000000000c000c00cf00cf003333333300000000ccccccccffffffff3030303000000000c0c0c0c0f0f0f0f00303030300000000000000000c0c0c0c33333333000000000c0c0c0ccfcfcfcf3333333300000000ccccccccffffffff3030303000000000c0c0c0c0f0f0f0f00303030300000000000000000c0c0c0c33333333000000000c0c0c0ccfcfcfcf033300330000000000cc00cc0cff00ff303000300000000000c000c0c0f000f0000300030000000000000000000c000c0033003300000000000c000c00cf00cf3303030000000000cc000000ff0c0c003030300000000000c0000000f0c0c0000300000000000000000000000c00000033000000000000000c000000cf0000003333330300000000cccccc00ffffff0c3030303000000000c0c0c000f0f0f0c00303030000000000000000000c0c0c0033333300000000000c0c0c00cfcfcf003333333300000000ccccccccffffffff3030303000000000c0c0c0c0f0f0f0f00303030300000000000000000c0c0c0c33333333000000000c0c0c0ccfcfcfcf003303330000000000cc00cc00ff0cff003030300000000000c000c000f0c0f0000300030000000000000000000c000c0033003300000000000c000c00cf00cf030033030000000000000c000c00cf0c30003030000000000000c000c000f0c00000000000000000000000000000000000000300000000000000000000000c003303333300000000cc00cc0cff0cffcf3030303000000000c000c0c0f0c0f0f00300030000000000000000000c000c0033003303000000000c000c00cf00cf0c3333333300000000ccccccccffffffff3030303000000000c0c0c0c0f0f0f0f00303030300000000000000000c0c0c0c33333333000000000c0c0c0ccfcfcfcf033303330000000000cc00cc0cff0cff303030300000000000c000c0c0f0c0f0000300030000000000000000000c000c0033003300000000000c000c00cf00cf33033303000000000c00cc00cf0cff0c3030303000000000c000c000f0c0f0c000000300000000000000000000000c00030033000000000000000c000c00cf003333333300000000cc0cccccffcfffff3030303000000000c0c0c0c0f0f0f0f00300030300000000000000000c000c0c33033333000000000c000c0ccf0ccfcf
  else 0x3333333300000000ccccccccffffffff3030303000000000c0c0c0c0f0f0f0f00303030300000000000000000c0c0c0c33333333000000000c0c0c0ccfcfcfcf033303330000000000cc00cc0cff0cff303030300000000000c000c0c0f0c0f0000300030000000000000000000c000c0033003300000000000c000c00cf00cf3303330300000000cc00cc00ff0cff0c3030303000000000c000c000f0c0f0c00300030000000000000000000c000c0033003300000000000c000c00cf00cf003333333300000000ccccccccffffffff3030303000000000c0c0c0c0f0f0f0f00303030300000000000000000c0c0c0c33333333000000000c0c0c0ccfcfcfcf3333333300000000ccccccccffffffff3030303000000000c0c0c0c0f0f0f0f00303030300000000000000000c0c0c0c33333333000000000c0c0c0ccfcfcfcf033303330000000000cc00cc0cff0cff303030300000000000c000c0c0f0c0f0000300030000000000000000000c000c0033003300000000000c000c00cf00cf3303330300000000cc00cc00ff0cff0c3030303000000000c000c000f0c0f0c00300030000000000000000000c000c0033003300000000000c000c00cf00cf003333333300000000ccccccccffffffff3030303000000000c0c0c0c0f0f0f0f00303030300000000000000000c0c0c0c33333333000000000c0c0c0ccfcfcfcf3333333300000000ccccccccffffffff3030303000000000c0c0c0c0f0f0f0f00303030300000000000000000c0c0c0c33333333000000000c0c0c0ccfcfcfcf033303330000000000cc00cc0cff0cff303030300000000000c000c0c0f0c0f0000300030000000000000000000c000c0033003300000000000c000c00cf00cf3303330300000000cc000c00ff0ccf0c3030303000000000c000c000f0c0f0c00300000000000000000000000c00000033000300000000000c000000cf000c003333333300000000cccccc0cffffffcf3030303000000000c0c0c0c0f0f0f0f00303030000000000000000000c0c0c0033333303000000000c0c0c00cfcfcf0c3333333300000000ccccccccffffffff3030303000000000c0c0c0c0f0f0f0f00303030300000000000000000c0c0c0c33333333000000000c0c0c0ccfcfcfcf033303330000000000cc00cc0cff0cff303030300000000000c000c0c0f0c0f0000300030000000000000000000c000c0033003300000000000c000c00cf00cf33033303000000000c00cc00cf0cff0c3030303000000000c000c000f0c0f0c000000300000000000000000000000c00030033000000000000000c000c00cf003333333300000000cc0cccccffcfffff3030303000000000c0c0c0c0f0f0f0f00300030300000000000000000c000c0c33033333000000000c000c0ccf0ccfcf

private def Slice (h i : Nat) : Prop :=
  ∀ s : Fin 32, ∀ a : Fin 32,
    (lookup h).testBit (32*(32*i+s.val)+a.val) =
      (legal h).testBit (bump (32*i+s.val) a.val)

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private theorem slice_2_0 : Slice 2 0 := by unfold Slice; decide +kernel
private theorem slice_2_1 : Slice 2 1 := by unfold Slice; decide +kernel
private theorem slice_2_2 : Slice 2 2 := by unfold Slice; decide +kernel
private theorem slice_2_3 : Slice 2 3 := by unfold Slice; decide +kernel
private theorem slice_2_4 : Slice 2 4 := by unfold Slice; decide +kernel
private theorem slice_2_5 : Slice 2 5 := by unfold Slice; decide +kernel
private theorem slice_2_6 : Slice 2 6 := by unfold Slice; decide +kernel
private theorem slice_2_7 : Slice 2 7 := by unfold Slice; decide +kernel
private theorem slice_4_0 : Slice 4 0 := by unfold Slice; decide +kernel
private theorem slice_4_1 : Slice 4 1 := by unfold Slice; decide +kernel
private theorem slice_4_2 : Slice 4 2 := by unfold Slice; decide +kernel
private theorem slice_4_3 : Slice 4 3 := by unfold Slice; decide +kernel
private theorem slice_4_4 : Slice 4 4 := by unfold Slice; decide +kernel
private theorem slice_4_5 : Slice 4 5 := by unfold Slice; decide +kernel
private theorem slice_4_6 : Slice 4 6 := by unfold Slice; decide +kernel
private theorem slice_4_7 : Slice 4 7 := by unfold Slice; decide +kernel
private theorem slice_6_0 : Slice 6 0 := by unfold Slice; decide +kernel
private theorem slice_6_1 : Slice 6 1 := by unfold Slice; decide +kernel
private theorem slice_6_2 : Slice 6 2 := by unfold Slice; decide +kernel
private theorem slice_6_3 : Slice 6 3 := by unfold Slice; decide +kernel
private theorem slice_6_4 : Slice 6 4 := by unfold Slice; decide +kernel
private theorem slice_6_5 : Slice 6 5 := by unfold Slice; decide +kernel
private theorem slice_6_6 : Slice 6 6 := by unfold Slice; decide +kernel
private theorem slice_6_7 : Slice 6 7 := by unfold Slice; decide +kernel

private theorem slices (h i : Nat) (hi : i < 8) : Slice h i := by
  have pick (g : Nat) (a : Slice g 0) (b : Slice g 1) (c : Slice g 2) (d : Slice g 3)
      (e : Slice g 4) (f : Slice g 5) (q : Slice g 6) (r : Slice g 7) : Slice g i := by
    have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases casesI with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  by_cases h2 : h=2
  · subst h
    exact pick 2 slice_2_0 slice_2_1 slice_2_2 slice_2_3 slice_2_4 slice_2_5 slice_2_6 slice_2_7
  by_cases h4 : h=4
  · subst h
    exact pick 4 slice_4_0 slice_4_1 slice_4_2 slice_4_3 slice_4_4 slice_4_5 slice_4_6 slice_4_7
  have aux := pick 6 slice_6_0 slice_6_1 slice_6_2 slice_6_3 slice_6_4 slice_6_5 slice_6_6 slice_6_7
  intro s a
  rw [show lookup h = lookup 6 by simp [lookup,h2,h4],
    show legal h = legal 6 by simp [legal,h2,h4]]
  exact aux s a

private theorem lookup_test {s a : Nat} (h : Nat) (hs : s<256) (ha : a<32) :
    (lookup h).testBit (32*s+a) = (legal h).testBit (bump s a) := by
  have hslice := slices h (s/32) (by omega) ⟨s%32,by omega⟩ ⟨a,ha⟩
  dsimp only at hslice
  rwa [show 32*(s/32)+s%32=s by omega] at hslice

private def tile : Nat → Nat
  | 0 => 0
  | n+1 => 2^32 * tile n + 1

private theorem tile_bit {v : Nat} (hv : v < 2^32) (n a : Nat) (ha : a < 32*n) :
    (tile n * v).testBit a = v.testBit (a%32) := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [tile,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.testBit_two_pow_mul_add _ hv]
    split
    · rw [Nat.mod_eq_of_lt (by omega : a<32)]
    · rw [ih _ (by omega),show (a-32)%32 = a%32 by omega]

private def repeats : Nat := 0x1000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001

private theorem repeats_eq : repeats = tile 256 := by decide +kernel

/-- Low 32 bits are repeated to fill the whole 13-bit mask universe.
A caller can share the same `tailSig` across all three launch classes. -/
def gateVectorBy (sig h : Nat) : Nat :=
  repeats * ((lookup h >>> (32*sig)) % (2^32))

def gateVector (z h : Nat) : Nat := gateVectorBy (tailSig z) h

theorem gateVector_exact {z h a : Nat} (ha : a < 8192) :
    (gateVector z h).testBit a = gate (2^13*z+a) h := by
  rw [gateVector,gateVectorBy,repeats_eq,
    tile_bit (Nat.mod_lt _ (Nat.two_pow_pos 32)) 256 a (by omega),
    Nat.testBit_mod_two_pow,decide_eq_true (by omega : a%32<32),Bool.true_and,
    Nat.testBit_shiftRight,lookup_test h (tailSig_lt z) (by omega),
    bump_eq ha z]
  rfl

theorem gateVector_sound {z h a : Nat} (ha : a < 8192) (hg : gate (2^13*z+a) h = true) :
    (gateVector z h).testBit a = true :=
  (gateVector_exact ha).trans hg

#print axioms gateVector_exact
#print axioms gateVector_sound

end LangtonsAnt.Twelve
