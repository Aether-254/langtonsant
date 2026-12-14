import FourteenSeed

namespace LangtonsAnt.Fourteen

set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- A constant lambda-pair coordinate with relative diagonal height h. -/
def point (X B : Int) (p h : Nat) : Point :=
  (X + p + (((h+1)/2 : Nat) : Int), B-X-p+((h/2 : Nat) : Int))

def Visible (X B : Int) (a : Board) (b : Nat) : Prop :=
  ∀ p h : Nat, h≤14 → a (point X B p h) = b.testBit (15*p+h)

theorem point_weight (X B : Int) (p h : Nat) :
    weight (point X B p h)=B+h := by
  simp only [point,weight]
  omega

theorem point_injective {X B : Int} {p h q j : Nat}
    (e : point X B p h=point X B q j) : p=q ∧ h=j := by
  have hw := congrArg weight e
  rw [point_weight,point_weight] at hw
  have hh : h=j := by omega
  subst j
  have hf := congrArg Prod.fst e
  simp only [point] at hf
  exact ⟨by omega,rfl⟩

theorem Visible.flip_at {X B : Int} {a : Board} {b p h : Nat}
    (ha : Visible X B a b) (hh : h≤14) :
    Visible X B (flip a (point X B p h)) (b ^^^ 2^(15*p+h)) := by
  intro q j hj
  rw [Nat.testBit_xor,Nat.testBit_two_pow,←ha q j hj]
  by_cases he : point X B q j = point X B p h
  · obtain ⟨rfl,rfl⟩ := point_injective he
    simp [flip]
  · have hn : 15*q+j≠15*p+h := by
      intro hidx
      have hq : q=p := by omega
      have hj' : j=h := by omega
      exact he (by rw [hq,hj'])
    simp [flip_other _ he,Ne.symm hn]

theorem Visible.shift {X B : Int} {a : Board} {b : Nat}
    (ha : Visible X B a b) (k : Nat) :
    Visible (X+k) B a (b >>> (15*k)) := by
  intro p h hh
  have hp : point (X+k) B p h = point X B (p+k) h := by
    apply Prod.ext <;> simp only [point,Int.natCast_add] <;> omega
  rw [hp,ha _ _ hh,Nat.testBit_shiftRight]
  congr 1
  omega

theorem Visible.flip_outside {X B : Int} {a : Board} {b : Nat} {q : Point}
    (ha : Visible X B a b) (hq : ∀ p h : Nat, h≤14 → point X B p h≠q) :
    Visible X B (flip a q) b := by
  intro p h hh
  rw [flip_other _ (hq p h hh),ha p h hh]

def seedGuardMask (d : Nat) : Nat := ([0xf8,0xfe,0x3ff] : List Nat).getD d 0
def seedGuardValue (d : Nat) : Nat := ([0xd8,0xf2,0x3b0] : List Nat).getD d 0

def seedStripe : Nat := 0xffe1ffc3ff87ff0ffe1ffc3ff87ff0ffe1ffc3ff87ff0ffe1ffc3ff87ff

def seedGuard (b p δ d : Nat) : Bool :=
  ((b >>> (15*(p-1+d)+δ)) &&& seedGuardMask d) == seedGuardValue d

/-- Inspect precisely the three leading projected columns and a certified
zero extension after sixteen further pair slots. The bound concerns only
the shifted suffix, not the absolute size of the tape. -/
def seed (b p h : Nat) : Bool :=
  let δ := h-2
  let tail := b >>> (15*(p+2)+δ)
  decide (1≤p ∧ (h=2 ∨ h=4 ∨ h=6)) &&
    (([0,1,2] : List Nat).all (seedGuard b p δ) &&
    (decide (tail < 2^(15*16)) && ((tail &&& seedStripe)==0)))

private theorem seedStart_range {j : Nat} (hj : j≤10) :
    (j+1)/2≤seedStart j+2 := by
  have h : ∀ j : Fin 11, (j.val+1)/2≤seedStart j.val+2 := by decide +kernel
  exact h ⟨j,by omega⟩

private theorem seedGuard_table {d j : Nat}
    (hd : d<3) (hj : j≤10) (hi : 2≤d+(j+1)/2)
    (hs : seedStart j≤d+(j+1)/2-2) :
    (seedGuardMask d).testBit j = true ∧
      (seedGuardValue d).testBit j = (seedColumn (d+(j+1)/2-2)).testBit j := by
  have h : ∀ d : Fin 3, ∀ j : Fin 11,
      2≤d.val+(j.val+1)/2 → seedStart j.val≤d.val+(j.val+1)/2-2 →
        (seedGuardMask d.val).testBit j.val = true ∧
          (seedGuardValue d.val).testBit j.val =
            (seedColumn (d.val+(j.val+1)/2-2)).testBit j.val := by decide +kernel
  exact h ⟨d,hd⟩ ⟨j,by omega⟩ hi hs

private theorem seedColumn_tail {i j : Nat} (hj : j≤10) (hi : (j+1)/2+1≤i) :
    (seedColumn i).testBit j = false := by
  by_cases h : i<6
  · have hh : ∀ i : Fin 6, ∀ j : Fin 11, (j.val+1)/2+1≤i.val →
        (seedColumn i.val).testBit j.val = false := by decide +kernel
    exact hh ⟨i,h⟩ ⟨j,by omega⟩ hi
  · obtain ⟨k,rfl⟩ : ∃ k, i=k+6 := ⟨i-6,by omega⟩
    change Nat.testBit 0 j = false
    exact Nat.zero_testBit j

private theorem stripe_on {a j : Nat} (ha : a<16) (hj : j≤10) :
    seedStripe.testBit (15*a+j)=true := by
  have h : ∀ a : Fin 16, ∀ j : Fin 11,
      seedStripe.testBit (15*a.val+j.val)=true := by decide +kernel
  exact h ⟨a,ha⟩ ⟨j,by omega⟩

private theorem seed_value {b p h i j : Nat}
    (hs : seed b p h=true) (hj : j≤10) (hji : seedStart j≤i) :
    b.testBit (15*(p+1+i-(j+1)/2)+(h-2+j)) = (seedColumn i).testBit j := by
  unfold seed at hs
  dsimp only at hs
  obtain ⟨⟨hp,hHeight⟩,hguards,hTail,hzero⟩ :=
    (by simpa only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using hs :
      (1≤p ∧ (h=2 ∨ h=4 ∨ h=6)) ∧
        (([0,1,2] : List Nat).all (seedGuard b p (h-2))=true) ∧
        (b >>> (15*(p+2)+(h-2)) < 2^(15*16)) ∧
        ((b >>> (15*(p+2)+(h-2))) &&& seedStripe)=0)
  let q := p+1+i-(j+1)/2
  have hstep := seedStart_range hj
  have hq : q+(j+1)/2=p+1+i := by dsimp [q]; omega
  change b.testBit (15*q+(h-2+j)) = (seedColumn i).testBit j
  by_cases hsml : q≤p+1
  · let d := q-(p-1)
    have hd : d<3 := by dsimp [d]; omega
    have hdp : p-1+d=q := by dsimp [d]; omega
    have hdi : d+(j+1)/2-2=i := by omega
    have hmem : d ∈ ([0,1,2] : List Nat) := by
      simp only [List.mem_cons]
      omega
    have hc := List.all_eq_true.mp hguards d hmem
    have e : ((b >>> (15*(p-1+d)+(h-2))) &&& seedGuardMask d) = seedGuardValue d :=
      eq_of_beq hc
    have ht := seedGuard_table hd hj (by omega : 2 ≤ d+(j+1)/2) (by rwa [hdi])
    have ebit := congrArg (fun n => Nat.testBit n j) e
    change (((b >>> (15*(p-1+d)+(h-2))) &&& seedGuardMask d).testBit j) =
      (seedGuardValue d).testBit j at ebit
    rw [Nat.testBit_and,Nat.testBit_shiftRight,ht.1,Bool.and_true,ht.2,hdi,hdp] at ebit
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ebit
  · let a := q-(p+2)
    let z := b >>> (15*(p+2)+(h-2))
    have hqa : q=p+2+a := by dsimp [a]; omega
    have hb : z.testBit (15*a+j) = b.testBit (15*q+(h-2+j)) := by
      unfold z
      rw [Nat.testBit_shiftRight]
      congr 1
      omega
    rw [←hb,seedColumn_tail hj (by omega)]
    by_cases ha : a<16
    · have hh := congrArg (fun n => Nat.testBit n (15*a+j)) hzero
      change (z &&& seedStripe).testBit (15*a+j) = (0:Nat).testBit (15*a+j) at hh
      rw [Nat.testBit_and,stripe_on ha hj,Bool.and_true,Nat.zero_testBit] at hh
      exact hh
    · apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le hTail (Nat.pow_le_pow_right (by decide) (by omega))

/-- Executable projected seed detection sound on any infinite physical board
represented by the packed visible half-strip. -/
theorem seed_sound {X B : Int} {s : State} {b p h : Nat}
    (hv : Visible X B s.board b) (hp : s.pos=point X B p h)
    (hd : s.dir=.east) (hs : seed b p h=true) : EventuallyStandard s := by
  have hh : 1≤p ∧ (h=2 ∨ h=4 ∨ h=6) := by
    have htest := (Bool.and_eq_true_iff.mp hs).1
    exact of_decide_eq_true htest
  apply seed_standard_rows hd
  intro i j hj hji
  have hj' := seedStart_range hj
  let q := p+1+i-(j+1)/2
  have hq : q+(j+1)/2=p+1+i := by dsimp [q]; omega
  have ht : h-2+j≤14 := by omega
  have he : (s.pos.1+i,s.pos.2+(j:Int)-2-i) = point X B q (h-2+j) := by
    rw [hp]
    apply Prod.ext <;> simp only [point] <;> omega
  rw [he,hv _ _ ht]
  exact seed_value hs hj hji

#print axioms Visible.flip_at
#print axioms Visible.shift
#print axioms seed_sound
end LangtonsAnt.Fourteen
