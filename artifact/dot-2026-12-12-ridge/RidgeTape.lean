import LangtonsAnt

/-!
# A cyclic port tape

Work on an integer lift of the same-pose segment. The switches at a
restored cell alternate even across the seam; those at a changed
cell need not. Periodicity here refers only to the finite tape, not
to subsequent ant dynamics. A slot is an integer modulo n.
-/
namespace LangtonsAnt.Ridge

structure Bead where
  pos : Point
  west : Bool
  south : Bool

/-- True axis = horizontal, true side = negative coordinate. -/
def Bead.port (b : Bead) (h : Bool) := if h then b.west else b.south

def Bead.tag (b : Bead) := b.west == b.south

def adj (p : Point) (h a : Bool) : Point :=
  let d : Int := if a then -1 else 1
  if h then (p.1+d,p.2) else (p.1,p.2+d)

/-- Go back for an arrival port and forward for a departure port. -/
def hop (h arrival : Bool) : Int := if h = arrival then -1 else 1

structure Tape where
  n : Int
  positive : 0 < n
  read : Int → Bead
  axis : Point → Bool
  parity : ∀ p h a, axis (adj p h a) = !axis p
  period : ∀ {i j}, i%n=j%n → read i = read j
  neighbor : ∀ i h, (read (i+hop h (axis (read i).pos))).pos =
    adj (read i).pos h ((read i).port h)
  single : ∀ {p}, (∀ i j, (read i).pos=p → (read j).pos=p → (read i).tag=(read j).tag) →
    ∀ i j, (read i).pos=p → (read j).pos=p → i%n=j%n

namespace Tape

variable (L : Tape)

def At (p : Point) (i : Int) := (L.read i).pos = p

def Hit (p : Point) (h a : Bool) (i : Int) := L.At p i ∧ (L.read i).port h = a

def Once (P : Int → Prop) := (∃ i, P i) ∧ ∀ i j, P i → P j → i%L.n=j%L.n

def Pair (P : Int → Prop) :=
  ∃ i j, P i ∧ P j ∧ i%L.n ≠ j%L.n ∧ ∀ t, P t → t%L.n=i%L.n ∨ t%L.n=j%L.n

def Link (p : Point) (i j : Int) :=
  i < j ∧ L.At p i ∧ L.At p j ∧ ∀ t, i < t → t < j → ¬ L.At p t

def Restored (p : Point) :=
  ∀ {i j}, L.Link p i j → (L.read i).tag ≠ (L.read j).tag

theorem shift {i j : Int} (h : i%L.n=j%L.n) (a : Int) :
    (i+a)%L.n=(j+a)%L.n := by
  rw [Int.add_emod,Int.add_emod j,h]

theorem unshift {i j a : Int} (h : (i+a)%L.n=(j+a)%L.n) : i%L.n=j%L.n := by
  have hx := L.shift h (-a)
  rwa [show i+a+ -a=i by omega,show j+a+ -a=j by omega] at hx

theorem repeat_read (i : Int) : L.read (i+L.n) = L.read i := by
  apply L.period
  rw [Int.add_emod,Int.emod_self,Int.add_zero,Int.emod_emod]

theorem locate (x base : Int) :
    ∃ y, base ≤ y ∧ y < base+L.n ∧ y%L.n=x%L.n := by
  let r := (x-base)%L.n
  have hr : 0 ≤ r := Int.emod_nonneg _ (Int.ne_of_gt L.positive)
  have hs : r < L.n := Int.emod_lt_of_pos _ L.positive
  refine ⟨base+r,by omega,by omega,?_⟩
  rw [Int.add_comm]
  have hh : r%L.n=(x-base)%L.n := Int.emod_emod _ _
  simpa using L.shift hh base

theorem interval_unique {i j : Int} (hi : i < j) (hj : j < i + L.n) :
    i%L.n ≠ j%L.n := by
  intro h
  have ht := L.shift h (-i)
  rw [show i + -i = 0 by omega, Int.zero_emod,Int.emod_eq_of_lt (by omega) (by omega)] at ht
  omega

theorem step_at {i : Int} {p : Point} (h : Bool) (hi : L.At p i) :
    L.At (adj p h ((L.read i).port h)) (i+hop h (L.axis p)) := by
  unfold At at *
  simpa only [hi] using L.neighbor i h

theorem step_hit {i : Int} {p : Point} {h a : Bool} (hi : L.Hit p h a i) :
    L.At (adj p h a) (i+hop h (L.axis p)) := by
  have he := L.step_at h hi.1
  rwa [hi.2] at he

private theorem adjacent_flip {p : Point} {h a b : Bool}
    (he : p=adj (adj p h a) h b) : b = !a := by
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  cases h <;> cases a <;> cases b <;> simp [adj] at hx hy ⊢ <;> omega

theorem cross {i : Int} {p : Point} {h a : Bool} (hi : L.Hit p h a i) :
    L.Hit (adj p h a) h (!a) (i+hop h (L.axis p)) := by
  have hb := L.step_hit hi
  refine ⟨hb,?_⟩
  have hh := L.step_at h hb
  rw [L.parity,show i+hop h (L.axis p)+hop h (!L.axis p) = i by
    cases h <;> cases L.axis p <;> simp [hop] <;> omega] at hh
  exact adjacent_flip (hi.1.symm.trans hh)

theorem cross_iff (i : Int) (p : Point) (h a : Bool) :
    L.Hit p h a i ↔ L.Hit (adj p h a) h (!a) (i+hop h (L.axis p)) := by
  refine ⟨L.cross,fun hq => ?_⟩
  have hh := L.cross hq
  rw [L.parity,show i+hop h (L.axis p)+hop h (!L.axis p) = i by
      cases h <;> cases L.axis p <;> simp [hop] <;> omega,
    show adj (adj p h a) h (!a) = p by
      cases h <;> cases a <;> apply Prod.ext <;> simp [adj] <;> omega,
    Bool.not_not] at hh
  exact hh

theorem once_shift {P Q : Int → Prop} (a : Int) (h : ∀ i, P i ↔ Q (i+a))
    (hp : L.Once P) : L.Once Q := by
  obtain ⟨⟨i,hi⟩,hu⟩ := hp
  have back (j : Int) (hj : Q j) : P (j-a) := (h _).mpr (by simpa using hj)
  refine ⟨⟨i+a,(h i).mp hi⟩,fun j k hj hk => ?_⟩
  simpa using L.shift (hu _ _ (back _ hj) (back _ hk)) a

theorem pair_shift {P Q : Int → Prop} (a : Int) (h : ∀ i, P i ↔ Q (i+a))
    (hp : L.Pair P) : L.Pair Q := by
  obtain ⟨i,j,hi,hj,hn,hs⟩ := hp
  refine ⟨i+a,j+a,(h i).mp hi,(h j).mp hj,fun he => hn (L.unshift he),fun k hk => ?_⟩
  rcases hs (k-a) ((h _).mpr (by simpa using hk)) with he|he
  · exact Or.inl (by simpa using L.shift he a)
  · exact Or.inr (by simpa using L.shift he a)

theorem once_cross {p : Point} {h a : Bool} (hp : L.Once (L.Hit p h a)) :
    L.Once (L.Hit (adj p h a) h (!a)) :=
  L.once_shift _ (fun i => L.cross_iff i p h a) hp

theorem pair_cross {p : Point} {h a : Bool} (hp : L.Pair (L.Hit p h a)) :
    L.Pair (L.Hit (adj p h a) h (!a)) :=
  L.pair_shift _ (fun i => L.cross_iff i p h a) hp

end Tape
end LangtonsAnt.Ridge

/-!
# Successive visits around the seam and restored outer rows
-/
namespace LangtonsAnt.Ridge.Tape

variable (L : Tape)

private theorem earliest {P : Nat → Prop} {n : Nat} (h : P n) :
    ∃ k : Nat, P k ∧ ∀ m < k, ¬ P m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hx : ∃ m < n, P m
    · obtain ⟨m,hm,hp⟩ := hx
      exact ih m hm hp
    · exact ⟨n,h,fun m hm hp => hx ⟨m,hm,hp⟩⟩

theorem next_link {p : Point} {i : Int} (hi : L.At p i) : ∃ j, L.Link p i j := by
  let P := fun m : Nat => L.At p (i+1+m)
  have hn : P (L.n-1).toNat := by
    unfold P At
    rw [show i+1+((L.n-1).toNat:Int) = i+L.n by have := L.positive;omega,L.repeat_read]
    exact hi
  obtain ⟨m,hm,hx⟩ := earliest hn
  refine ⟨i+1+m,by omega,hi,hm,fun t ht hu hp => hx (t-i-1).toNat (by omega) ?_⟩
  unfold P
  rwa [show i+1+((t-i-1).toNat:Int)=t by omega]

theorem translate {p : Point} {i j : Int} (hl : L.Link p i j) {d : Int}
    (hd : (i+d)%L.n=i%L.n) : L.Link p (i+d) (j+d) := by
  have hr (t : Int) : L.read (t+d) = L.read t := by
    apply L.period
    have ht := L.shift hd (t-i)
    rwa [show i+d+(t-i) = t+d by omega,show i+(t-i)=t by omega] at ht
  obtain ⟨hle,hi,hj,hx⟩ := hl
  refine ⟨by omega,?_,?_,fun t ht hu hp => hx (t-d) (by omega) (by omega) ?_⟩
  · unfold At;rw [hr];exact hi
  · unfold At;rw [hr];exact hj
  · unfold At;rw [← hr (t-d),show t-d+d=t by omega];exact hp

theorem unique_right {p : Point} {i j k : Int}
    (h : L.Link p i j) (g : L.Link p i k) : j=k := by
  have ha : ¬ j<k := fun ht => g.2.2.2 j h.1 ht h.2.2.1
  have hb : ¬ k<j := fun ht => h.2.2.2 k g.1 ht g.2.2.1
  omega

theorem unique_left {p : Point} {i j k : Int}
    (h : L.Link p i k) (g : L.Link p j k) : i=j := by
  have ha : ¬ i<j := fun ht => h.2.2.2 j ht g.1 g.2.1
  have hb : ¬ j<i := fun ht => g.2.2.2 i ht h.1 h.2.1
  omega

theorem next_eq {p : Point} {i j a b : Int}
    (h : L.Link p i j) (g : L.Link p a b) (ha : i%L.n=a%L.n) : j%L.n=b%L.n := by
  have hd : (i+(a-i))%L.n=i%L.n := by rw [show i+(a-i)=a by omega,ha]
  have ht := L.translate h hd
  rw [show i+(a-i)=a by omega] at ht
  have hh := L.shift hd (j-i)
  rw [show i+(a-i)+(j-i) = j+(a-i) by omega,L.unique_right ht g,
    show i+(j-i)=j by omega] at hh
  exact hh.symm

theorem prev_eq {p : Point} {i j a b : Int}
    (h : L.Link p i j) (g : L.Link p a b) (hb : j%L.n=b%L.n) : i%L.n=a%L.n := by
  have hd : (j+(b-j))%L.n=j%L.n := by rw [show j+(b-j)=b by omega,hb]
  have hh := L.shift hd (i-j)
  rw [show j+(b-j)+(i-j) = i+(b-j) by omega,show j+(i-j)=i by omega] at hh
  have ht := L.translate h hh
  rw [show j+(b-j)=b by omega] at ht
  rw [L.unique_left ht g] at hh
  exact hh.symm

/-- A two-cycle at p leaves no third slot there. -/
theorem two_cycle {p : Point} {i j k : Int}
    (h : L.Link p i j) (g : L.Link p j k) (he : k%L.n=i%L.n) {t : Int} (ht : L.At p t) :
    t%L.n=i%L.n ∨ t%L.n=j%L.n := by
  obtain ⟨a,ha,hb,hc⟩ := L.locate t i
  have hle : i+L.n ≤ k := Int.le_of_not_gt (fun hh =>
    L.interval_unique (Int.lt_trans h.1 g.1) hh he.symm)
  have hp : L.At p a := by unfold At;rw [L.period hc];exact ht
  by_cases hi : a=i
  · subst a;exact Or.inl hc.symm
  by_cases hj : a=j
  · subst a;exact Or.inr hc.symm
  by_cases hd : a<j
  · exact False.elim (h.2.2.2 a (by omega) hd hp)
  · exact False.elim (g.2.2.2 a (by omega) (by omega) hp)

theorem once_other {p : Point} {P Q : Int → Prop} (hp : L.Once P)
    (hq : ∀ i, P i ∨ Q i → L.At p i)
    (hx : ∀ {i j}, L.Link p i j → (P i → Q j) ∧ (Q i → P j)) : L.Once Q := by
  obtain ⟨⟨i,hi⟩,hu⟩ := hp
  obtain ⟨j,hj⟩ := L.next_link (hq i (Or.inl hi))
  refine ⟨⟨j,(hx hj).1 hi⟩,fun a b ha hb => ?_⟩
  obtain ⟨u,ht⟩ := L.next_link (hq a (Or.inr ha))
  obtain ⟨v,hw⟩ := L.next_link (hq b (Or.inr hb))
  exact L.prev_eq ht hw (hu u v ((hx ht).2 ha) ((hx hw).2 hb))

theorem pair_union {P Q R : Int → Prop} (hp : L.Once P) (hq : L.Once Q)
    (hd : ∀ i j, P i → Q j → i%L.n ≠ j%L.n)
    (he : ∀ i, R i ↔ P i ∨ Q i) : L.Pair R := by
  obtain ⟨⟨i,hi⟩,hu⟩ := hp
  obtain ⟨⟨j,hj⟩,hv⟩ := hq
  exact ⟨i,j,(he i).mpr (Or.inl hi),(he j).mpr (Or.inr hj),hd i j hi hj,
    fun t ht => ((he t).mp ht).imp (fun h => hu t i h hi) (fun h => hv t j h hj)⟩

theorem wall {p : Point} {h a c : Bool} (hr : L.Restored p)
    (hw : ∀ i, L.At p i → (L.read i).port (!h)=c)
    (hu : L.Once (L.Hit p h a)) :
    L.Once (L.Hit p h (!a)) ∧ L.Pair (L.Hit p (!h) c) := by
  have flip {i j : Int} (hl : L.Link p i j) :
      (L.read i).port h ≠ (L.read j).port h := by
    have he := (hw i hl.2.1).trans (hw j hl.2.2.1).symm
    intro hd
    apply hr hl
    cases h <;> simp [Bead.port] at he hd <;> simp only [Bead.tag,he,hd]
  have hv : L.Once (L.Hit p h (!a)) := by
    apply L.once_other (p := p) hu (fun _ h => h.elim And.left And.left)
    intro i j hl
    have hf := flip hl
    exact ⟨fun ha => ⟨hl.2.2.1,by rw [ha.2] at hf;cases a <;> simpa using hf⟩,
       fun ha => ⟨hl.2.2.1,by rw [ha.2] at hf;cases a <;> simpa using hf⟩⟩
  refine ⟨hv,L.pair_union hu hv ?_ ?_⟩
  · intro i j hi hj he
    have hn := hi.2
    rw [L.period he,hj.2] at hn
    cases a <;> contradiction
  · intro i
    constructor
    · intro hi
      by_cases he : (L.read i).port h = a
      · exact Or.inl ⟨hi.1,he⟩
      · exact Or.inr ⟨hi.1,by cases a <;> simpa using he⟩
    · intro hi
      have hp : L.At p i := hi.elim And.left And.left
      exact ⟨hp,hw i hp⟩

theorem corner {p : Point} {w s : Bool} (he : ∃ i, L.At p i)
    (hw : ∀ i, L.At p i → (L.read i).west=w)
    (hs : ∀ i, L.At p i → (L.read i).south=s) :
    L.Once (L.Hit p true w) ∧ L.Once (L.Hit p false s) := by
  obtain ⟨i,hi⟩ := he
  have hu := L.single (p := p) (fun j k hj hk => by
    simp only [Bead.tag,hw j hj,hw k hk,hs j hj,hs k hk])
  exact ⟨⟨⟨i,hi,hw i hi⟩,fun j k hj hk => hu j k hj.1 hk.1⟩,
    ⟨⟨i,hi,hs i hi⟩,fun j k hj hk => hu j k hj.1 hk.1⟩⟩

end LangtonsAnt.Ridge.Tape
