import LastPortal

/-!
# When can a finite board realize the entire read stream?

A periodically recurring black read on perpetual first visits is
a clear obstruction. For any translating source, even one of
infinite support, it is the only obstruction.
-/
namespace LangtonsAnt.Oblique.Clock.Ink
open Footprint Chord Chord.Tripod

def First (s : State) (n : Nat) : Prop :=
  ∀ j, j<n → (run s j).pos≠(run s n).pos

def Spill (s : State) (T P : Nat) : Prop :=
  ∃ n, T≤n ∧ ∀ k, First s (n+P*k) ∧ readColor s (n+P*k)=true

def FiniteWord (s : State) : Prop :=
  ∃ t, FiniteSupport t.board ∧ ∀ j, readColor s j=readColor t j

def Hull (s : State) (T P : Nat) (v p : Point) : Prop :=
  ∃ i j k l : Nat, i<T+P ∧ j<T+P ∧
    p=ray v (run s i).pos k ∧ (run s j).pos=ray v p l

variable {s t : State} {v p : Point} {T P n : Nat}

theorem First.ink (h : First s n) : readColor s n=s.board (run s n).pos :=
  board_unchanged_of_avoids s _ n h

theorem First.move (h : First s n) (he : ∀ j, readColor s j=readColor t j) :
    First t n := by
  intro j hj hg
  have hx := (frame_eq t j n).mpr hg
  rw [←(show readColor s=readColor t from funext he)] at hx
  exact h j hj ((frame_eq s j n).mp hx)

theorem Spill.move (h : Spill s T P) (he : ∀ j, readColor s j=readColor t j) :
    Spill t T P := by
  obtain ⟨n,hn,hh⟩ := h
  exact ⟨n,hn,fun k => ⟨(hh k).1.move he,(he _).symm.trans (hh k).2⟩⟩

theorem finite_clear (hp : 0<P) (hf : FiniteSupport s.board) : ¬Spill s T P := by
  rintro ⟨n,_,h⟩
  obtain ⟨ps,hb⟩ := hf
  obtain ⟨i,j,hij,he⟩ := finite_list_repeats ps (fun k => (run s (n+P*k)).pos)
    (fun k => hb _ ((h k).1.ink.symm.trans (h k).2))
  have := Nat.mul_lt_mul_of_pos_left hij hp
  exact (h j).1 (n+P*i) (by omega) he

theorem FiniteWord.clear (h : FiniteWord s) (hp : 0<P) : ¬Spill s T P := by
  obtain ⟨t,hf,he⟩ := h
  exact fun g => finite_clear hp hf (g.move he)

private theorem shade (h : HighwayFrom s T P v) (hn : T≤n)
    (hf : First s n) (hb : readColor s n=true) (he : ¬Spill s T P) :
    ∃ j l : Nat, j<T+P ∧ (run s j).pos=ray v (run s n).pos l := by
  apply Classical.byContradiction
  intro hs
  apply he
  refine ⟨n,hn,?_⟩
  intro k
  refine ⟨?_,((repeat_shift h k).reads_periodic hn).trans hb⟩
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    intro j hj eq
    by_cases hu : j<T+P
    · exact hs ⟨j,k+1,hu,eq.trans (repeat_shift h (k+1) n hn).1⟩
    obtain ⟨r,rfl⟩ := Nat.le.dest (by omega : P≤j)
    rw [Nat.mul_succ,←Nat.add_assoc,Nat.add_comm P r,
      (h r (by omega)).1,(h (n+P*k) (by omega)).1] at eq
    rw [Nat.mul_succ] at hj
    apply ih r (by omega)
    simp only [Prod.mk.injEq] at eq
    exact Prod.ext (by omega) (by omega)

/-- Every active mark lies on an integral drift segment with both
endpoints amongst the first T+P query positions. -/
theorem sandwich (hp : 0<P) (h : HighwayFrom s T P v) (he : ¬Spill s T P)
    (hb : s.board p=true) (hq : ∃ j, (run s j).pos=p) : Hull s T P v p := by
  obtain ⟨n,hn,hf⟩ := exists_first_nat (fun i => (run s i).pos=p) hq
  subst p
  by_cases hw : n<T+P
  · exact ⟨n,n,0,0,hw,hw,(zero v _).symm,(zero v _).symm⟩
  have first : First s n := hf
  obtain ⟨j,l,hj,hl⟩ := shade h (by omega : T≤n) first (first.ink.trans hb) he
  let i := T+(n-T)%P
  let k := (n-T)/P
  have hi : i<T+P := by unfold i;have := Nat.mod_lt (n-T) hp;omega
  have hk : i+P*k=n := by
    unfold i k
    rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le (by omega)]
  have hg := (repeat_shift h k i (by unfold i;omega)).1
  rw [hk] at hg
  exact ⟨i,j,k,l,hi,hj,hg,hl⟩

theorem active (hp : 0<P) (h : HighwayFrom s T P v) (hf : FiniteSupport s.board)
    (hb : s.board p=true) (hq : ∃ j, (run s j).pos=p) : Hull s T P v p :=
  sandwich hp h (finite_clear hp hf) hb hq

#print axioms First.move
#print axioms Spill.move
#print axioms finite_clear
#print axioms FiniteWord.clear
#print axioms sandwich
#print axioms active
end LangtonsAnt.Oblique.Clock.Ink

/-!
# A projection bound and clipping the support

Any affine halfspace containing the observed prefix also contains
all of its active ink. In particular one may intersect the initial
black set with a square around the *initial* head, even when the
translation starts later.
-/
namespace LangtonsAnt.Oblique.Clock.Ink
open Footprint Chord Chord.Tripod

variable {s : State} {o p v : Point} {T P B R n : Nat}

theorem Hull.ceiling (h : Hull s T P v p) (f : Point → Int) (d c : Int)
    (ha : ∀ z, f (addPoint v z)=f z+d)
    (hc : ∀ i, i<T+P → f (run s i).pos≤c) : f p≤c := by
  have he (q : Point) (k : Nat) : f (ray v q k)=f q+(k:Int)*d := by
    induction k with
    | zero => simp [Footprint.zero]
    | succ k ih =>
      rw [more,ha,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]
      omega
  obtain ⟨i,j,k,l,hi,hj,hk,hl⟩ := h
  by_cases hd : 0≤d
  · have hu := hc j hj
    rw [hl,he] at hu
    have := Int.mul_nonneg (Int.natCast_nonneg l) hd
    omega
  · rw [hk,he]
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) (by omega : d≤0)
    have := hc i hi
    omega

theorem Hull.near (h : Hull s T P v p) (hb : ∀ i, i<T+P → Near o (run s i).pos B) :
    Near o p B := by
  have hx := h.ceiling Prod.fst v.1 (o.1+B)
    (fun z => by simp [addPoint,Int.add_comm])
    (fun i hi => by have := hb i hi;unfold Near mag at this;omega)
  have hy := h.ceiling Prod.snd v.2 (o.2+B)
    (fun z => by simp [addPoint,Int.add_comm])
    (fun i hi => by have := hb i hi;unfold Near mag at this;omega)
  have hl := h.ceiling (fun z => -z.1) (-v.1) (-o.1+B)
    (fun z => by simp only [addPoint];omega)
    (fun i hi => by have := hb i hi;unfold Near mag at this;omega)
  have hr := h.ceiling (fun z => -z.2) (-v.2) (-o.2+B)
    (fun z => by simp only [addPoint];omega)
    (fun i hi => by have := hb i hi;unfold Near mag at this;omega)
  unfold Near mag
  omega

theorem Hull.radius (h : Hull s T P v p) : Near s.pos p ((T+P)/2) := by
  apply h.near
  intro i hi
  exact Tripod.close (T:=0) (P:=T+P) (i:=0) (j:=i) s
    (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega)

def square (o : Point) (R : Nat) : List Point :=
  let ns := List.range (2*R+1)
  ns.flatMap fun (i : Nat) => ns.map fun (j : Nat) => (o.1+(i:Int)-R,o.2+(j:Int)-R)

theorem square_iff : p∈square o R ↔ Near o p R := by
  simp only [square,List.mem_flatMap,List.mem_map,List.mem_range,Near,mag]
  constructor
  · rintro ⟨i,hi,j,hj,h⟩
    obtain ⟨a,b⟩ := Prod.mk.inj
      (show (o.1+(i:Int)-R,o.2+(j:Int)-R)=(p.1,p.2) from h)
    omega
  · intro h
    refine ⟨(p.1-o.1+R).toNat,by omega,(p.2-o.2+R).toNat,by omega,?_⟩
    apply Prod.ext <;> omega

theorem finite_box (h : Local s R) : FiniteSupport s.board :=
  ⟨square s.pos R,fun p hp => square_iff.mpr (h p hp)⟩

def clipped (s : State) (R : Nat) : State :=
  { s with board := fun p =>
    s.board p && decide (mag (p.1-s.pos.1)≤R ∧ mag (p.2-s.pos.2)≤R) }

theorem clipped_iff : (clipped s R).board p=true ↔ s.board p=true ∧ Near s.pos p R := by
  simp only [clipped,Bool.and_eq_true,decide_eq_true_eq,Near]

theorem clipped_local (s : State) (R : Nat) : Local (clipped s R) R :=
  fun _ h => (clipped_iff.mp h).2

theorem clipped_min (h : Local s B) (R : Nat) : Local (clipped s R) (min B R) := by
  intro p hp
  obtain ⟨hb,hr⟩ := clipped_iff.mp hp
  have := h p hb
  change Near s.pos p (min B R)
  unfold Near at *
  omega

theorem preserve (hp : 0<P) (h : HighwayFrom s T P v) (he : ¬Spill s T P)
    (hb : ∀ i, i<T+P → Near s.pos (run s i).pos B) :
    ∀ i, readColor s i=readColor (clipped s B) i := by
  intro i
  have hc : Same s (clipped s B) (i+1) := by
    apply (Clock.same_iff (by exact ⟨rfl,rfl⟩ : Match s (clipped s B))).mpr
    intro j _
    apply Bool.eq_iff_iff.mpr
    rw [clipped_iff]
    exact ⟨fun g => ⟨g,(sandwich hp h he g ⟨j,rfl⟩).near hb⟩,And.left⟩
  exact hc i (by omega)

theorem clip (hp : 0<P) (h : HighwayFrom s T P v) (he : ¬Spill s T P) :
    ∀ i, readColor s i=readColor (clipped s ((T+P)/2)) i := by
  apply preserve hp h he
  intro i hi
  exact Tripod.close (T:=0) (P:=T+P) (i:=0) (j:=i) s (Nat.zero_le _) (Nat.zero_le _)
    (by omega) (by omega)

theorem finite_iff (hp : 0<P) (h : HighwayFrom s T P v) :
    FiniteWord s ↔ ¬Spill s T P :=
  ⟨fun hf => hf.clear hp,fun he =>
    ⟨_,finite_box (clipped_local _ _),clip hp h he⟩⟩

theorem obstruction (hp : 0<P) (h : HighwayFrom s T P v) :
    (¬FiniteWord s) ↔
      ∃ n, T≤n ∧ ∀ k, (∀ j, j<n+P*k → (run s j).pos≠(run s (n+P*k)).pos)
        ∧ readColor s (n+P*k)=true := by
  rw [finite_iff hp h,Classical.not_not]
  rfl

#print axioms Hull.ceiling
#print axioms Hull.near
#print axioms Hull.radius
#print axioms square_iff
#print axioms finite_box
#print axioms clipped_min
#print axioms preserve
#print axioms clip
#print axioms finite_iff
#print axioms obstruction
end LangtonsAnt.Oblique.Clock.Ink
