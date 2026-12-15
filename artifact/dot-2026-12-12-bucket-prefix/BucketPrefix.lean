import LassoCensus

/-!
# Full observation recovery with both a radius and a count

A state with N marks must be listed without repetitions. There is
no promise of an eventual translation. The tested heads and headings
are allowed to vary.
-/
namespace LangtonsAnt.Oblique.Clock.Bucket
open Review Lasso Chord Chord.Tripod

structure Good (R N : Nat) (f : FiniteState) : Prop where
  unique : f.black.Nodup
  size : f.black.length=N
  box : Local f.toState R

def Spent (s : State) (R n : Nat) (c : Bool) : Prop :=
  ∀ p, Near s.pos p R → s.board p=c → Seen s n p

def Locked (R N : Nat) (f : FiniteState) (n : Nat) : Prop :=
  ∀ g, Good R N g → Same f.toState g.toState n →
    ∀ j, readColor f.toState j=readColor g.toState j

def align (s : State) (g : FiniteState) : FiniteState :=
  ⟨g.black.map (fun p => world s (back g.toState p)),s.pos,s.dir⟩

variable {s : State} {R N n : Nat} {f g : FiniteState} {p : Point}

theorem ink : f.toState.board p=true ↔ p∈f.black :=
  ⟨fun h => of_decide_eq_true h,fun h => decide_eq_true h⟩

theorem Good.align (h : Good R N g) (s : State) : Good R N (Bucket.align s g) := by
  constructor
  · apply List.pairwise_map.mpr
    apply h.unique.imp
    intro p q hn he
    have hm := congrArg (fun x => world g.toState (back s x)) he
    simp only [back_world,world_back] at hm
    exact hn hm
  · simp only [Bucket.align,List.length_map,h.size]
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (ink.mp hp)
    apply (world_near s _).mp
    apply (world_near g.toState _).mpr
    rw [world_back]
    exact h.box _ (ink.mpr hq)

theorem align_ink (s : State) (g : FiniteState) (p : Point) :
    (align s g).toState.board (world s p)=g.toState.board (world g.toState p) := by
  apply Bool.eq_iff_iff.mpr
  rw [ink,ink]
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := List.mem_map.mp h
    have hm := congrArg (fun x => world g.toState (back s x)) he
    simp only [back_world,world_back] at hm
    exact hm ▸ hq
  · intro h
    exact List.mem_map.mpr ⟨_,h,by rw [back_world]⟩

theorem align_reads (s : State) (g : FiniteState) (i : Nat) :
    readColor (align s g).toState i=readColor g.toState i := by
  have ha := home_pose (align s g).toState
  have hb := home_pose g.toState
  have hm : Footprint.Match (home (align s g).toState) (home g.toState) :=
    ⟨ha.1.trans hb.1.symm,ha.2.trans hb.2.symm⟩
  have he : Same (home (align s g).toState) (home g.toState) (i+1) := by
    apply (Clock.same_iff hm).mpr
    intro j _
    rw [home_board,home_board]
    exact align_ink s g _
  rw [←home_reads,←home_reads g.toState]
  exact he i (by omega)

private theorem equal_ink (h : Good R N f) (k : Good R N g) (hs : f.black⊆g.black) :
    ∀ p, f.toState.board p=g.toState.board p := by
  intro p
  apply Bool.eq_iff_iff.mpr
  rw [ink,ink]
  refine ⟨fun hp => hs hp,?_⟩
  intro hp
  apply Classical.byContradiction
  intro hx
  have h₀ : (p::f.black).Nodup := List.nodup_cons.mpr ⟨hx,h.unique⟩
  have h₁ : p::f.black⊆g.black := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl|he
    · exact hp
    · exact hs he
  have := h₀.length_le_of_subset h₁
  rw [List.length_cons,h.size,k.size] at this
  omega

theorem lock (h : Good R N f)
    (he : Covered f.toState R n ∨ Spent f.toState R n true ∨ Spent f.toState R n false) :
    Locked R N f n := by
  intro g k hg
  rcases he with hc|he
  · exact hc.certain h.box g.toState k.box hg
  let t := align f.toState g
  have kt : Good R N t := k.align f.toState
  have hm : Footprint.Match f.toState t.toState := ⟨rfl,rfl⟩
  have hx : Same f.toState t.toState n :=
    fun i hi => (hg i hi).trans (align_reads f.toState g i).symm
  have known (p : Point) (hp : Seen f.toState n p) :
      f.toState.board p=t.toState.board p := by
    obtain ⟨i,hi,rfl⟩ := hp
    exact (Clock.same_iff hm).mp hx i hi
  have all (p : Point) : f.toState.board p=t.toState.board p := by
    rcases he with hd|hw
    · refine equal_ink h kt ?_ p
      intro q hq
      have h₀ : f.toState.board q=true := ink.mpr hq
      exact ink.mp ((known q (hd _ (h.box _ h₀) h₀)).symm.trans h₀)
    · symm
      refine equal_ink kt h ?_ p
      intro q hq
      have h₀ : t.toState.board q=true := ink.mpr hq
      cases hh : f.toState.board q with
      | true => exact ink.mp hh
      | false =>
        have hc := known q (hw _ (kt.box _ h₀) hh)
        rw [hh,h₀] at hc
        contradiction
  intro i
  have hi : Same f.toState t.toState (i+1) :=
    (Clock.same_iff hm).mpr (fun _ _ => all _)
  exact (hi i (by omega)).trans (align_reads _ _ i)

#print axioms Good.align
#print axioms align_ink
#print axioms align_reads
#print axioms lock
end LangtonsAnt.Oblique.Clock.Bucket

/-!
# Exchange an unseen local site for an opposite-color site

If none of the three tests suffices, there is a still-unseen
queried site and a free site of the opposite color. Moving one
mark gives a different full tape with exactly the same count,
radius bound, initial pose and observed readings.
-/
namespace LangtonsAnt.Oblique.Clock.Bucket
open Review Lasso Chord Chord.Tripod

def swap (f : FiniteState) (a b : Point) : FiniteState :=
  ⟨b::f.black.erase a,f.pos,f.dir⟩

variable {R N n : Nat} {f : FiniteState} {a b p : Point} {c : Bool}

theorem swap_ink (h : Good R N f) :
    (swap f a b).toState.board p=true ↔ p=b ∨ p≠a ∧ f.toState.board p=true := by
  rw [ink,ink]
  change p∈b::f.black.erase a ↔ _
  rw [List.mem_cons,h.unique.mem_erase_iff]

theorem swap_good (h : Good R N f) (ha : f.toState.board a=true)
    (hb : f.toState.board b=false) (hr : Near f.toState.pos b R) :
    Good R N (swap f a b) := by
  have hma := ink.mp ha
  have hmb : b∉f.black := by intro e;have := (ink (f:=f)).mpr e;rw [hb] at this;contradiction
  constructor
  · exact List.nodup_cons.mpr ⟨fun hp => hmb (List.mem_of_mem_erase hp),h.unique.erase _⟩
  · have := List.length_pos_of_mem hma
    change (b::f.black.erase a).length=N
    rw [List.length_cons,List.length_erase,ite_eq_left hma,←h.size]
    omega
  · intro q hq
    rcases (swap_ink h).mp hq with rfl|he
    · exact hr
    · exact h.box _ he.2

theorem exchange (h : Good R N f) (hl : Locked R N f n)
    (ha : f.toState.board a=true) (hb : f.toState.board b=false) (hr : Near f.toState.pos b R)
    (ua : ¬Seen f.toState n a) (ub : ¬Seen f.toState n b) :
    ∀ i, (run f.toState i).pos≠a ∧ (run f.toState i).pos≠b := by
  have k := swap_good h ha hb hr
  have hm : Footprint.Match f.toState (swap f a b).toState := ⟨rfl,rfl⟩
  have hs : Same f.toState (swap f a b).toState n := by
    apply (Clock.same_iff hm).mpr
    intro i hi
    have xa : (run f.toState i).pos≠a := fun he => ua ⟨i,hi,he⟩
    have xb : (run f.toState i).pos≠b := fun he => ub ⟨i,hi,he⟩
    apply Bool.eq_iff_iff.mpr
    rw [swap_ink h]
    exact ⟨fun e => .inr ⟨xa,e⟩,fun e => (e.resolve_left xb).2⟩
  intro i
  have he : Same f.toState (swap f a b).toState (i+1) := fun j _ => hl _ k hs j
  have hx := (Clock.same_iff hm).mp he i (by omega)
  constructor
  · intro eq
    rw [eq,ha] at hx
    rcases (swap_ink h).mp hx.symm with hm|hm
    · rw [hm,hb] at ha;contradiction
    · exact hm.1 rfl
  · intro eq
    rw [eq,hb] at hx
    have hp : (swap f a b).toState.board b=true := (swap_ink h).mpr (.inl rfl)
    rw [hp] at hx;contradiction

theorem available (h : ¬Spent f.toState R n c) :
    ∃ p, Near f.toState.pos p R ∧ f.toState.board p=c ∧ ¬Seen f.toState n p := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro p hp he
  exact Classical.byContradiction (fun e => hn ⟨p,hp,he,e⟩)

theorem locked_iff (h : Good R N f) :
    Locked R N f n ↔ Covered f.toState R n ∨
      Spent f.toState R n true ∨ Spent f.toState R n false := by
  refine ⟨?_,lock h⟩
  intro hl
  by_cases hd : Spent f.toState R n true
  · exact .inr (.inl hd)
  by_cases hw : Spent f.toState R n false
  · exact .inr (.inr hw)
  obtain ⟨a,_,ha,ua⟩ := available hd
  obtain ⟨b,hr,hb,ub⟩ := available hw
  apply Or.inl
  intro i hi
  apply Classical.byContradiction
  intro hm
  cases he : f.toState.board (run f.toState i).pos with
  | true => exact (exchange h hl he hb hr hm ub i).1 rfl
  | false => exact (exchange h hl ha he hi ua hm i).2 rfl

#print axioms swap_ink
#print axioms swap_good
#print axioms exchange
#print axioms available
#print axioms locked_iff
end LangtonsAnt.Oblique.Clock.Bucket

/-!
# How many entries have been determined by a finite tape?

The two prices count first readings of each color inside the
initial R-square. The input need not be a periodic word. For a
realizable tape, these are exact counts of occupied slots, not
upper estimates.
-/
namespace LangtonsAnt.Oblique.Clock.Bucket
open Ink Review Lasso Survey Chord Chord.Tripod

def seen (s : State) (n : Nat) (p : Point) :=
  (List.range n).any fun i => decide ((run s i).pos=p)

def region (s : State) (R : Nat) (c : Bool) :=
  (square s.pos R).filter fun p => s.board p==c

def known (s : State) (R n : Nat) (c : Bool) :=
  (region s R c).filter (seen s n)

def remaining (s : State) (R n : Nat) :=
  (square s.pos R).filter fun p => !seen s n p

variable {s : State} {R n N : Nat} {f : FiniteState} {p : Point} {c : Bool}

theorem seen_iff : seen s n p=true ↔ Seen s n p := by
  simp only [seen,List.any_eq_true,List.mem_range,decide_eq_true_eq,Seen]

theorem region_iff : p∈region s R c ↔ Near s.pos p R ∧ s.board p=c := by
  rw [region,List.mem_filter,beq_iff_eq,square_iff]

theorem known_iff :
    p∈known s R n c ↔ (Near s.pos p R ∧ s.board p=c) ∧ Seen s n p := by
  rw [known,List.mem_filter,region_iff,seen_iff]

theorem remaining_iff : p∈remaining s R n ↔ Near s.pos p R ∧ ¬Seen s n p := by
  rw [remaining,List.mem_filter,square_iff,Bool.not_eq_true',←seen_iff,Bool.eq_false_iff]

theorem spent_iff :
    Spent s R n c ↔ (known s R n c).length=(region s R c).length := by
  rw [known,List.length_filter_eq_length_iff]
  simp only [seen_iff,region_iff]
  exact ⟨fun h p hp => h _ hp.1 hp.2,fun h p hp he => h p ⟨hp,he⟩⟩

theorem size_square (p : Point) (R : Nat) : (square p R).length=area R := by
  let g := fun (i : Nat) => (List.range (2*R+1)).map fun (j : Nat) =>
    (p.1+(i:Int)-R,p.2+(j:Int)-R)
  have aux (xs : List Nat) : (xs.flatMap g).length=xs.length*(2*R+1) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
        Nat.add_mul xs.length 1,Nat.one_mul,Nat.add_comm]
      simp only [g,List.length_map,List.length_range]
  have he := aux (List.range (2*R+1))
  rw [List.length_range] at he
  exact he

theorem full_size (s : State) (R : Nat) :
    (region s R true).length+(region s R false).length=area R := by
  have aux (ps : List Point) :
      (ps.filter (fun p => s.board p==true)).length+
      (ps.filter (fun p => s.board p==false)).length=ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      cases hc : s.board p <;> simp [hc] at ih ⊢ <;> omega
  exact (aux _).trans (size_square s.pos R)

theorem prices (s : State) (R n : Nat) :
    (known s R n true).length+(known s R n false).length+
      (remaining s R n).length=area R := by
  have aux (ps : List Point) :
      ((ps.filter (fun p => s.board p==true)).filter (seen s n)).length+
      ((ps.filter (fun p => s.board p==false)).filter (seen s n)).length+
      (ps.filter (fun p => !seen s n p)).length=ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      cases hc : s.board p <;> cases hh : seen s n p <;>
        simp [hc,hh] at ih ⊢ <;> omega
  exact (aux _).trans (size_square s.pos R)

theorem capacity (h : Good R N f) :
    (region f.toState R true).length=N ∧
      (region f.toState R false).length+N=area R := by
  have he : (region f.toState R true).length=N := by
    rw [←h.size]
    have hd : (region f.toState R true).Nodup := (square_distinct _ _).filter _
    refine Nat.le_antisymm (hd.length_le_of_subset ?_) (h.unique.length_le_of_subset ?_)
    · exact fun _ hp => ink.mp (region_iff.mp hp).2
    · exact fun _ hp => region_iff.mpr ⟨h.box _ (ink.mpr hp),ink.mpr hp⟩
  have hu := full_size f.toState R
  exact ⟨he,by omega⟩

#print axioms known_iff
#print axioms remaining_iff
#print axioms spent_iff
#print axioms prices
#print axioms capacity
end LangtonsAnt.Oblique.Clock.Bucket

/-!
# Prices from the observed bits alone

Each position is computed in the standard origin/north frame.
Count an index only when its position differs from all earlier
ones and lies in the square. At a first query the supplied bit
is precisely the initial color.
-/
namespace LangtonsAnt.Oblique.Clock.Bucket
open Ink Review Lasso Survey Chord Chord.Tripod

def symbol (xs : List Bool) (i : Nat) := xs[i]?.getD false
def first (xs : List Bool) (i : Nat) :=
  (List.range i).all fun j => decide (wordPos (symbol xs) j≠wordPos (symbol xs) i)
def owed (R : Nat) (xs : List Bool) (c : Bool) :=
  ((List.range xs.length).filter fun i =>
    first xs i && (decide (speed (wordPos (symbol xs) i)≤R) && (symbol xs i==c))).length

variable {s : State} {R N i : Nat} {f : FiniteState} {xs : List Bool} {c : Bool}

theorem located (hx : Shows s xs) (hi : i<xs.length) :
    wordPos (symbol xs) i=wordPos (readColor s) i := by
  exact congrArg Prod.fst (wordTrace_congr (n:=i) (w:=symbol xs) (u:=readColor s)
    (fun j hj => by simp [symbol,hx _ (by omega : j<xs.length)]))

theorem first_iff (hx : Shows s xs) (hi : i<xs.length) :
    first xs i=true ↔ First s i := by
  simp only [first,List.all_eq_true,List.mem_range,decide_eq_true_eq,First]
  constructor
  · intro h j hj he
    exact h j hj (by rw [located hx hi,located hx (by omega : j<xs.length),frame_eq];exact he)
  · intro h j hj he
    rw [located hx hi,located hx (by omega : j<xs.length),frame_eq] at he
    exact h j hj he

theorem due (hx : Shows s xs) :
    owed R xs c=(known s R xs.length c).length := by
  let b := fun p => inside s R p && (s.board p==c)
  have same (p : Point) : p∈arrivals s b xs.length ↔ p∈known s R xs.length c := by
    simp only [arrivals_iff,b,Bool.and_eq_true,inside_iff,beq_iff_eq,known_iff]
    exact and_comm
  have ht : owed R xs c=(arrivals s b xs.length).length := by
    unfold arrivals owed
    rw [List.length_map]
    apply congrArg List.length
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,first_iff hx hi,fresh_iff,decide_eq_true_eq,b,
      inside_iff,beq_iff_eq]
    apply and_congr_right
    intro hf
    have hc : symbol xs i=readColor s i := by simp [symbol,hx i hi]
    rw [located hx hi,hc,hf.ink,←frame_near]
    apply and_congr_left
    intro _
    simp only [Near,mag,speed]
    omega
  rw [ht]
  have hd : (known s R xs.length c).Nodup := ((square_distinct _ _).filter _).filter _
  exact Nat.le_antisymm ((Survey.unique _ _ _).length_le_of_subset (fun _ hp => (same _).mp hp))
    (hd.length_le_of_subset (fun _ hp => (same _).mpr hp))

theorem limits (h : Good R N f) (hx : Shows f.toState xs) :
    owed R xs true≤N ∧ N+owed R xs false≤area R := by
  rw [due hx,due hx]
  have hl (c : Bool) :
      (known f.toState R xs.length c).length≤(region f.toState R c).length :=
    List.length_filter_le _ _
  have h₁ := hl true
  have h₂ := hl false
  have hc := capacity h
  omega

theorem locked_prices (h : Good R N f) (hx : Shows f.toState xs) :
    Locked R N f xs.length ↔ Covered f.toState R xs.length ∨
      owed R xs true=N ∨ N+owed R xs false=area R := by
  rw [locked_iff h,spent_iff,spent_iff,due hx,due hx,(capacity h).1]
  have hc := (capacity h).2
  apply or_congr Iff.rfl
  omega

#print axioms located
#print axioms first_iff
#print axioms due
#print axioms limits
#print axioms locked_prices
end LangtonsAnt.Oblique.Clock.Bucket

/-!
# Feasibility of any finite read prefix under an exact ink budget

The input is just the radius R, exact black count N and list
of observed reads. No pose or realizability promise is needed.
-/
namespace LangtonsAnt.Oblique.Clock.Bucket
open Ink Review Lasso Chord Chord.Tripod

def Compatible (R N : Nat) (xs : List Bool) : Prop :=
  ∃ f, Good R N f ∧ Shows f.toState xs

def accepts (R N : Nat) (xs : List Bool) :=
  feasible R xs && decide (owed R xs true≤N ∧ N+owed R xs false≤area R)

variable {s : State} {R N : Nat} {f : FiniteState} {xs : List Bool}

theorem furnish (hl : Local s R) (hx : Shows s xs)
    (hb : owed R xs true≤N) (hw : N+owed R xs false≤area R) :
    Compatible R N xs := by
  let dark := known s R xs.length true
  let count := N-dark.length
  let extra := (remaining s R xs.length).take count
  let f : FiniteState := ⟨dark++extra,s.pos,s.dir⟩
  have sub : extra⊆remaining s R xs.length := fun _ hp => List.mem_of_mem_take hp
  have h0 : dark.Nodup := ((square_distinct _ _).filter _).filter _
  have h1 : (remaining s R xs.length).Nodup := (square_distinct _ _).filter _
  have h2 : extra.Nodup := List.Nodup.sublist (List.take_sublist _ _) h1
  have hf : Good R N f := by
    constructor
    · apply List.pairwise_append.mpr
      refine ⟨h0,h2,?_⟩
      intro p hp q hq he
      subst q
      exact (remaining_iff.mp (sub hq)).2 (known_iff.mp hp).2
    · change (dark++extra).length=N
      rw [List.length_append]
      unfold extra count dark
      rw [List.length_take]
      rw [due hx] at hb hw
      have := prices s R xs.length
      omega
    · intro p hp
      have hmem : p∈dark++extra := ink.mp hp
      rcases List.mem_append.mp hmem with h|h
      · exact (known_iff.mp h).1.1
      · exact (remaining_iff.mp (sub h)).1
  refine ⟨f,hf,hx.transport ?_⟩
  apply (Clock.same_iff (by exact ⟨rfl,rfl⟩ : Footprint.Match s f.toState)).mpr
  intro i hi
  have hv : Seen s xs.length (run s i).pos := ⟨i,hi,rfl⟩
  apply Bool.eq_iff_iff.mpr
  rw [ink]
  change s.board (run s i).pos=true ↔ (run s i).pos∈dark++extra
  rw [List.mem_append]
  constructor
  · exact fun h => .inl (known_iff.mpr ⟨⟨hl _ h,h⟩,hv⟩)
  · rintro (h|h)
    · exact (known_iff.mp h).1.2
    · exact ((remaining_iff.mp (sub h)).2 hv).elim

theorem accepts_iff : accepts R N xs=true ↔ Compatible R N xs := by
  rw [accepts,Bool.and_eq_true,feasible_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨s,hl,hx⟩,hb,hw⟩
    exact furnish hl hx hb hw
  · rintro ⟨f,hf,hx⟩
    exact ⟨⟨f.toState,hf.box,hx⟩,limits hf hx⟩

theorem range :
    Compatible R N xs ↔ Realized R xs ∧ owed R xs true≤N ∧ N+owed R xs false≤area R := by
  rw [←accepts_iff,accepts,Bool.and_eq_true,feasible_iff,decide_eq_true_eq]

#print axioms furnish
#print axioms accepts_iff
#print axioms range
#eval accepts 0 0 [false]
#eval accepts 0 1 [false]
#eval accepts 1 2 [true,true]
#eval accepts 1 2 [true,true,true]
end LangtonsAnt.Oblique.Clock.Bucket
