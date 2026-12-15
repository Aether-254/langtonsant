import LassoFit

/-!
# All attainable exact black counts in one square

Fix an infinite tape u followed by repetitions of w. Initial
black marks on the live footprint are mandatory; every site
off the footprint within the R-box is an independent choice.
-/
namespace LangtonsAnt.Oblique.Clock.Lasso
open Ink Chord Chord.Tripod

def holes (u w : List Bool) (R : Nat) : List Point :=
  let T := u.length
  let P := w.length
  let v := velocity u w
  let ph := phases u w
  (square (0,0) R).filter fun p =>
    !((ph.filterMap (slot T P v p)).any fun _ => true)

def expand (u w : List Bool) (ys : List Point) : FiniteState :=
  ⟨(seed u w).black++ys,(0,0),.north⟩

def Stock (u w : List Bool) (R N : Nat) (f : FiniteState) : Prop :=
  f.black.Nodup ∧ f.black.length=N ∧ Local f.toState R ∧ Runs u w f.toState

def Attains (u w : List Bool) (R N : Nat) : Prop :=
  0<w.length ∧ ∃ f, Stock u w R N f

variable {u w : List Bool} {R N : Nat} {ys : List Point} {p : Point} {f : FiniteState}

theorem holes_iff : p∈holes u w R ↔ Near (0,0) p R ∧ live u w p=false := by
  change p∈(square (0,0) R).filter (fun q => !live u w q) ↔ _
  rw [List.mem_filter,square_iff,Bool.not_eq_true']

theorem holes_unique (u w : List Bool) (R : Nat) : (holes u w R).Nodup :=
  (square_distinct (0,0) R).filter _

theorem upper (hp : 0<w.length) (hf : Runs u w f.toState)
    (hd : f.black.Nodup) (hl : Local f.toState R) :
    f.black.length≤(seed u w).black.length+(holes u w R).length := by
  have h : Realizable u w := ⟨hp,_,f.finiteSupport,hf⟩
  have hm : f.black ⊆ ((seed u w).black++holes u w R).map (world f.toState) := by
    intro p hb
    have hh : f.toState.board p=true := decide_eq_true hb
    refine List.mem_map.mpr ⟨back f.toState p,?_,world_back _ _⟩
    rw [List.mem_append]
    rcases either h hf hh with he|he
    · exact .inl he
    · refine .inr (holes_iff.mpr ⟨(world_near f.toState _).mpr ?_,he⟩)
      rw [world_back]
      exact hl _ hh
  have he := hd.length_le_of_subset hm
  rwa [List.length_map,List.length_append] at he

private theorem aligned (u w : List Bool) (ys : List Point) (p : Point) :
    world (expand u w ys).toState p=p := by
  change addPoint (0,0) (rotatePoint .north p)=p
  simp [addPoint,rotatePoint]

theorem expand_iff (h : Realizable u w) (hl : Local (seed u w).toState R) :
    ((expand u w ys).black.Nodup ∧ Local (expand u w ys).toState R ∧
      Runs u w (expand u w ys).toState) ↔ ys.Nodup ∧ ys ⊆ holes u w R := by
  change (((seed u w).black++ys).Nodup ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨hd,hb,hf⟩
    obtain ⟨_,hy,hdis⟩ := List.pairwise_append.mp hd
    refine ⟨hy,?_⟩
    intro p hp
    have hi : p∈(expand u w ys).black := List.mem_append.mpr (.inr hp)
    have hc : (expand u w ys).toState.board p=true := decide_eq_true hi
    apply holes_iff.mpr
    refine ⟨hb p hc,Bool.eq_false_iff.mpr ?_⟩
    intro he
    have hz := (cylinder h).mp hf p he
    rw [aligned,hc] at hz
    exact hdis p (of_decide_eq_true hz) p hp rfl
  · rintro ⟨hy,hsub⟩
    refine ⟨List.pairwise_append.mpr ⟨unique_marks u w,hy,?_⟩,?_,(cylinder h).mpr ?_⟩
    · intro p hp q hq he
      subst q
      have hg := (holes_iff.mp (hsub hq)).2
      rw [marked_live h hp] at hg
      contradiction
    · intro p hp
      have hmem : p∈(seed u w).black++ys := of_decide_eq_true hp
      rcases List.mem_append.mp hmem with he|he
      · exact hl p (decide_eq_true he)
      · exact (holes_iff.mp (hsub he)).1
    · intro p hp
      have hn : p∉ys := by
        intro he
        have hg := (holes_iff.mp (hsub he)).2
        rw [hp] at hg
        contradiction
      rw [aligned]
      change decide (p∈(seed u w).black)=decide (p∈(seed u w).black++ys)
      simp [hn]

def place (u w : List Bool) (R N : Nat) :=
  expand u w ((holes u w R).take (N-(seed u w).black.length))

theorem fill (h : Realizable u w) (hl : Local (seed u w).toState R)
    (ha : (seed u w).black.length≤N) (hb : N≤(seed u w).black.length+(holes u w R).length) :
    Stock u w R N (place u w R N) := by
  let m := N-(seed u w).black.length
  obtain ⟨hd,h₀,hr⟩ := (expand_iff (ys:=(holes u w R).take m) h hl).mpr
    ⟨List.Nodup.sublist (List.take_sublist _ _) (holes_unique u w R),
      fun _ hp => List.mem_of_mem_take hp⟩
  refine ⟨hd,?_,h₀,hr⟩
  change ((seed u w).black++(holes u w R).take m).length=N
  rw [List.length_append,List.length_take]
  unfold m
  omega

theorem interval :
    Attains u w R N ↔ Realizable u w ∧ Local (seed u w).toState R ∧
      (seed u w).black.length≤N ∧ N≤(seed u w).black.length+(holes u w R).length := by
  constructor
  · rintro ⟨hp,f,hd,rfl,hl,hf⟩
    have h : Realizable u w := ⟨hp,f.toState,f.finiteSupport,hf⟩
    exact ⟨h,minimum_radius h hf hl,least hp hf,upper hp hf hd hl⟩
  · rintro ⟨h,hl,ha,hb⟩
    exact ⟨h.1,_,fill h hl ha hb⟩

#print axioms holes_iff
#print axioms holes_unique
#print axioms upper
#print axioms expand_iff
#print axioms fill
#print axioms interval
end LangtonsAnt.Oblique.Clock.Lasso

/-!
# Executable interval and witness for a specified count

If the observed word is unrealizable or its mandatory support
does not fit the radius, there is no interval. Otherwise both
endpoints are inclusive. The black list computed by the selector
has exactly the requested number of distinct points.
-/
namespace LangtonsAnt.Oblique.Clock.Lasso
open Ink Chord Chord.Tripod

def small (f : FiniteState) (R : Nat) :=
  f.black.all fun p => decide (mag (p.1-f.pos.1)≤R ∧ mag (p.2-f.pos.2)≤R)

def menu (u w : List Bool) (R : Nat) : Option (Nat × Nat) :=
  let f := seed u w
  if verify u w && small f R then some (f.black.length,f.black.length+(holes u w R).length)
  else none

def reserve (u w : List Bool) (R N : Nat) : Option FiniteState :=
  if (menu u w R).any (fun ab => decide (ab.1≤N ∧ N≤ab.2)) then some (place u w R N)
  else none

variable {u w : List Bool} {R N a b : Nat} {f : FiniteState}

theorem small_iff : small f R=true ↔ Local f.toState R := by
  simp only [small,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h p hp => h p (of_decide_eq_true hp),fun h p hp => h p (decide_eq_true hp)⟩

theorem menu_iff : menu u w R=some (a,b) ↔ Realizable u w ∧
    Local (seed u w).toState R ∧ (seed u w).black.length=a ∧
    (seed u w).black.length+(holes u w R).length=b := by
  unfold menu
  dsimp only
  split
  next h =>
    rw [Bool.and_eq_true,verify_iff,small_iff] at h
    simp [h.1,h.2]
  next h =>
    rw [Bool.and_eq_true,verify_iff,small_iff] at h
    refine ⟨by simp,?_⟩
    rintro ⟨hr,hl,_,_⟩
    exact (h ⟨hr,hl⟩).elim

theorem menu_spec :
    Attains u w R N ↔ ∃ a b, menu u w R=some (a,b) ∧ a≤N ∧ N≤b := by
  rw [interval]
  constructor
  · rintro ⟨h,hl,ha,hb⟩
    exact ⟨_,_,menu_iff.mpr ⟨h,hl,rfl,rfl⟩,ha,hb⟩
  · rintro ⟨a,b,he,ha,hb⟩
    obtain ⟨h,hl,rfl,rfl⟩ := menu_iff.mp he
    exact ⟨h,hl,ha,hb⟩

theorem reserve_iff :
    reserve u w R N=some f ↔ Attains u w R N ∧ place u w R N=f := by
  rw [menu_spec]
  unfold reserve
  cases h : menu u w R with
  | none => simp
  | some pair =>
    obtain ⟨a,b⟩ := pair
    have hh : (∃ x y : Nat, some (a,b)=some (x,y) ∧ x≤N ∧ N≤y) ↔ a≤N ∧ N≤b := by
      constructor
      · rintro ⟨x,y,he,hx,hy⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
        exact ⟨hx,hy⟩
      · exact fun e => ⟨a,b,rfl,e⟩
    rw [hh]
    by_cases e : a≤N ∧ N≤b
    · simp [e]
    · simp [e]

theorem reserve_none : reserve u w R N=none ↔ ¬Attains u w R N := by
  constructor
  · intro h he
    have := reserve_iff.mpr ⟨he,rfl⟩
    rw [h] at this
    contradiction
  · intro h
    cases he : reserve u w R N with
    | none => rfl
    | some f => exact (h (reserve_iff.mp he).1).elim

theorem reserve_stock (h : reserve u w R N=some f) : 0<w.length ∧ Stock u w R N f := by
  obtain ⟨he,rfl⟩ := reserve_iff.mp h
  obtain ⟨hr,hl,ha,hb⟩ := interval.mp he
  exact ⟨hr.1,fill hr hl ha hb⟩

#print axioms small_iff
#print axioms menu_iff
#print axioms menu_spec
#print axioms reserve_iff
#print axioms reserve_none
#print axioms reserve_stock

#eval menu [] highwayWord 5
#eval menu [] highwayWord 6
#eval (reserve [] highwayWord 6 23).map fun f => f.black.length
end LangtonsAnt.Oblique.Clock.Lasso
