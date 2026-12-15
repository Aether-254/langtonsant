import ChordOptimal

/-!
# A dyadic search for either a wide axis chord or a physical return

One representative per column and row suffices. If no sampled
point is separated from its representative by more than D, every
sampled axis chord has length at most 2D. That weaker bound still
implies eventual translation on finite support.
-/
namespace LangtonsAnt.Oblique.Chord.Stride

abbrev Stamp := Nat × Point

def snapshots : Nat → FiniteState → Nat → List Stamp → FiniteState × List Stamp
  | 0,f,_,acc => (f,acc)
  | n+1,f,i,acc => snapshots n f.step (i+1) ((i,f.pos)::acc)

def walk (n : Nat) (f : FiniteState) : FiniteState := (snapshots n f 0 []).1

def Gap (D : Nat) (p q : Point) : Prop :=
  (p.1=q.1 ∧ D<(q.2-p.2).natAbs) ∨ (p.2=q.2 ∧ D<(q.1-p.1).natAbs)

def gap (D : Nat) (p q : Point) : Bool :=
  decide ((p.1=q.1 ∧ D<(q.2-p.2).natAbs) ∨ (p.2=q.2 ∧ D<(q.1-p.1).natAbs))

def index (axis : Point → Int) : List Stamp → List Stamp → List Stamp
  | [],ys => ys
  | p::ps,ys => index axis ps
      (if ys.any (fun q => axis p.2 == axis q.2) then ys else p::ys)

def sweep (D : Nat) (ys : List Stamp) : List Stamp → Option (Stamp × Stamp)
  | [] => none
  | p::ps =>
    match ys.find? (fun q => gap D p.2 q.2) with
    | some q => some (p,q)
    | none => sweep D ys ps

def reps (xs : List Stamp) := index Prod.fst xs [] ++ index Prod.snd xs []

def clashes (D : Nat) (xs : List Stamp) := sweep D (reps xs) xs

variable {s : State} {f : FiniteState} {T i j n D : Nat} {xs ys : List Stamp} {p q : Stamp}
  {a : Point → Int}

private theorem shift (s : State) (i : Nat) : run (step s) i=run s (1+i) := by
  rw [run_add];rfl

theorem snapshots_state (n : Nat) (f : FiniteState) (i : Nat) (xs : List Stamp) :
    (snapshots n f i xs).1.toState=run f.toState n := by
  induction n generalizing f i xs with
  | zero => rfl
  | succ n ih =>
    rw [snapshots,ih,FiniteState.toState_step,shift,Nat.add_comm]

theorem walk_state (n : Nat) (f : FiniteState) : (walk n f).toState=run f.toState n :=
  snapshots_state n f 0 []

theorem recorded : p∈(snapshots n f i xs).2 ↔ p∈xs ∨
    ∃ j, j<n ∧ p=(i+j,(run f.toState j).pos) := by
  induction n generalizing i f xs with
  | zero => simp [snapshots]
  | succ n ih =>
    rw [snapshots,ih,List.mem_cons,FiniteState.toState_step]
    constructor
    · rintro (h|⟨k,hk,rfl⟩)
      · rcases h with h|h
        · exact .inr ⟨0,by omega,h⟩
        · exact .inl h
      · exact .inr ⟨1+k,by omega,by rw [shift,Nat.add_assoc]⟩
    · rintro (h|⟨(_|k),hk,rfl⟩)
      · exact .inl (.inr h)
      · exact .inl (.inl rfl)
      · exact .inr ⟨k,by omega,by rw [shift,Nat.add_assoc,Nat.add_comm 1]⟩

theorem recorded_zero : p∈(snapshots n f 0 []).2 ↔
    p.1<n ∧ p.2=(run f.toState p.1).pos := by
  rw [recorded]
  constructor
  · rintro (h|⟨k,hk,rfl⟩)
    · contradiction
    · rw [Nat.zero_add];exact ⟨hk,rfl⟩
  · intro h
    exact .inr ⟨p.1,h.1,Prod.ext (Nat.zero_add _).symm h.2⟩

private theorem keep (h : p∈ys) : p∈index a xs ys := by
  induction xs generalizing ys with
  | nil => exact h
  | cons q xs ih =>
    rw [index]
    apply ih
    split
    · exact h
    · exact List.mem_cons_of_mem _ h

private theorem key (a : Point → Int) (h : p∈xs) (ys : List Stamp) :
    ∃ q∈index a xs ys, a p.2=a q.2 := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons q xs ih =>
    rw [index]
    rcases List.mem_cons.mp h with rfl|h
    · split
      next he =>
        obtain ⟨r,hr,hz⟩ := List.any_eq_true.mp he
        exact ⟨r,keep hr,eq_of_beq hz⟩
      next => exact ⟨_,keep List.mem_cons_self,rfl⟩
    · exact ih h _

private theorem source (h : p∈index a xs ys) : p∈xs ∨ p∈ys := by
  induction xs generalizing ys with
  | nil => exact .inr h
  | cons q xs ih =>
    rw [index] at h
    rcases ih h with he|he
    · exact .inl (List.mem_cons_of_mem _ he)
    · split at he
      · exact .inr he
      · rcases List.mem_cons.mp he with rfl|he
        · exact .inl List.mem_cons_self
        · exact .inr he

private theorem present (h : p∈reps xs) : p∈xs := by
  rcases List.mem_append.mp h with he|he
  · exact (source he).resolve_right (by simp)
  · exact (source he).resolve_right (by simp)

private theorem sweep_hit (h : sweep D ys xs=some (p,q)) :
    p∈xs ∧ q∈ys ∧ Gap D p.2 q.2 := by
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    rw [sweep] at h
    split at h
    next r hr =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨List.mem_cons_self,List.mem_of_find?_eq_some hr,?_⟩
      simpa only [Gap,gap,decide_eq_true_eq] using List.find?_some hr
    next =>
      obtain ⟨h₁,h₂,h₃⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h₁,h₂,h₃⟩

private theorem sweep_miss (h : sweep D ys xs=none) (hp : p∈xs) (hq : q∈ys) :
    ¬Gap D p.2 q.2 := by
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    rw [sweep] at h
    split at h
    next => contradiction
    next hr =>
      rcases List.mem_cons.mp hp with rfl|hp
      · have he := List.find?_eq_none.mp hr q hq
        simpa [Gap,gap] using he
      · exact ih h hp

theorem clash_hit (h : clashes D (snapshots n f 0 []).2=some (p,q)) :
    Gap D (run f.toState p.1).pos (run f.toState q.1).pos := by
  obtain ⟨hp,hq,hg⟩ := sweep_hit h
  rw [←(recorded_zero.mp hp).2,←(recorded_zero.mp (present hq)).2]
  exact hg

theorem clash_miss (h : clashes D (snapshots n f 0 []).2=none) (hi : i<n) (hj : j<n) :
    (x f.toState i=x f.toState j → y f.toState j≤y f.toState i+(2*D:Nat)) ∧
    (y f.toState i=y f.toState j → x f.toState j≤x f.toState i+(2*D:Nat)) := by
  let p : Stamp := (i,(run f.toState i).pos)
  let q : Stamp := (j,(run f.toState j).pos)
  have hp : p∈(snapshots n f 0 []).2 := recorded_zero.mpr ⟨hi,rfl⟩
  have hq : q∈(snapshots n f 0 []).2 := recorded_zero.mpr ⟨hj,rfl⟩
  have bound : ∀ r∈reps (snapshots n f 0 []).2, ¬Gap D p.2 r.2 ∧ ¬Gap D q.2 r.2 :=
    fun _ hr => ⟨sweep_miss h hp hr,sweep_miss h hq hr⟩
  constructor
  · obtain ⟨r,hr,he⟩ := key Prod.fst hp []
    have h₀ := bound r (List.mem_append.mpr (.inl hr))
    simp only [p,q,Gap,x,y] at he h₀ ⊢
    omega
  · obtain ⟨r,hr,he⟩ := key Prod.snd hp []
    have h₀ := bound r (List.mem_append.mpr (.inr hr))
    simp only [p,q,Gap,x,y] at he h₀ ⊢
    omega

theorem Gap.rejects {α β : Nat} (h : Gap D (run s i).pos (run s j).pos)
    (hβ : 0<β) (hf : FiniteSupport s.board) (hd : α/β≤D) : ¬Strip s 0 α β := by
  intro h₀
  have hh := ((free_iff hβ hf).mpr h₀).chords hβ
  rw [run_zero] at hh
  have h₁ := hh.1 i j
  have h₂ := hh.1 j i
  have h₃ := hh.2 i j
  have h₄ := hh.2 j i
  unfold Gap at h
  unfold x y at h₁ h₂ h₃ h₄
  omega

#print axioms clash_hit
#print axioms clash_miss
#print axioms Gap.rejects
end LangtonsAnt.Oblique.Chord.Stride


/-!
# Searching periods at one anchor

An optional direction look-ahead discards impossible periods. A
candidate that survives is checked on every differing black cell,
against the exact ray footprint of the first block, with the list
of origins evaluated just once.
-/
namespace LangtonsAnt.Oblique.Chord.Stride

open Footprint

def echo : Nat → FiniteState → FiniteState → Bool
  | 0,f,g => decide (f.dir=g.dir)
  | n+1,f,g => decide (f.dir=g.dir) && echo n f.step g.step

def shared (r z : FiniteState) (P : Nat) (v : Point) : Bool :=
  let ps := (snapshots P r 0 []).2
  decide (r.pos=z.pos ∧ r.dir=z.dir) &&
    (r.black++z.black).all fun p =>
      r.toState.board p == z.toState.board p ||
        !(ps.any (fun w => onRay v w.2 p))

def delta (f g : FiniteState) : Point := subPoint g.pos f.pos

def passes (f g : FiniteState) (P : Nat) : Bool :=
  let v := delta f g
  echo 32 f g && shared (f.translate v) g P v

def search (f : FiniteState) : Nat → Nat → FiniteState → Option (Nat × Point)
  | 0,_,_ => none
  | k+1,n,g =>
    let z := g.step
    if passes f z (n+1) then some (n+1,delta f z) else search f k (n+1) z

variable {s : State} {f g : FiniteState} {P k n : Nat} {v : Point}

private theorem echo_ok (h : ∀ i, (run f.toState i).dir=(run g.toState i).dir) :
    echo k f g=true := by
  induction k generalizing f g with
  | zero => exact decide_eq_true (h 0)
  | succ k ih =>
    rw [echo,Bool.and_eq_true]
    refine ⟨decide_eq_true (h 0),ih (fun i => ?_)⟩
    have he := h (1+i)
    rw [run_add,run_add] at he
    rw [FiniteState.toState_step,FiniteState.toState_step]
    exact he

theorem shared_eq (r z : FiniteState) (P : Nat) (v : Point) :
    shared r z P v=same r z P v := by
  have he (p : Point) :
      ((snapshots P r 0 []).2.any (fun w => onRay v w.2 p)) = touches r P v p := by
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true,touches_iff]
    constructor
    · rintro ⟨w,hw,hg⟩
      obtain ⟨k,he⟩ := onRay_iff.mp hg
      rw [(recorded_zero.mp hw).2] at he
      exact ⟨w.1,k,(recorded_zero.mp hw).1,he⟩
    · rintro ⟨i,k,hi,he⟩
      exact ⟨(i,(run r.toState i).pos),recorded_zero.mpr ⟨hi,rfl⟩,onRay_iff.mpr ⟨k,he⟩⟩
  simp only [shared,same,he]

theorem passes_iff (hp : 0<P) (hg : g.toState=run f.toState P) :
    passes f g P=true ↔ HighwayFrom f.toState 0 P (delta f g) := by
  simp only [passes,Bool.and_eq_true,shared_eq,same_iff,FiniteState.toState_translate,hg,
    ←physical hp]
  refine ⟨fun h => h.2,fun h => ⟨echo_ok (fun i => ?_),h⟩⟩
  rw [hg,←run_add,Nat.add_comm P]
  exact (h i (by omega)).2.symm

private theorem advance_state (hg : g.toState=run f.toState n) :
    g.step.toState=run f.toState (n+1) := by
  rw [FiniteState.toState_step,hg,run_succ]

theorem search_hit (h : search f k n g=some (P,v)) (hg : g.toState=run f.toState n) :
    0<P ∧ HighwayFrom f.toState 0 P v := by
  induction k generalizing n g with
  | zero => contradiction
  | succ k ih =>
    rw [search] at h
    split at h
    next he =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨Nat.succ_pos _,(passes_iff (Nat.succ_pos _) (advance_state hg)).mp he⟩
    next => exact ih h (advance_state hg)

private theorem delta_eq (hh : HighwayFrom f.toState 0 P v) (hg : g.toState=run f.toState P) :
    delta f g=v := by
  have he : g.pos = (f.pos.1+v.1,f.pos.2+v.2) := by
    have hw := hh 0 (Nat.le_refl _)
    rw [Nat.zero_add] at hw
    exact (congrArg State.pos hg).trans hw.1
  apply Prod.ext <;> simp only [delta,subPoint,he] <;> omega

theorem search_total (h : search f k n g=none) (hg : g.toState=run f.toState n)
    (hn : n<P) (hk : P≤n+k) (hh : HighwayFrom f.toState 0 P v) : False := by
  induction k generalizing n g with
  | zero => omega
  | succ k ih =>
    rw [search] at h
    split at h
    next => contradiction
    next he =>
      by_cases h₀ : P=n+1
      · subst P
        apply he
        rw [passes_iff (Nat.succ_pos _) (advance_state hg),delta_eq hh (advance_state hg)]
        exact hh
      · exact ih h (advance_state hg) (by omega) (by omega)

#print axioms shared_eq
#print axioms passes_iff
#print axioms search_hit
#print axioms search_total
end LangtonsAnt.Oblique.Chord.Stride


/-!
# A total dyadic algorithm

The nth stage uses one anchor, after k=2^n steps, and tries all
periods up to k there. The prefix before that anchor is screened
for a single wide axis chord. No candidate triples are enumerated.
-/
namespace LangtonsAnt.Oblique.Chord.Stride

inductive Finding where
  | broken (i j : Nat)
  | locked (t P : Nat) (v : Point)
  deriving Repr, DecidableEq

def Finding.Valid (s : State) (D : Nat) : Finding → Prop
  | .broken i j => Gap D (run s i).pos (run s j).pos
  | .locked t P v => 0<P ∧ HighwayFrom s t P v

def day (f : FiniteState) (D n : Nat) : Option Finding :=
  let k := 2^n
  let u := snapshots k f 0 []
  match clashes D u.2 with
  | some (p,q) => some (.broken p.1 q.1)
  | none =>
    match search u.1 k 0 u.1 with
    | none => none
    | some (P,v) => some (.locked k P v)

variable {s : State} {f : FiniteState} {D n P T α β : Nat} {v : Point} {z : Finding}

theorem day_hit (h : day f D n=some z) : z.Valid f.toState D := by
  dsimp only [day] at h
  split at h
  next p q hp =>
    obtain rfl := Option.some.inj h
    exact clash_hit hp
  next =>
    split at h
    next => contradiction
    next P v hv =>
      obtain rfl := Option.some.inj h
      obtain ⟨hp,hh⟩ := search_hit hv (by rfl)
      rw [snapshots_state] at hh
      exact ⟨hp,highwayFrom_run hh⟩

theorem day_miss (h : day f D n=none) :
    clashes D (snapshots (2^n) f 0 []).2=none ∧
    search (walk (2^n) f) (2^n) 0 (walk (2^n) f)=none := by
  dsimp only [day] at h
  split at h
  next => contradiction
  next h₁ =>
    split at h
    next h₂ => exact ⟨h₁,h₂⟩
    next => contradiction

private theorem periodic_of_miss (h : ∀ n, day f D n=none) : NonAxialTail f.toState := by
  have he (i j : Nat) := clash_miss (i:=i) (j:=j) (day_miss (h (i+j))).1
    (by have := Nat.lt_two_pow_self (n:=i+j);omega)
    (by have := Nat.lt_two_pow_self (n:=i+j);omega)
  have hc : Chords f.toState (2*D) := ⟨fun i j => (he i j).1,fun i j => (he i j).2⟩
  apply (nonaxial_iff f.finiteSupport).mpr
  rcases hc.orientation with g|g
  · exact .inl ⟨0,_,g⟩
  · exact .inr ⟨0,_,g⟩

theorem completes (f : FiniteState) (D : Nat) : ∃ n, (day f D n).isSome=true := by
  apply Classical.byContradiction
  intro h
  have he (n : Nat) : day f D n=none := by
    cases hn : day f D n with
    | none => rfl
    | some e => exact (h ⟨n,by simp [hn]⟩).elim
  obtain ⟨t,P,m,l,hp,_,_,hh⟩ := periodic_of_miss he
  let n := t+P
  let k := 2^n
  have hk : t+P<k := Nat.lt_two_pow_self
  have hs : HighwayFrom (walk k f).toState 0 P (m,l) := by
    rw [walk_state]
    intro i _
    simp only [←run_add,←Nat.add_assoc]
    exact hh (k+i) (by omega)
  exact search_total (P:=P) (day_miss (he n)).2 rfl hp (by change P≤0+k;omega) hs

private def seek (p : Nat → Bool) (h : ∃ n, p n=true) (i : Nat)
    (hi : i≤Classical.choose h) : {j : Nat // p j=true ∧ ∀ k, i≤k → k<j → p k=false} :=
  if e : p i=true then ⟨i,e,by intro k h₀ h₁;omega⟩
  else
    let z := seek p h (i+1) (by
      have hn : i≠Classical.choose h := fun he => e (he.symm ▸ Classical.choose_spec h)
      omega)
    ⟨z.val,z.property.1,by
      intro k hk hl
      by_cases g : k=i
      · rw [g]; exact Bool.eq_false_iff.mpr e
      · exact z.property.2 k (by omega) hl⟩
termination_by Classical.choose h - i
decreasing_by
  have hn : i≠Classical.choose h := fun he => e (he.symm ▸ Classical.choose_spec h)
  omega

def diagnose (f : FiniteState) (D : Nat) : Finding :=
  let n := seek (fun j => (day f D j).isSome) (completes f D) 0 (Nat.zero_le _)
  (day f D n.val).get n.property.1

theorem diagnosed (f : FiniteState) (D : Nat) : (diagnose f D).Valid f.toState D := by
  let n := seek (fun j => (day f D j).isSome) (completes f D) 0 (Nat.zero_le _)
  exact day_hit (n:=n.val) (Option.some_get n.property.1).symm

theorem diagnosed_at (f : FiniteState) (D : Nat) :
    ∃ n, day f D n=some (diagnose f D) ∧ ∀ j, j<n → day f D j=none := by
  let n := seek (fun j => (day f D j).isSome) (completes f D) 0 (Nat.zero_le _)
  refine ⟨n.val,(Option.some_get n.property.1).symm,?_⟩
  intro j hj
  have he : (day f D j).isSome=false := n.property.2 j (Nat.zero_le _) hj
  cases h : day f D j with
  | none => rfl
  | some e => simp [h] at he

theorem exact_run (s : State) (T α β : Nat) : Exact (run s T) 0 α β ↔ Exact s T α β := by
  constructor
  · rintro ⟨a,b,W,B,ha,hb,hw,h⟩
    refine ⟨a,b,W,B,ha,hb,hw,?_⟩
    intro i hi
    obtain ⟨j,rfl⟩ := Nat.le.dest hi
    rw [run_add]
    exact h j (Nat.zero_le _)
  · rintro ⟨a,b,W,B,ha,hb,hw,h⟩
    refine ⟨a,b,W,B,ha,hb,hw,?_⟩
    intro i _
    rw [←run_add]
    exact h (T+i) (by omega)

theorem strip_run (s : State) (T α β : Nat) : Strip (run s T) 0 α β ↔ Strip s T α β := by
  rw [Strip,←rotate_run,exact_run,exact_run]
  rfl

def Finding.answer (f : FiniteState) (α β : Nat) : Finding → Bool
  | .broken _ _ => false
  | .locked t P v =>
    let c := profile f t P v
    decide (0<c.scale ∧ β*c.cost 0≤α*c.scale)

theorem answer_iff (hβ : 0<β) (hd : α/β≤D) (h : z.Valid f.toState D) :
    z.answer f α β=true ↔ Strip f.toState 0 α β := by
  cases z with
  | broken i j =>
    have hn : ¬Strip f.toState 0 α β := Gap.rejects h hβ f.finiteSupport hd
    exact ⟨by intro he;contradiction,fun he => (hn he).elim⟩
  | locked t P v =>
    obtain ⟨hp,hh⟩ := h
    rw [profile_iff hβ hp hh]
    simp only [Finding.answer,Profile.passes,decide_eq_true_eq]

def decideStrip (f : FiniteState) (T α β : Nat) : Bool :=
  let g := walk T f
  (diagnose g (α/β)).answer g α β

theorem decideStrip_iff (hβ : 0<β) :
    decideStrip f T α β=true ↔ Strip f.toState T α β := by
  dsimp only [decideStrip]
  rw [answer_iff hβ (Nat.le_refl _) (diagnosed _ _),walk_state,strip_run]

#print axioms day_hit
#print axioms completes
#print axioms diagnosed
#print axioms diagnosed_at
#print axioms answer_iff
#print axioms decideStrip_iff

#eval diagnose finiteBlank 0
#eval diagnose highwaySeed 10
#eval decideStrip highwaySeed 3 10 1
#eval decideStrip highwaySeed 0 9 1
end LangtonsAnt.Oblique.Chord.Stride
