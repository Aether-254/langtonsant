import HairpinGap

/-! ### PumpWalk -/
/-!
# A symbolic finite path on pairwise distinct sites

The word records actual absolute query positions as well as bits.
Its geometry is independent of the board. A single induction
realizes the whole word, including the final toggles.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump
open Onset TimeReversal Plane

abbrev Mark := Point × Bool
abbrev Tape := List Mark
def ids (w : Tape) := w.map Prod.fst

inductive Draw : Point → Direction → Tape → Point → Direction → Prop where
  | stop (p : Point) (d : Direction) : Draw p d [] p d
  | more {p : Point} {d : Direction} {b : Bool} {w : Tape} {q : Point} {e : Direction} :
      Draw (move p (turn b d)) (turn b d) w q e → Draw p d ((p,b)::w) q e

variable {p q r : Point} {d e f : Direction} {w z : Tape} {B : Board}

theorem Draw.add (a : Draw p d w q e) (b : Draw q e z r f) :
    Draw p d (w++z) r f := by
  induction a with
  | stop => exact b
  | more _ ih => exact .more (ih b)

def lift (p : Point) : Point := (p.1-1,p.2+1)
def up (m : Mark) : Mark := (lift m.1,m.2)

theorem lift_move (p : Point) (d : Direction) :
    lift (move p d)=move (lift p) d := by
  cases d <;> apply Prod.ext <;> simp only [lift,move] <;> omega

theorem Draw.lifted (h : Draw p d w q e) :
    Draw (lift p) d (w.map up) (lift q) e := by
  induction h with
  | stop => exact .stop _ _
  | more _ ih =>
    rw [lift_move] at ih
    exact .more ih

theorem ids_cons (m : Mark) (w : Tape) : ids (m::w)=m.1::ids w := rfl
theorem ids_add (w z : Tape) : ids (w++z)=ids w++ids z := by
  simp only [ids,List.map_append]
theorem ids_mem {p : Point} {w : Tape} : p ∈ ids w ↔ ∃ b, (p,b) ∈ w := by
  rw [ids,List.mem_map]
  constructor
  · rintro ⟨⟨q,b⟩,h,e⟩
    change q=p at e
    exact ⟨b,e ▸ h⟩
  · rintro ⟨b,h⟩
    exact ⟨_,h,rfl⟩

theorem unique_bit (hn : (ids w).Nodup) {a b : Bool}
    (ha : (p,a) ∈ w) (hb : (p,b) ∈ w) : a=b := by
  induction w with
  | nil => contradiction
  | cons m w ih =>
    obtain ⟨he,hf⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp ha with ea|ia <;> rcases List.mem_cons.mp hb with eb|ib
    · exact congrArg Prod.snd (ea.trans eb.symm)
    · subst m
      exact (he (ids_mem.mpr ⟨b,ib⟩)).elim
    · subst m
      exact (he (ids_mem.mpr ⟨a,ia⟩)).elim
    · exact ih hf ia ib

def Written (B : Board) (w : Tape) := ∀ m ∈ w, B m.1=m.2
def entered (B : Board) (p : Point) (d : Direction) : State := ⟨B,p,d⟩

structure Completed (B : Board) (p : Point) (d : Direction) (w : Tape)
    (q : Point) (e : Direction) : Prop where
  pos : (run (entered B p d) w.length).pos=q
  dir : (run (entered B p d) w.length).dir=e
  board : ∀ x, (run (entered B p d) w.length).board x=
    if x ∈ ids w then !(B x) else B x
  reads : ∀ (u : Tape) (m : Mark) (v : Tape), w=u++m::v →
    readColor (entered B p d) u.length=m.2

theorem Draw.fire (h : Draw p d w q e) (hn : (ids w).Nodup) (hw : Written B w) :
    Completed B p d w q e := by
  induction h generalizing B with
  | stop =>
    refine ⟨rfl,rfl,fun x => ?_,?_⟩
    · simp [ids,entered]
    · intro u m v he
      have ht := congrArg List.length he
      simp at ht
  | @more p d b w q e _ ih =>
    have hb : B p=b := hw _ List.mem_cons_self
    have he : step (entered B p d)=entered (flip B p) (move p (turn b d)) (turn b d) := by
      simp only [entered,step,hb]
    have hp : p ∉ ids w := (List.nodup_cons.mp hn).1
    have hn' : (ids w).Nodup := (List.nodup_cons.mp hn).2
    have hw' : Written (flip B p) w := by
      intro m hm
      have ha : m.1≠p := by
        intro a
        exact hp (List.mem_map.mpr ⟨m,hm,a⟩)
      rw [flip_other _ ha]
      exact hw _ (List.mem_cons_of_mem _ hm)
    have hh := ih hn' hw'
    have hx : run (entered B p d) ((p,b)::w).length =
        run (entered (flip B p) (move p (turn b d)) (turn b d)) w.length := by
      rw [List.length_cons,← step_run,he]
    refine ⟨by rw [hx,hh.pos],by rw [hx,hh.dir],?_,?_⟩
    · intro x
      rw [hx,hh.board,ids_cons]
      by_cases eq : x=p
      · subst x
        simp [hp,flip_same]
      · simp [eq]
    · intro u m v eq
      cases u with
      | nil =>
        have hm := (List.cons.inj eq).1
        rw [← hm]
        exact hb
      | cons a u =>
        have hy : w=u++m::v := (List.cons.inj eq).2
        rw [List.length_cons,show u.length+1=1+u.length by omega,← read_after]
        change readColor (step (entered B p d)) u.length=m.2
        rw [he]
        exact hh.reads _ _ _ hy

end LangtonsAnt.Bilateral.Hairpin.Pump

/-! ### PumpRibbon -/
/-!
# Growing the tip in an empty wedge

Each fold adds four queries and moves the previous tip northwest
one unit, then comes back. Both endpoint poses stay fixed.
The slanted lower boundary of the wedge keeps the newly added
queries distinct from the shifted interior.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump
open Onset TimeReversal Plane

def Zone (p : Point) :=
  (-5≤weight p ∧ weight p≤ -3 ∧ 2≤p.2) ∨
  (weight p= -2 ∧ 0≤p.2) ∨ (weight p= -1 ∧ 1≤p.2)

instance (p : Point) : Decidable (Zone p) := by unfold Zone;infer_instance

def leading : Tape :=
  [((0,1),false),((1,1),false),((1,0),false),((0,0),true),((0,-1),false),
   ((-1,-1),false),((-1,0),true)]

def ending : Tape :=
  [((-6,1),true),((-5,1),false),((-5,0),false),((-6,0),true)]

def cap : Tape :=
  [((-2,0),false),((-2,1),true),((-3,1),false),((-3,2),true),((-4,2),false),
   ((-4,3),true),((-5,3),true),((-5,2),false),((-6,2),true)]

def beginLeg : Tape := [((-2,0),false),((-2,1),true)]
def endLeg : Tape := [((-7,2),true),((-6,2),false)]

def ribbon : Nat → Tape
  | 0 => cap
  | k+1 => beginLeg ++ (ribbon k).map up ++ endLeg

def all (k : Nat) := leading ++ ribbon k ++ ending
def time (k : Nat) := 21+4*k
def tip : Point := (-6,-1)

theorem direct : Draw (0,1) .north leading (-2,0) .west :=
  .more (.more (.more (.more (.more (.more (.more (.stop _ _)))))))

theorem bend : Draw (-2,0) .west cap (-6,1) .south :=
  .more (.more (.more (.more (.more (.more (.more (.more (.more (.stop _ _)))))))))

theorem away : Draw (-2,0) .west beginLeg (lift (-2,0)) .west :=
  .more (.more (.stop _ _))

theorem back : Draw (lift (-6,1)) .south endLeg (-6,1) .south :=
  .more (.more (.stop _ _))

theorem finish : Draw (-6,1) .south ending tip .south :=
  .more (.more (.more (.more (.stop _ _))))

theorem draws (k : Nat) : Draw (-2,0) .west (ribbon k) (-6,1) .south := by
  induction k with
  | zero => exact bend
  | succ k ih => exact (away.add ih.lifted).add back

theorem complete (k : Nat) : Draw (0,1) .north (all k) tip .south :=
  (direct.add (draws k)).add finish

theorem ribbon_length (k : Nat) : (ribbon k).length=9+4*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [ribbon,List.length_append,List.length_map,ih,
      show beginLeg.length=2 by rfl,show endLeg.length=2 by rfl]
    omega

theorem duration (k : Nat) : (all k).length+1=time k := by
  simp only [time,all,List.length_append,ribbon_length,
    show leading.length=7 by rfl,show ending.length=4 by rfl]
  omega

theorem drawings :
    (ids cap).Nodup ∧ (∀ p ∈ ids cap, Zone p) ∧
    (ids (beginLeg++endLeg)).Nodup ∧ (∀ p ∈ ids (beginLeg++endLeg), Zone p) ∧
    (ids (leading++ending)).Nodup ∧ (∀ p ∈ ids (leading++ending), ¬Zone p) := by
  decide +kernel

theorem inner {p : Point} (hp : Zone p) :
    Zone (lift p) ∧ lift p ∉ ids (beginLeg++endLeg) := by
  simp only [Zone,weight,lift,ids,beginLeg,endLeg,List.cons_append,List.nil_append,
    List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hp ⊢
  omega

theorem lifted_ids (w : Tape) : ids (w.map up)=(ids w).map lift := by
  simp only [ids,List.map_map]
  rfl

theorem between {a b c : Tape} (h : (ids (a++c)).Nodup) (hb : (ids b).Nodup)
    (hx : ∀ p ∈ ids b, p ∉ ids (a++c)) :
    (ids (a++b++c)).Nodup := by
  rw [ids_add,List.nodup_append] at h
  rw [ids_add,ids_add,List.nodup_append,List.nodup_append]
  refine ⟨⟨h.1,hb,?_⟩,h.2.1,?_⟩
  · intro p hp q hq eq
    subst p
    apply hx q hq
    rw [ids_add]
    exact List.mem_append_left _ hp
  · intro p hp q hq eq
    rcases List.mem_append.mp hp with ha|he
    · exact h.2.2 p ha q hq eq
    · subst q
      apply hx p he
      rw [ids_add]
      exact List.mem_append_right _ hq

theorem sound (k : Nat) : (ids (ribbon k)).Nodup ∧ ∀ p ∈ ids (ribbon k), Zone p := by
  induction k with
  | zero => exact ⟨drawings.1,drawings.2.1⟩
  | succ k ih =>
    have hb : (ids ((ribbon k).map up)).Nodup := by
      rw [lifted_ids]
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ ih.1
      intro p q h e
      apply h
      unfold lift at e
      apply Prod.ext <;> simp only [Prod.mk.injEq] at e <;> omega
    have he (p : Point) (hp : p ∈ ids ((ribbon k).map up)) :
        Zone p ∧ p ∉ ids (beginLeg++endLeg) := by
      rw [lifted_ids] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact inner (ih.2 q hq)
    rw [ribbon]
    refine ⟨between drawings.2.2.1 hb (fun p hp => (he p hp).2),?_⟩
    intro p hp
    have hx := drawings.2.2.2.1 p
    rw [ids_add,List.mem_append] at hx
    rw [ids_add,ids_add,List.mem_append,List.mem_append] at hp
    rcases hp with (ha|hh)|hc
    · exact hx (Or.inl ha)
    · exact (he p hh).1
    · exact hx (Or.inr hc)

theorem simple (k : Nat) : (ids (all k)).Nodup := by
  apply between drawings.2.2.2.2.1 (sound k).1
  exact fun p hp h => drawings.2.2.2.2.2 p h ((sound k).2 p hp)

end LangtonsAnt.Bilateral.Hairpin.Pump

/-! ### PumpMask -/
/-!
# Guarding a double-infinite encounter

The standard phases are 3 and 81, both facing south. Their
eleven-level strips overlap on two diagonals. All black obligations
in the common footprint agree off the fixed finite middle. In
particular the shared site (0,-1) is deliberately queried.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump
open TimeReversal Onset Onset.Cost Plate Plane

def fixed := leading ++ ending
def first := film 3 .south
def last := film 81 .south
def edge : List Point :=
  [(-2,1),(-3,2),(-2,0),(-3,1),(-5,2),(-6,3),(-6,2),(-7,3),(-7,2),(-8,3)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem tags :
    orient 3 .south=.west ∧ orient 81 .south=.west ∧
    rank 3=9 ∧ rank 81=7 ∧
    certifiedColor (3+103)=false ∧ certifiedColor (81+103)=false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem holes :
    ∀ p ∈ edge, ¬live 3 .south p ∧ ¬live 81 .south (subPoint p tip) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem touch :
    ∀ m ∈ fixed,
      (live 3 .south m.1 → (m.2=true ↔ m.1 ∈ first)) ∧
      (live 81 .south (subPoint m.1 tip) → ((!m.2)=true ↔ subPoint m.1 tip ∈ last)) := by
  have tests : fixed.all (fun m => decide (
      (live 3 .south m.1 → (m.2=true ↔ m.1 ∈ first)) ∧
      (live 81 .south (subPoint m.1 tip) → ((!m.2)=true ↔ subPoint m.1 tip ∈ last)))) =
      true := by decide +kernel
  intro m hm
  exact of_decide_eq_true (List.all_eq_true.mp tests m hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem overlap :
    (∀ p ∈ first, live 81 .south (subPoint p tip) →
      p ∈ ids fixed ∨ subPoint p tip ∈ last) ∧
    (∀ r ∈ last, live 3 .south (addPoint tip r) →
      addPoint tip r ∈ ids fixed ∨ addPoint tip r ∈ first) := by
  have a : first.all (fun p => decide (
      live 81 .south (subPoint p tip) → p ∈ ids fixed ∨ subPoint p tip ∈ last)) =
      true := by decide +kernel
  have b : last.all (fun r => decide (
      live 3 .south (addPoint tip r) → addPoint tip r ∈ ids fixed ∨ addPoint tip r ∈ first)) =
      true := by decide +kernel
  exact ⟨fun p hp => of_decide_eq_true (List.all_eq_true.mp a p hp),
    fun r hr => of_decide_eq_true (List.all_eq_true.mp b r hr)⟩

variable {p : Point} {k i : Nat}

theorem later (ho : orient i .south=.west) (h : live i .south p) (n : Nat) :
    live i .south (addPoint p (2*(n:Int),-2*(n:Int))) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m+104*n,?_⟩
  rw [point_eq,original,ho] at hm ⊢
  rw [point,show (i+(m+104*n))%104=(i+m)%104 by omega,
    show (i+(m+104*n))/104=(i+m)/104+n by omega]
  apply Prod.ext <;>
    simp only [point,place,inverseRotation,rotatePoint,addPoint,Prod.mk.injEq] at hm ⊢ <;> omega

set_option maxHeartbeats 1200000 in
theorem corridor (h : Zone p) : ¬live 3 .south p ∧ ¬live 81 .south (subPoint p tip) := by
  let y : Int := if weight p≤ -3 then 2 else if weight p= -2 then 0 else 1
  let n := (p.2-y).toNat/2
  let v := (2*(n:Int),-2*(n:Int))
  have hx : addPoint p v ∈ edge := by
    have pair (q : Point) (a b : Int) (hw : weight q=a+b)
        (hy : b≤q.2 ∧ q.2≤b+1) : q=(a,b) ∨ q=(a-1,b+1) := by
      rcases q with ⟨x,z⟩
      simp only [weight,Prod.mk.injEq] at hw hy ⊢
      omega
    have hw : weight (addPoint p v)=weight p := by
      simp only [weight,addPoint,v]
      omega
    have hm : y≤p.2 := by
      unfold Zone at h
      unfold y
      split
      · omega
      · split <;> omega
    have hy : y≤(addPoint p v).2 ∧ (addPoint p v).2≤y+1 := by
      simp only [addPoint,v,n]
      omega
    have hz : weight p= -1 ∨ weight p= -2 ∨ weight p= -3 ∨
        weight p= -4 ∨ weight p= -5 := by unfold Zone at h;omega
    rcases hz with e|e|e|e|e
    · have ey : y=1 := by unfold y;rw [e] <;> decide
      rcases pair (addPoint p v) (-2) 1 (by rw [hw,e] <;> decide) (by rwa [ey] at hy) with a|a <;>
        rw [a] <;> decide
    · have ey : y=0 := by unfold y;rw [e] <;> decide
      rcases pair (addPoint p v) (-2) 0 (by rw [hw,e] <;> decide) (by rwa [ey] at hy) with a|a <;>
        rw [a] <;> decide
    · have ey : y=2 := by unfold y;rw [e] <;> decide
      rcases pair (addPoint p v) (-5) 2 (by rw [hw,e] <;> decide) (by rwa [ey] at hy) with a|a <;>
        rw [a] <;> decide
    · have ey : y=2 := by unfold y;rw [e] <;> decide
      rcases pair (addPoint p v) (-6) 2 (by rw [hw,e] <;> decide) (by rwa [ey] at hy) with a|a <;>
        rw [a] <;> decide
    · have ey : y=2 := by unfold y;rw [e] <;> decide
      rcases pair (addPoint p v) (-7) 2 (by rw [hw,e] <;> decide) (by rwa [ey] at hy) with a|a <;>
        rw [a] <;> decide
  obtain ⟨a,b⟩ := holes _ hx
  constructor
  · exact fun ha => a (later tags.1 ha n)
  · intro hb
    apply b
    rw [show subPoint (addPoint p v) tip=addPoint (subPoint p tip) v by
      apply Prod.ext <;> simp only [addPoint,subPoint] <;> omega]
    exact later tags.2.1 hb n

theorem in_fixed (h : p ∈ ids fixed) (k : Nat) : p ∈ ids (all k) := by
  rw [fixed,ids_add,List.mem_append] at h
  rw [all,ids_add,ids_add,List.mem_append,List.mem_append]
  exact h.imp Or.inl id

theorem seen {m : Mark} (hm : m ∈ all k)
    (h : live 3 .south m.1 ∨ live 81 .south (subPoint m.1 tip)) :
    m ∈ fixed := by
  rw [all,List.mem_append,List.mem_append] at hm
  rw [fixed,List.mem_append]
  rcases hm with (ha|hb)|hc
  · exact Or.inl ha
  · have hh := corridor ((sound k).2 _ (List.mem_map.mpr ⟨m,hb,rfl⟩))
    exact (h.elim hh.1 hh.2).elim
  · exact Or.inr hc

def reserve (p : Point) := decide (p ∈ first ∨ subPoint p tip ∈ last)
def input (k : Nat) : Board := fun p =>
  if p ∈ ids (all k) then decide ((p,true) ∈ all k) else reserve p
def init (k : Nat) := reverseC (entered (input k) (0,0) .south)
def postAt (k : Nat) := entered (input k) (0,1) .north

theorem finite (k : Nat) : FiniteSupport (init k).board := by
  apply reverseC_finiteSupport (s:=entered (input k) (0,0) .south)
  refine ⟨ids (all k) ++ (first ++ last.map (addPoint tip)),?_⟩
  intro p hp
  change input k p=true at hp
  simp only [List.mem_append,List.mem_map]
  by_cases h : p ∈ ids (all k)
  · exact Or.inl h
  rw [input,ite_eq_right h,reserve,decide_eq_true_iff] at hp
  exact Or.inr (hp.imp id (fun e => ⟨_,e,addPoint_subPoint _ _⟩))

theorem writes (k : Nat) : Written (input k) (all k) := by
  rintro ⟨p,b⟩ h
  change input k p=b
  rw [input,ite_eq_left (ids_mem.mpr ⟨b,h⟩)]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  exact ⟨fun ht => unique_bit (simple k) h ht,fun e => e ▸ h⟩

theorem rear (k : Nat) : Cycle (reverseC (init k)) 3 := by
  rw [init,reverseC_involutive]
  apply (centered (d:=.south) (by decide : 3<104) rfl rfl).mpr
  intro p hp
  change input k p=true ↔ p ∈ first
  by_cases h : p ∈ ids (all k)
  · obtain ⟨b,hb⟩ := ids_mem.mp h
    have he : input k p=b := writes k _ hb
    rw [he]
    exact (touch _ (seen hb (Or.inl hp))).1 hp
  rw [input,ite_eq_right h,reserve,decide_eq_true_iff]
  constructor
  · rintro (ha|hb)
    · exact ha
    have hx := overlap.2 _ hb
    rw [addPoint_subPoint] at hx
    exact (hx hp).resolve_left (fun e => h (in_fixed e k))
  · exact Or.inl

theorem departure (k : Nat) : step (init k)=postAt k := by
  rw [init,step_reverseC]
  rfl

theorem event (k : Nat) : Completed (input k) (0,1) .north (all k) tip .south :=
  (complete k).fire (simple k) (writes k)

theorem arrival (k : Nat) :
    run (init k) (time k)=run (postAt k) (all k).length := by
  rw [← duration,← step_run,departure]

theorem destination (k : Nat) :
    (run (init k) (time k)).pos=tip ∧ (run (init k) (time k)).dir=.south := by
  rw [arrival]
  exact ⟨(event k).pos,(event k).dir⟩

theorem front (k : Nat) : Cycle (run (init k) (time k)) 81 := by
  rw [centered_at (by decide : 81<104),(destination k).1,(destination k).2,arrival]
  intro p hp
  unfold postAt
  rw [(event k).board]
  by_cases h : p ∈ ids (all k)
  · rw [ite_eq_left h]
    obtain ⟨b,hb⟩ := ids_mem.mp h
    have he : input k p=b := writes k _ hb
    rw [he]
    exact (touch _ (seen hb (Or.inr hp))).2 hp
  rw [ite_eq_right h,input,ite_eq_right h,reserve,decide_eq_true_iff]
  constructor
  · rintro (ha|hb)
    · exact (overlap.1 _ ha hp).resolve_left (fun e => h (in_fixed e k))
    · exact hb
  · exact Or.inr

end LangtonsAnt.Bilateral.Hairpin.Pump

/-! ### PumpTime -/
/-!
# Absolute endpoint data do not bound the physical clocks

The two phases, two positions, headings and overlapping highway
strips stay fixed. There are exactly 21+4k steps to both first
physical onsets, and the first canonical delays are 23 and 101.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump
open TimeReversal Onset Onset.Cost Plate Plane

theorem start_mask (k : Nat) : input k (0,0)=true := by
  have hm : ((0,0),true) ∈ all k := by
    rw [all,List.mem_append,List.mem_append]
    exact Or.inl (Or.inl (by decide))
  exact writes k _ hm

theorem initial_pose (k : Nat) : (init k).pos=(0,0) ∧ (init k).dir=.west := by
  refine ⟨rfl,?_⟩
  change oppositeC (LangtonsAnt.turn (input k (0,0)) .south)=.west
  rw [start_mask]
  rfl

theorem framed (k : Nat) : Joined (init k) (time k) .west (-9) 0 := by
  have hb := Plane.frame (by decide : 3<104) (rear k)
  have hf := Plane.frame (by decide : 81<104) (front k)
  constructor
  · rw [init,reverseC_involutive] at hb ⊢
    change Frame _ (orient 3 .south)
      (measure (orient 3 .south) (0,0)-rank 3) at hb
    rw [tags.1,tags.2.2.1] at hb
    exact hb
  · rw [(destination k).1,(destination k).2,tags.2.1,tags.2.2.2.1] at hf
    exact hf

theorem forward_bit (k : Nat) : readColor (init k) (time k-1)=true := by
  let a : Tape := [((-6,1),true),((-5,1),false),((-5,0),false)]
  let u : Tape := leading ++ ribbon k ++ a
  have hx : all k=u++[((-6,0),true)] := by
    simp only [u,all,List.append_assoc];rfl
  have hh : time k-1=1+u.length := by
    have hu := duration k
    rw [hx,List.length_append,show ([((-6,0),true)] : Tape).length=1 by rfl] at hu
    omega
  rw [hh,← read_after]
  change readColor (step (init k)) u.length=true
  rw [departure]
  exact (event k).reads u ((-6,0),true) [] hx

theorem backward_bit (k : Nat) : readColor (returning (init k) (time k)) (time k-1)=true := by
  have he : readColor (init k) 1=false := by
    have hh : input k (0,1)=false := writes k ((0,1),false) List.mem_cons_self
    rw [readColor,show run (init k) 1=step (init k) by rfl,departure]
    exact hh
  have h := read_reverseC_run (init k) 1 (time k-1)
  rw [show 1+(time k-1)=time k by unfold time;omega,he] at h
  exact h

structure Fixed (s : State) (T : Nat) : Prop where
  witness : Witness s T .west (-9) 0 T T
  origin : s.pos=(0,0) ∧ s.dir=.west
  endPose : (run s T).pos=(-6,-1) ∧ (run s T).dir=.south
  backward : Cycle (reverseC s) 3
  forward : Cycle (run s T) 81
  firstForward : Canonical s (T+23) ∧ StandardHighwayFrom s (T+23) (2,-2)
  firstBackward : Canonical (returning s T) (T+101) ∧
    StandardHighwayFrom (returning s T) (T+101) (2,-2)

theorem family (k : Nat) : Fixed (init k) (21+4*k) := by
  have hj := framed k
  have ht : 0<time k := by unfold time;omega
  have hf := mismatch ht (by decide : 0<81) (by decide) (front k)
    hj.right.law (by rw [tags.2.2.2.2.2];exact forward_bit k)
  have hr : run (returning (init k) (time k)) (time k)=reverseC (init k) :=
    reverse_after _ _
  have hb := mismatch (s:=returning (init k) (time k)) (v:=(2,-2))
    ht (by decide : 0<3) (by decide)
    (by rw [hr];exact rear k) (by rw [hr];exact hj.left.law)
    (by rw [tags.2.2.2.2.1];exact backward_bit k)
  exact ⟨⟨finite k,hj,hf.1,hb.1⟩,initial_pose k,destination k,rear k,front k,hf.2,hb.2⟩

end LangtonsAnt.Bilateral.Hairpin.Pump

/-! ### PumpShore -/
/-!
# Arbitrarily long exact delays invisible on both displayed half-planes

The examples eventually agree outside a remote part of a fixed
five-level band. This is stronger than agreement on every prescribed
finite displayed region, but is not equality of entire boards.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump
open TimeReversal Onset Plane

def down (p : Point) : Point := (p.1+1,p.2-1)

variable {k l : Nat} {p : Point} {H : Int} {b : Bool}

theorem ascent (w : Tape) :
    (p,b) ∈ w.map up ↔ (down p,b) ∈ w := by
  rw [List.mem_map]
  constructor
  · rintro ⟨m,h,e⟩
    have he : m=(down p,b) := by
      simp only [up,lift,Prod.mk.injEq] at e
      apply Prod.ext
      · have ex := congrArg Prod.fst e.1
        have ey := congrArg Prod.snd e.1
        apply Prod.ext <;> simp only [down] at ex ey ⊢ <;> omega
      · exact e.2
    rwa [← he]
  · intro he
    refine ⟨_,he,?_⟩
    simp [up,lift,down]

theorem absent (h : ¬Zone p) (k : Nat) : (p,b) ∉ ribbon k :=
  fun he => h ((sound k).2 p (ids_mem.mpr ⟨_,he⟩))

theorem behind (ha : p.2<k) (hb : p.2<l) :
    (p,b) ∈ ribbon k ↔ (p,b) ∈ ribbon l := by
  induction k generalizing p l with
  | zero =>
    have h : ¬Zone p := by unfold Zone;omega
    exact iff_of_false (absent h _) (absent h _)
  | succ k ih =>
    cases l with
    | zero =>
      have h : ¬Zone p := by unfold Zone;omega
      exact iff_of_false (absent h _) (absent h _)
    | succ l =>
      have hx := ih (l:=l) (p:=down p) (by unfold down;omega) (by unfold down;omega)
      simp only [ribbon,List.mem_append,ascent,hx]

def Visible (H : Int) (p : Point) := p.2<H ∨ ¬Zone p

theorem synced (ha : H≤k) (hb : H≤l) (hp : Visible H p) :
    (p,b) ∈ all k ↔ (p,b) ∈ all l := by
  have he : (p,b) ∈ ribbon k ↔ (p,b) ∈ ribbon l := by
    rcases hp with a|a
    · exact behind (by omega) (by omega)
    · exact iff_of_false (absent a _) (absent a _)
  simp only [all,List.mem_append,he]

theorem same_places (ha : H≤k) (hb : H≤l) (hp : Visible H p) :
    p ∈ ids (all k) ↔ p ∈ ids (all l) := by
  rw [ids_mem,ids_mem]
  exact exists_congr fun _ => synced ha hb hp

theorem same_input (ha : H≤k) (hb : H≤l) (hp : Visible H p) :
    input k p=input l p := by
  have he := same_places ha hb hp
  by_cases hm : p ∈ ids (all k)
  · rw [input,input,ite_eq_left hm,ite_eq_left (he.mp hm)]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff,decide_eq_true_iff]
    exact synced ha hb hp
  · rw [input,input,ite_eq_right hm,ite_eq_right (mt he.mpr hm)]

structure SameView (H : Int) (s r : State) : Prop where
  pos : s.pos=r.pos
  dir : s.dir=r.dir
  cells : ∀ p, Visible H p → s.board p=r.board p

theorem stability (ha : H≤k) (hb : H≤l) :
    SameView H (init k) (init l) ∧
    SameView H (run (init k) (time k)) (run (init l) (time l)) := by
  constructor
  · refine ⟨rfl,(initial_pose k).2.trans (initial_pose l).2.symm,?_⟩
    intro p hp
    change flip (input k) (0,0) p=flip (input l) (0,0) p
    by_cases he : p=(0,0)
    · subst p
      rw [flip_same,flip_same,same_input ha hb hp]
    · rw [flip_other _ he,flip_other _ he,same_input ha hb hp]
  · refine ⟨(destination k).1.trans (destination l).1.symm,
      (destination k).2.trans (destination l).2.symm,?_⟩
    intro p hp
    rw [arrival,arrival,postAt,postAt,(event k).board,(event l).board,same_input ha hb hp]
    have he := same_places ha hb hp
    by_cases hm : p ∈ ids (all k)
    · rw [ite_eq_left hm,ite_eq_left (he.mp hm)]
    · rw [ite_eq_right hm,ite_eq_right (mt he.mpr hm)]

theorem delayed (H : Int) (N : Nat) :
    ∃ s r t u, Fixed s t ∧ Fixed r u ∧ N<t ∧ t+N<u ∧
      SameView H s r ∧ SameView H (run s t) (run r u) := by
  let k := H.toNat+N
  let l := k+N+1
  exact ⟨_,_,_,_,family k,family l,by unfold k;omega,by unfold l;omega,
    stability (k:=k) (l:=l) (by unfold k;omega) (by unfold l k;omega)⟩

/-- Even the two displayed endpoints together do not give a finite upper
bound for the exact onset, on this single fixed choice of phases. -/
theorem unbounded (H : Int) (f : State → State → Nat)
    (locality : ∀ s r t u, SameView H s r → SameView H t u → f s t=f r u) :
    ∃ s t, Fixed s t ∧ f s (run s t)<t := by
  let k := H.toNat
  let n := f (init k) (run (init k) (time k))
  let l := k+n
  obtain ⟨ha,hb⟩ := stability (H:=H) (k:=k) (l:=l)
    (by unfold k;omega) (by unfold l k;omega)
  refine ⟨init l,time l,family l,?_⟩
  rw [← locality _ _ _ _ ha hb]
  change n<time l
  unfold time l
  omega

end LangtonsAnt.Bilateral.Hairpin.Pump
