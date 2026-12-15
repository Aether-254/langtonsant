import BoundedMemory
import DelayedHighway
import Symmetry

/-!
# Canonical entrance, period and drift

On any initial board, even one of infinite support, the physical,
heading and read periods coincide without changing the start time.
Every positive period valid eventually is already valid at the
earliest physical entrance. Position data alone can start precisely
one observation earlier: they determine the next heading, not the
initial one.
-/
namespace LangtonsAnt.Oblique.Clock

def Reads (s : State) (t P : Nat) : Prop :=
  ∀ i, t≤i → readColor s (i+P) = readColor s i

def Heads (s : State) (t P : Nat) : Prop :=
  ∀ i, t≤i → (run s (i+P)).dir = (run s i).dir

def Spatial (s : State) (t P : Nat) (v : Point) : Prop :=
  ∀ i, t≤i → (run s (i+P)).pos=addPoint (run s i).pos v

def times (v : Point) (k : Nat) : Point := (k*v.1,k*v.2)

variable {s : State} {t T P Q k : Nat} {v w : Point}

private theorem has_turn (d e : Direction) : ∃ r, rotateDir r d=e := by
  cases d <;> cases e <;>
    first | exact ⟨.north,rfl⟩ | exact ⟨.east,rfl⟩ | exact ⟨.south,rfl⟩ | exact ⟨.west,rfl⟩

private theorem affine (h : Reads s t P) :
    ∃ r v, ∀ i, t≤i → (run s (i+P)).pos=addPoint v (rotatePoint r (run s i).pos) ∧
      (run s (i+P)).dir=rotateDir r (run s i).dir := by
  obtain ⟨r,hr⟩ := has_turn (run s t).dir (run s (t+P)).dir
  let v := subPoint (run s (t+P)).pos (rotatePoint r (run s t).pos)
  let a := translate v (rotateState r (run s t))
  let b := run s (t+P)
  have hp : a.pos=b.pos := by
    change addPoint v (rotatePoint r (run s t).pos)=(run s (t+P)).pos
    apply Prod.ext <;> simp only [v,addPoint,subPoint] <;> omega
  have hd : a.dir=b.dir := hr
  have hc (j : Nat) : readColor a j=readColor b j := by
    unfold a b
    rw [translate_readColor,rotate_readColor]
    have he : readColor (run s t) j=readColor s (t+j) := by rw [readColor,readColor,run_add]
    have hi : readColor (run s (t+P)) j=readColor s (t+P+j) := by rw [readColor,readColor,run_add s (t+P)]
    rw [he,hi,show t+P+j=t+j+P by omega,h (t+j) (by omega)]
  refine ⟨r,v,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.le.dest hi
  obtain ⟨he,hg,_⟩ := run_coupling hp hd hc j
  unfold a b at he hg
  rw [translate_run,rotate_run,←run_add,←run_add] at he hg
  rw [show t+j+P=t+P+j by omega]
  exact ⟨he.symm,hg.symm⟩

private theorem spin_free {r : Direction} (hr : r≠.north) (u p : Point) :
    let f := fun x => addPoint u (rotatePoint r x)
    f (f (f (f p)))=p := by
  cases r <;> first | contradiction | (apply Prod.ext <;> simp only [rotatePoint,addPoint] <;> omega)

private theorem four (r d : Direction) :
    rotateDir r (rotateDir r (rotateDir r (rotateDir r d)))=d := by
  cases r <;> cases d <;> rfl

theorem Reads.highway (h : Reads s t P) : ∃ v, HighwayFrom s t P v := by
  by_cases hp : P=0
  · subst P;exact ⟨(0,0),by simp [HighwayFrom]⟩
  obtain ⟨r,v,hv⟩ := affine h
  have he : r=.north := by
    apply Classical.byContradiction
    intro hr
    have h₀ : HighwayFrom s t (P+P+P+P) (0,0) := by
      intro i hi
      obtain ⟨a,b⟩ := hv i hi
      obtain ⟨c,d⟩ := hv (i+P) (by omega)
      obtain ⟨e,f⟩ := hv (i+P+P) (by omega)
      obtain ⟨g,h'⟩ := hv (i+P+P+P) (by omega)
      simp only [←Nat.add_assoc]
      rw [g,h',e,f,c,d,a,b,four]
      refine ⟨?_,rfl⟩
      simpa only [Int.add_zero] using spin_free hr v (run s i).pos
    exact h₀.drift_ne_zero (by omega) rfl
  subst r
  refine ⟨v,?_⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := hv i hi
  refine ⟨?_,h₂⟩
  rw [h₁]
  apply Prod.ext <;> simp only [addPoint,rotatePoint] <;> omega

theorem reads_iff : Reads s t P ↔ ∃ v, HighwayFrom s t P v :=
  ⟨Reads.highway,by rintro ⟨v,h⟩;exact fun _ hi => h.reads_periodic hi⟩

theorem heads_iff : Heads s t P ↔ Reads s t P := by
  constructor
  · intro h i hi
    have hd := h (i+1) (by omega)
    rw [show i+1+P=i+P+1 by omega] at hd
    change turn (readColor s (i+P)) (run s (i+P)).dir = turn (readColor s i) (run s i).dir at hd
    rw [h i hi] at hd
    exact turn_color_injective _ hd
  · intro h
    obtain ⟨v,hv⟩ := h.highway
    exact fun i hi => (hv i hi).2

theorem Spatial.of_shift (h : HighwayFrom s t P v) : Spatial s t P v :=
  fun i hi => (h i hi).1

theorem Spatial.pose (h : Spatial s t P v) : HighwayFrom s (t+1) P v := by
  intro i hi
  refine ⟨h i (by omega),?_⟩
  obtain _|j := i
  · omega
  have hm := h (j+1) (by omega)
  rw [show j+1+P=j+P+1 by omega] at hm ⊢
  change move (run s (j+P)).pos (run s (j+P+1)).dir =
    addPoint (move (run s j).pos (run s (j+1)).dir) v at hm
  rw [h j (by omega)] at hm
  have step_dir (p : Point) (d e : Direction)
      (he : move (addPoint p v) d = addPoint (move p e) v) : d=e := by
    cases d <;> cases e <;> first | rfl | (simp only [move,addPoint,Prod.mk.injEq] at he;omega)
  exact step_dir _ _ _ hm

/-- Omitting the heading buys exactly one observation (up to time zero).
The entering direction and the endpoint recover the preceding position. -/
theorem spatial_iff : Spatial s t P v ↔ HighwayFrom s (t+1) P v := by
  refine ⟨Spatial.pose,?_⟩
  intro h j hj
  obtain ⟨hp,hd⟩ := h (j+1) (by omega)
  rw [show j+1+P=j+P+1 by omega] at hp hd
  change move (run s (j+P)).pos (run s (j+P+1)).dir =
    addPoint (move (run s j).pos (run s (j+1)).dir) v at hp
  rw [hd] at hp
  cases he : (run s (j+1)).dir <;> rw [he] at hp
  all_goals
    simp only [move,addPoint,Prod.mk.injEq] at hp
    apply Prod.ext <;> simp only [addPoint] <;> omega

theorem repeat_shift (h : HighwayFrom s t P v) (k : Nat) :
    HighwayFrom s t (P*k) (times v k) := by
  intro i hi
  induction k with
  | zero => simp [times]
  | succ k ih =>
    obtain ⟨hp,hd⟩ := h (i+P*k) (by omega)
    rw [Nat.mul_succ,←Nat.add_assoc,hp,hd,ih.1,ih.2]
    refine ⟨?_,rfl⟩
    apply Prod.ext <;> simp only [times,Int.natCast_succ,Int.add_mul,Int.one_mul] <;> omega

theorem Spatial.repeated (h : Spatial s t P v) (k : Nat) :
    Spatial s t (P*k) (times v k) := by
  intro i hi
  induction k with
  | zero => simp [times]
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,h (i+P*k) (by omega),ih]
    apply Prod.ext <;> simp only [addPoint,times,Int.natCast_succ,Int.add_mul,Int.one_mul] <;> omega

/-- A second eventual shift agrees already at the first shift's onset. -/
theorem Spatial.pull (h : Spatial s t P v) (hp : 0<P) (g : Spatial s T Q w) :
    Spatial s t Q w := by
  intro i hi
  have h₀ := Nat.le_mul_of_pos_left T hp
  have hz := g (i+P*T) (by omega)
  rw [show i+P*T+Q=i+Q+P*T by omega,h.repeated T (i+Q) (by omega),h.repeated T i hi] at hz
  simp only [addPoint,Prod.mk.injEq] at hz
  apply Prod.ext <;> simp only [addPoint] <;> omega

theorem pull (h : HighwayFrom s t P v) (hp : 0<P) (g : HighwayFrom s T Q w) :
    HighwayFrom s t Q w := by
  intro i hi
  refine ⟨(Spatial.of_shift h).pull hp (Spatial.of_shift g) i hi,?_⟩
  have h₀ := Nat.le_mul_of_pos_left T hp
  have hz := (g (i+P*T) (by omega)).2
  rw [show i+P*T+Q=i+Q+P*T by omega,(repeat_shift h T (i+Q) (by omega)).2,
    (repeat_shift h T i hi).2] at hz
  exact hz

theorem unique (h : HighwayFrom s t P v) (g : HighwayFrom s T P w) : v=w := by
  have he := (h (t+T) (by omega)).1.symm.trans (g (t+T) (by omega)).1
  simp only [Prod.mk.injEq] at he
  exact Prod.ext (by omega) (by omega)

private theorem difference (h : HighwayFrom s t P v) (g : HighwayFrom s t Q w)
    (hp : P≤Q) : HighwayFrom s t (Q-P) (subPoint w v) := by
  intro i hi
  obtain ⟨he,hd⟩ := h (i+(Q-P)) (by omega)
  rw [show i+(Q-P)+P=i+Q by omega] at he hd
  rw [(g i hi).1] at he
  rw [(g i hi).2] at hd
  refine ⟨?_,hd.symm⟩
  simp only [Prod.mk.injEq] at he
  apply Prod.ext <;> simp only [subPoint] <;> omega

/-- A complete reduced signature. No shape, direction or finite-support
assumption is necessary; the positive period is least among all starts. -/
structure Fundamental (s : State) (t P : Nat) (v : Point) : Prop where
  pos : 0<P
  shift : HighwayFrom s t P v
  entry : ∀ T Q w, 0<Q → HighwayFrom s T Q w → t≤T
  least : ∀ T Q w, 0<Q → HighwayFrom s T Q w → P≤Q

theorem fundamental_of (g : HighwayFrom s T Q w) (hq : 0<Q) :
    ∃ t P v, Fundamental s t P v := by
  obtain ⟨a,⟨k,u,hk,ha⟩,he⟩ := exists_first_nat
    (fun a => ∃ k u, 0<k ∧ HighwayFrom s a k u) ⟨T,Q,w,hq,g⟩
  obtain ⟨b,⟨i,v,hb,hi⟩,hl⟩ := exists_first_nat
    (fun b => ∃ i v, 0<b ∧ HighwayFrom s i b v) ⟨Q,T,w,hq,g⟩
  refine ⟨a,b,v,hb,pull ha hk hi,?_,?_⟩
  · intro j n d hn hd
    exact Nat.le_of_not_lt fun hj => he j hj ⟨n,d,hn,hd⟩
  · intro j n d hn hd
    exact Nat.le_of_not_lt fun hn' => hl n hn' ⟨j,d,hn,hd⟩

theorem Fundamental.eq (h : Fundamental s t P v) (g : Fundamental s T Q w) :
    t=T ∧ P=Q ∧ v=w := by
  have he := Nat.le_antisymm (h.entry T Q w g.pos g.shift) (g.entry t P v h.pos h.shift)
  have hp := Nat.le_antisymm (h.least T Q w g.pos g.shift) (g.least t P v h.pos h.shift)
  subst Q
  exact ⟨he,rfl,unique h.shift g.shift⟩

theorem Fundamental.div (h : Fundamental s t P v) (g : HighwayFrom s T Q w) :
    ∃ k, Q=P*k ∧ w=times v k := by
  have he := pull h.shift h.pos g
  have hl := Nat.mul_div_le Q P
  have hd := difference (repeat_shift h.shift (Q/P)) he hl
  have hr := Nat.mod_lt Q h.pos
  have hw := Nat.mod_add_div Q P
  have eq : Q=P*(Q/P) := by
    by_cases hn : 0<Q-P*(Q/P)
    · have := h.least _ _ _ hn hd
      omega
    · omega
  refine ⟨Q/P,eq,?_⟩
  have hh : HighwayFrom s t Q (times v (Q/P)) := by
    have h' := repeat_shift h.shift (Q/P)
    rwa [←eq] at h'
  exact unique g hh

theorem Fundamental.translation_iff (h : Fundamental s t P v) :
    HighwayFrom s T Q w ↔ (Q=0 ∧ w=(0,0)) ∨
      (t≤T ∧ ∃ k : Nat, 0<k ∧ Q=P*k ∧ w=times v k) := by
  constructor
  · intro g
    obtain ⟨k,hq,hw⟩ := h.div g
    cases k with
    | zero => left;simpa [times] using And.intro hq hw
    | succ k =>
      have hp : 0<Q := hq.symm ▸ Nat.mul_pos h.pos (Nat.succ_pos k)
      exact Or.inr ⟨h.entry T Q w hp g,k+1,Nat.succ_pos k,hq,hw⟩
  · rintro (⟨rfl,rfl⟩|⟨ht,k,_,rfl,rfl⟩)
    · simp [HighwayFrom]
    · exact fun i hi => repeat_shift h.shift k i (by omega)

theorem Fundamental.read_iff (h : Fundamental s t P v) :
    Reads s T Q ↔ Q=0 ∨ t≤T ∧ P∣Q := by
  rw [reads_iff]
  constructor
  · rintro ⟨w,g⟩
    rcases h.translation_iff.mp g with ⟨hq,_⟩|⟨ht,k,_,hq,_⟩
    · exact Or.inl hq
    · exact Or.inr ⟨ht,k,hq⟩
  · rintro (rfl|⟨ht,k,rfl⟩)
    · exact ⟨(0,0),by simp [HighwayFrom]⟩
    · exact ⟨times v k,fun i hi => repeat_shift h.shift k i (by omega)⟩

theorem Fundamental.head_iff (h : Fundamental s t P v) :
    Heads s T Q ↔ Q=0 ∨ t≤T ∧ P∣Q := heads_iff.trans h.read_iff

theorem Fundamental.position_iff (h : Fundamental s t P v) :
    Spatial s T Q w ↔ (Q=0 ∧ w=(0,0)) ∨
      (t-1≤T ∧ ∃ k : Nat, 0<k ∧ Q=P*k ∧ w=times v k) := by
  rw [spatial_iff,h.translation_iff,show t-1≤T ↔ t≤T+1 by omega]

#print axioms reads_iff
#print axioms heads_iff
#print axioms spatial_iff
#print axioms pull
#print axioms fundamental_of
#print axioms Fundamental.eq
#print axioms Fundamental.div
#print axioms Fundamental.translation_iff
#print axioms Fundamental.read_iff
#print axioms Fundamental.head_iff
#print axioms Fundamental.position_iff
end LangtonsAnt.Oblique.Clock


/-!
# Synchronization of complete suffixes

Comparing read strings at two offsets on the same infinite trajectory
already determines a translating pair of poses. On a trajectory with
a fundamental signature the nontrivial equalities are exactly the
congruent tail indices.
-/
namespace LangtonsAnt.Oblique.Clock

variable {s : State} {t P a b : Nat} {v : Point}

def Synced (s : State) (a b : Nat) : Prop :=
  ∀ j, readColor s (a+j)=readColor s (b+j)

theorem Synced.symm (h : Synced s a b) : Synced s b a := fun j => (h j).symm

theorem synced_reads (hab : a≤b) : Synced s a b ↔ Reads s a (b-a) := by
  constructor
  · intro h i hi
    obtain ⟨j,rfl⟩ := Nat.le.dest hi
    rw [show a+j+(b-a)=b+j by omega]
    exact (h j).symm
  · intro h j
    rw [show b+j=a+j+(b-a) by omega]
    exact (h (a+j) (by omega)).symm

theorem synced_heads (hab : a≤b) :
    Synced s a b ↔ ∀ j, (run s (a+j)).dir=(run s (b+j)).dir := by
  rw [synced_reads hab,←heads_iff]
  constructor
  · intro h j
    rw [show b+j=a+j+(b-a) by omega]
    exact (h (a+j) (by omega)).symm
  · intro h i hi
    obtain ⟨j,rfl⟩ := Nat.le.dest hi
    rw [show a+j+(b-a)=b+j by omega]
    exact (h j).symm

theorem synced_shift (hab : a≤b) :
    Synced s a b ↔ HighwayFrom s a (b-a) (subPoint (run s b).pos (run s a).pos) := by
  rw [synced_reads hab,reads_iff]
  constructor
  · rintro ⟨w,g⟩
    have he := (g a (Nat.le_refl _)).1
    rw [Nat.add_sub_of_le hab] at he
    rw [he]
    have hw : subPoint ((run s a).pos.1+w.1,(run s a).pos.2+w.2) (run s a).pos=w := by
      apply Prod.ext <;> simp only [subPoint] <;> omega
    rwa [hw]
  · exact fun h => ⟨_,h⟩

private theorem synchronized (h : Fundamental s t P v) (hab : a≤b) :
    Synced s a b ↔ a=b ∨ (t≤a ∧ t≤b ∧ a%P=b%P) := by
  rw [synced_reads hab,h.read_iff]
  constructor
  · rintro (he|⟨ht,k,hk⟩)
    · exact .inl (by omega)
    · refine .inr ⟨ht,by omega,?_⟩
      rw [show b=a+P*k by omega,Nat.add_mul_mod_self_left]
  · rintro (rfl|⟨ht,_,he⟩)
    · exact .inl (by omega)
    · refine .inr ⟨ht,b/P-a/P,?_⟩
      rw [Nat.mul_sub]
      have ha := Nat.mod_add_div a P
      have hb := Nat.mod_add_div b P
      omega

theorem Fundamental.synced_iff (h : Fundamental s t P v) :
    Synced s a b ↔ a=b ∨ (t≤a ∧ t≤b ∧ a%P=b%P) := by
  rcases Nat.le_total a b with h₁|h₁
  · exact synchronized h h₁
  · have he : Synced s a b ↔ Synced s b a := ⟨Synced.symm,Synced.symm⟩
    rw [he,synchronized h h₁]
    omega

#print axioms synced_reads
#print axioms synced_heads
#print axioms synced_shift
#print axioms Fundamental.synced_iff
end LangtonsAnt.Oblique.Clock
