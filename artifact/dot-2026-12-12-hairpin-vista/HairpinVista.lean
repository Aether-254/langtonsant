import HairpinBalance

/-!
# A diagnostic ray in the prescribed-count family

At site i on this ray, the ordinary initial board marks equality
with the hidden index k. The ordinary terminal board instead marks
the strict initial interval i < k. Nothing is sampled on the
computed trajectory between these two displays.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista
open TimeReversal Onset Plane

variable {k l i M : Nat} {p : Point} {b : Bool} {H : Int}

def lamp (i : Nat) : Point := (-6-(i:Int),2+(i:Int))

theorem lamp_zone (i : Nat) : Zone (lamp i) := by
  left
  simp only [lamp,weight]
  omega

theorem lamp_not_origin (i : Nat) : lamp i≠(0,0) := by
  simp only [ne_eq,lamp,Prod.mk.injEq]
  omega

theorem lamp_off_stock (i k M : Nat) : lamp i ∉ stock k M := by
  intro hp
  have he (y : Nat) : lamp i≠dotAt y := by
    simp only [ne_eq,lamp,dotAt,Prod.mk.injEq]
    omega
  rcases List.mem_cons.mp hp with h|h
  · exact he _ h
  · obtain ⟨j,_,e⟩ := List.mem_map.mp h
    exact he _ e.symm

theorem lamp_ribbon (i k : Nat) (b : Bool) :
    (lamp i,b) ∈ ribbon k ↔
      (i=k ∧ b=true) ∨ (i<k ∧ b=false) := by
  induction k generalizing i with
  | zero =>
    cases b <;> simp [ribbon,cap,lamp] <;> omega
  | succ k ih =>
    have hf : (lamp i,b) ∉ beginLeg := by
      simp only [lamp,beginLeg,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
      omega
    have he : (lamp i,b) ∈ endLeg ↔ i=0 ∧ b=false := by
      cases b <;> simp [lamp,endLeg] <;> omega
    rw [ribbon,List.mem_append,List.mem_append,ascent,he]
    simp only [hf,false_or]
    cases i with
    | zero =>
      have hz : ¬Zone (down (lamp 0)) := by decide
      have hu : (down (lamp 0),b) ∉ ribbon k := absent hz k
      simp [hu]
    | succ i =>
      have hl : down (lamp (i+1))=lamp i := by
        apply Prod.ext <;> simp only [down,lamp] <;> omega
      rw [hl,ih]
      simp

theorem lamp_total (i k M : Nat) (b : Bool) :
    lamp i ∈ total k (stock k M) b ↔
      (i=k ∧ b=true) ∨ (i<k ∧ b=false) := by
  have h : lamp i ∉ ids fixed := fun e => drawings.2.2.2.2.2 _ e (lamp_zone i)
  have hb : lamp i ∉ bank := fun e => outside (lamp_zone i) (bank_mem.mp e).1
  have hm : (lamp i,b) ∉ fixed := fun e => h (ids_mem.mpr ⟨_,e⟩)
  rw [fixed,List.mem_append] at hm
  have hx : (lamp i,b) ∉ leading := fun e => hm (Or.inl e)
  have hy : (lamp i,b) ∉ ending := fun e => hm (Or.inr e)
  rw [total,List.mem_append,List.mem_append,mem_marks,all,List.mem_append,List.mem_append]
  simp only [hx,hy,hb,lamp_off_stock,false_or,or_false,lamp_ribbon]

theorem permitted (ha : 33+2*k≤M) : Clear k (stock k M) :=
  stock_clear (by rwa [price_eq])

theorem initial_mem (ha : 33+2*k≤M) (p : Point) :
    (startAt k M).board p=true ↔ p≠(0,0) ∧ p ∈ total k (stock k M) true :=
  ((permitted ha).in_list p).trans (total_unique (permitted ha) true).mem_erase_iff

theorem terminal_mem (ha : 33+2*k≤M) (p : Point) :
    (endAt k M).board p=true ↔ p ∈ total k (stock k M) false :=
  (permitted ha).out_list p

theorem readout (ha : 33+2*k≤M) (i : Nat) :
    ((startAt k M).board (lamp i)=true ↔ i=k) ∧
    ((endAt k M).board (lamp i)=true ↔ i<k) := by
  rw [initial_mem ha,terminal_mem ha,lamp_total,lamp_total]
  simp [lamp_not_origin]

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista

/-!
# Exactly how much of the ribbon is shared

The cap and every longer ribbon agree through their first two
rows. Translation then propagates the agreement. At the far end
of the box only the common extreme mark can survive high enough.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista
open TimeReversal Onset Plane

variable {k l i M : Nat} {p : Point} {b : Bool} {H : Int}

def toe : Tape := [((-2,0),false)]
def base : Tape := beginLeg ++ toe.map up

theorem toe_limit (hp : p.2<1) (k : Nat) :
    (p,b) ∈ ribbon k ↔ (p,b) ∈ toe := by
  cases k with
  | zero =>
    have ha : ∀ m ∈ cap, m.1.2<1 → m ∈ toe := by decide
    have hb : ∀ m ∈ toe, m ∈ cap := by decide
    exact ⟨fun e => ha _ e hp,fun e => hb _ e⟩
  | succ k =>
    have ha : ∀ m ∈ beginLeg, m.1.2<1 → m ∈ toe := by decide
    have hb : ∀ m ∈ toe, m ∈ beginLeg := by decide
    have hc : ∀ m ∈ endLeg, 2≤m.1.2 := by decide
    have h0 : ¬Zone (down p) := by unfold Zone down;omega
    rw [ribbon,List.mem_append,List.mem_append,ascent]
    constructor
    · rintro ((h|h)|h)
      · exact ha _ h hp
      · exact (absent h0 k h).elim
      · have ht : 2≤p.2 := hc _ h
        omega
    · exact fun h => Or.inl (Or.inl (hb _ h))

theorem base_limit (hp : p.2<2) (k : Nat) :
    (p,b) ∈ ribbon k ↔ (p,b) ∈ base := by
  cases k with
  | zero =>
    have ha : ∀ m ∈ cap, m.1.2<2 → m ∈ base := by decide
    have hb : ∀ m ∈ base, m ∈ cap := by decide
    exact ⟨fun e => ha _ e hp,fun e => hb _ e⟩
  | succ k =>
    have hh : (p,b) ∉ endLeg := by
      intro he
      have hc : ∀ m ∈ endLeg, 2≤m.1.2 := by decide
      have ht : 2≤p.2 := hc _ he
      omega
    have hy : (down p).2<1 := by unfold down;omega
    rw [ribbon,List.mem_append,List.mem_append,ascent,toe_limit hy,
      base,List.mem_append,ascent]
    simp only [hh,or_false]

theorem aligned (ha : p.2<(k:Int)+2) (hb : p.2<(l:Int)+2) :
    (p,b) ∈ ribbon k ↔ (p,b) ∈ ribbon l := by
  induction k generalizing p l with
  | zero =>
    have hp : p.2<2 := by omega
    exact (base_limit hp _).trans (base_limit hp _).symm
  | succ k ih =>
    cases l with
    | zero =>
      have hp : p.2<2 := by omega
      exact (base_limit hp _).trans (base_limit hp _).symm
    | succ l =>
      have hx := ih (l:=l) (p:=down p) (by unfold down;omega) (by unfold down;omega)
      simp only [ribbon,List.mem_append,ascent,hx]

theorem stock_absent (ha : 33+2*k≤M) (he : H≤(k:Int)+2) (hp : Visible H p) :
    p ∉ stock k M := by
  intro hm
  obtain ⟨hz,hy,_⟩ := stock_shape hm (by rwa [price_eq])
  rcases hp with a|a
  · omega
  · exact a hz

theorem low (ha : 33+2*k≤M) (hb : 33+2*l≤M)
    (hk : H≤(k:Int)+2) (hl : H≤(l:Int)+2) (hp : Visible H p) :
    p ∈ total k (stock k M) b ↔ p ∈ total l (stock l M) b := by
  have eq : (p,b) ∈ ribbon k ↔ (p,b) ∈ ribbon l := by
    rcases hp with a|a
    · exact aligned (by omega) (by omega)
    · exact iff_of_false (absent a _) (absent a _)
  simp only [total,List.mem_append,mem_marks,all,eq,
    stock_absent ha hk hp,stock_absent hb hl hp,or_false]

theorem high (ha : 33+2*k≤M) (hp : Zone p) (hy : (M:Int)<p.2+k) :
    p ∈ total k (stock k M) b ↔ p=flag M := by
  rw [total,List.mem_append,List.mem_append,mem_marks,stock,List.mem_cons]
  constructor
  · rintro ((e|e)|e|e)
    · have ht := all_top (k:=k) (p:=p) (ids_mem.mpr ⟨_,e⟩)
      omega
    · exact (outside hp (bank_mem.mp e).1).elim
    · exact e
    · obtain ⟨i,hi,eq⟩ := List.mem_map.mp e
      rw [List.mem_range,price_eq] at hi
      have hz := congrArg Prod.snd eq
      simp only [dotAt] at hz
      omega
  · exact fun e => Or.inr (Or.inl e)

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista

/-!
# A common visibility specification for two different displays

An allowed display includes the diagnostic cells below H. Inside
the moving band it shows nothing else except low enough or high
enough pixels. This includes the original half-plane observation
and the four-edge observation with H equal to its thickness minus 3.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista
open TimeReversal Onset Plane

variable {k l i M : Nat} {p : Point} {b : Bool} {H : Int}

variable {V : Point → Prop} {s r : State}

structure Access (V : Point → Prop) (M : Nat) (H : Int) : Prop where
  scan : ∀ i : Nat, (i:Int)+2<H → V (lamp i)
  limit : ∀ p, V p → Visible H p ∨ (Zone p ∧ (M:Int)+2-H<p.2)

/-- The outermost W integer layers of the common box and its exterior.
Zero layers contain only the exterior, which is white for this family. -/
def Shell (M W : Nat) (p : Point) :=
  p.1< -(M:Int)-10+W ∨ 5-(W:Int)<p.1 ∨
  p.2< -3+(W:Int) ∨ (M:Int)+8-W<p.2

theorem low_access (M : Nat) (H : Int) : Access (Visible H) M H := by
  constructor
  · exact fun i hi => Or.inl (by unfold lamp;omega)
  · exact fun p hp => Or.inl hp

theorem shell_access (M W : Nat) : Access (Shell M W) M ((W:Int)-3) := by
  constructor
  · intro i hi
    unfold Shell lamp
    omega
  · intro p hp
    by_cases hz : Zone p
    · by_cases h : p.2<(W:Int)-3
      · exact Or.inl (Or.inl h)
      · refine Or.inr ⟨hz,?_⟩
        unfold Zone weight at hz
        unfold Shell at hp
        omega
    · exact Or.inl (Or.inr hz)

theorem combined_access (M W : Nat) :
    Access (fun p => Shell M W p ∨ Visible ((W:Int)-3) p) M ((W:Int)-3) := by
  refine ⟨fun i hi => Or.inl ((shell_access M W).scan _ hi),?_⟩
  intro p hp
  exact hp.elim ((shell_access M W).limit _) Or.inl

structure Reads (V : Point → Prop) (s r : State) : Prop where
  pos : s.pos=r.pos
  dir : s.dir=r.dir
  cells : ∀ p, V p → s.board p=r.board p

theorem Reads.symm (h : Reads V s r) : Reads V r s :=
  ⟨h.pos.symm,h.dir.symm,fun p hp => (h.cells p hp).symm⟩

def Hidden (H : Int) (k l : Nat) := k=l ∨ H≤(k:Int)+2 ∧ H≤(l:Int)+2

theorem agree (hv : Access V M H) (ha : 33+2*k≤M) (hb : 33+2*l≤M)
    (hu : Hidden H k l) :
    Reads V (startAt k M) (startAt l M) ∧ Reads V (endAt k M) (endAt l M) := by
  rcases hu with e|⟨hk,hl⟩
  · subst l
    exact ⟨⟨rfl,rfl,fun _ _ => rfl⟩,⟨rfl,rfl,fun _ _ => rfl⟩⟩
  have same (p : Point) (hp : V p) (b : Bool) :
      p ∈ total k (stock k M) b ↔ p ∈ total l (stock l M) b := by
    rcases hv.limit p hp with h|⟨hz,h⟩
    · exact low ha hb hk hl h
    · exact (high ha hz (by omega)).trans (high hb hz (by omega)).symm
  have a := (permitted ha).initial
  have c := (permitted hb).initial
  have d := (permitted ha).terminal
  have e := (permitted hb).terminal
  refine ⟨⟨a.1.trans c.1.symm,a.2.trans c.2.symm,?_⟩,
    ⟨d.1.trans e.1.symm,d.2.trans e.2.symm,?_⟩⟩
  · intro p hp
    apply Bool.eq_iff_iff.mpr
    rw [initial_mem ha,initial_mem hb,same p hp]
  · intro p hp
    apply Bool.eq_iff_iff.mpr
    rw [terminal_mem ha,terminal_mem hb,same p hp]

theorem distinguish (hv : Access V M H) (ha : 33+2*k≤M) (hb : 33+2*l≤M)
    (h : k<l) (hy : (k:Int)+2<H) :
    ¬ Reads V (startAt k M) (startAt l M) ∧ ¬ Reads V (endAt k M) (endAt l M) := by
  have hp := hv.scan k hy
  obtain ⟨a,b⟩ := readout ha k
  obtain ⟨c,d⟩ := readout hb k
  constructor
  · intro he
    have e := he.cells _ hp
    exact (Nat.ne_of_lt h) (c.mp (e.symm.trans (a.mpr rfl)))
  · intro he
    have e := he.cells _ hp
    exact (Nat.lt_irrefl k) (b.mp (e.trans (d.mpr h)))

theorem infer_hidden (hv : Access V M H) (ha : 33+2*k≤M) (hb : 33+2*l≤M)
    (he : Reads V (startAt k M) (startAt l M) ∨ Reads V (endAt k M) (endAt l M)) :
    Hidden H k l := by
  have hx : ¬(k<l ∧ (k:Int)+2<H) := by
    rintro ⟨h,hy⟩
    obtain ⟨x,y⟩ := distinguish hv ha hb h hy
    exact he.elim x y
  have hy : ¬(l<k ∧ (l:Int)+2<H) := by
    rintro ⟨h,hz⟩
    obtain ⟨x,y⟩ := distinguish hv hb ha h hz
    exact he.elim (fun h => x h.symm) (fun h => y h.symm)
  unfold Hidden
  omega

theorem threshold (hv : Access V M H) (ha : 33+2*k≤M) (hb : 33+2*l≤M) :
    (Reads V (startAt k M) (startAt l M) ↔ Hidden H k l) ∧
    (Reads V (endAt k M) (endAt l M) ↔ Hidden H k l) :=
  ⟨⟨fun e => infer_hidden hv ha hb (Or.inl e),fun h => (agree hv ha hb h).1⟩,
    ⟨fun e => infer_hidden hv ha hb (Or.inr e),fun h => (agree hv ha hb h).2⟩⟩

theorem shell_threshold (W : Nat) (ha : 33+2*k≤M) (hb : 33+2*l≤M) :
    (Reads (Shell M W) (startAt k M) (startAt l M) ↔ k=l ∨ W≤k+5 ∧ W≤l+5) ∧
    (Reads (Shell M W) (endAt k M) (endAt l M) ↔ k=l ∨ W≤k+5 ∧ W≤l+5) := by
  obtain ⟨a,b⟩ := threshold (shell_access M W) ha hb
  have h : Hidden ((W:Int)-3) k l ↔ k=l ∨ W≤k+5 ∧ W≤l+5 := by
    unfold Hidden
    omega
  exact ⟨a.trans h,b.trans h⟩

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista

/-!
# Sharp error over the full fixed-count family

No algorithm can improve the result on this family even given both
ordinary endpoint displays, both head poses, both black counts and
both boxes. A scan of the terminal ray alone suffices.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista
open TimeReversal Onset Plane

variable {k l i M : Nat} {p : Point} {b : Bool} {H : Int}

variable {V : Point → Prop} {s r : State} {E : Nat}

def scan (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => if s.board (lamp n) then n+1 else scan s n

theorem scan_end (ha : 33+2*k≤M) (n : Nat) :
    scan (endAt k M) n = min k n := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,ih]
    by_cases h : n<k
    · rw [ite_eq_left ((readout ha n).2.mpr h)]
      omega
    · rw [ite_eq_right (mt (readout ha n).2.mp h)]
      omega

theorem scan_eq (hv : Access V M H) (h : Reads V s r) {n : Nat}
    (hd : n≤(H-2).toNat) : scan s n = scan r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan,scan,h.cells _ (hv.scan n (by omega)),ih (by omega)]

def estimate (M : Nat) (H : Int) (_ : State) (s : State) : Nat :=
  let d := (H-2).toNat
  let j := scan s d
  if j<d then 21+4*j else 21+2*(d+(M-33)/2)

def ObservablePair (V : Point → Prop) (M : Nat) (f : State → State → Nat) :=
  ∀ s r x y, Reads V s r → Reads V x y →
    Census s M → Census r M → Census x (M+3) → Census y (M+3) →
    Box s M → Box r M → Box x M → Box y M → f s x=f r y

def FullAccuracy (V : Point → Prop) (M E : Nat) :=
  ∃ f, ObservablePair V M f ∧ ∀ k : Nat, 33+2*k≤M →
    f (startAt k M) (endAt k M) ≤ 21+4*k+E ∧
    21+4*k ≤ f (startAt k M) (endAt k M)+E

theorem estimate_local (hv : Access V M H) :
    ObservablePair V M (estimate M H) := by
  intro _ _ _ _ _ h _ _ _ _ _ _ _ _
  simp only [estimate,scan_eq hv h (Nat.le_refl _)]

theorem estimate_error (ha : 33+2*k≤M) (he : 2*((M-33)/2-(H-2).toNat)≤E) :
    estimate M H (startAt k M) (endAt k M) ≤ 21+4*k+E ∧
    21+4*k ≤ estimate M H (startAt k M) (endAt k M)+E := by
  unfold estimate
  simp only [scan_end ha]
  split <;> omega

theorem lower (hv : Access V M H) (hf : FullAccuracy V M E) :
    2*((M-33)/2-(H-2).toNat)≤E := by
  let d := (H-2).toNat
  let u := (M-33)/2
  change 2*(u-d)≤E
  obtain ⟨f,hf,he⟩ := hf
  by_cases h : d<u
  · have hb : 33+2*u≤M := by unfold u at *;omega
    have ha : 33+2*d≤M := by omega
    have hu : Hidden H d u := by unfold Hidden d;unfold d at h;omega
    obtain ⟨a,b⟩ := agree hv ha hb hu
    have hd : price d≤M := Nat.le_trans (Nat.le_of_eq (price_eq d)) ha
    have ht : price u≤M := Nat.le_trans (Nat.le_of_eq (price_eq u)) hb
    obtain ⟨_,cd,ed⟩ := stocked hd
    obtain ⟨_,cu,eu⟩ := stocked ht
    obtain ⟨xd,yd⟩ := rectangles hd
    obtain ⟨xu,yu⟩ := rectangles ht
    have hx := hf _ _ _ _ a b cd cu ed eu xd xu yd yu
    have h1 := (he _ ha).1
    have h2 := (he _ hb).2
    omega
  · omega

theorem full_minimax (hv : Access V M H) :
    FullAccuracy V M E ↔ 2*((M-33)/2-(H-2).toNat)≤E :=
  ⟨lower hv,fun he => ⟨_,estimate_local hv,fun _ ha => estimate_error ha he⟩⟩

theorem visible_minimax (H : Int) (M E : Nat) :
    FullAccuracy (Visible H) M E ↔ 2*((M-33)/2-(H-2).toNat)≤E :=
  full_minimax (low_access M H)

theorem shell_minimax (M W E : Nat) :
    FullAccuracy (Shell M W) M E ↔ 2*((M-33)/2-(W-5))≤E := by
  rw [full_minimax (shell_access M W)]
  omega

theorem combined_minimax (M W E : Nat) :
    FullAccuracy (fun p => Shell M W p ∨ Visible ((W:Int)-3) p) M E ↔
      2*((M-33)/2-(W-5))≤E := by
  rw [full_minimax (combined_access M W)]
  omega

theorem exact_iff (M W : Nat) :
    FullAccuracy (Shell M W) M 0 ↔ (M-33)/2≤W-5 := by
  rw [shell_minimax]
  omega

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista
