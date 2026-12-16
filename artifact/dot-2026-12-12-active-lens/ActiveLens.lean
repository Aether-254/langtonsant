import BilateralDebit

/-!
# A phase's future-active ink moves exactly with the phase

The supply condition allows black sites outside the future path
even on an infinite board. The phase itself begins at time zero;
later starts are handled by taking a suffix.
-/
namespace LangtonsAnt.Bilateral.Active
open Trim Debit Onset Onset.Cost

variable {s r : State} {p q v : Point} {i j n k t m P R : Nat}

def Supply (s : State) := ∃ xs, Stock s xs

def Tight (s : State) (R : Nat) := ∀ p, Used s p → Near s.pos p R

theorem Supply.of_finite (h : FiniteSupport s.board) : Supply s := exists_stock h

theorem Supply.of_cover {xs : List Point} (h : ∀ p, Used s p → p ∈ xs) : Supply s := by
  obtain ⟨ys,hn,hm⟩ := listed (Used s) xs
  exact ⟨ys,hn,fun p => (hm p).trans ⟨And.right,fun hx => ⟨h _ hx,hx⟩⟩⟩

theorem Supply.later (h : Supply s) (n : Nat) : Supply (run s n) := by
  obtain ⟨_,hx⟩ := h
  obtain ⟨ys,hy,_⟩ := hx.balance n
  exact ⟨ys,hy⟩

theorem Supply.earlier (h : Supply (run s n)) : Supply s := by
  obtain ⟨xs,hx⟩ := h
  apply Supply.of_cover (xs:=visits s n ++ xs)
  rintro p ⟨⟨k,hk⟩,hb⟩
  apply List.mem_append.mpr
  by_cases e : p ∈ visits s n
  · exact Or.inl e
  have hn : n≤k := Nat.le_of_not_gt (fun f => e (visit_iff.mpr ⟨k,f,hk⟩))
  exact Or.inr ((hx.mem _).mpr
    ⟨⟨k-n,by rwa [← run_add,Nat.add_sub_of_le hn]⟩,(unchanged e).trans hb⟩)

theorem used_path (h : Path s r) (p : Point) : Used s p ↔ Used r p := by
  rw [Used,Used,← scans h p]
  exact ⟨fun hg => ⟨hg.1,(h.agree hg.1).symm.trans hg.2⟩,
    fun hg => ⟨hg.1,(h.agree hg.1).trans hg.2⟩⟩

theorem used_shift (s : State) (v p : Point) :
    Used (translate v s) (addPoint p v) ↔ Used s p := by
  have hx (q : Point) : addPoint v q=addPoint p v ↔ q=p := by
    simp only [addPoint,Prod.mk.injEq]
    constructor
    · intro h
      apply Prod.ext <;> omega
    · rintro rfl
      omega
  have hb : (translate v s).board (addPoint p v)=s.board p := by
    change s.board (subPoint (addPoint p v) v)=_
    exact congrArg s.board (by apply Prod.ext <;> simp [addPoint,subPoint])
  have hm (k : Nat) : (run (translate v s) k).pos=addPoint p v ↔ (run s k).pos=p := by
    rw [translate_run]
    exact hx _
  simp only [Used,Scanned,hb,hm]

theorem translated (h : HighwayFrom s 0 P v) : Path (translate v s) (run s P) := by
  intro k
  rw [translate_run,← run_add,Nat.add_comm P k]
  have he := h k (Nat.zero_le _)
  refine ⟨?_,he.2.symm⟩
  change addPoint v (run s k).pos=_
  rw [he.1]
  apply Prod.ext <;> simp only [addPoint] <;> omega

theorem moves (h : HighwayFrom s 0 P v) (p : Point) :
    Used (run s P) (addPoint p v) ↔ Used s p :=
  ((used_path (translated h) _).symm).trans (used_shift _ _ _)

theorem suffix (h : HighwayFrom s t P v) (ht : t≤n) :
    HighwayFrom (run s n) 0 P v := by
  intro j _
  rw [← run_add,← run_add,← Nat.add_assoc]
  exact h (n+j) (by omega)

theorem Tight.next (h : Tight s R) (hh : HighwayFrom s 0 P v) :
    Tight (run s P) R := by
  intro p hp
  let q := subPoint p v
  have he : addPoint q v=p := by apply Prod.ext <;> simp [q,addPoint,subPoint]
  rw [← he] at hp ⊢
  have ha := h q ((moves hh q).mp hp)
  have hb : (run s P).pos=addPoint s.pos v := by
    simpa only [Nat.zero_add,run_zero,addPoint] using (hh 0 (Nat.zero_le _)).1
  rw [hb]
  simp only [Near,addPoint] at ha ⊢
  omega

end LangtonsAnt.Bilateral.Active

/-!
# Strict bracketing by departure sites before one whole period

The forward phase may already query p, so the lower shift may be
zero. The opposite bracket has a strictly positive shift: p+v, not
only p, lies on the integral segment between the two departures.
-/
namespace LangtonsAnt.Bilateral.Active
open Trim Debit Onset Onset.Cost

variable {s r : State} {p q v : Point} {i j n k t m P R : Nat}

def ray (p v : Point) (n : Nat) := addPoint p (offset v n)

theorem ray_zero (p v : Point) : ray p v 0=p := addPoint_zero _

theorem ray_next (p v : Point) (n : Nat) :
    ray p v (n+1)=addPoint (ray p v n) v :=
  (addPoint_assoc _ _ _).symm

structure Bracket (s : State) (P : Nat) (v p : Point) : Prop where
  earlier : ∃ i k, i<P ∧ ray (run s i).pos v k=p
  ahead : ∃ j l, j<P ∧ ray p v (l+1)=(run s j).pos

theorem lower_ray (h : HighwayFrom s 0 P v) (hp : 0<P) (hs : Scanned s p) :
    ∃ i k, i<P ∧ ray (run s i).pos v k=p := by
  obtain ⟨j,hj⟩ := hs
  refine ⟨j%P,j/P,Nat.mod_lt _ hp,?_⟩
  have he := (copies h (j%P) (Nat.zero_le _) (j/P)).1
  rw [Nat.mul_comm (j/P) P,Nat.mod_add_div] at he
  exact he.symm.trans hj

theorem rising (hv : v≠(0,0)) : ∃ f : Point → Int, ∀ p, f p<f (addPoint p v) := by
  by_cases e : v.1=0
  · have hn : v.2≠0 := fun h => hv (Prod.ext e h)
    by_cases h : v.2<0
    · exact ⟨fun p => -p.2,fun p => by simp only [addPoint];omega⟩
    · exact ⟨fun p => p.2,fun p => by simp only [addPoint];omega⟩
  · by_cases h : v.1<0
    · exact ⟨fun p => -p.1,fun p => by simp only [addPoint];omega⟩
    · exact ⟨fun p => p.1,fun p => by simp only [addPoint];omega⟩

theorem escape (hv : v≠(0,0)) (p : Point) (xs : List Point) :
    ∃ n, ray p v n ∉ xs := by
  obtain ⟨f,hf⟩ := rising hv
  have grow (n : Nat) : f p+n≤f (ray p v n) := by
    induction n with
    | zero => simp [ray_zero]
    | succ n ih => rw [ray_next];have := hf (ray p v n);omega
  have bound : ∃ c : Int, ∀ q ∈ xs, f q≤c := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons q l ih =>
      obtain ⟨b,hb⟩ := ih
      refine ⟨max b (f q),?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|he
      · omega
      · have := hb x he
        omega
  obtain ⟨c,hc⟩ := bound
  let n := (c-f p+1).toNat
  refine ⟨n,?_⟩
  intro hn
  have ha := grow n
  have hb := hc _ hn
  unfold n at ha hb
  omega

theorem upper_ray (h : HighwayFrom s 0 P v) (hp : 0<P) (hf : Supply s) (hu : Used s p) :
    ∃ j l, j<P ∧ ray p v (l+1)=(run s j).pos := by
  apply Classical.byContradiction
  intro hn
  have all (k : Nat) : Used s (ray p v k) := by
    induction k with
    | zero => rwa [ray_zero]
    | succ k ih =>
      have hx : Used (run s P) (ray p v (k+1)) := by
        rw [ray_next,moves h]
        exact ih
      have he : ray p v (k+1) ∉ visits s P := by
        intro hm
        obtain ⟨j,hj,ha⟩ := visit_iff.mp hm
        exact hn ⟨j,k,hj,ha.symm⟩
      obtain ⟨⟨j,hj⟩,hb⟩ := hx
      exact ⟨⟨P+j,by rwa [run_add]⟩,(unchanged he).symm.trans hb⟩
  obtain ⟨xs,hx⟩ := hf
  obtain ⟨k,hk⟩ := escape (h.drift_ne_zero hp) p xs
  exact hk ((hx.mem _).mpr (all k))

theorem bracket (h : HighwayFrom s 0 P v) (hp : 0<P) (hf : Supply s) (hu : Used s p) :
    Bracket s P v p :=
  ⟨lower_ray h hp hu.1,upper_ray h hp hf hu⟩

end LangtonsAnt.Bilateral.Active

/-!
# A two-sided bound from any directed step potential

A gauge has unit cost per move up to the change of a function of
the direction. The cost correction vanishes over the whole period.
Both halves of a phase can be charged to bound its projection.
-/
namespace LangtonsAnt.Bilateral.Active
open Trim Debit Onset Onset.Cost

variable {s r : State} {p q v : Point} {i j n k t m P R : Nat}

def Shift (f : Point → Int) (v : Point) (d : Int) :=
  ∀ p, f (addPoint p v)=f p+d

def Gauge (f : Point → Int) (g : Direction → Int) :=
  ∀ s : State,
    f (step s).pos-f s.pos≤1+g (step s).dir-g s.dir ∧
    f s.pos-f (step s).pos≤1+g (step s).dir-g s.dir

variable {f : Point → Int} {g : Direction → Int} {d l u : Int}

theorem Shift.rays (h : Shift f v d) (p : Point) (k : Nat) :
    (0≤d → f p≤f (ray p v k)) ∧ (d≤0 → f (ray p v k)≤f p) := by
  induction k with
  | zero => simp [ray_zero]
  | succ k ih => rw [ray_next,h];omega

theorem Bracket.band (h : Bracket s P v p) (hs : Shift f v d)
    (hb : ∀ i, i<P → l≤f (run s i).pos ∧ f (run s i).pos≤u) :
    l≤f p ∧ f p≤u ∧ l≤f (addPoint p v) ∧ f (addPoint p v)≤u := by
  obtain ⟨i,k,hi,he⟩ := h.earlier
  obtain ⟨j,m,hj,ha⟩ := h.ahead
  have x := hs.rays (run s i).pos k
  have y := hs.rays p m
  rw [he] at x
  have z := congrArg f ha
  rw [ray_next,hs] at z
  have h₀ := hb i hi
  have h₁ := hb j hj
  rw [hs p]
  omega

theorem Bracket.ceiling (h : Bracket s P v p) (hs : Shift f v d)
    (hb : ∀ i, i<P → f (run s i).pos≤u) :
    f p≤u ∧ f (addPoint p v)≤u := by
  obtain ⟨i,k,hi,he⟩ := h.earlier
  obtain ⟨j,m,hj,ha⟩ := h.ahead
  have x := hs.rays (run s i).pos k
  have y := hs.rays p m
  rw [he] at x
  have z := congrArg f ha
  rw [ray_next,hs] at z
  have h₀ := hb i hi
  have h₁ := hb j hj
  rw [hs p]
  omega

theorem Bracket.half_plane (h : Bracket s P v p) (a b c : Int)
    (hb : ∀ i, i<P → a*(run s i).pos.1+b*(run s i).pos.2≤c) :
    a*p.1+b*p.2≤c ∧ a*(p.1+v.1)+b*(p.2+v.2)≤c := by
  have hs : Shift (fun q => a*q.1+b*q.2) v (a*v.1+b*v.2) := by
    intro q
    simp only [addPoint,Int.mul_add]
    omega
  exact h.ceiling hs hb

theorem Gauge.run_bound (h : Gauge f g) (s : State) (n : Nat) :
    f (run s n).pos-f s.pos≤n+g (run s n).dir-g s.dir ∧
    f s.pos-f (run s n).pos≤n+g (run s n).dir-g s.dir := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx := h (run s n)
    rw [run_succ]
    omega

theorem Gauge.arcs (h : Gauge f g) (hh : HighwayFrom s 0 P v) (he : Shift f v d)
    (i : Nat) (hi : i<P) :
    2*f s.pos+d-P ≤ 2*f (run s i).pos ∧
    2*f (run s i).pos ≤ 2*f s.pos+d+P := by
  have hx := h.run_bound s i
  have hy := h.run_bound (run s i) (P-i)
  have he₁ : (run s P).pos=addPoint s.pos v ∧ (run s P).dir=s.dir := by
    simpa only [Nat.zero_add,run_zero,addPoint] using hh 0 (Nat.zero_le _)
  rw [← run_add,Nat.add_sub_of_le (Nat.le_of_lt hi),he₁.1,he₁.2,he] at hy
  omega

theorem Bracket.lens (h : Bracket s P v p) (hh : HighwayFrom s 0 P v)
    (hg : Gauge f g) (he : Shift f v d) :
    2*(f p-f s.pos).natAbs + d.natAbs ≤ P := by
  have hs : Shift (fun p => 2*f p) v (2*d) := by
    intro p
    simp only [he p]
    omega
  have hb := h.band hs (hg.arcs hh he)
  simp only [he p] at hb
  omega

end LangtonsAnt.Bilateral.Active

/-!
# Both coordinate clocks and both signed diagonal gauges
-/
namespace LangtonsAnt.Bilateral.Active
open Trim Debit Onset Onset.Cost

variable {s r : State} {p q v : Point} {i j n k t m P R : Nat}

def axis (b : Bool) (p : Point) : Int := if b then p.1 else p.2
def activeSide (b : Bool) (d : Direction) : Int := if d.horizontal=b then 1 else 0
def slope (b : Bool) (p : Point) : Int := if b then p.1+p.2 else p.1-p.2

theorem clock (b : Bool) : Gauge (fun p => 2*axis b p) (activeSide b) := by
  rintro ⟨B,p,d⟩
  cases d <;> cases he : B p <;> cases b <;>
    simp [axis,step,turn,move,he,activeSide,Direction.left,Direction.right,
      Direction.horizontal] <;> omega

theorem unity (b : Bool) : Gauge (slope b) (fun _ => 0) := by
  intro s
  change slope b (move s.pos (step s).dir)-slope b s.pos ≤ 1+0-0 ∧
    slope b s.pos-slope b (move s.pos (step s).dir) ≤ 1+0-0
  cases (step s).dir <;> cases b <;> simp [slope,move] <;> omega

theorem Bracket.coordinate (h : Bracket s P v p) (hh : HighwayFrom s 0 P v) (b : Bool) :
    4*(axis b p-axis b s.pos).natAbs + 2*(axis b v).natAbs ≤ P := by
  have hs : Shift (fun q => 2*axis b q) v (2*axis b v) := by
    intro q
    cases b <;> simp [axis,addPoint] <;> omega
  have hx := h.lens hh (clock b) hs
  omega

theorem Bracket.diagonal (h : Bracket s P v p) (hh : HighwayFrom s 0 P v) (b : Bool) :
    2*(slope b p-slope b s.pos).natAbs + (slope b v).natAbs ≤ P := by
  apply h.lens hh (unity b)
  intro q
  cases b <;> simp [slope,addPoint] <;> omega

def radius (P : Nat) (v : Point) :=
  (P-2*min v.1.natAbs v.2.natAbs)/4

theorem Bracket.center (h : Bracket s P v p) (hh : HighwayFrom s 0 P v) :
    Near s.pos p (radius P v) := by
  have x := h.coordinate hh true
  have y := h.coordinate hh false
  simp only [axis,Bool.false_eq_true,ite_true,ite_false] at x y
  unfold Near radius
  omega

theorem bounded (h : HighwayFrom s 0 P v) (hp : 0<P) (hf : Supply s) :
    Tight s (radius P v) :=
  fun _ hu => (bracket h hp hf hu).center h

theorem all_late (h : HighwayFrom s t P v) (hp : 0<P) (hf : Supply s)
    (ht : t≤n) : Tight (run s n) (radius P v) :=
  bounded (suffix h ht) hp (hf.later n)

theorem finite_late (h : HighwayFrom s t P v) (hp : 0<P) (hf : FiniteSupport s.board)
    (ht : t≤n) (hu : Scanned (run s n) p) (hb : (run s n).board p=true) :
    Bracket (run s n) P v p ∧ Near (run s n).pos p (P/4) := by
  have hh := suffix h ht
  have he := bracket hh hp ((Supply.of_finite hf).later n) (p:=p) ⟨hu,hb⟩
  have ha := he.center hh
  refine ⟨he,?_⟩
  unfold Near at ha ⊢
  unfold radius at ha
  omega

end LangtonsAnt.Bilateral.Active
