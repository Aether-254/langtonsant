import StripParity

/-!
# Extremal width-three traces

The first two (or three) rows launch the trajectory. Each further
pair of rows drives a twenty-step transfer with the same boundary
colors. No infinite initial coloring is needed.
-/

namespace LangtonsAnt.StripRow

namespace Witness

abbrev inside (B T : Int) (p : Point) : Prop := 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ B ≤ p.2 ∧ p.2 < T

abbrev Confined (s : State) (n : Nat) (B T : Int) : Prop :=
  ∀ i : Fin n, inside B T (run s i.val).pos

def aheadColor (x y : Int) : Bool := decide (x=1 ∨ x=0 ∧ y%2=1)

def tile : State :=
  ⟨fun (x,y) => if y<0 then decide (y = -2 ∨ x≠1) else aheadColor x y, (0,0), .north⟩

def evenSeed : State := ⟨fun (x,y) => decide (y=0 ∧ x=1), (0,0), .north⟩
def oddSeed : State := ⟨fun (x,y) => decide (x=0 ∧ y≠1 ∨ x=1 ∧ y≠0), (0,0), .east⟩

abbrev Ready (s : State) (Y : Int) : Prop :=
  s.pos=(0,Y) ∧ s.dir=.north ∧
  ∀ x : Fin 3, s.board (x.val,Y-2)=true ∧ s.board (x.val,Y-1)=decide (x.val≠1)

theorem tile_check : Confined tile 20 (-2) 2 ∧ Ready (run tile 20) 2 := by decide +kernel

theorem even_check : Confined evenSeed 8 0 2 ∧ Ready (run evenSeed 8) 2 := by decide +kernel

theorem odd_check : Confined oddSeed 17 0 3 ∧ Ready (run oddSeed 17) 3 := by decide +kernel

variable {s t : State} {B T Y : Int} {n k : Nat}

theorem splice (ht : Confined t n B T) (hr : Ready (run t n) T) (hw : B+2≤T)
    (hp : s.pos=t.pos) (hd : s.dir=t.dir)
    (hb : ∀ p, inside B T p → s.board p=t.board p) :
    Confined s n B T ∧ Ready (run s n) T ∧
    (∀ p : Point, T≤p.2 → (run s n).board p=s.board p) := by
  have track : ∀ i, i≤n →
      (run s i).pos=(run t i).pos ∧ (run s i).dir=(run t i).dir ∧
      (∀ p, inside B T p → (run s i).board p=(run t i).board p) ∧
      (∀ p : Point, T≤p.2 → (run s i).board p=s.board p) := by
    intro i hi
    induction i with
    | zero => exact ⟨hp,hd,hb,fun _ _ => rfl⟩
    | succ i ih =>
      obtain ⟨hp',hd',hb',hf⟩ := ih (by omega)
      have hc := ht ⟨i,hi⟩
      have he := hb' _ hc
      rw [run_succ,run_succ]
      simp only [step,hp',hd',he,true_and]
      constructor
      · intro p h
        simp only [LangtonsAnt.flip,hb' p h]
      · intro p hp
        rw [flip_other _ (show p ≠ (run t i).pos from by
          intro heq
          rw [heq] at hp
          exact (Int.not_le.mpr hc.2.2.2) hp)]
        exact hf p hp
  obtain ⟨hp',hd',hb',hf⟩ := track n (by omega)
  refine ⟨?_,⟨hp'.trans hr.1,hd'.trans hr.2.1,?_⟩,hf⟩
  · intro i
    rw [(track i (Nat.le_of_lt i.isLt)).1]
    exact ht i
  · intro x
    rw [hb' _ (by unfold inside; dsimp; omega),hb' _ (by unfold inside; dsimp; omega)]
    exact hr.2.2 x

def Ahead (s : State) (Y : Int) (k : Nat) : Prop :=
  ∀ p, inside Y (Y+2*(k:Int)) p → s.board p=aheadColor p.1 (p.2-Y)

theorem transit (hr : Ready s Y) (ha : Ahead s Y (k+1)) :
    Confined s 20 (Y-2) (Y+2) ∧ Ready (run s 20) (Y+2) ∧ Ahead (run s 20) (Y+2) k := by
  let t := translate (0,Y) tile
  have ht : Confined t 20 (Y-2) (Y+2) := by
    intro i
    have hi := tile_check.1 i
    unfold t
    rw [translate_run]
    simp only [translate,addPoint,inside,Int.zero_add] at hi ⊢
    omega
  have hur : Ready (run t 20) (Y+2) := by
    unfold t
    rw [translate_run]
    obtain ⟨hp,hd,hb⟩ := tile_check.2
    simp only [Ready,translate,addPoint,subPoint,hp,hd,Int.zero_add,Int.sub_zero,true_and]
    intro x
    rw [show Y+2-2-Y=2-2 by omega,show Y+2-1-Y=2-1 by omega]
    exact hb x
  have hbo : ∀ p, inside (Y-2) (Y+2) p → s.board p=t.board p := by
    rintro ⟨x,y⟩ h
    simp only [t,translate,subPoint,tile,Int.sub_zero]
    by_cases hy : y<Y
    · obtain ⟨h₀,h₁⟩ := hr.2.2 ⟨x.toNat,by unfold inside at h; dsimp at h; omega⟩
      simp only [Int.toNat_of_nonneg (show 0≤x from h.1)] at h₀ h₁
      have hxy : x.toNat≠1 ↔ x≠1 := by omega
      rw [ite_eq_left (show y-Y<0 by omega)]
      have hy' : y=Y-2 ∨ y=Y-1 := by unfold inside at h; dsimp at h; omega
      rcases hy' with h' | h'
      · subst y
        simp [h₀]
        omega
      · subst y
        simp [h₁,hxy]
        omega
    · rw [ite_eq_right (show ¬ y-Y<0 by omega)]
      exact ha _ (by unfold inside at *; dsimp at *; omega)
  obtain ⟨hs,hready,hf⟩ := splice ht hur (by omega)
    (hr.1.trans (show (0,Y)=t.pos by simp [t,translate,tile,addPoint])) hr.2.1 hbo
  refine ⟨hs,hready,?_⟩
  intro p h
  rw [hf p (by unfold inside at h; omega),ha _ (by unfold inside at h ⊢; omega)]
  unfold aheadColor
  rw [show (p.2-Y)%2=(p.2-(Y+2))%2 by omega]

theorem compose {m : Nat} {L U : Int}
    (ht : Confined s n B T) (hu : Confined (run s n) m L U)
    (hL : B≤L) (hU : T≤U) : Confined s (n+m) B U := by
  intro i
  by_cases h : i.val<n
  · have hi : inside B T (run s i).pos := ht ⟨i,h⟩
    exact ⟨hi.1,hi.2.1,hi.2.2.1,Int.lt_of_lt_of_le hi.2.2.2 hU⟩
  · have hi : inside L U (run (run s n) (i.val-n)).pos := hu ⟨i.val-n,by omega⟩
    rw [←run_add,show n+(i.val-n)=i.val by omega] at hi
    exact ⟨hi.1,hi.2.1,Int.le_trans hL hi.2.2.1,hi.2.2.2⟩

theorem iterate (hr : Ready s Y) (ha : Ahead s Y k) :
    Confined s (20*k) (Y-2) (Y+2*(k:Int)) ∧ Ready (run s (20*k)) (Y+2*(k:Int)) := by
  induction k generalizing s Y with
  | zero =>
    constructor
    · intro i; have hi := i.isLt; omega
    · simpa using hr
  | succ k ih =>
    obtain ⟨ht,hf,ha'⟩ := transit hr ha
    obtain ⟨hc,hd⟩ := ih hf ha'
    rw [show 20*(k+1) = 20+20*k by omega,run_add,
      show Y+2*((k+1:Nat):Int)=(Y+2)+2*(k:Int) by omega]
    exact ⟨compose ht hc (by omega) (by omega),hd⟩

def seed (t : State) (Y : Int) (k : Nat) : State :=
  { t with board := fun p =>
    if inside 0 (Y+2*(k:Int)) p then
      if p.2<Y then t.board p else aheadColor p.1 (p.2-Y)
    else false }

theorem seed_support (t : State) (Y : Int) (k : Nat) :
    FiniteSupport (seed t Y k).board := by
  refine ⟨(List.range (Y+2*(k:Int)).toNat).flatMap
    (fun j : Nat => [(0,(j:Int)),(1,(j:Int)),(2,(j:Int))]),?_⟩
  rintro ⟨x,y⟩ h
  have hi : inside 0 (Y+2*(k:Int)) (x,y) := by
    apply Classical.byContradiction
    intro hc
    simp [seed,hc] at h
  unfold inside at hi
  dsimp at hi
  apply List.mem_flatMap.mpr
  refine ⟨y.toNat,List.mem_range.mpr (by omega),?_⟩
  simp [Int.toNat_of_nonneg (show 0≤y by omega)]
  omega

theorem launch (ht : Confined t n 0 Y) (hr : Ready (run t n) Y) (hy : 2≤Y) (k : Nat) :
    Confined (seed t Y k) (n+20*k) 0 (Y+2*(k:Int)) ∧
    Ready (run (seed t Y k) (n+20*k)) (Y+2*(k:Int)) := by
  have hb : ∀ p, inside 0 Y p → (seed t Y k).board p=t.board p := by
    intro p h
    have hi : inside 0 (Y+2*(k:Int)) p := by unfold inside at h ⊢; omega
    simp only [seed,ite_eq_left hi,ite_eq_left h.2.2.2]
  obtain ⟨hs,hready,hf⟩ := splice (s:=seed t Y k) ht hr (by omega) rfl rfl hb
  have ha : Ahead (run (seed t Y k) n) Y k := by
    intro p h
    rw [hf _ h.2.2.1]
    have hi : inside 0 (Y+2*(k:Int)) p := by unfold inside at h ⊢; omega
    simp only [seed,ite_eq_left hi,ite_eq_right (Int.not_lt.mpr h.2.2.1)]
  obtain ⟨hc,hd⟩ := iterate hready ha
  rw [run_add]
  exact ⟨compose hs hc (by omega) (by omega),hd⟩

def extremal (H : Nat) : State :=
  if H%2=0 then seed evenSeed 2 ((H-2)/2)
  else seed oddSeed 3 ((H-3)/2)

theorem extremal_spec (H : Nat) (hH : 3≤H) :
    FiniteSupport (extremal H).board ∧
    Confined (extremal H) (10*H-12-H%2) 0 H ∧
    Ready (run (extremal H) (10*H-12-H%2)) H := by
  unfold extremal
  split
  · have he := launch even_check.1 even_check.2 (by decide) ((H-2)/2)
    rw [show (2:Int)+2*(((H-2)/2:Nat):Int)=(H:Int) by omega,
      show 8+20*((H-2)/2)=10*H-12-H%2 by omega] at he
    exact ⟨seed_support _ _ _,he⟩
  · have he := launch odd_check.1 odd_check.2 (by decide) ((H-3)/2)
    rw [show (3:Int)+2*(((H-3)/2:Nat):Int)=(H:Int) by omega,
      show 17+20*((H-3)/2)=10*H-12-H%2 by omega] at he
    exact ⟨seed_support _ _ _,he⟩

end Witness

open Witness

/-- A finite prepainted board attaining the residence bound. At the
first excluded time the ant crosses the upper edge going north. -/
theorem rectangle_extremal (H : Nat) (hH : 3≤H) :
    ∃ s : State, FiniteSupport s.board ∧ Band 1 s (10*H-12-H%2) ∧
      (∀ i, i<10*H-12-H%2 → 0 ≤ (run s i).pos.2 ∧ (run s i).pos.2 < (H:Int)) ∧
      (run s (10*H-12-H%2)).pos=(0,(H:Int)) ∧ (run s (10*H-12-H%2)).dir=.north := by
  obtain ⟨hf,hc,hp,hd,_⟩ := extremal_spec H hH
  refine ⟨extremal H,hf,?_,?_,hp,hd⟩
  · intro i hi
    have h := hc ⟨i,hi⟩
    exact ⟨h.1,h.2.1⟩
  · intro i hi
    exact (hc ⟨i,hi⟩).2.2

/-- Exact maximum number of consecutive positions in a 3×H rectangle,
including when the initial board must have finite support. -/
theorem rectangle_residence_iff {H n : Nat} (hH : 4≤H) :
    (∃ s : State, FiniteSupport s.board ∧ Band 1 s n ∧
      ∀ i, i<n → 0 ≤ (run s i).pos.2 ∧ (run s i).pos.2 < (H:Int)) ↔
    n ≤ 10*H-12-H%2 := by
  constructor
  · rintro ⟨s,_,hb,hr⟩
    have he := rectangle_parity (B:=0) hb hH (by simpa using hr)
    omega
  · intro hn
    obtain ⟨s,hf,hb,hr,_⟩ := rectangle_extremal H (by omega)
    exact ⟨s,hf,fun i hi => hb i (by omega),fun i hi => hr i (by omega)⟩

end LangtonsAnt.StripRow
