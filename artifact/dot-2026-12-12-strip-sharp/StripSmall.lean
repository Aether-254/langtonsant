import StripWitness

/-!
# Small rectangles

An exhaustive kernel-checked decision tree. A cell's color need only be
chosen on its first visit; every revisit follows the stored color.
-/

namespace LangtonsAnt.StripRow

namespace Small

abbrev partialBoard := Point → Option Bool

def paint (u : partialBoard) (p : Point) (b : Bool) : partialBoard :=
  fun q => if q=p then some b else u q

abbrev within (W H : Nat) (p : Point) : Prop :=
  0≤p.1 ∧ p.1<(W:Int) ∧ 0≤p.2 ∧ p.2<(H:Int)

def check (W H : Nat) : Nat → partialBoard → Point → Direction → Bool
  | 0,_,_,_ => false
  | n+1,u,p,d =>
    if within W H p then
      let go := fun b =>
        let d' := turn b d
        check W H n (paint u p (!b)) (move p d') d'
      match u p with
      | some b => go b
      | none => go false && go true
    else true

abbrev caseCheck (W H n : Nat) : Prop :=
  ∀ x : Fin W, ∀ y : Fin H,
    let go := check W H n (fun _ => none) (x.val,y.val)
    go .north=true ∧ go .east=true ∧ go .west=true ∧ go .south=true

def Agrees (u : partialBoard) (s : State) : Prop :=
  ∀ p b, u p=some b → s.board p=b

theorem Agrees.paint_step {u : partialBoard} {s : State} (ha : Agrees u s) :
    Agrees (paint u s.pos (!s.board s.pos)) (step s) := by
  intro p b hb
  by_cases h : p=s.pos
  · subst p
    simp [paint] at hb
    simp [step,hb]
  · simp [paint,h] at hb
    exact (flip_other _ h).trans (ha _ _ hb)

variable {W H n : Nat} {s : State}

theorem check_sound {u : partialBoard} (ha : Agrees u s)
    (hc : check W H n u s.pos s.dir = true)
    (ht : ∀ i, i<n → within W H (run s i).pos) : False := by
  induction n generalizing u s with
  | zero => contradiction
  | succ n ih =>
    have h₀ : within W H s.pos := ht 0 (by omega)
    rw [check,ite_eq_left h₀] at hc
    apply ih ha.paint_step
    · cases he : u s.pos with
      | some b =>
        have hb := ha _ _ he
        rw [he] at hc
        simp only [step,hb]
        exact hc
      | none =>
        rw [he,Bool.and_eq_true] at hc
        simp only [step]
        cases s.board s.pos
        · exact hc.1
        · exact hc.2
    · intro i hi
      have he := ht (1+i) (by omega)
      rw [run_add] at he
      exact he

theorem case_sound {X B : Int} (hc : caseCheck W H (n+1))
    (ht : ∀ i, i<n+1 → X ≤ (run s i).pos.1 ∧ (run s i).pos.1 < X+W ∧
      B ≤ (run s i).pos.2 ∧ (run s i).pos.2 < B+H) : False := by
  let t := translate (-X,-B) s
  have hw : ∀ i, i<n+1 → within W H (run t i).pos := by
    intro i hi
    have he := ht i hi
    unfold t
    rw [translate_run]
    simp only [within,translate,addPoint]
    omega
  have hp : within W H t.pos := hw 0 (by omega)
  unfold within at hp
  have h := hc ⟨t.pos.1.toNat,by omega⟩ ⟨t.pos.2.toNat,by omega⟩
  dsimp only at h
  rw [Int.toNat_of_nonneg hp.1,Int.toNat_of_nonneg hp.2.2.1] at h
  refine check_sound (u:=fun _ => none) (by intro _ _ he; contradiction) ?_ hw
  cases t.dir
  · exact h.1
  · exact h.2.1
  · exact h.2.2.2
  · exact h.2.2.1

theorem one : caseCheck 3 1 3 := by decide +kernel
theorem two : caseCheck 3 2 13 := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem three : caseCheck 3 3 18 := by decide +kernel

theorem case_limit {X B : Int} {m : Nat} (hc : caseCheck W H (n+1))
    (ht : ∀ i, i<m → X ≤ (run s i).pos.1 ∧ (run s i).pos.1 < X+W ∧
      B ≤ (run s i).pos.2 ∧ (run s i).pos.2 < B+H) : m≤n := by
  by_cases h : m≤n
  · exact h
  · exact False.elim (case_sound (s:=s) (X:=X) (B:=B) hc (fun i hi => ht i (by omega)))

open Witness

def shortSeed : State := seed
  ⟨fun (x,y) => decide (x+y=1), (0,0), .north⟩ 2 0

theorem short_check : Confined shortSeed 2 0 1 ∧ Confined shortSeed 12 0 2 := by
  decide +kernel

end Small

/-- Maximum number of consecutive visits in three columns and H rows. -/
def capacity3 (H : Nat) : Nat :=
  if H=0 then 0 else if H=1 then 2 else if H=2 then 12 else 10*H-12-H%2

open Small Witness

theorem rectangle_max {s : State} {X B : Int} {n H : Nat}
    (hb : Band X s n) (hr : ∀ i, i<n → B ≤ (run s i).pos.2 ∧ (run s i).pos.2 < B+H) :
    n ≤ capacity3 H := by
  have ht (i : Nat) (hi : i<n) : X-1 ≤ (run s i).pos.1 ∧ (run s i).pos.1 < X-1+((3:Nat):Int) ∧
      B ≤ (run s i).pos.2 ∧ (run s i).pos.2 < B+H := by
    have h := hb i hi
    exact ⟨h.1,by omega,hr i hi⟩
  by_cases h₀ : H=0
  · by_cases h : n=0
    · omega
    have := hr 0 (by omega)
    omega
  by_cases h₁ : H=1
  · subst H
    exact case_limit (n:=2) (s:=s) one ht
  by_cases h₂ : H=2
  · subst H
    exact case_limit (n:=12) (s:=s) two ht
  by_cases h₃ : H=3
  · subst H
    exact case_limit (n:=17) (s:=s) three ht
  have he := rectangle_parity hb (H:=H) (by omega) hr
  simp [capacity3,h₀,h₁,h₂]
  omega

private theorem at_origin (H : Nat) :
    ∃ s : State, FiniteSupport s.board ∧ Confined s (capacity3 H) 0 H := by
  have hf : FiniteSupport shortSeed.board := seed_support _ _ _
  by_cases h₀ : H=0
  · subst H
    exact ⟨shortSeed,hf,fun i => Fin.elim0 i⟩
  by_cases h₁ : H=1
  · subst H; exact ⟨shortSeed,hf,short_check.1⟩
  by_cases h₂ : H=2
  · subst H; exact ⟨shortSeed,hf,short_check.2⟩
  obtain ⟨hf',hc,_⟩ := extremal_spec H (by omega)
  simp [capacity3,h₀,h₁,h₂]
  exact ⟨_,hf',hc⟩

/-- Sharp, including degenerate heights and arbitrary integer translates.
The upper bound itself does not require finite support. -/
theorem rectangle_exact (X B : Int) (H n : Nat) :
    (∃ s : State, FiniteSupport s.board ∧ Band X s n ∧
      ∀ i, i<n → B ≤ (run s i).pos.2 ∧ (run s i).pos.2 < B+H) ↔ n ≤ capacity3 H := by
  constructor
  · rintro ⟨s,_,hb,hr⟩
    exact rectangle_max hb hr
  · intro hn
    obtain ⟨s,hf,hc⟩ := at_origin H
    refine ⟨translate (X-1,B) s,finiteSupport_translate hf _,?_,?_⟩
    · intro i hi
      have h : inside 0 H (run s i).pos := hc ⟨i,by omega⟩
      rw [translate_run]
      simp only [translate,addPoint]
      unfold inside at h
      omega
    · intro i hi
      have h : inside 0 H (run s i).pos := hc ⟨i,by omega⟩
      rw [translate_run]
      simp only [translate,addPoint]
      unfold inside at h
      omega

end LangtonsAnt.StripRow
