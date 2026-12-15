import RippleLedger

/-!
# An explicit finite board for a proposed key

Place the predecessor of the normalized path at (0,-1). Its heading
can always be chosen so that either initial cell color gives the same
first move north. The eight translations below encode any two initial
signal bits and either key. No infinite board is submitted to the test.
-/
namespace LangtonsAnt.Ripple

def dock : Bool → Bool → Bool → Point
  | false, false, false => (3,1)
  | false, false, true  => (0,1)
  | false, true,  false => (2,0)
  | false, true,  true  => (1,0)
  | true,  false, false => (0,0)
  | true,  false, true  => (3,0)
  | true,  true,  false => (1,1)
  | true,  true,  true  => (2,1)

theorem dock_bits (b c k : Bool) :
    mark (addPoint (dock b c k) heel)=b ∧ mark (dock b c k)=c ∧
    (((dock b c k).1+(dock b c k).2)%2=1 ↔ k=true) := by
  cases b <;> cases c <;> cases k <;> decide

def gate (C : Board) : State :=
  ⟨C,heel,if C heel then .east else .west⟩

theorem gate_step (C : Board) :
    step (gate C)=⟨LangtonsAnt.flip C heel,(0,0),.north⟩ := by
  cases he : C heel <;> simp only [step,gate,he] <;> rfl

def seed (L : List Point) := gate (fun p => decide (p∈L))

def build (x : Nat → Bool) (k : Bool) (n : Nat) :=
  translate (dock (x 0) (x 1) k) (seed (invoice (guess x k) n))

def check (x : Nat → Bool) (k : Bool) (n : Nat) : Bool :=
  let w := guess x k
  let r := readColor (step (seed (invoice w n)))
  (List.range n).all fun i => r i == w i

theorem seed_light (L : List Point) : Light (seed L) L.length :=
  ⟨L,Nat.le_refl _,fun _ hp => of_decide_eq_true hp⟩

theorem build_light (x : Nat → Bool) (k : Bool) (n : Nat) :
    Light (build x k n) (bill (guess x k) n) := (seed_light _).shift _

theorem build_frame (x : Nat → Bool) (k : Bool) (n : Nat) :
    signal (build x k n) 0=x 0 ∧ signal (build x k n) 1=x 1 ∧ key (build x k n)=k := by
  let D := dock (x 0) (x 1) k
  let C := fun p => decide (p∈invoice (guess x k) n)
  have h : run (build x k n) 1 = translate D (step (gate C)) :=
    (translate_run D (gate C) 1)
  refine ⟨?_,?_,?_⟩
  · exact (dock_bits (x 0) (x 1) k).1
  · rw [signal,h,gate_step]
    simpa [translate,addPoint] using (dock_bits (x 0) (x 1) k).2.1
  · rw [←key_run _ 1,h,gate_step]
    cases e : x 0 <;> cases f : x 1 <;> cases k <;>
      simp [key,axisParity,translate,addPoint,weight,D,e,f,dock,Direction.horizontal] <;> decide

theorem check_iff (x : Nat → Bool) (k : Bool) (n : Nat) :
    check x k n=true ↔
    Same (readColor (step (seed (invoice (guess x k) n)))) (guess x k) n := by
  simp [check,List.all_eq_true,Same]

theorem passes {x : Nat → Bool} {k : Bool} {n : Nat} (h : check x k n=true) :
    Same (signal (build x k n)) x (n+2) := by
  obtain ⟨ha,hb,hk⟩ := build_frame x k n
  apply Same.recover (k:=k) ha hb
  have e := right_guess (build x k n)
  rw [hk] at e
  rw [e]
  let D := dock (x 0) (x 1) k
  let a := seed (invoice (guess x k) n)
  have hg : step (build x k n)=translate D (step a) := translate_run D a 1
  intro i hi
  simp only [canonical,normalize_readColor,hg,translate_readColor]
  exact (check_iff x k n).mp h i hi

end LangtonsAnt.Ripple
