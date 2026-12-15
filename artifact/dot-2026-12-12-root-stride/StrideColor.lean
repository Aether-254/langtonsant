import StrideReplay
import StrideBlock

/-!
# Exact duration of covering one parity class

The block may contain any number of other queries. Its starting
phase is unrestricted. Finite lower examples delay the first
query in the selected class until time 3.
-/

namespace LangtonsAnt.RangePower.Root.Stride
open Phase
noncomputable section

def Marked (C : Hue) (A : List Point) (s : State) (n : Nat) :=
  ∀ i<n, hue (run s i).pos=C → (run s i).pos∈A

def test (A : List Point) : Nat → State → Bool
  | 0,_ => true
  | k+1,s => decide (hue s.pos=(true,true) → s.pos∈A) && test A k (step s)

def late (m : Nat) : State :=
  ⟨(sample ((-1,-2)::(0,-1)::(cells m).filter (fun p => p != (-1,-1)))).board,(-1,-2),.east⟩

def LateTrial := ∀ m, 0<m → m≤3 → test (line m) (20*m-1) (late m)=true

def offset (C : Hue) : Point := (if C.1 then 0 else 1, if C.2 then 0 else 1)

variable {s : State} {A : List Point} {m n : Nat} {C : Hue}

theorem offset_iff (C : Hue) (p : Point) :
    hue (addPoint (offset C) p)=C ↔ hue p=(true,true) := by
  obtain ⟨x,y⟩ := C
  cases x <;> cases y <;> simp [offset,hue,addPoint] <;> omega

theorem Marked.delay (h : Marked (true,true) A s n) (C : Hue) :
    Marked C (A.map (addPoint (offset C))) (translate (offset C) s) n := by
  intro i hi
  rw [translate_run]
  intro he
  exact List.mem_map.mpr ⟨_,h i hi ((offset_iff C _).mp he),rfl⟩

theorem Marked.crop (h : Marked C A s n) {k : Nat} (hk : k≤n) :
    Marked C A s k := fun i hi => h i (Nat.lt_of_lt_of_le hi hk)

theorem test_sound (h : test A n s=true) : Marked (true,true) A s n := by
  induction n generalizing s with
  | zero => intro i hi;omega
  | succ n ih =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at h
    intro i hi
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [Nat.add_comm,run_add]
      exact ih h.2 i (by omega)

theorem late_finite (m : Nat) : FiniteSupport (late m).board :=
  sample_finite _

theorem marked_upper (hc : scan 56 [] Profile.white=true)
    (hm : 0<m) (hu : m≤3) (hl : A.length≤m) (h : Marked C A s n) :
    n<20*m := by
  apply Nat.lt_of_not_ge
  intro hn
  obtain ⟨r,hr,he⟩ := hits C s
  have ht : Covers A (run s r) (5*m) := by
    intro i hi
    rw [←run_add]
    exact h _ (by omega) ((sample_phase s r i).trans he)
  exact Nat.lt_irrefl _ (limit hc hm hu hl ht)

theorem marked_of (hc : scan 56 [] Profile.white=true) (ht : LateTrial)
    (hm : 0<m) (hu : m≤3) (C : Hue) :
    (∃ s A, FiniteSupport s.board ∧ A.length≤m ∧ Marked C A s n) ↔ n<20*m := by
  constructor
  · rintro ⟨s,A,_,hl,h⟩
    exact marked_upper hc hm hu hl h
  · intro hn
    refine ⟨_,_,finiteSupport_translate (late_finite m) (offset C),?_,
      ((test_sound (ht m hm hu)).delay C).crop (by omega)⟩
    rw [List.length_map,line_size hm hu]
    exact Nat.le_refl _

end
end LangtonsAnt.RangePower.Root.Stride
