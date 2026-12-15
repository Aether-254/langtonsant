import BookUpper

/-!
# Finite witnesses by direct replay

Each witness is just a list of initially black cells. Count the
visited sites independently of the adaptive tape, by adding each
queried position to an initially empty list unless already present.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook
open Picket.Time (Covers seen_cover)
open Mouth.Pocket.Ten (trace rangeSize)

def collect : Nat → State → List Point → List Point
  | 0,_,A => A
  | n+1,s,A => collect n (step s) (if s.pos∈A then A else s.pos::A)

def test (m M n : Nat) (F : List Point) :=
  decide (F.length≤M ∧ (collect n (sample F) []).length≤m)

def Trials := ∀ p : Fin 19, ∀ q : Fin 8, ∃ F,
  test p.val q.val (chart p.val q.val) F=true

def InkAtMost (s : State) (M : Nat) :=
  ∃ F : List Point, F.length≤M ∧ ∀ p, s.board p=true → p∈F

variable {s : State} {A F : List Point} {m M n k : Nat}

theorem collect_spec (s : State) (n : Nat) (A : List Point) :
    A⊆collect n s A ∧ Covers s n (collect n s A) := by
  induction n generalizing s A with
  | zero => exact ⟨fun _ h => h,by intro i hi;omega⟩
  | succ n ih =>
    let B := if s.pos∈A then A else s.pos::A
    obtain ⟨hs,he⟩ := ih (step s) B
    refine ⟨fun p hp => hs ?_,?_⟩
    · unfold B
      split
      · exact hp
      · exact List.mem_cons_of_mem _ hp
    · intro i hi
      cases i with
      | zero =>
        apply hs
        change s.pos∈B
        unfold B
        split
        · assumption
        · exact List.mem_cons_self
      | succ i =>
        rw [trace,Nat.add_comm i 1,run_add]
        exact he i (by omega)

theorem test_sound (ht : test m M n F=true) (hk : k≤n) :
    InkAtMost (sample F) M ∧ rangeSize (sample F) k≤m := by
  rw [test,decide_eq_true_eq] at ht
  refine ⟨⟨F,ht.1,fun _ h => of_decide_eq_true h⟩,?_⟩
  apply Nat.le_trans _ ht.2
  apply RangePower.cover (t:=0)
  intro i hi
  rw [Nat.zero_add]
  exact (collect_spec _ _ _).2 _ (Nat.lt_of_lt_of_le hi hk)

theorem InkAtMost.finite (h : InkAtMost s M) : FiniteSupport s.board := by
  obtain ⟨F,_,hF⟩ := h
  exact ⟨F,hF⟩

theorem lower (ht : Trials) (hm : m≤18) (hn : n≤chart m M) :
    ∃ s, Canonical s ∧ InkAtMost s M ∧ rangeSize s n≤m := by
  obtain ⟨F,hF⟩ := ht ⟨m,by omega⟩ ⟨min M 7,by omega⟩
  rw [clipped m M] at hn
  obtain ⟨⟨G,hG,he⟩,hl⟩ := test_sound hF hn
  exact ⟨sample F,sample_canonical _,⟨G,Nat.le_trans hG (Nat.min_le_left _ _),he⟩,hl⟩

theorem upper_ink (hc : Verified) (hm : m≤18)
    (hi : InkAtMost s M) (ha : rangeSize s n ≤ m) :
    n≤chart m M := by
  obtain ⟨F,hl,he⟩ := hi
  exact upper hc hm ha hl (b:=true) (fun p _ => he p) (seen_cover s n)

end LangtonsAnt.RangePower.Root.TraceBook
