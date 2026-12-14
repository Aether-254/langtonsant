import ShoreSquare
import ShoreForce
import CometBridge

/-! # In a common-lane row four marked labels have the same path parity -/
namespace LangtonsAnt.OddTransit.Comet
open TwoCellDiagonal Node
open Light (score)

def mark (side : Bool) (x : Node) : Bool :=
  high (false,true) x == side && x != zeta && x != eta

def fits (side : Bool) : Bool → List Node → Bool
  | _, [] => true
  | p, x::xs => (p || !mark side x) && fits side (!p) xs

def alternating (side : Bool) (xs : List Node) := fits side true xs || fits side false xs

namespace Scene
variable {P : Nat} {r : Nat → Bool} {t : Int}
variable (A : Scene P r t) (hd : wordDrift P r = (2,-2))

def Common (side : Bool) := ∃ L, ∀ i, mark side i=true → Light.lane P r (A.phase i) = L

private theorem aligned_eq (q : Ray.Roster P r t)
    (ha : q.align=false) (hd : wordDrift P r = (2,-2)) :
    Light.lane P r q.up = Light.lane P r q.down := by
  simp only [Ray.Roster.align,decide_eq_false_iff_not,Light.lane,Light.right,hd] at ha
  simp only [Light.lane,hd]
  omega

include hd

theorem common_lower (q : Ray.Roster P r t) (hq : A.lo=q.toCore)
    (ha : q.align=false) : A.Common false := by
  have h₁ := aligned_eq q ha hd
  have h₂ := Light.lane_prior_eq q.wu_pre
  have h₃ := Light.lane_prior_eq q.wd_pre
  refine ⟨Light.lane P r q.up,?_⟩
  intro x hx
  cases x <;> simp [mark,high] at hx <;> simp [phase,hq,←h₂,←h₃,h₁]

theorem common_upper (q : Ray.Roster P r (t+2)) (hq : A.hi=q.toCore)
    (ha : q.align=false) : A.Common true := by
  have h₁ := aligned_eq q ha hd
  have h₂ := Light.lane_prior_eq q.wu_pre
  have h₃ := Light.lane_prior_eq q.wd_pre
  refine ⟨Light.lane P r q.up,?_⟩
  intro x hx
  cases x <;> simp [mark,high] at hx <;> simp [phase,hq,←h₂,←h₃,h₁]

theorem parity_path {side : Bool} (hc : A.Common side) (xs : List Node)
    (ha : ∀ e ∈ arcs xs, A.link e.1 e.2) : alternating side xs = true := by
  obtain ⟨L,hL⟩ := hc
  let live (i : Node) := decide (Light.lane P r (A.phase i)=L)
  have step (i j : Node) (h : A.link i j) : live j = !(live i) := by
    have hn := A.toggle hd h
    have hb : L=0 ∨ L=1 := by
      cases side
      · rw [←hL U (by decide)]
        simp only [Light.lane,hd];omega
      · rw [←hL V (by decide)]
        simp only [Light.lane,hd];omega
    simp only [Light.lane,hd] at hn
    by_cases h : Light.lane P r (A.phase i)=L
    · have h' : Light.lane P r (A.phase j)≠L := by
        simp only [Light.lane,hd] at *;omega
      simp [live,h,h']
    · have h' : Light.lane P r (A.phase j)=L := by
        simp only [Light.lane,hd] at *;omega
      simp [live,h,h']
  have aux (i : Node) (ys : List Node)
      (hh : ∀ e ∈ arcs (i::ys), A.link e.1 e.2) : fits side (live i) (i::ys)=true := by
    induction ys generalizing i with
    | nil =>
      cases hm : mark side i
      · simp [fits,hm]
      · simp [fits,hm,live,hL i hm]
    | cons j js ih =>
      rw [fits,←step i j (hh (i,j) (by simp [arcs]))]
      have hu := ih j (fun e he => hh e (List.mem_cons_of_mem _ he))
      cases hm : mark side i
      · simp [hu]
      · simp [hu,live,hL i hm]
  cases xs with
  | nil => rfl
  | cons i ys =>
    have hh := aux i ys ha
    unfold alternating
    cases he : live i <;> rw [he] at hh <;> simp [hh]

end Scene
end LangtonsAnt.OddTransit.Comet
