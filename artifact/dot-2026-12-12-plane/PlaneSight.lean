import PlaneGate
import PlaneFrame

/-!
# A single list of witnessing observations, independent of the line

The eight tests are the two strict signs on each coordinate and
four closed quadrants with the origin omitted. A witness may serve
several tests.
-/
namespace LangtonsAnt.Pigment.Plane
open Dock
set_option maxHeartbeats 850000
variable {n c : Nat} {s : State} {ps : List Point} {ns : List Nat}

def events : List (Point → Bool) := [west,east,low,high,sw,nw,se,ne]

def Seen (s : State) (ns : List Nat) :=
  ∀ goal∈events, ∃ i∈ns, goal (v s i)=true

theorem gather {goals : List (Point → Bool)}
    (checks : ∀ goal∈goals, verified goal n c)
    (h : Covers s n ps) (l : ps.length≤c) :
    ∃ js : List Nat, js.length=goals.length ∧ (∀ i∈js, i≤n) ∧
      ∀ goal∈goals, ∃ i∈js, goal (v s i)=true := by
  induction goals with
  | nil => exact ⟨[],by simp⟩
  | cons g gs ih =>
    obtain ⟨k,a,b⟩ := crosses (goal:=g) (checks g (List.mem_cons_self ..)) h l
    obtain ⟨js,len,w,e⟩ := ih (fun f u => checks _ (List.mem_cons_of_mem _ u))
    refine ⟨k::js,by simp [len],?_,?_⟩
    · intro i p
      rcases List.mem_cons.mp p with rfl|z
      · exact a
      exact w _ z
    intro f p
    rcases List.mem_cons.mp p with rfl|z
    · exact ⟨k,List.mem_cons_self ..,b⟩
    obtain ⟨j,m,y⟩ := e _ z
    exact ⟨j,List.mem_cons_of_mem _ m,y⟩

def dot (d p : Point) := d.1*p.1+d.2*p.2

theorem strong {a b x y : Int} (p : 0<a) (q : 0<b) (z : strict x y=true) :
    a*x+b*y<0 := by
  rw [strict,decide_eq_true_eq] at z
  by_cases e : x<0
  · have u := Int.mul_neg_of_pos_of_neg p e
    have t := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt q) z.2.1
    omega
  have u := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt p) z.1
  have t := Int.mul_neg_of_pos_of_neg q (by omega : y<0)
  omega

theorem Seen.negative (e : Seen s ns) (a b : Int) (z : a≠0 ∨ b≠0) :
    ∃ i∈ns, a*(v s i).1+b*(v s i).2<0 := by
  by_cases x : a=0
  · subst a
    by_cases y : 0<b
    · obtain ⟨i,h,t⟩ := e low (by simp [events])
      rw [low,decide_eq_true_eq] at t
      exact ⟨i,h,by simpa using Int.mul_neg_of_pos_of_neg y t⟩
    obtain ⟨i,h,t⟩ := e high (by simp [events])
    rw [high,decide_eq_true_eq] at t
    exact ⟨i,h,by simpa using Int.mul_neg_of_neg_of_pos (by omega : b<0) t⟩
  by_cases y : b=0
  · subst b
    by_cases p : 0<a
    · obtain ⟨i,h,t⟩ := e west (by simp [events])
      rw [west,decide_eq_true_eq] at t
      exact ⟨i,h,by simpa using Int.mul_neg_of_pos_of_neg p t⟩
    obtain ⟨i,h,t⟩ := e east (by simp [events])
    rw [east,decide_eq_true_eq] at t
    exact ⟨i,h,by simpa using Int.mul_neg_of_neg_of_pos (by omega : a<0) t⟩
  by_cases p : 0<a
  · by_cases q : 0<b
    · obtain ⟨i,h,t⟩ := e sw (by simp [events])
      exact ⟨i,h,strong p q t⟩
    obtain ⟨i,h,t⟩ := e nw (by simp [events])
    unfold nw at t
    exact ⟨i,h,by simpa [Int.neg_mul,Int.mul_neg] using strong p (by omega : 0< -b) t⟩
  by_cases q : 0<b
  · obtain ⟨i,h,t⟩ := e se (by simp [events])
    unfold se at t
    exact ⟨i,h,by simpa [Int.neg_mul,Int.mul_neg] using strong (by omega : 0< -a) q t⟩
  obtain ⟨i,h,t⟩ := e ne (by simp [events])
  unfold ne at t
  exact ⟨i,h,by simpa [Int.neg_mul,Int.mul_neg] using strong (by omega : 0< -a) (by omega : 0< -b) t⟩

#print axioms gather
#print axioms strong
#print axioms Seen.negative
end LangtonsAnt.Pigment.Plane
