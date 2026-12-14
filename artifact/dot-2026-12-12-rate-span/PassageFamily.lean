import PassageOpposite

/-!
# A balance sheet for any chosen family of attained cuts
-/
namespace LangtonsAnt.FinitePassage.Span
open Catalogue

private def depth (s : State) (N k : Nat) (xs : List Int) : List Int :=
  xs.filter (fun X => decide ((stack X s N).length=k))

private def shallow (s : State) (N k : Nat) (xs : List Int) : List Int :=
  xs.filter (fun X => decide ((stack X s N).length≤k))

private theorem depth_mem {s : State} {N k : Nat} {xs : List Int} {X : Int}
    (h : X∈depth s N k xs) : X∈xs ∧ (stack X s N).length=k :=
  ⟨(List.mem_filter.mp h).1,of_decide_eq_true (List.mem_filter.mp h).2⟩

private theorem early {s : State} {N : Nat} {xs : List Int}
    (h : ∀ X∈xs, stack X s N ≠ []) :
    2*xs.length ≤ total s N xs + (depth s N 1 xs).length ∧
    3*xs.length ≤ total s N xs + 2*(depth s N 1 xs).length + (depth s N 2 xs).length ∧
    4*xs.length ≤ total s N xs + 2*(depth s N 1 xs).length + (depth s N 2 xs).length +
      (shallow s N 3 xs).length := by
  induction xs with
  | nil => simp [depth,shallow]
  | cons X xs ih =>
    obtain ⟨h1,h2,h3⟩ := ih (fun Y hY => h Y (List.mem_cons_of_mem X hY))
    have hp := List.length_pos_iff.mpr (h X (by simp))
    simp only [depth,shallow,total,List.filter_cons,decide_eq_true_eq,List.length_cons,
      List.map_cons,List.sum_cons] at h1 h2 h3 ⊢
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

private theorem late (s : State) (N k : Nat) (xs : List Int) :
    (k+1)*xs.length ≤ total s N xs + (k+1)*(shallow s N k xs).length := by
  induction xs with
  | nil => simp [shallow]
  | cons X xs ih =>
    simp only [shallow,total,List.filter_cons,decide_eq_true_eq,List.length_cons,
      List.map_cons,List.sum_cons,Nat.mul_succ] at ih ⊢
    split <;> (try rw [List.length_cons,Nat.mul_succ]) <;> omega

/-- D cuts, E total entries, observation horizon N. -/
structure Family (N D E : Nat) : Prop where
  singles : 2*D ≤ E+1
  pairs : ∃ r, r*r≤N ∧ 3*D ≤ E+2+r ∧
    ∀ C : Nat, 3≤C → ∃ u v, C*C*u≤3*N ∧ v≤3*capacity C 2 ∧ 4*D≤E+2+r+u+v
  deep : ∀ k C : Nat, k≤C → ∃ u v, C*C*u≤k*N ∧ v≤k*capacity C (k-1) ∧
    (k+1)*D≤E+(k+1)*(u+v)

/-- The ledger is valid even when different cuts were attained at
different times and no chosen cut is still active at the horizon. -/
theorem family {s : State} {A : Int} {N : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A≤p.1 → s.board p=false)
    (hd : DistinctThrough s A N) {xs : List Int} (hn : xs.Nodup)
    (hx : ∀ X∈xs, A≤X ∧ ∃ t≤N, X≤(run s t).pos.1) :
    Family N xs.length (total s N xs) := by
  have slots {k C : Nat} (hc : k≤C) :
      ∃ u v, C*C*u≤k*N ∧ v≤k*capacity C (k-1) ∧ (shallow s N k xs).length=u+v := by
    refine short_accounts h₀ hw hd (Nat.le_refl N) hc (List.filter_sublist.nodup hn) ?_
    intro X h
    obtain ⟨hm,he⟩ := List.mem_filter.mp h
    exact ⟨(hx X hm).1,(hx X hm).2,of_decide_eq_true he⟩
  have h1 : (depth s N 1 xs).length≤1 := by
    refine slot_bound h₀ hw hd (Nat.le_refl N) (F := [[0]]) (by simp)
      (List.filter_sublist.nodup hn) ?_
    intro X hX
    obtain ⟨hm,he⟩ := depth_mem hX
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp he
    exact ⟨(hx X hm).1,by simp [shape,ha,normalized]⟩
  let r := (depth s N 2 xs).length
  have h2 : r*r≤N := by
    by_cases hp : r=0
    · simp [hp]
    have ht := twin_quadratic h₀ hw hd (Nat.le_refl N) (xs := depth s N 2 xs)
      (List.filter_sublist.nodup hn) (show 0<r by omega)
      (fun X hm => ⟨(hx X (depth_mem hm).1).1,(depth_mem hm).2⟩)
    change r*r+4 ≤ N+r%2 at ht
    omega
  obtain ⟨he,hf,hg⟩ := early (s := s) (N := N) (xs := xs) (by
    intro X h
    obtain ⟨ha,hr⟩ := hx X h
    exact reached_occupied (Int.lt_of_lt_of_le h₀ ha) hr)
  refine ⟨by omega,⟨r,h2,by omega,?_⟩,?_⟩
  · intro C hc
    obtain ⟨u,v,hu,hv,hl⟩ := slots hc
    exact ⟨u,v,hu,hv,by omega⟩
  · intro k C hc
    obtain ⟨u,v,hu,hv,hl⟩ := slots hc
    have ht := late s N k xs
    rw [hl] at ht
    exact ⟨u,v,hu,hv,ht⟩

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.family
