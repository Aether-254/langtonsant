import ShuttleFive
import StripFiveInk
import LoomBand

/-!
# Square-root initial budgets for prescribed launches

A launch here means a genuinely least positive translating pose
onset with a standard future. Only the prefix through that onset,
including both endpoints, is confined to the initial column budget.
Nothing restricts the subsequent highway to the same columns.

The upper bounds on residence are the established StripFour,
StripFive and Loom theorems. The converse uses an explicit shuttle
that itself launches a standard highway, not just an arbitrary long
finite trajectory.
-/
namespace LangtonsAnt.Shuttle.Scale

structure Launch (w : Nat) (X : Int) (r : FiniteState) (T : Nat) : Prop where
  ink : r.black.Nodup
  start : ∀ p ∈ r.black, X≤p.1 ∧ p.1<X+w
  cols : ∀ i, i≤T → X≤(run r.toState i).pos.1 ∧ (run r.toState i).pos.1<X+w
  period : ∃ Q v, 0<Q ∧ HighwayFrom r.toState T Q v
  first : ∀ j q, 0<q → ∀ v, HighwayFrom r.toState j q v → T≤j
  standard : ∃ U v, StandardHighwayFrom r.toState U v

structure Rows (r : FiniteState) (T : Nat) (B : Int) (H : Nat) : Prop where
  positive : 0<H
  start : ∀ p ∈ r.black, B≤p.2 ∧ p.2<B+H
  rows : ∀ i, i≤T → B≤(run r.toState i).pos.2 ∧ (run r.toState i).pos.2<B+H

variable {w T H n : Nat} {X B : Int} {r : FiniteState}

theorem four_ink (hl : Launch w X r T) (hw : w≤4) :
    T ≤ 30*r.black.length+25 := by
  have hb : ∀ i, i<T+1 → X≤(run r.toState i).pos.1 ∧ (run r.toState i).pos.1≤X+3 := by
    intro i hi
    have := hl.cols i (by omega)
    omega
  have hh := StripFour.initial_black_budget (cells:=r.black) hb
    (fun _ _ h => of_decide_eq_true h)
  omega

theorem four_rows (hl : Launch w X r T) (hr : Rows r T B H) (hw : w≤4) :
    T ≤ 42*(H-1)+1 := by
  have hp := hr.positive
  have hb : Loom.Strip X r.toState T := by
    intro i hi
    have := hl.cols i hi
    unfold Loom.Within
    omega
  have hh := Loom.band (A:=B) (m:=H-1) hb (by
    intro i hi
    have := hr.rows i hi
    omega)
  omega

theorem five_ink (hl : Launch w X r T) (hw : w≤5) :
    T ≤ 96*(r.black.length*r.black.length)+448*r.black.length+513 := by
  have hb : ∀ i, i<T+1 → X≤(run r.toState i).pos.1 ∧ (run r.toState i).pos.1≤X+4 := by
    intro i hi
    have := hl.cols i (by omega)
    omega
  have hh := StripFive.initial_row_budget (rows:=r.black.map Prod.snd) hb (by
    intro i _ h _
    exact List.mem_map.mpr ⟨(run r.toState i).pos,of_decide_eq_true h,rfl⟩)
  rw [List.length_map,StripFive.budget] at hh
  omega

theorem five_rows (hl : Launch w X r T) (hr : Rows r T B H) (hw : w≤5) :
    T+3 ≤ 24*(H*H/4)+4*H := by
  have hb : ∀ i, i<T+1 → X≤(run r.toState i).pos.1 ∧ (run r.toState i).pos.1≤X+4 := by
    intro i hi
    have := hl.cols i (by omega)
    omega
  exact StripFive.rectangle (B:=B) hr.positive hb (fun i hi => hr.rows i (by omega))

/-- A vertical restriction only on the *initial* ink; not on the head. -/
def SeedRows (r : FiniteState) (B : Int) (H : Nat) :=
  ∀ p ∈ r.black, B≤p.2 ∧ p.2<B+H

def levels (B : Int) (H : Nat) := (List.range H).map fun (i : Nat) => B+(i:Int)

theorem covered (hs : SeedRows r B H) {p : Point} (h : r.toState.board p=true) :
    p.2 ∈ levels B H := by
  have hh := hs p (of_decide_eq_true h)
  exact List.mem_map.mpr ⟨(p.2-B).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem four_seed (hl : Launch w X r T) (hs : SeedRows r B H) (hw : w≤4) :
    T≤120*H+25 := by
  let grid := (levels B H).flatMap fun y => [(X,y),(X+1,y),(X+2,y),(X+3,y)]
  have hlen : ∀ l : List Int,
      (l.flatMap fun y => [(X,y),(X+1,y),(X+2,y),(X+3,y)]).length=4*l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp <;> omega
  have hb : ∀ i, i<T+1 → X≤(run r.toState i).pos.1 ∧ (run r.toState i).pos.1≤X+3 := by
    intro i hi
    have := hl.cols i (by omega)
    omega
  have hh := StripFour.initial_black_budget (cells:=grid) hb (by
    intro i hi h
    have hx := hb i (by omega)
    apply List.mem_flatMap.mpr
    refine ⟨(run r.toState i).pos.2,covered hs h,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    generalize (run r.toState i).pos=p at hx ⊢
    rcases p with ⟨a,b⟩
    simp only [Prod.mk.injEq,and_true]
    omega)
  unfold grid at hh
  rw [hlen,levels,List.length_map,List.length_range] at hh
  omega

theorem five_seed (hl : Launch w X r T) (hs : SeedRows r B H) (hw : w≤5) :
    T≤96*(H*H)+448*H+513 := by
  have hb : ∀ i, i<T+1 → X≤(run r.toState i).pos.1 ∧ (run r.toState i).pos.1≤X+4 := by
    intro i hi
    have := hl.cols i (by omega)
    omega
  have hh := StripFive.initial_row_budget (rows:=levels B H) hb (fun _ _ h _ => covered hs h)
  rw [levels,List.length_map,List.length_range,StripFive.budget] at hh
  omega

theorem tight_launch (hw : 5≤w) (hn : r.black.Nodup)
    (hp : Paired r.toState T (T+25))
    (hc : ∀ i, i≤T → Tight n (run r.toState i)) :
    Launch w 0 r T ∧ Rows r T (-(2*(n:Int)+11)) (4*n+16) ∧ r.black.length≤10*n+42 := by
  have hs : Tight n r.toState := hc 0 (Nat.zero_le _)
  obtain ⟨_,l,hl,_,hm,he,hi⟩ := hs
  have hm' : ∀ p, p ∈ l ↔ p ∈ r.black := by
    intro p
    exact (he p).trans decide_eq_true_iff
  have hb : ∀ p ∈ r.black, inFive n p := fun p h => hi p ((hm' p).mpr h)
  have hh : ∀ i, i≤T → withinHead n (run r.toState i).pos := fun i h => (hc i h).1
  have hlen := ((List.perm_ext_iff_of_nodup hl hn).mpr hm').length_eq
  obtain ⟨h₁,h₂,h₃,_⟩ := hp
  refine ⟨⟨hn,?_,?_,⟨104,(-2,-2),by decide,h₁⟩,h₂,⟨T+25,(-2,-2),h₃⟩⟩,
    ⟨by omega,?_,?_⟩,by omega⟩
  · intro p h
    have hx := hb p h
    unfold inFive at hx
    omega
  · intro i h
    have hx := hh i h
    unfold withinHead at hx
    omega
  · intro p h
    have hx := hb p h
    unfold inFive at hx
    omega
  · intro i h
    have hx := hh i h
    unfold withinHead at hx
    omega

/-- Existence for each N, with explicit bounds on *both* input sizes.
Compare with five_ink and five_rows: neither scale can be o(√N). -/
theorem every_budget (N : Nat) :
    ∃ (r : FiniteState) (B : Int) (H : Nat), Launch 5 0 r N ∧ Rows r N B H ∧
      (H-5)*(H-5) ≤ 2*N+141 ∧
      (2*r.black.length-29)*(2*r.black.length-29) ≤ 25*(2*N+141) := by
  obtain ⟨n,d,_,_,hh,hn,_,hp,hc⟩ := every_delay_five N
  let r := (thin n).run d
  obtain ⟨hl,hr,hm⟩ := tight_launch (r:=r) (w:=5) (by decide) hn hp hc
  refine ⟨r,_,_,hl,hr,?_,?_⟩
  · rw [show 4*n+16-5=4*n+11 by omega]
    exact hh
  · have he : 2*r.black.length-29 ≤ 5*(4*n+11) := by omega
    apply Nat.le_trans (Nat.mul_le_mul he he)
    rw [show 5*(4*n+11)*(5*(4*n+11))=25*((4*n+11)*(4*n+11)) by
      change _=(5*5)*((4*n+11)*(4*n+11))
      ac_rfl]
    exact Nat.mul_le_mul_left 25 hh

theorem beyond (C D : Nat) :
    ∃ n, (C*(10*n+42)+D<physicalStart n) ∧ (C*(4*n+16)+D<physicalStart n) := by
  let n := 2*(C+D+1)
  have h₁ : 10*C≤8*n := by unfold n;omega
  have h₂ : 42*C+D≤60*n := by unfold n;omega
  have hh := Nat.mul_le_mul_right n h₁
  have hm : C*(10*n+42)+D<physicalStart n := by
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm C 10,Nat.mul_comm C 42]
    unfold physicalStart
    omega
  exact ⟨n,hm,Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.mul_le_mul_left C (by omega : 4*n+16≤10*n+42)) D) hm⟩

theorem example_launch (n : Nat) (hw : 5≤w) :
    Launch w 0 (thin n) (physicalStart n) ∧
    Rows (thin n) (physicalStart n) (-(2*(n:Int)+11)) (4*n+16) ∧
    (thin n).black.length≤10*n+42 := by
  have hp := thin_pair n
  rw [(clocks n).2.2] at hp
  exact tight_launch hw (thin_nodup n) hp (thin_control n)

/-- No vertical restriction in the initial-mass version. -/
theorem ink_threshold (w : Nat) :
    (∃ C D : Nat, ∀ X r T, Launch w X r T → T≤C*r.black.length+D) ↔ w≤4 := by
  constructor
  · rintro ⟨C,D,h⟩
    apply Nat.le_of_not_gt
    intro hw
    obtain ⟨n,h₁,_⟩ := beyond C D
    obtain ⟨hl,_,hm⟩ := example_launch (w:=w) n (by omega)
    have hh := h _ _ _ hl
    have := Nat.mul_le_mul_left C hm
    omega
  · exact fun hw => ⟨30,25,fun _ _ _ hl => four_ink hl hw⟩

theorem height_threshold (w : Nat) :
    (∃ C D : Nat, ∀ X r T B H, Launch w X r T → Rows r T B H → T≤C*H+D) ↔ w≤4 := by
  constructor
  · rintro ⟨C,D,h⟩
    apply Nat.le_of_not_gt
    intro hw
    obtain ⟨n,_,h₂⟩ := beyond C D
    obtain ⟨hl,hr,_⟩ := example_launch (w:=w) n (by omega)
    exact (Nat.not_le_of_lt h₂) (h _ _ _ _ _ hl hr)
  · intro hw
    refine ⟨42,1,?_⟩
    intro _ _ _ _ _ hl hr
    have := four_rows hl hr hw
    omega

theorem initial_height_threshold (w : Nat) :
    (∃ C D : Nat, ∀ X r T B H, Launch w X r T → SeedRows r B H → T≤C*H+D) ↔ w≤4 := by
  constructor
  · rintro ⟨C,D,h⟩
    apply Nat.le_of_not_gt
    intro hw
    obtain ⟨n,_,h₂⟩ := beyond C D
    obtain ⟨hl,hr,_⟩ := example_launch (w:=w) n (by omega)
    exact (Nat.not_le_of_lt h₂) (h _ _ _ (-(2*(n:Int)+11)) (4*n+16) hl hr.start)
  · exact fun hw => ⟨120,25,fun _ _ _ _ _ hl hs => four_seed hl hs hw⟩

end LangtonsAnt.Shuttle.Scale
