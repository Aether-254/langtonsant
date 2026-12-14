import ConeDepth

/-!
# Four-quadrant accounting

Each non-root site is strictly inside one quadrant or sits on two
bounding rays. The total score, counting interior sites twice and ray
sites once, is exactly twice the non-root mass.
-/

namespace LangtonsAnt.RangePower.Root.Cone
open Patch (Guard)
noncomputable section
open scoped Classical

def score (A : List Point) (p : Point) := 2*count A (strict p) + rays A p

def flipY (p : Point) : Point := (p.1,-p.2)

def pair (A : List Point) (p : Point) :=
  score A p + score (A.map reflect) (reflect p)

private def pulse (P : Prop) : Nat := if P then 1 else 0

private theorem on {P : Prop} (h : P) : pulse P = 1 := by simp [pulse,h]
private theorem off {P : Prop} (h : ¬P) : pulse P = 0 := by simp [pulse,h]

private def unit (p z : Point) :=
  2*pulse (strict p z) +
  pulse (ray true (push true p) z) +
  pulse (ray false (push false p) z)

private theorem unit_score (p z : Point) (A : List Point) :
    score (z::A) p = score A p + unit p z := by
  simp only [score,rays,cons,unit,pulse]
  omega

private theorem unit_total (p z : Point) :
    unit p z + unit (reflect p) (reflect z) + unit (flipY p) (flipY z) +
      unit (reflect (flipY p)) (reflect (flipY z)) +
      2*pulse (z=p) = 2 := by
  rcases Int.lt_trichotomy p.1 z.1 with hx | hx | hx <;>
    rcases Int.lt_trichotomy p.2 z.2 with hy | hy | hy <;>
    simp (disch:=omega) [unit,reflect,flipY,Prod.ext_iff,strict,ray,closed,push,on,off]

theorem mass (p : Point) (A : List Point) :
    pair A p + pair (A.map flipY) (flipY p) + 2*count A (fun z => z=p) = 2*A.length := by
  induction A with
  | nil => rfl
  | cons z xs ih =>
    simp only [pair,List.map_cons,unit_score,cons,List.length_cons] at ih ⊢
    have hh := unit_total p z
    unfold pulse at hh
    omega

variable {A : List Point} {p : Point} {s : State} {n K w : Nat}

theorem flipped (g : Guard s n A K) (p : Point) :
    ∃ t, Guard t n (A.map flipY) K ∧ visits t n (flipY p) = visits s n p := by
  refine ⟨swap (mirror (swap s)),?_,?_⟩
  · have h := g.transpose.reflect.transpose
    rw [List.map_map,List.map_map] at h
    exact h
  · rw [show flipY p = (p.1,-p.2) from rfl,swap_visits]
    have he := mirror_visits (swap s) n (p.2,p.1)
    rw [swap_visits] at he
    exact he

private theorem select_pair (g : Guard s n A K) (hp : p∈A) (he : pair A p≤w) :
    ∃ t B q, Guard t n B K ∧ q∈B ∧ B.length=A.length ∧
      visits t n q=visits s n p ∧ 2*score B q≤w := by
  by_cases h : 2*score A p≤w
  · exact ⟨s,A,p,g,hp,rfl,rfl,h⟩
  · unfold pair at he
    exact ⟨mirror s,A.map reflect,reflect p,g.reflect,List.mem_map.mpr ⟨_,hp,rfl⟩,
      List.length_map _,mirror_visits s n p,by omega⟩

theorem choose (g : Guard s n A K) (hp : p∈A) :
    ∃ t B q, Guard t n B K ∧ q∈B ∧ B.length=A.length ∧
      visits t n q=visits s n p ∧ 2*score B q≤A.length-1 := by
  have h := mass p A
  have := one hp
  by_cases he : pair A p ≤ A.length-1
  · exact select_pair g hp he
  · obtain ⟨t,ht,hv⟩ := flipped g p
    obtain ⟨u,B,q,gu,hq,hl,hu,hh⟩ := select_pair ht
      (show flipY p ∈ A.map flipY from List.mem_map.mpr ⟨_,hp,rfl⟩)
      (show pair (A.map flipY) (flipY p) ≤ A.length-1 by omega)
    exact ⟨u,B,q,gu,hq,hl.trans (List.length_map _),hu.trans hv,hh⟩

end
end LangtonsAnt.RangePower.Root.Cone
