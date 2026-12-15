import RailWing
import RailClassify

/-!
# One cheap side at budget seven

The two strict sides of a pose cannot both have four discrepancies.
On a side with at most three, an exterior stripe uses two. A possible
third cannot be on it (parity), nor on another exterior stripe
(pairing). If it is farther out it is an isolated tip; otherwise
the two exterior discrepancies form an isolated wing.
-/
namespace LangtonsAnt.Hamming.Rails
open Ridge

def Inside (e : Bool) (p : Point) (c : Board) (u : State) (q : Point) :=
  u.board q≠c q ∧ signed e q.1 < signed e p.1

def Light (e : Bool) (p : Point) (c : Board) (u : State) :=
  ∀ xs : List Point, xs.Nodup → (∀ q∈xs, Inside e p c u q) → xs.length≤3

variable {k : Nat} {p : Point} {s u : State} {c : Board} {e : Bool}
  {F X : List Int} {x : Int}

theorem opposite (h : Ball c k u) (hk : k≤7) {xs : List Point} (hd : xs.Nodup)
    (hl : 4≤xs.length)
    (hs : ∀ q∈xs, u.board q≠c q ∧ signed e p.1 < signed e q.1) : Light e p c u := by
  obtain ⟨zs,hz,hc⟩ := h
  intro ys hy hi
  have hn : (xs++ys).Nodup := by
    refine List.nodup_append.mpr ⟨hd,hy,?_⟩
    intro a ha b hb he
    subst b
    exact Int.not_lt_of_ge (Int.le_of_lt (hi a hb).2) (hs a ha).2
  have hf : xs++ys ⊆ zs := by
    intro q hq
    rcases List.mem_append.mp hq with hm|hm
    · exact hc _ (hs q hm).1
    · exact hc _ (hi q hm).1
  have := hn.length_le_of_subset hf
  rw [List.length_append] at this
  omega

theorem light_side (p : Point) (h : Ball c k u) (hk : k≤7) :
    Light true p c u ∨ Light false p c u := by
  by_cases he : Light true p c u
  · exact Or.inl he
  · simp only [Light,Classical.not_forall] at he
    obtain ⟨xs,hd,hs,hl⟩ := he
    right
    apply opposite h hk hd (by omega)
    intro q hq
    have := hs q hq
    exact ⟨this.1,by simpa [signed] using this.2⟩

def NoTriple (F : List Int) (c : Board) (u : State) :=
  ∀ x : Int, x∉F → ∀ a b z : Int, a≠b → a≠z → b≠z →
    (∀ y, u.board (x,y)≠c (x,y) ↔ y=a ∨ y=b ∨ y=z) → False

theorem noTriple {i j : Nat} (hp : (run s i).pos=(run s j).pos)
    (hd : (run s i).dir=(run s j).dir)
    (hf : ∀ q : Point, q.1∉F → (run s j).board q=c q) :
    NoTriple F c (run s i) := by
  intro x hx a b z ha hz hb he
  obtain ⟨R,_,hr⟩ := segment s hp hd (by
    intro h
    subst j
    exact (he a).mpr (Or.inl rfl) (hf _ hx))
  apply no_triple R (x:=x) ha hz hb
  intro y
  rw [hr,hf _ hx,he]

structure Screen (p : Point) (F X : List Int) (c : Board) (u : State) : Prop where
  base : F ⊆ X
  head : p.1∈F
  separate : ∀ y∈F, ∀ z, z∉X → z+2≤y ∨ y+2≤z
  paired : Paired c F u
  triples : NoTriple F c u
  guard : ∀ e x a b, signed e x≤signed e p.1 → x∉X → Pair e c u x a b → b=a+1

namespace Screen

private theorem extras {a b : Int} (hl : Light e p c u)
    (hx : signed e x<signed e p.1) (hab : a<b)
    (ha : u.board (x,a)≠c (x,a)) (hb : u.board (x,b)≠c (x,b))
    {t z : Point} (ht : Inside e p c u t) (hz : Inside e p c u z)
    (ht₁ : t≠(x,a)) (ht₂ : t≠(x,b)) (hz₁ : z≠(x,a)) (hz₂ : z≠(x,b)) : t=z := by
  apply Classical.byContradiction
  intro hn
  have hd : [t,z,(x,a),(x,b)].Nodup := by
    simp [hn,ht₁,ht₂,hz₁,hz₂,Int.ne_of_lt hab]
  have h := hl _ hd (by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact ht
    · exact hz
    · exact ⟨ha,hx⟩
    · exact ⟨hb,hx⟩)
  exact (show ¬ 4≤3 by decide) h

theorem shape (h : Screen p F X c u) (hl : Light e p c u)
    (hx : signed e x<signed e p.1) (hf : x∉X) {a b : Int} (hab : a<b)
    (ha : u.board (x,a)≠c (x,a)) (hb : u.board (x,b)≠c (x,b)) :
    (∃ z, Tip e c u z) ∨ ∃ y, Wing e p F c u x y := by
  have ho : x∉F := fun m => hf (h.base m)
  have same (t : Point) (ht : u.board t≠c t) (hs : t.1=x) : t.2=a ∨ t.2=b := by
    rcases t with ⟨v,z⟩
    change v=x at hs
    subst v
    change z=a ∨ z=b
    apply Classical.byContradiction
    intro hn
    apply h.triples x ho a b z (by omega) (by omega) (by omega)
    intro y
    constructor
    · intro hy
      by_cases he : y=a ∨ y=b
      · exact he.imp id Or.inl
      have heq : (x,y)=(x,z) := extras hl hx hab ha hb ⟨hy,hx⟩ ⟨ht,hx⟩
        (by simp;omega) (by simp;omega) (by simp;omega) (by simp;omega)
      exact Or.inr (Or.inr (congrArg Prod.snd heq))
    · rintro (rfl|rfl|rfl)
      · exact ha
      · exact hb
      · exact ht
  have other (t : Point) (ht : u.board t≠c t) (hs : signed e t.1<signed e p.1)
      (hne : t.1≠x) : t.1∈F := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨z,hz,he,hd⟩ := h.paired t ht hn
    apply hz
    apply extras (t:=z) (z:=t) hl hx hab ha hb ⟨hd,by rwa [he]⟩ ⟨ht,hs⟩
    all_goals intro eq; have := congrArg Prod.fst eq;dsimp only at this;omega
  have hh : Gap e x p.1 := by
    have := h.separate _ h.head x hf
    cases e <;> simp [Gap,signed] at hx ⊢ <;> omega
  by_cases he : ∃ t, u.board t≠c t ∧ signed e t.1<signed e x
  · obtain ⟨t,ht,hs⟩ := he
    have hu := Int.lt_trans hs hx
    have hne : t.1≠x := fun he => by rw [he] at hs;omega
    have hg : Gap e t.1 x := by
      have := h.separate _ (other _ ht hu hne) x hf
      cases e <;> simp [Gap,signed] at hs ⊢ <;> omega
    refine Or.inl ⟨t,ht,?_⟩
    intro z hz
    by_cases hm : z.1=x
    · right;rw [hm];exact hg
    by_cases hz' : signed e z.1<signed e p.1
    · left
      apply extras hl hx hab ha hb ⟨hz,hz'⟩ ⟨ht,hu⟩
      all_goals intro eq; have := congrArg Prod.fst eq;dsimp only at this;omega
    · right;unfold Gap at *;omega
  · have hk : Pair e c u x a b := by
      refine ⟨hab,ha,hb,?_⟩
      intro t ht
      by_cases hm : t.1=x
      · exact Or.inl ⟨hm,same t ht hm⟩
      right
      by_cases hs : signed e t.1<signed e p.1
      · have := h.separate _ (other t ht hs hm) x hf
        have hv : ¬signed e t.1<signed e x := fun hlt => he ⟨t,ht,hlt⟩
        cases e <;> simp [Gap,signed] at hv ⊢ <;> omega
      · unfold Gap at *;omega
    have := h.guard e x a b (Int.le_of_lt hx) hf hk
    subst b
    exact Or.inr ⟨a,hx,ho,hk,other⟩

theorem reduce (h : Screen p F X c u) (hl : Light e p c u)
    {q : Point} (hd : u.board q≠c q) (hx : signed e q.1<signed e p.1) (hf : q.1∉X) :
    (∃ z, Tip e c u z) ∨ ∃ y, Wing e p F c u q.1 y := by
  obtain ⟨⟨x,y⟩,hne,he,hz⟩ := h.paired q hd (fun hm => hf (h.base hm))
  rcases q with ⟨l,r⟩
  change x=l at he
  subst x
  have hy : y≠r := fun h => hne (by rw [h])
  rcases Int.lt_or_gt_of_ne hy with h₁|h₁
  · exact h.shape hl hx hf h₁ hz hd
  · exact h.shape hl hx hf h₁ hd hz

end Screen
end LangtonsAnt.Hamming.Rails
