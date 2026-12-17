import SignSkipLead

/-!
# Startup cost for waits crossing the stable cut

There are only finitely many query indices before c. For each of their
sites seen again at or after c, reserve one such visit by a deadline B.
This is a first-use bound, not a bound on the site's last visit.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip

open Bilateral Bilateral.Active Price Pace

variable {s : State} {P T U W A R B a b c i j k m n t K : Nat} {xs : List Nat}
  {ys zs : List (Nat × Nat)} {y : Nat × Nat}

structure Start (s : State) (c B : Nat) : Prop where
  bound : c≤B
  returns : ∀ i, i<c → (∃ j, c≤j ∧ site s j=site s i) →
    ∃ j, c≤j ∧ j≤B ∧ site s j=site s i

theorem start (s : State) (c : Nat) : ∃ B, Start s c B := by
  let hit := fun i j => c≤j ∧ site s j=site s i
  have he (n : Nat) : ∃ B, c≤B ∧ ∀ i, i<n → (∃ j, hit i j) → ∃ j, j≤B ∧ hit i j := by
    induction n with
    | zero => exact ⟨c,Nat.le_refl _,by intro i hi;omega⟩
    | succ n ih =>
      obtain ⟨B,hb,hr⟩ := ih
      by_cases hx : ∃ j, hit n j
      · obtain ⟨j,hj⟩ := hx
        refine ⟨max B j,by omega,?_⟩
        intro i hi hm
        by_cases hv : i=n
        · subst i;exact ⟨j,by omega,hj⟩
        obtain ⟨k,hk,hu⟩ := hr i (by omega) hm
        exact ⟨k,by omega,hu⟩
      refine ⟨B,hb,?_⟩
      intro i hi hm
      by_cases hv : i=n
      · subst i;exact (hx hm).elim
      exact hr i (by omega) hm
  obtain ⟨B,hb,hh⟩ := he c
  refine ⟨B,hb,?_⟩
  intro i hi hx
  obtain ⟨j,hj,hv,hm⟩ := hh i hi hx
  exact ⟨j,hv,hj,hm⟩

theorem waiting (h : Ready s P U W R A c) (hu : Start s c B)
    (b : Nat) (hi : i≤t) (he : site s i=site s t) :
    ∃ ys, Pack s P R A b i t ys ∧
      t-max b i≤min t B-max b i+pay b ys+W*(ys.length+1) := by
  by_cases ht : t≤B
  · exact ⟨[],skip_nil hi,by omega⟩
  by_cases hc : c≤i
  · obtain ⟨ys,hy,hp⟩ := h.cover b hc hi he
    exact ⟨ys,hy,by omega⟩
  have hb := hu.bound
  obtain ⟨j,hj,hk,hq⟩ := hu.returns i (by omega) ⟨t,by omega,he.symm⟩
  obtain ⟨ys,hy,hp⟩ := h.cover b hj (by omega : j≤t) (hq.trans he)
  exact ⟨ys,hy.widen (by omega) (Nat.le_refl _),by omega⟩

theorem avoid_cons (h : Pack s P R A b a i ys) (g : Pack s P R A b (i+1) t zs)
    (hx : Trace s (i+1) t xs) (hh : Avoids xs zs) :
    Avoids (i::xs) (ys++zs) := by
  intro y hy x hm
  rcases List.mem_append.mp hy with hv|hv
  · have hj := (h.each y hv).2.1
    rcases List.mem_cons.mp hm with hs|hs
    · exact .inr (by omega)
    have hk := (hx.inside x hs).1
    exact .inr (by omega)
  rcases List.mem_cons.mp hm with hs|hs
  · have hj := (g.each y hv).1
    exact .inl (by omega)
  exact hh y hv x hs

theorem charge (h : Ready s P U W R A c) (hu : Start s c B)
    (b : Nat) (hx : Trace s a t xs) :
    ∃ ys, Pack s P R A b a t ys ∧ Avoids xs ys ∧
      t-max b a≤min t B-max b a+pay b ys+W*(ys.length+1)+(W+1)*xs.length := by
  induction xs generalizing a with
  | nil =>
    obtain ⟨ys,hy,hp⟩ := waiting h hu b hx.ordered hx.path
    exact ⟨ys,hy,by simp [Avoids],by simpa using hp⟩
  | cons i xs ih =>
    obtain ⟨hi,ht,he,hh⟩ := Price.tail hx
    obtain ⟨ys,hy,hp⟩ := waiting h hu b hi he
    obtain ⟨zs,hz,ha,hq⟩ := ih hh
    refine ⟨ys++zs,hy.append hz (by omega),avoid_cons hy hz hh ha,?_⟩
    rw [pay_append,List.length_append,List.length_cons,Nat.mul_succ (W+1)]
    rw [Nat.mul_succ W,Nat.mul_add]
    rw [Nat.mul_succ W] at hp hq
    omega

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip
