module
public import Init
public section

/-!
A complete outcome theorem for the impartial misère games 0.734 and 0.735.
A zero is an inert padding symbol. A move selects a positive heap, takes
one or two leaving at most one heap, or takes one or three leaving two
positive heaps. Only game 0.735 permits taking a whole heap of size three.
-/

namespace Octal73

def remnant (h : Nat) : List Nat := if h = 0 then [] else [h]

inductive Step : Bool → Nat → List Nat → Prop where
  | one (g : Bool) (a : Nat) : Step g (a+1) (remnant a)
  | two (g : Bool) (a : Nat) : Step g (a+2) (remnant a)
  | three : Step true 3 []
  | splitOne (g : Bool) (a b : Nat) (ha : 0 < a) (hb : 0 < b) : Step g (a+b+1) [a,b]
  | splitThree (g : Bool) (a b : Nat) (ha : 0 < a) (hb : 0 < b) : Step g (a+b+3) [a,b]

def Move (g : Bool) (u v : List Nat) : Prop :=
  ∃ (s t r : List Nat) (h : Nat), u = s ++ h :: t ∧ v = s ++ r ++ t ∧ Step g h r

mutual
  inductive Losing (g : Bool) : List Nat → Prop where
    | ofAll (u : List Nat) (legal : ∃ v, Move g u v)
        (win : ∀ v, Move g u v → Winning g v) : Losing g u
  inductive Winning (g : Bool) : List Nat → Prop where
    | terminal (u : List Nat) (stop : ∀ v, ¬Move g u v) : Winning g u
    | ofMove (u v : List Nat) (step : Move g u v) (lose : Losing g v) : Winning g u
end

def oddHalf (h : Nat) := if h % 2 = 1 then h/2 else 0

def F : List Nat → Nat
  | [] => 0
  | h :: u => h/2 + F u

def L : List Nat → Nat
  | [] => 0
  | h :: u => max (oddHalf h) (L u)

def P (t f l : Nat) : Prop :=
  (f = 0 ∧ t%2 = 1) ∨ (0 < f ∧ t%2 = 0 ∧
   ((f%2 = 0 ∧ 2*l ≤ f) ∨ (f%2 = 1 ∧ f+3 ≤ 2*l)))

def marked (u : List Nat) := P u.sum (F u) (L u)

theorem oh_le (h : Nat) : oddHalf h ≤ h/2 := by
  unfold oddHalf
  split <;> omega

theorem bounds (s : List Nat) : L s ≤ F s ∧ 2*F s ≤ s.sum := by
  induction s with
  | nil => simp [L,F]
  | cons a u ih =>
    have e := oh_le a
    simp only [L,F,List.sum_cons]
    omega

theorem F_app (s t : List Nat) : F (s++t) = F s + F t := by
  induction s with
  | nil => simp [F]
  | cons h v ih => simp [F,ih,Nat.add_assoc]

theorem L_app (s t : List Nat) : L (s++t) = max (L s) (L t) := by
  induction s with
  | nil => simp [L]
  | cons h v ih => simp only [List.cons_append,L,ih]; omega

theorem stats (s t r : List Nat) :
    marked (s++r++t) ↔ P ((s++t).sum+r.sum) (F (s++t)+F r) (max (L (s++t)) (L r)) := by
  simp only [marked,List.sum_append,F_app,L_app]
  rw [Nat.add_right_comm s.sum r.sum t.sum, Nat.add_right_comm (F s) (F r) (F t)]
  rw [show max (max (L s) (L r)) (L t) = max (max (L s) (L t)) (L r) by omega]

theorem cut (s t : List Nat) (h : Nat) :
    (s++h::t).sum = (s++t).sum+h ∧ F (s++h::t) = F (s++t)+h/2 ∧
    L (s++h::t) = max (L (s++t)) (oddHalf h) := by
  simp only [List.sum_append,List.sum_cons,F_app,L_app,F,L]
  omega

theorem rem_stats (a : Nat) :
    (remnant a).sum = a ∧ F (remnant a) = a/2 ∧ L (remnant a) = oddHalf a := by
  unfold remnant
  split
  · subst a; decide
  · simp [F,L]

theorem progress {g : Bool} {h : Nat} {r : List Nat} (m : Step g h r) : r.sum < h := by
  cases m with
  | one _ a | two _ a => rw [(rem_stats a).1]; omega
  | three | splitOne | splitThree => simp only [List.sum_cons,List.sum_nil]; omega

theorem decreases {g : Bool} {s v : List Nat} (m : Move g s v) : v.sum < s.sum := by
  obtain ⟨u,t,r,h,rfl,rfl,hm⟩ := m
  have d := progress hm
  simp only [List.sum_append,List.sum_cons]
  omega

theorem take1 {g : Bool} (h : Nat) (hh : 1 ≤ h) : Step g h (remnant (h-1)) := by
  have p := Step.one g (h-1)
  rwa [Nat.sub_add_cancel hh] at p

theorem take2 {g : Bool} (h : Nat) (hh : 2 ≤ h) : Step g h (remnant (h-2)) := by
  have p := Step.two g (h-2)
  rwa [Nat.sub_add_cancel hh] at p

/-- Only a take-two move can preserve the parity of the total.
It decreases F by one and decreases L by at most one. -/
theorem safe_two (t f l a : Nat) (p : P (t+(a+2)) (f+(a+2)/2) (max l (oddHalf (a+2)))) :
    ¬P (t+a) (f+a/2) (max l (oddHalf a)) := by
  have m : oddHalf a ≤ oddHalf (a+2) ∧ oddHalf (a+2) ≤ oddHalf a+1 := by
    unfold oddHalf; (repeat' split) <;> omega
  unfold P at *
  omega

theorem safe_odd (t f l h : Nat) (r : List Nat) (bound : l ≤ f)
    (p : P (t+h) (f+h/2) (max l (oddHalf h)))
    (par : h%2 ≠ r.sum%2) (small : F r ≤ h/2)
    (last : F r = 0 → h ≤ 3 ∨ h = 5) :
    ¬P (t+r.sum) (f+F r) (max l (L r)) := by
  have f5 : h = 5 → oddHalf h = 2 := by intro e; subst h; rfl
  have h3 : h ≤ 3 → oddHalf h ≤ 1 := by have := oh_le h; omega
  unfold P at *
  omega

theorem step_safe {g : Bool} {h : Nat} {r : List Nat} (m : Step g h r)
    (t f l : Nat) (bound : l ≤ f) (p : P (t+h) (f+h/2) (max l (oddHalf h))) :
    ¬P (t+r.sum) (f+F r) (max l (L r)) := by
  cases m with
  | one _ a =>
    have := rem_stats a
    apply safe_odd _ _ _ _ _ bound p <;> omega
  | two _ a =>
    obtain ⟨e,d,u⟩ := rem_stats a
    rw [e,d,u]
    exact safe_two t f l a p
  | three =>
    apply safe_odd _ _ _ _ _ bound p <;> simp [F]
  | splitOne | splitThree =>
    apply safe_odd _ _ _ _ _ bound p <;> simp only [List.sum_cons,List.sum_nil,F] <;> omega

theorem safe {g : Bool} {u v : List Nat} (m : Move g u v) (p : marked u) : ¬marked v := by
  obtain ⟨s,t,r,h,rfl,rfl,mh⟩ := m
  obtain ⟨a,b,c⟩ := cut s t h
  unfold marked at p
  rw [a,b,c] at p
  rw [stats]
  exact step_safe mh _ _ _ (bounds _).1 p

theorem pick {s : List Nat} (pos : 0 < F s) : ∃ h ∈ s, 2 ≤ h := by
  induction s with
  | nil => simp [F] at pos
  | cons a t ih =>
    by_cases le : 2 ≤ a
    · exact ⟨a, by simp, le⟩
    rw [F] at pos
    obtain ⟨h,m,e⟩ := ih (by omega)
    exact ⟨h,by simp [m],e⟩

theorem pickOdd {s : List Nat} (odd : s.sum%2 = 1) : ∃ h ∈ s, h%2 = 1 := by
  induction s with
  | nil => simp at odd
  | cons a t ih =>
    by_cases o : a%2 = 1
    · exact ⟨a, by simp, o⟩
    rw [List.sum_cons] at odd
    obtain ⟨h,m,e⟩ := ih (by omega)
    exact ⟨h,by simp [m],e⟩

theorem pickTop {s : List Nat} (pos : 0 < L s) :
    ∃ h ∈ s, h%2 = 1 ∧ h/2 = L s := by
  induction s with
  | nil => simp [L] at pos
  | cons a t ih =>
    rw [L] at pos ⊢
    by_cases le : oddHalf a ≤ L t
    · obtain ⟨h,m,o,e⟩ := ih (by omega)
      exact ⟨h,by simp [m],o,by omega⟩
    · refine ⟨a,by simp,?_⟩
      unfold oddHalf at *
      (repeat' first | split | split at *) <;> omega

def Reach (g : Bool) (u : List Nat) := ∃ v, Move g u v ∧ marked v

def Hit (g : Bool) (h t f l : Nat) := ∃ r, Step g h r ∧ P (t+r.sum) (f+F r) (max l (L r))

theorem via {g : Bool} {u : List Nat} {h : Nat} (mem : h ∈ u)
    (make : ∀ t f l, u.sum = t+h → F u = f+h/2 → L u = max l (oddHalf h) → l ≤ f →
      Hit g h t f l) : Reach g u := by
  obtain ⟨s,v,rfl⟩ := List.mem_iff_append.mp mem
  obtain ⟨a,b,c⟩ := cut s v h
  obtain ⟨r,m,p⟩ := make _ _ _ a b c (bounds _).1
  exact ⟨_,⟨s,v,r,h,rfl,rfl,m⟩,(stats s v r).mpr p⟩

theorem pickPos {u : List Nat} (p : 0 < u.sum) : ∃ h ∈ u, 0 < h := by
  induction u with
  | nil => simp at p
  | cons x v ih =>
    rw [List.sum_cons] at p
    by_cases k : 0 < x
    · exact ⟨x,by simp,k⟩
    obtain ⟨y,m,z⟩ := ih (by omega)
    exact ⟨y,by simp [m],z⟩

theorem hasMove {u : List Nat} (g : Bool) (p : 0 < u.sum) : ∃ v, Move g u v := by
  obtain ⟨h,m,hh⟩ := pickPos p
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp m
  exact ⟨_,s,t,_,h,rfl,rfl,take1 h hh⟩

theorem pickHalf {u : List Nat} (p : 0 < F u) :
    ∃ h ∈ u, 2 ≤ h ∧ (2*L u ≤ F u ∨ oddHalf h = L u) := by
  by_cases k : 2*L u ≤ F u
  · obtain ⟨h,m,e⟩ := pick p
    exact ⟨h,m,e,Or.inl k⟩
  obtain ⟨h,m,o,e⟩ := pickTop (s := u) (by omega)
  exact ⟨h,m,by omega,Or.inr (by rw [oddHalf, if_pos o, e])⟩

theorem cut_le {u : List Nat} {h f l : Nat} (choice : 2*L u ≤ F u ∨ oddHalf h = L u)
    (ef : F u = f+h/2) (el : L u = max l (oddHalf h)) (lf : l ≤ f) :
    2*l ≤ F u := by
  have := oh_le h
  omega

theorem hit1 {g : Bool} {h t f l : Nat} (hh : 1 ≤ h)
    (good : P (t+(h-1)) (f+(h-1)/2) (max l (oddHalf (h-1)))) : Hit g h t f l := by
  obtain ⟨a,b,c⟩ := rem_stats (h-1)
  exact ⟨_,take1 h hh,by rwa [a,b,c]⟩

theorem hit2 {g : Bool} {h t f l : Nat} (hh : 2 ≤ h)
    (good : P (t+(h-2)) (f+(h-2)/2) (max l (oddHalf (h-2)))) : Hit g h t f l := by
  obtain ⟨a,b,c⟩ := rem_stats (h-2)
  exact ⟨_,take2 h hh,by rwa [a,b,c]⟩

theorem hitPair {g : Bool} {h t f l : Nat} (a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (e : h = a+b+1 ∨ h = a+b+3)
    (good : P (t+(a+b)) (f+(a/2+b/2)) (max l (max (oddHalf a) (oddHalf b)))) :
    Hit g h t f l := by
  refine ⟨[a,b],?_,by simpa [F,L] using good⟩
  rcases e with e|e
  · rw [e]; exact .splitOne _ _ _ ha hb
  · rw [e]; exact .splitThree _ _ _ ha hb

theorem corner {u : List Nat} {g : Bool} (p : 0 < u.sum) (z : F u = 0)
    (bad : ¬marked u) : Reach g u := by
  obtain ⟨h,m,k⟩ := pickPos p
  apply via m
  intro t f l et ef el lf
  unfold marked P at bad
  apply hit1 k
  unfold P
  omega

theorem boundary {u : List Nat} {g : Bool} (one : F u = 1) : Reach g u := by
  obtain ⟨h,m,k⟩ := pick (s := u) (by omega)
  apply via m
  intro t f l et ef el lf
  by_cases odd : u.sum%2 = 1
  · apply hit2 k; unfold P; omega
  by_cases h2 : h = 2
  · apply hit1 (by omega); unfold P; omega
  apply hitPair 1 1 (by decide) (by decide) (by omega)
  unfold P; omega

theorem odd_even {u : List Nat} {g : Bool} (p : 2 ≤ F u) (odd : u.sum%2 = 1)
    (even : F u%2 = 0) : Reach g u := by
  have sel : ∃ h ∈ u, h%2 = 1 ∧ oddHalf h = L u := by
    by_cases z : 0 < L u
    · obtain ⟨h,m,o,e⟩ := pickTop z
      exact ⟨h,m,o,by rw [oddHalf, if_pos o, e]⟩
    obtain ⟨h,m,o⟩ := pickOdd odd
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp m
    have e := (cut s t h).2.2
    exact ⟨h,by simp, o,by omega⟩
  obtain ⟨h,m,o,w⟩ := sel
  apply via m
  intro t f l et ef el lf
  have bound := cut_le (Or.inr w) ef el lf
  apply hit1 (by omega)
  have z : oddHalf (h-1) = 0 := by unfold oddHalf; split <;> omega
  unfold P
  omega

/-- Split an odd heap into odd parts as evenly as their parity permits. -/
theorem odd_split {g : Bool} {h t f l : Nat} (hh : 2 ≤ h) (o : h%2 = 1)
    (odd : (t+h)%2 = 1) (p : 3 ≤ f+h/2) (k : (f+h/2)%2 = 1)
    (le : 2*l ≤ f+h/2) : Hit g h t f l := by
  let a := 2*((h/2-1)/2)+1
  let b := h-1-a
  have data : 0 < a ∧ 0 < b ∧ h = a+b+1 ∧ a%2 = 1 ∧ b%2 = 1 ∧
      a/2+b/2+1 = h/2 ∧ 2*(a/2) ≤ h/2 ∧ 2*(b/2) ≤ h/2 := by
    dsimp [a,b]
    omega
  have aa : 2*(a/2)+1 ≤ f+h/2 := by omega
  have bb : 2*(b/2)+1 ≤ f+h/2 := by omega
  apply hitPair a b data.1 data.2.1 (Or.inl data.2.2.1)
  have := oh_le a
  have := oh_le b
  unfold P
  omega

theorem odd_odd {u : List Nat} {g : Bool} (p : 3 ≤ F u) (odd : u.sum%2 = 1)
    (of' : F u%2 = 1) : Reach g u := by
  obtain ⟨h,m,hh,c⟩ := pickHalf (u := u) (by omega)
  apply via m
  intro t f l et ef el lf
  have bound := cut_le c ef el lf
  by_cases o : h%2 = 1
  · exact odd_split hh o (by omega) (by omega) (by omega) (by omega)
  by_cases h2 : h = 2
  · subst h
    apply hit1 (by decide)
    have : oddHalf (2-1) = 0 := by decide
    unfold P; omega
  apply hitPair 1 (h-2) (by decide) (by omega) (by omega)
  have a : oddHalf 1 = 0 := by rfl
  have b : oddHalf (h-2) = 0 := by unfold oddHalf; split <;> omega
  unfold P
  omega

theorem even_odd {u : List Nat} {g : Bool} (p : 3 ≤ F u) (even : u.sum%2 = 0)
    (of' : F u%2 = 1) (bad : ¬marked u) : Reach g u := by
  obtain ⟨h,m,hh,c⟩ := pickHalf (u := u) (by omega)
  apply via m
  intro t f l et ef el lf
  have bound := cut_le c ef el lf
  have dec : oddHalf (h-2) = 0 ∨ oddHalf (h-2)+1 = oddHalf h := by
    unfold oddHalf; (repeat' split) <;> omega
  apply hit2 hh
  unfold marked P at bad
  unfold P
  omega

theorem smallMember {s : List Nat} {k : Nat} (mem : k ∈ s) : k/2 ≤ F s := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp mem
  have := (cut a b k).2.1
  omega

theorem even_even {u : List Nat} {g : Bool} (p : 2 ≤ F u) (even : u.sum%2 = 0)
    (ef : F u%2 = 0) (bad : ¬marked u) : Reach g u := by
  unfold marked P at bad
  have dom : F u+2 ≤ 2*L u := by omega
  obtain ⟨h,m,o,e⟩ := pickTop (s := u) (by omega)
  by_cases alone : F u = h/2
  · apply via m
    intro t f l et eq el lf
    by_cases two : F u = 2
    · apply hitPair 1 1 (by decide) (by decide) (by omega)
      unfold P; omega
    have a : oddHalf (h-2) = (h-2)/2 := by rw [oddHalf,if_pos (by omega)]
    apply hit2 (by omega)
    unfold P; omega
  have other : ∃ k ∈ u, 2 ≤ k ∧ k/2 < L u := by
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp m
    have eq := (cut s t h).2.1
    obtain ⟨k,mk,hk⟩ := pick (s := s++t) (by omega)
    have ks := smallMember mk
    have km : k ∈ s ++ h :: t := by
      simp only [List.mem_append,List.mem_cons] at mk ⊢
      exact mk.imp_right Or.inr
    exact ⟨k,km,hk,by omega⟩
  obtain ⟨k,km,hk,sk⟩ := other
  apply via km
  intro t f l et eq el lf
  have := oh_le k
  apply hit2 hk
  unfold P; omega

theorem reaches {g : Bool} {u : List Nat} (p : 0 < u.sum) (bad : ¬marked u) :
    Reach g u := by
  by_cases z : F u = 0
  · exact corner p z bad
  by_cases one : F u = 1
  · exact boundary one
  by_cases odd : u.sum%2 = 1
  · by_cases f : F u%2 = 1
    · exact odd_odd (by omega) odd f
    · exact odd_even (by omega) odd (by omega)
  by_cases f : F u%2 = 1
  · exact even_odd (by omega) (by omega) f bad
  exact even_even (by omega) (by omega) (by omega) bad

theorem classify (g : Bool) (u : List Nat) :
    (Losing g u ↔ marked u) ∧ (Winning g u ↔ ¬marked u) := by
  induction u using WellFounded.induction (measure (fun v : List Nat => v.sum)).wf with
  | h u ih =>
    have child (v) (m : Move g u v) := ih v (decreases m)
    have pos (p : marked u) : 0 < u.sum := by
      have := bounds u
      unfold marked P at p
      omega
    constructor
    · constructor
      · intro loss
        refine Classical.byContradiction fun neg => ?_
        have nz : 0 < u.sum := by
          cases loss with
          | ofAll _ has _ =>
            obtain ⟨v,m⟩ := has
            have := decreases m
            omega
        obtain ⟨w,t,p⟩ := reaches (g := g) nz neg
        cases loss with
        | ofAll _ _ win => exact (child w t).2.mp (win w t) p
      · intro p
        exact .ofAll u (hasMove g (pos p)) fun v m => (child v m).2.mpr (safe m p)
    · constructor
      · intro win p
        cases win with
        | terminal _ none =>
          obtain ⟨v,m⟩ := hasMove g (pos p)
          exact none v m
        | ofMove _ v m l => exact safe m p ((child v m).1.mp l)
      · intro neg
        by_cases nz : 0 < u.sum
        · obtain ⟨v,m,p⟩ := reaches (g := g) nz neg
          exact .ofMove u v m ((child v m).1.mpr p)
        exact .terminal u (by intro v m; have := decreases m; omega)

theorem boundL {s : List Nat} {b : Nat} (le : ∀ x ∈ s, x ≤ b) : L s ≤ b/2 := by
  induction s with
  | nil => simp [L]
  | cons a v ih =>
    rw [List.forall_mem_cons] at le
    have := ih le.2
    have := oh_le a
    rw [L]
    omega

theorem smallTail {s : List Nat} (le : ∀ x ∈ s, x < 2) : F s = 0 ∧ L s = 0 := by
  induction s with
  | nil => simp [F,L]
  | cons a v ih =>
    rw [List.forall_mem_cons] at le
    have := ih le.2
    have := oh_le a
    rw [F,L]
    omega

theorem firstBranch {s : List Nat} {a : Nat} (ha : 8 ≤ a) (le : ∀ x ∈ s, x < 2) :
    marked (a::s) ↔ marked ((a-4)::s) := by
  obtain ⟨f,l⟩ := smallTail le
  simp only [marked,P,F,L,List.sum_cons,f,l,Nat.add_zero,Nat.max_zero]
  unfold oddHalf
  (repeat' split) <;> omega

theorem shift2 (h : Nat) (hh : 2 ≤ h) :
    (h-2)/2+1 = h/2 ∧
    ((oddHalf (h-2) = 0 ∧ oddHalf h = 0) ∨ oddHalf (h-2)+1 = oddHalf h) := by
  unfold oddHalf
  (repeat' split) <;> omega

theorem pairBranch {a b : Nat} {s : List Nat} (ha : 8 ≤ a)
    (hb : 2 ≤ b) (le : ∀ x ∈ s, x ≤ b) :
    marked (a::b::s) ↔ marked ((a-2)::(b-2)::s) := by
  have a2 := shift2 a (by omega)
  have b2 := shift2 b hb
  have ls := boundL le
  have lf := (bounds s).1
  have x : 2 * L s ≤ (a-2)/2 + ((b-2)/2 + F s) := by omega
  have t : 2 ≤ (a-2)/2 + ((b-2)/2 + F s) := by omega
  simp only [marked,P,F,L,List.sum_cons]
  omega

def reduce : List Nat → List Nat
  | [] => []
  | [a] => [a-4]
  | a::b::s => if b < 2 then (a-4)::b::s else (a-2)::(b-2)::s

/-- The printed reduction for either game. A possible zero remainder is inert. -/
theorem preserve (g : Bool) (a : Nat) (s : List Nat) (ha : 8 ≤ a)
    (sorted : (a::s).Pairwise (fun x y => y ≤ x)) :
    Losing g (a::s) ↔ Losing g (reduce (a::s)) := by
  rw [(classify g _).1,(classify g _).1]
  cases s with
  | nil => exact firstBranch ha (by simp)
  | cons b s =>
    have le := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1
    rw [reduce]
    split
    · apply firstBranch ha
      rw [List.forall_mem_cons]
      exact ⟨by omega,fun x hx => by have := le x hx; omega⟩
    · exact pairBranch ha (by omega) le

theorem eraseZero (g : Bool) (u v : List Nat) :
    Losing g (u ++ 0 :: v) ↔ Losing g (u ++ v) := by
  rw [(classify g _).1,(classify g _).1]
  simp [marked,F_app,L_app,List.sum_append,F,L,oddHalf]

theorem smallCounterexample (g : Bool) :
    Winning g [3,1] ∧ Losing g [1,1,1] ∧ Move g [3,1] [1,1,1] := by
  rw [(classify g _).2,(classify g _).1]
  refine ⟨?_,?_,[],[1],[1,1],3,rfl,rfl,.splitOne g 1 1 (by decide) (by decide)⟩ <;>
    simp [marked,P,F,L,oddHalf]

end Octal73

/-!
The statement of proposal 172751 also asks to erase zero heaps and re-sort.
We allow every permutation of the resulting positive heaps.
-/

namespace Octal73

theorem perm_stats {u v : List Nat} (perm : u.Perm v) :
    u.sum = v.sum ∧ F u = F v ∧ L u = L v := by
  induction perm with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons h _ ih => simp only [List.sum_cons,F,L,ih.1,ih.2.1,ih.2.2,and_self]
  | swap a b s =>
    simp only [List.sum_cons,F,L]
    omega
  | trans _ _ ih jh =>
    exact ⟨ih.1.trans jh.1,ih.2.1.trans jh.2.1,ih.2.2.trans jh.2.2⟩

theorem filter_stats (u : List Nat) :
    let v := u.filter (fun h => decide (0 < h))
    u.sum = v.sum ∧ F u = F v ∧ L u = L v := by
  induction u with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a s ih =>
    dsimp only at ih ⊢
    cases a with
    | zero => simpa [F,L,oddHalf] using ih
    | succ a => simp [F,L,ih.1,ih.2.1,ih.2.2]

/-- The two outcome classes agree after the full reduction, zero erasure
and any reordering, in particular the requested decreasing reordering. -/
theorem normalized (g : Bool) (a : Nat) (s v : List Nat) (ha : 8 ≤ a)
    (sorted : (a::s).Pairwise (fun x y => y ≤ x))
    (res : v.Perm ((reduce (a::s)).filter fun h => decide (0 < h))) :
    (Losing g (a::s) ↔ Losing g v) ∧ (Winning g (a::s) ↔ Winning g v) := by
  have p := perm_stats res
  have f := filter_stats (reduce (a::s))
  have m : marked (a::s) ↔ marked v := by
    have b := preserve g a s ha sorted
    rw [(classify g _).1,(classify g _).1] at b
    refine b.trans ?_
    unfold marked
    rw [p.1,p.2.1,p.2.2,f.1,f.2.1,f.2.2]
  rw [(classify g _).1,(classify g _).1,(classify g _).2,(classify g _).2,m]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem reduction_822 (g : Bool) :
    (Losing g [8,2,2] ↔ Losing g [6,2]) ∧ (Winning g [8,2,2] ↔ Winning g [6,2]) :=
  normalized g 8 [2,2] [6,2] (by decide) (by decide) (by exact List.Perm.refl _)

end Octal73

/-!
All valid parameter quadruples for both codes. Entries reduced to zero
are retained as padding, which is harmless by Octal73.eraseZero.
-/
namespace Octal73

def lower (t q r : Nat) : List Nat → List Nat
  | [] => []
  | [a] => [a-t]
  | a::b::s => if b < q+r then (a-t)::b::s else (a-r)::(b-r)::s

def Works (g : Bool) (p t q r : Nat) : Prop :=
  0 < t ∧ 0 < r ∧ ∀ (a : Nat) (s : List Nat), p+t ≤ a → (∀ h ∈ a::s, 0 < h) →
    (a::s).Pairwise (fun x y => y ≤ x) →
    (Losing g (a::s) ↔ Losing g (lower t q r (a::s)))

theorem useWorks {g : Bool} {p t q r : Nat} (w : Works g p t q r)
    (a : Nat) (s : List Nat) (ha : p+t ≤ a) (v : ∀ h ∈ a::s, 0 < h)
    (sorted : (a::s).Pairwise (fun x y => y ≤ x)) :
    marked (a::s) ↔ marked (lower t q r (a::s)) := by
  simpa only [(classify g _).1] using w.2.2 a s ha v sorted

theorem consecutive (a : Nat) (ha : 2 ≤ a) : marked [a+1,a,1] ↔ a%2 = 0 := by
  simp [marked,P,F,L,oddHalf]
  (repeat' split) <;> omega

theorem evenPair {g : Bool} {p t q r : Nat} (w : Works g p t q r) : r%2 = 0 := by
  let a := 2*(p+t+q+r+2)
  have big : p+t+q+r+2 ≤ a := by dsimp [a]; omega
  have ev : a%2 = 0 := by dsimp [a]; omega
  have e := useWorks w (a+1) [a,1] (by omega) (by simp; omega)
    (by simp [List.pairwise_cons]; omega)
  rw [lower, if_neg (by omega),show a+1-r = a-r+1 by omega,
      consecutive a (by omega),consecutive (a-r) (by omega)] at e
  omega

theorem oneHeap (a : Nat) (ha : 2 ≤ a) : marked [a] ↔ a%4 = 0 := by
  simp [marked,P,F,L,oddHalf]
  (repeat' split) <;> omega

theorem singlePeriod {g : Bool} {p t q r : Nat} (w : Works g p t q r) : t%4 = 0 := by
  let a := 4*(p+t+2)
  have big : p+t+2 ≤ a := by dsimp [a]; omega
  have ev : a%4 = 0 := by dsimp [a]; omega
  have e := useWorks w a [] (by omega) (by simp; omega) (by simp)
  rw [lower,oneHeap a (by omega),oneHeap (a-t) (by omega)] at e
  omega

theorem testOne (a : Nat) (ha : 2 ≤ a) : marked [a,1] ↔ 7 ≤ a ∧ a%4 = 3 := by
  simp [marked,P,F,L,oddHalf]
  (repeat' split) <;> omega

theorem preperiod {g : Bool} {p t q r : Nat} (w : Works g p t q r) : 4 ≤ p := by
  have et := singlePeriod w
  have er := evenPair w
  have tpos := w.1
  have rpos := w.2.1
  refine Classical.byContradiction fun neg => ?_
  have e := useWorks w (t+3) [1] (by omega) (by simp) (by simp [List.pairwise_cons])
  rw [lower, if_pos (by omega), testOne (t+3) (by omega), testOne (t+3-t) (by omega)] at e
  omega

/-- A row of twos with one final singleton. -/
def twos : Nat → List Nat
  | 0 => [1]
  | k+1 => 2 :: twos k

theorem twos_ready (k : Nat) :
    (twos k).sum = 2*k+1 ∧ F (twos k) = k ∧ L (twos k) = 0 ∧
    (∀ h ∈ twos k, 0 < h ∧ h ≤ 2) ∧ (twos k).Pairwise (fun a b => b ≤ a) := by
  induction k with
  | zero => simp [twos,F,L,oddHalf]
  | succ k ih =>
    obtain ⟨a,b,c,d,e⟩ := ih
    rw [twos,List.sum_cons,F,L,a,b,c,List.forall_mem_cons,List.pairwise_cons]
    refine ⟨by omega,by omega,by decide,⟨by decide,d⟩,fun h m => (d h m).2,e⟩

theorem tailTest (h k : Nat) (oh : h%2 = 1) (hk : 2 ≤ k) (even : (h/2+k)%2 = 0) :
    marked (h::twos k) ↔ h/2 ≤ k := by
  obtain ⟨a,b,c,_⟩ := twos_ready k
  simp only [marked,P,List.sum_cons,F,L,a,b,c,oddHalf,if_pos oh,Nat.max_zero]
  omega

theorem secondThreshold {g : Bool} {p t q r : Nat} (w : Works g p t q r) :
    q+r ≤ 2 := by
  have et := singlePeriod w
  have tp := w.1
  refine Classical.byContradiction fun neg => ?_
  let n := p+t+1
  let a := 2*(n+1)+5
  have bar : n = p+t+1 := rfl
  have hi : a = 2*(n+1)+5 := rfl
  obtain ⟨_,_,_,bounds,sorted⟩ := twos_ready (n+1)
  have claim := useWorks w a (twos (n+1)) (by omega)
    (List.forall_mem_cons.mpr ⟨by omega,fun h m => (bounds h m).1⟩)
    (List.pairwise_cons.mpr ⟨fun h m => by have := (bounds h m).2; omega, sorted⟩)
  have r1 : lower t q r (a::twos (n+1)) = (a-t)::twos (n+1) := by
    rw [twos,lower,if_pos (by omega)]
  rw [r1, tailTest _ _ (by omega) (by omega) (by omega),
      tailTest _ _ (by omega) (by omega) (by omega)] at claim
  omega

theorem anyFirst {h t : Nat} {s : List Nat} (hbig : 4+t ≤ h) (mult : t%4 = 0)
    (le : ∀ a ∈ s, a < 2) : marked (h::s) ↔ marked ((h-t)::s) := by
  obtain ⟨f,l⟩ := smallTail le
  simp only [marked,P,F,L,List.sum_cons,f,l,Nat.add_zero,Nat.max_zero]
  unfold oddHalf
  (repeat' split) <;> omega

theorem parameters (g : Bool) (p t q r : Nat) :
    Works g p t q r ↔ 4 ≤ p ∧ 0 < t ∧ t%4 = 0 ∧ q = 0 ∧ r = 2 := by
  constructor
  · intro w
    have a := evenPair w
    have b := secondThreshold w
    have c := w.2.1
    exact ⟨preperiod w,w.1,singlePeriod w,by omega,by omega⟩
  rintro ⟨hp,ht,div,rfl,rfl⟩
  refine ⟨ht, by decide, ?_⟩
  intro a s ha _valid order
  rw [(classify g _).1,(classify g _).1]
  cases s with
  | nil => exact anyFirst (by omega) div (by simp)
  | cons b v =>
    have le := (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1
    rw [lower]
    split
    · apply anyFirst (by omega) div
      rw [List.forall_mem_cons]
      exact ⟨by omega,fun x m => by have := le x m; omega⟩
    · exact pairBranch (by omega) (by omega) le

end Octal73

/-!
The full indistinguishability relation for 0.734 and 0.735.
Contexts in Same are genuine lists of positive heaps.
-/
namespace Octal73

def R (u : List Nat) := 2 * L u - (F u + 1)

def Same (g : Bool) (u v : List Nat) : Prop :=
  ∀ z : List Nat, (∀ h ∈ z, 0 < h) → (Losing g (u ++ z) ↔ Losing g (v ++ z))

theorem smallR (u : List Nat) : R u ≤ F u ∧ (0 < R u → R u + 1 ≤ F u) := by
  have h := (bounds u).1
  unfold R
  omega

theorem R_app (u v : List Nat) : R (u ++ v) = max (R u - F v) (R v - F u) := by
  unfold R
  rw [F_app,L_app]
  omega

theorem context73 (g : Bool) (u z : List Nat) :
    Losing g (u ++ z) ↔
    (F u + F z = 0 ∧ (u.sum + z.sum)%2 = 1) ∨
    (0 < F u + F z ∧ (u.sum + z.sum)%2 = 0 ∧
      ((F u + F z)%2 = 0 ↔ R u ≤ F z ∧ R z ≤ F u)) := by
  rw [(classify g _).1]
  unfold marked P R
  rw [List.sum_append,F_app,L_app]
  omega

theorem pairContext (j t : Nat) :
    ∃ z : List Nat, (∀ h ∈ z, 0 < h) ∧ F z = j ∧ R z = 0 ∧ z.sum%2 = t%2 := by
  refine ⟨remnant (2*j) ++ remnant (t%2),?_,?_⟩
  · simp only [List.mem_append,remnant]
    (repeat' split) <;> simp <;> omega
  · obtain ⟨a,b,c⟩ := rem_stats (2*j)
    obtain ⟨e,f,l⟩ := rem_stats (t%2)
    unfold R
    rw [F_app,L_app,List.sum_append,a,b,c,e,f,l]
    unfold oddHalf
    (repeat' split) <;> omega

theorem oddContext (j t : Nat) :
    ∃ z : List Nat, (∀ h ∈ z, 0 < h) ∧ F z = j+1 ∧ R z = j ∧ z.sum%2 = t%2 := by
  refine ⟨(2*j+3)::remnant ((t+1)%2),?_,?_⟩
  · unfold remnant
    split <;> simp
    omega
  · obtain ⟨e,f,l⟩ := rem_stats ((t+1)%2)
    unfold R
    rw [F,L,List.sum_cons,e,f,l]
    unfold oddHalf
    (repeat' split) <;> omega

theorem sameParity {g : Bool} {u v : List Nat} (h : Same g u v) :
    u.sum%2 = v.sum%2 ∧ F u%2 = F v%2 := by
  obtain ⟨z,hz,f,r,t⟩ := pairContext (2*(F u+F v+1)+F u) u.sum
  have e := h z hz
  rw [context73,context73] at e
  have ub := (smallR u).1
  have vb := (smallR v).1
  omega

theorem forceF {g : Bool} {u v : List Nat} (h : Same g u v) : F v ≤ F u := by
  have par := sameParity h
  obtain ⟨z,hz,f,r,t⟩ := oddContext (F v) u.sum
  have e := h z hz
  rw [context73,context73] at e
  have vb := (smallR v).1
  omega

theorem sameSymm {g : Bool} {u v : List Nat} (h : Same g u v) : Same g v u :=
  fun z hz => (h z hz).symm

theorem forceR {g : Bool} {u v : List Nat} (h : Same g u v) : R v ≤ R u := by
  have par := sameParity h
  have eq := Nat.le_antisymm (forceF (sameSymm h)) (forceF h)
  obtain ⟨z,hz,f,r,t⟩ := pairContext (R u) u.sum
  have e := h z hz
  rw [context73,context73] at e
  have vb := (smallR v).1
  omega

theorem quotient (g : Bool) (u v : List Nat) :
    Same g u v ↔ F u = F v ∧ u.sum%2 = v.sum%2 ∧ R u = R v := by
  constructor
  · intro h
    have w := sameSymm h
    exact ⟨Nat.le_antisymm (forceF w) (forceF h), (sameParity h).1,
      Nat.le_antisymm (forceR w) (forceR h)⟩
  rintro ⟨f,t,r⟩ z _
  rw [context73,context73,f,r,Nat.add_mod u.sum z.sum 2, t,
      ← Nat.add_mod v.sum z.sum 2]

theorem differentEven (g : Bool) (m n : Nat) (hne : m ≠ n) :
    ¬ Same g [2*m+2] [2*n+2] := by
  intro same
  have e := ((quotient g _ _).mp same).1
  simp [F] at e
  omega

end Octal73
