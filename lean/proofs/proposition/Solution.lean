import Target

/- Bhagat, Kulkarni, Larsson and Murali, arXiv:2510.24280v2, Problem 2.
We first get an unspecified period from bounded centered outcomes.
The gap below the largest legal take then forces maximal play in the
second half of every sufficiently late block. This makes the comparisons
in the first half monotone along that period. -/

private abbrev Rules := Bool × Bool
private abbrev Pay := ℕ × ℕ
private abbrev Row := Bool → Bool → Pay

private def pick (f : Bool) (p q : Pay) : Pay :=
  if p.1 < q.1 then q
  else if q.1 < p.1 then p
  else if f then (p.1, max p.2 q.2) else (p.1, min p.2 q.2)

private def likes (f : Bool) (p q : Pay) : Prop :=
  q.1 ≤ p.1 ∧ (p.1 = q.1 → if f then q.2 ≤ p.2 else p.2 ≤ q.2)

private theorem pick_spec (f : Bool) (p q : Pay) :
    (pick f p q = p ∨ pick f p q = q) ∧ likes f (pick f p q) p ∧ likes f (pick f p q) q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  cases f <;> simp [pick, likes] <;> split_ifs <;> simp_all <;> omega

private theorem likes_trans {f : Bool} {p q r : Pay} (a : likes f p q) (b : likes f q r) :
    likes f p r := by
  cases f <;> simp [likes] at * <;> omega

private def choose (n : ℕ) (f : Bool) (g : ℕ → Pay) (p : Pay) (s : ℕ) : Pay :=
  if 0 < s ∧ s ≤ n then pick f p (g s) else p

private def entry (S : List ℕ) (n : ℕ) (a : Array Row) : Row :=
  fun f g => S.foldl (choose n f fun s =>
    let t := a.getD (n-s) (fun _ _ => (0,0)) g f
    (s + t.2, t.1)) (0,0)

private def table (S : List ℕ) (n : ℕ) : Array Row :=
  Nat.rec (motive := fun _ => Array Row) Array.empty
    (fun i a => a.push (entry S i a)) n

private def play (S : List ℕ) (c : Rules) (n : ℕ) : Pay :=
  (table S (n+1)).getD n (fun _ _ => (0,0)) c.1 c.2

private theorem table_size (S : List ℕ) (n : ℕ) : (table S n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((table S n).push _).size = n + 1
    rw [Array.size_push, ih]

private theorem table_get (S : List ℕ) (n i : ℕ) (h : i < n) :
    (table S n)[i]? = some (entry S i (table S i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((table S n).push (entry S n (table S n)))[i]? = _
    rw [Array.getElem?_push, table_size]
    split
    · subst i; rfl
    · exact ih (by omega)

private theorem play_eq (S : List ℕ) (c : Rules) (n : ℕ) :
    play S c n = S.foldl (choose n c.1 fun s =>
      (s + (play S c.swap (n-s)).2, (play S c.swap (n-s)).1)) (0,0) := by
  unfold play
  rw [Array.getD_eq_getD_getElem?, table_get S _ _ (Nat.lt_succ_self n)]
  unfold entry
  simp only [Option.getD_some, Prod.fst_swap, Prod.snd_swap]
  congr 1
  funext p s
  unfold choose
  split
  · dsimp only
    rw [Array.getD_eq_getD_getElem?, table_get S n (n-s) (by omega),
      Array.getD_eq_getD_getElem?, table_get S _ (n-s) (by omega)]
  · rfl

private theorem fold_spec (S : List ℕ) (n : ℕ) (f : Bool) (g : ℕ → Pay) (p : Pay) :
    let q := S.foldl (choose n f g) p
    (q = p ∨ ∃ s ∈ S, 0 < s ∧ s ≤ n ∧ q = g s) ∧
    likes f q p ∧ ∀ s ∈ S, 0 < s → s ≤ n → likes f q (g s) := by
  induction S generalizing p with
  | nil => cases f <;> simp [likes]
  | cons s S ih =>
    have hs : (choose n f g p s = p ∨
        (0 < s ∧ s ≤ n ∧ choose n f g p s = g s)) ∧
        likes f (choose n f g p s) p ∧
        (0 < s → s ≤ n → likes f (choose n f g p s) (g s)) := by
      unfold choose
      split
      · obtain ⟨ha,hb,hc⟩ := pick_spec f p (g s)
        exact ⟨ha.imp_right (fun e => ⟨by omega, by omega, e⟩), hb, fun _ _ => hc⟩
      · exact ⟨Or.inl rfl, by cases f <;> simp [likes], by intros; omega⟩
    obtain ⟨ha,hb,hc⟩ := ih (choose n f g p s)
    refine ⟨?_, likes_trans hb hs.2.1, ?_⟩
    · rcases ha with e | ⟨t,ht,hpos,hle,e⟩
      · rcases hs.1 with h | ⟨hpos,hle,h⟩
        · exact Or.inl (e.trans h)
        · exact Or.inr ⟨s, List.mem_cons_self, hpos, hle, e.trans h⟩
      · exact Or.inr ⟨t,List.mem_cons_of_mem _ ht,hpos,hle,e⟩
    · intro t ht hp hl
      rcases List.mem_cons.mp ht with rfl | h
      · exact likes_trans hb (hs.2.2 hp hl)
      · exact hc t h hp hl

private theorem play_spec (S : List ℕ) (c : Rules) (n : ℕ) :
    (play S c n = (0,0) ∨ ∃ s ∈ S, 0 < s ∧ s ≤ n ∧
      play S c n = (s + (play S c.swap (n-s)).2, (play S c.swap (n-s)).1)) ∧
    ∀ s ∈ S, 0 < s → s ≤ n →
      likes c.1 (play S c n) (s + (play S c.swap (n-s)).2, (play S c.swap (n-s)).1) := by
  rw [play_eq S c n]
  have a := fold_spec S n c.1
    (fun s => (s + (play S c.swap (n-s)).2, (play S c.swap (n-s)).1)) (0,0)
  exact ⟨a.1, a.2.2⟩

private structure Game (S : List ℕ) (M : ℕ) : Prop where
  pos : 0 < M
  mem : M ∈ S
  le : ∀ s ∈ S, s ≤ M

private theorem max_game {S : List ℕ} (ne : S ≠ []) (hp : ∀ s ∈ S, 0 < s) :
    Game S (S.foldl max 0) := by
  rw [List.foldl_max]
  cases h : S.max? with
  | none => exact (ne (List.max?_eq_none_iff.mp h)).elim
  | some M =>
    obtain ⟨hm,hl⟩ := List.max?_eq_some_iff.mp h
    simp only [Option.getD_some, Nat.zero_max]
    exact ⟨hp _ hm, hm, hl⟩

private theorem chosen {S : List ℕ} {M : ℕ} (g : Game S M) (c : Rules)
    {n : ℕ} (hn : M ≤ n) :
    ∃ s ∈ S, 0 < s ∧ s ≤ M ∧
      play S c n = (s + (play S c.swap (n-s)).2, (play S c.swap (n-s)).1) := by
  obtain ⟨a,b⟩ := play_spec S c n
  rcases a with h | ⟨s,hs,ht,_,he⟩
  · have := (b M g.mem g.pos hn).1
    have := g.pos
    rw [h] at *
    simp only at *
    omega
  · exact ⟨s,hs,ht,g.le s hs,he⟩

/-- Center each coordinate so that a maximal move interchanges the two. -/
private def A (S : List ℕ) (c : Rules) (n : ℕ) : ℤ := 2 * ((play S c n).1 : ℤ) - n
private def B (S : List ℕ) (M : ℕ) (c : Rules) (n : ℕ) : ℤ :=
  2 * ((play S c n).2 : ℤ) + M - n

private def better (f : Bool) (x y u v : ℤ) : Prop :=
  u ≤ x ∧ (x = u → if f then v ≤ y else y ≤ v)

private theorem opt {S : List ℕ} {M : ℕ} (g : Game S M) (c : Rules)
    {n : ℕ} (hn : M ≤ n) {s : ℕ} (hs : s ∈ S) (hp : 0 < s) :
    better c.1 (A S c n) (B S M c n)
      (B S M c.swap (n-s) - (M - (s : ℤ)))
      (A S c.swap (n-s) + (M - (s : ℤ))) := by
  have h := g.le s hs
  have r := (play_spec S c n).2 s hs hp (by omega)
  unfold likes at r
  unfold better A B
  dsimp only at r
  cases he : c.1 <;> simp [he] at r ⊢ <;> omega

private theorem realize {S : List ℕ} {M : ℕ} (g : Game S M) (c : Rules)
    {n : ℕ} (hn : M ≤ n) :
    ∃ s ∈ S, 0 < s ∧ s ≤ M ∧
      A S c n = B S M c.swap (n-s) - (M - (s : ℤ)) ∧
      B S M c n = A S c.swap (n-s) + (M - (s : ℤ)) := by
  obtain ⟨s,hs,hp,hl,h⟩ := chosen g c hn
  refine ⟨s,hs,hp,hl,?_⟩
  unfold A B
  rw [h]
  dsimp only
  omega

private theorem centered_bounds {S : List ℕ} {M : ℕ} (g : Game S M)
    (n : ℕ) (c : Rules) :
    -(M : ℤ) ≤ A S c n ∧ -(M : ℤ) ≤ B S M c n ∧ A S c n + B S M c n ≤ M := by
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    have total : A S c n + B S M c n ≤ M := by
      rcases (play_spec S c n).1 with h | ⟨s,_,hp,hl,h⟩
      · unfold A B
        rw [h]
        dsimp only
        omega
      · have ht := (ih (n-s) (by omega) c.swap).2.2
        unfold A B at *
        rw [h]
        dsimp only
        omega
    by_cases hn : n < M
    · unfold A B at *
      omega
    have hm := g.pos
    have hl := (ih (n-M) (by omega) c.swap).2.1
    have hh := (opt g c (by omega : M ≤ n) g.mem hm).1
    obtain ⟨s,_,hs,hsm,_,hb⟩ := realize g c (by omega : M ≤ n)
    have hh' := (ih (n-s) (by omega) c.swap).1
    omega

private theorem transfer {S : List ℕ} {M : ℕ} (g : Game S M)
    (n k : ℕ) (hn : M ≤ n)
    (h : ∀ s ∈ S, 0 < s → ∀ c : Rules,
      A S c (n-s+k) = A S c (n-s) ∧ B S M c (n-s+k) = B S M c (n-s))
    (c : Rules) :
    A S c (n+k) = A S c n ∧ B S M c (n+k) = B S M c n := by
  obtain ⟨s,hs,hp,hl,ha,hb⟩ := realize g c hn
  obtain ⟨t,ht,hq,hm,hx,hy⟩ := realize g c (by omega : M ≤ n+k)
  have r := opt g c hn ht hq
  have u := opt g c (by omega : M ≤ n+k) hs hp
  rw [show n+k-t = n-t+k by omega, (h t ht hq c.swap).1] at hy
  rw [show n+k-t = n-t+k by omega, (h t ht hq c.swap).2] at hx
  rw [show n+k-s = n-s+k by omega, (h s hs hp c.swap).1,
      (h s hs hp c.swap).2, ← ha, ← hb] at u
  rw [← hx, ← hy] at r
  unfold better at *
  cases he : c.1 <;> simp [he] at r u <;> omega

/-- The prefix needed for each subsequent step has bounded length and finite range. -/
private theorem some_period {S : List ℕ} {M : ℕ} (g : Game S M) :
    ∃ H k : ℕ, 0 < k ∧ ∀ n ≥ H, ∀ c : Rules,
      A S c (n+k) = A S c n ∧ B S M c (n+k) = B S M c n := by
  let encode (n : ℕ) (c : Rules) : Fin (3*M+1) × Fin (3*M+1) :=
    (⟨(A S c n + M).toNat, by have := centered_bounds g n c; omega⟩,
     ⟨(B S M c n + M).toNat, by have := centered_bounds g n c; omega⟩)
  let window (n : ℕ) (i : Fin M) (c : Rules) := encode (n+i.val) c
  obtain ⟨a,b,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite window
  obtain ⟨u,v,hu,hv⟩ : ∃ u v : ℕ, u < v ∧ window u = window v := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨a,b,h,he⟩
    · exact ⟨b,a,h,he.symm⟩
  refine ⟨u,v-u,by omega,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnu c
    by_cases h : n < u + M
    · have e := congrFun (congrFun hv ⟨n-u, by omega⟩) c
      change encode (u+(n-u)) c = encode (v+(n-u)) c at e
      rw [show u+(n-u) = n by omega, show v+(n-u) = n+(v-u) by omega] at e
      have x := congrArg (fun p => p.1.val) e
      have y := congrArg (fun p => p.2.val) e
      dsimp only [encode] at x y
      have := centered_bounds g n c
      have := centered_bounds g (n+(v-u)) c
      omega
    · apply transfer g n _ (by omega) _ c
      intro s hs hp
      have := g.le s hs
      exact ih (n-s) (by omega) (by omega)

/-- In a block starting at 2kM both players can secure kM. In the second
half the mover can secure a further M. -/
private theorem floor_pay {S : List ℕ} {M : ℕ} (g : Game S M)
    (k n : ℕ) (c : Rules) (h : 2*(k*M) ≤ n) :
    k*M ≤ (play S c n).1 ∧ k*M ≤ (play S c n).2 ∧
    (2*(k*M)+M ≤ n → k*M+M ≤ (play S c n).1) := by
  induction n using Nat.strong_induction_on generalizing c k with
  | h n ih =>
    have hm := g.pos
    have hi (l : ℕ) (u : 2*(l*M)+M ≤ n) : l*M+M ≤ (play S c n).1 := by
      have low := (ih (n-M) (by omega) l c.swap (by omega)).2.1
      have up := (play_spec S c n).2 M g.mem hm (by omega)
      have q := up.1
      dsimp only at q
      omega
    refine ⟨?_,?_,hi k⟩
    · cases k with
      | zero => simp
      | succ k =>
        rw [Nat.succ_mul k M] at h ⊢
        exact hi k (by omega)
    · cases k with
      | zero => simp
      | succ k =>
        rw [Nat.succ_mul k M] at h ⊢
        obtain ⟨s,_,hp,hl,e⟩ := chosen g c (by omega : M ≤ n)
        rw [e]
        exact (ih (n-s) (by omega) k c.swap (by omega)).2.2 (by omega)

private theorem available {S : List ℕ} {M : ℕ} (g : Game S M)
    (n : ℕ) (c : Rules) : (play S c n).1 + (play S c n).2 ≤ n := by
  have h := (centered_bounds g n c).2.2
  unfold A B at h
  omega

private structure Runner (S : List ℕ) (M s : ℕ) : Prop where
  small : s < M
  legal : s = 0 ∨ (s ∈ S ∧ 0 < s)
  cap : ∀ t ∈ S, t < M → t ≤ s

private theorem runner_exists {S : List ℕ} {M : ℕ} (g : Game S M)
    (hp : ∀ t ∈ S, 0 < t) : ∃ s, Runner S M s := by
  let L := S.filter fun t => decide (t < M)
  by_cases he : L = []
  · refine ⟨0,g.pos,Or.inl rfl,?_⟩
    intro t ht h
    have : t ∈ L := List.mem_filter.mpr ⟨ht,decide_eq_true h⟩
    simp [he] at this
  · have q := max_game he (fun t ht => hp t (List.mem_filter.mp ht).1)
    obtain ⟨hs,hl⟩ := List.mem_filter.mp q.mem
    exact ⟨_, of_decide_eq_true hl, Or.inr ⟨hs,q.pos⟩, fun t ht h =>
      q.le t (List.mem_filter.mpr ⟨ht,decide_eq_true h⟩)⟩

/-- In the first half the mover's shortfall from kM+r is eventually
strictly less than the gap M-s. Taking s carries the estimate from a
larger residue of the previous block, whatever the reply. -/
private theorem low_bound {S : List ℕ} {M s : ℕ} (g : Game S M) (u : Runner S M s)
    (k r : ℕ) (hr : r < M) (hk : M ≤ k+r) (c : Rules) :
    k*M + r < (play S c (2*(k*M)+r)).1 + (M-s) := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    rw [Nat.succ_mul k M]
    have hm := g.pos
    have hs := u.small
    rcases u.legal with h | ⟨hmem,hp⟩
    · have lo := (floor_pay g (k+1) (2*(k*M+M)+r) c
        (by rw [Nat.succ_mul k M]; omega)).1
      rw [Nat.succ_mul k M] at lo
      omega
    have hx := ((play_spec S c (2*(k*M+M)+r)).2 s hmem hp (by omega)).1
    dsimp only at hx
    by_cases h : s ≤ r
    · have lo := (floor_pay g (k+1) (2*(k*M+M)+r-s) c.swap
        (by rw [Nat.succ_mul k M]; omega)).2.1
      rw [Nat.succ_mul k M] at lo
      omega
    obtain ⟨t,_,ht,hl,he⟩ := chosen g c.swap (by omega : M ≤ 2*(k*M+M)+r-s)
    rw [he, Prod.swap_swap] at hx
    dsimp only at hx
    by_cases h' : 2*(k*M)+M ≤ 2*(k*M+M)+r-s-t
    · have lo := (floor_pay g k (2*(k*M+M)+r-s-t) c (by omega)).2.2 h'
      omega
    · let q := (M-s)+(M-t)+r
      have lo := ih q (by unfold q; omega) (by unfold q; omega)
      rw [show 2*(k*M+M)+r-s-t = 2*(k*M)+q by unfold q; omega] at hx
      unfold q at *
      omega

/-- In the second half of each sufficiently late block a smaller move
cannot match the return from taking M. -/
private theorem high_move {S : List ℕ} {M s : ℕ} (g : Game S M) (u : Runner S M s)
    (k r : ℕ) (hr : r < M) (hk : M ≤ k) (c : Rules) :
    play S c (2*(k*M)+r+M) =
      (M + (play S c.swap (2*(k*M)+r)).2, (play S c.swap (2*(k*M)+r)).1) := by
  obtain ⟨t,ht,_,hl,he⟩ := chosen g c (by omega : M ≤ 2*(k*M)+r+M)
  by_cases h : t = M
  · simpa [h] using he
  have hst := u.cap t ht (by omega)
  have hx := (floor_pay g k (2*(k*M)+r+M) c (by omega)).2.2 (by omega)
  rw [he] at hx
  dsimp only at hx
  have total := available g (2*(k*M)+r+M-t) c.swap
  by_cases h' : t ≤ r
  · have ho := (floor_pay g k (2*(k*M)+r+M-t) c.swap (by omega)).2.2 (by omega)
    omega
  · have ho := low_bound g u k (r+(M-t)) (by omega) (by omega) c.swap
    rw [show 2*(k*M)+r+M-t = 2*(k*M)+(r+(M-t)) by omega] at hx total
    omega

private theorem low_improves {S : List ℕ} {M s : ℕ} (g : Game S M) (u : Runner S M s)
    (k r : ℕ) (hr : r < M) (hk : M ≤ k) (c : Rules) :
    let n := 2*(k*M)+r
    better c.1 (A S c (n+2*M)) (B S M c (n+2*M)) (A S c n) (B S M c n) := by
  let n := 2*(k*M)+r
  have h := (play_spec S c (n+2*M)).2 M g.mem g.pos (by omega)
  rw [show n+2*M-M = 2*(k*M)+r+M by unfold n; omega,
    high_move g u k r hr hk c.swap, Prod.swap_swap] at h
  unfold likes at h
  dsimp only at h ⊢
  unfold better A B n at *
  cases he : c.1 <;> simp [he] at h ⊢ <;> omega

private theorem better_trans {f : Bool} {x y u v a b : ℤ}
    (h : better f x y u v) (e : better f u v a b) : better f x y a b := by
  cases f <;> simp [better] at * <;> omega

private def Same (S : List ℕ) (M : ℕ) (c : Rules) (n : ℕ) : Prop :=
  A S c (n+2*M) = A S c n ∧ B S M c (n+2*M) = B S M c n

/-- Follow one residue around a complete circuit of the periodic tail.
The fixed preference makes each comparison in the same direction. -/
private theorem low_same {S : List ℕ} {M s : ℕ} (g : Game S M) (u : Runner S M s)
    {H p : ℕ} (hp : 0 < p)
    (per : ∀ n ≥ H, ∀ c : Rules, A S c (n+p) = A S c n ∧ B S M c (n+p) = B S M c n)
    (k r : ℕ) (hr : r < M) (hk : M ≤ k) (hn : H ≤ 2*(k*M)+r) (c : Rules) :
    Same S M c (2*(k*M)+r) := by
  let n := 2*(k*M)+r
  have chain (j : ℕ) :
      better c.1 (A S c (n+2*M+j*(2*M))) (B S M c (n+2*M+j*(2*M)))
        (A S c (n+2*M)) (B S M c (n+2*M)) := by
    induction j with
    | zero => simp [better]
    | succ j ih =>
      have h := low_improves g u (k+1+j) r hr (by omega) c
      have e : 2*((k+1+j)*M)+r = n+2*M+j*(2*M) := by
        unfold n
        rw [Nat.add_mul, Nat.succ_mul k M, Nat.mul_left_comm j]
        omega
      dsimp only at h
      rw [e] at h
      rw [Nat.succ_mul j, ← Nat.add_assoc]
      exact better_trans h ih
  have rep (i : ℕ) : A S c (n+i*p) = A S c n ∧ B S M c (n+i*p) = B S M c n := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      have r' := per (n+i*p) (by unfold n; omega) c
      exact ⟨r'.1.trans ih.1, r'.2.trans ih.2⟩
  have h := chain (p-1)
  have e : n+2*M+(p-1)*(2*M) = n+2*M*p := by
    rw [Nat.mul_comm (2*M) p]
    conv => rhs; arg 2; lhs; rw [show p = p-1+1 by omega]
    rw [Nat.succ_mul (p-1) (2*M)]
    omega
  rw [e, (rep (2*M)).1, (rep (2*M)).2] at h
  have f := low_improves g u k r hr hk c
  change A S c (n+2*M) = A S c n ∧ B S M c (n+2*M) = B S M c n
  change better c.1 (A S c (n+2*M)) (B S M c (n+2*M)) (A S c n) (B S M c n) at f
  cases he : c.1 <;> simp [better,he] at f h <;> omega

private theorem high_same {S : List ℕ} {M s : ℕ} (g : Game S M) (u : Runner S M s)
    (k r : ℕ) (hr : r < M) (hk : M ≤ k) (c : Rules)
    (h : Same S M c.swap (2*(k*M)+r)) :
    Same S M c (2*(k*M)+r+M) := by
  unfold Same A B at *
  rw [show 2*(k*M)+r+M+2*M = 2*((k+1)*M)+r+M by rw [Nat.succ_mul k M]; omega,
    high_move g u (k+1) r hr (by omega) c, high_move g u k r hr hk c,
    show 2*((k+1)*M)+r = 2*(k*M)+r+2*M by rw [Nat.succ_mul k M]; omega]
  dsimp only
  omega

private def difference (S : List ℕ) (c d : Rules) (n : ℕ) : ℤ × ℤ :=
  (Int.ofNat (play S d n).1 - Int.ofNat (play S c n).1,
   Int.ofNat (play S d n).2 - Int.ofNat (play S c n).2)

private theorem transfer_diff {S : List ℕ} {M n k : ℕ}
    (h : ∀ c : Rules, A S c (n+k) = A S c n ∧ B S M c (n+k) = B S M c n)
    (c d : Rules) : difference S c d (n+k) = difference S c d n := by
  have hc := h c
  have hd := h d
  unfold A B at hc hd
  simp only [difference, Int.ofNat_eq_natCast, Prod.mk.injEq]
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro S ne pos _ c d
  let M := S.foldl max 0
  have g : Game S M := max_game ne pos
  obtain ⟨s,u⟩ := runner_exists g pos
  obtain ⟨H,p,hp,per⟩ := some_period g
  refine ⟨H + 2*(M*M) + 2*M,?_⟩
  intro n hn
  apply transfer_diff (S := S) (M := M) (n := n) (k := 2*M) _ c d
  intro b
  let k := n / (2*M)
  let r := n % (2*M)
  have hm := g.pos
  have rem : r < 2*M := Nat.mod_lt n (by omega)
  have e : n = 2*(k*M)+r := by
    rw [Nat.mul_comm k M, ← Nat.mul_assoc, Nat.add_comm]
    exact (Nat.mod_add_div n (2*M)).symm
  have hk : M ≤ k := by
    by_contra! h
    have := Nat.mul_le_mul_right M (show k ≤ M by omega)
    omega
  have hH : H ≤ 2*(k*M) := by omega
  rw [e]
  by_cases h : r < M
  · exact low_same g u hp per k r h hk (by omega) b
  · rw [show 2*(k*M)+r = 2*(k*M)+(r-M)+M by omega]
    exact high_same g u k (r-M) (by omega) hk b
      (low_same g u hp per k (r-M) (by omega) hk (by omega) b.swap)
