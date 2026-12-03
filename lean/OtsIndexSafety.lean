/-
  Euclid Research — one-time-signature index safety under crash, restart and failover

  A stateful hash-based signer (XMSS-family, e.g. the Ax scheme proposed for
  Solana's Quantumglow consensus) holds a counter of one-time keys. Signing two
  different messages with the same index leaks enough of that one-time key to
  allow forgeries. This file models a signer with durable storage, crashes and
  restarts, and proves:

  * `no_reuse`         Under write-ahead persistence AND fresh restart, no index
                       is ever used for two different messages, on any execution.
  * `naive_reuses`     Without write-ahead persistence, a single crash suffices
                       to reuse an index.
  * `stale_reuses`     With write-ahead persistence but restart from a stale
                       snapshot (backup restore, lagging hot standby), an index
                       is reused.
  * `safe_can_sign`    The safe discipline is not vacuous: it can sign.

  Core Lean 4 only (no Mathlib). Check with:  lean OtsIndexSafety.lean
-/

namespace Euclid.OTS

/-- Signer state.
    `durable` : next free index as recorded in durable storage
    `vol`     : the running signer's in-memory next index (`none` = not running)
    `log`     : every (index, message) pair ever emitted -/
structure Sys (α : Type) where
  durable : Nat
  vol     : Option Nat
  log     : List (Nat × α)

/-- The safety property: an index is never used for two different messages. -/
def NoReuse {α : Type} (log : List (Nat × α)) : Prop :=
  ∀ i a b, (i, a) ∈ log → (i, b) ∈ log → a = b

/-- Transitions, parameterised by two operational disciplines.
    `wa`    (write-ahead): sign with index `n` only once `durable > n`.
    `fresh` (fresh restart): a restarted signer resumes from at least `durable`. -/
inductive Step {α : Type} (wa fresh : Bool) : Sys α → Sys α → Prop
  /-- Durable storage only moves forward. -/
  | persist (s : Sys α) (d : Nat) (hd : s.durable ≤ d) :
      Step wa fresh s { s with durable := d }
  /-- Emit a signature with the current index and advance in memory. -/
  | sign (s : Sys α) (n : Nat) (m : α) (hv : s.vol = some n)
      (hw : wa = true → n < s.durable) :
      Step wa fresh s { s with vol := some (n + 1), log := (n, m) :: s.log }
  /-- Crash: in-memory state is lost, durable storage survives. -/
  | crash (s : Sys α) : Step wa fresh s { s with vol := none }
  /-- Restart or failover: a signer resumes from counter value `k`. -/
  | restart (s : Sys α) (k : Nat) (hv : s.vol = none)
      (hk : fresh = true → s.durable ≤ k) :
      Step wa fresh s { s with vol := some k }

def init {α : Type} : Sys α := ⟨0, some 0, []⟩

inductive Reach {α : Type} (wa fresh : Bool) : Sys α → Prop
  | init : Reach wa fresh init
  | step {s t : Sys α} : Reach wa fresh s → Step wa fresh s t → Reach wa fresh t

/-! ## The safe discipline -/

/-- Inductive invariant: every emitted index is below durable storage and below
    the running counter, and no index is reused. -/
abbrev Inv {α : Type} (s : Sys α) : Prop :=
  (∀ p ∈ s.log, p.1 < s.durable) ∧
  (∀ n, s.vol = some n → ∀ p ∈ s.log, p.1 < n) ∧
  NoReuse s.log

theorem step_inv {α : Type} {s t : Sys α} (hi : Inv s) (h : Step true true s t) :
    Inv t := by
  obtain ⟨h1, h2, h3⟩ := hi
  cases h with
  | persist d hd =>
    exact ⟨fun p hp => Nat.lt_of_lt_of_le (h1 p hp) hd, h2, h3⟩
  | sign n m hv hw =>
    have hn : n < s.durable := hw rfl
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hn
      · exact h1 p hp'
    · intro k hk p hp
      have hk' : n + 1 = k := Option.some.inj hk
      rcases List.mem_cons.mp hp with rfl | hp'
      · show n < k
        omega
      · have : p.1 < n := h2 n hv p hp'
        omega
    · intro i a b ha hb
      rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
      · obtain ⟨_, e1⟩ := Prod.mk.inj ha
        obtain ⟨_, e2⟩ := Prod.mk.inj hb
        rw [e1, e2]
      · obtain ⟨e1, _⟩ := Prod.mk.inj ha
        have hlt : i < n := h2 n hv (i, b) hb
        exact absurd hlt (by omega)
      · obtain ⟨e2, _⟩ := Prod.mk.inj hb
        have hlt : i < n := h2 n hv (i, a) ha
        exact absurd hlt (by omega)
      · exact h3 i a b ha hb
  | crash =>
    exact ⟨h1, fun n hn => (by simp at hn), h3⟩
  | restart k hv hk =>
    have hk0 : s.durable ≤ k := hk rfl
    refine ⟨h1, ?_, h3⟩
    intro j hj p hp
    have hkj : k = j := Option.some.inj hj
    have : p.1 < s.durable := h1 p hp
    omega

theorem reach_inv {α : Type} {s : Sys α} (h : Reach true true s) : Inv s := by
  induction h with
  | init =>
    exact ⟨fun p hp => (by simp [init] at hp), fun n _ p hp => (by simp [init] at hp),
      fun i a b ha _ => (by simp [init] at ha)⟩
  | @step s t _ hst ih => exact step_inv ih hst

/-- **Index safety.** With write-ahead persistence and fresh restarts, no
    reachable execution ever uses one index for two different messages, whatever
    the interleaving of signatures, persists, crashes and restarts. -/
theorem no_reuse {α : Type} {s : Sys α} (h : Reach true true s) : NoReuse s.log :=
  (reach_inv h).2.2

/-! ## Each discipline is necessary -/

/-- **Without write-ahead persistence**, one crash suffices to reuse index 0. -/
theorem naive_reuses : ∃ s : Sys Nat, Reach false true s ∧ ¬ NoReuse s.log := by
  refine ⟨⟨0, some 1, [(0, 2), (0, 1)]⟩, ?_, ?_⟩
  · exact
      Reach.step
        (Reach.step
          (Reach.step
            (Reach.step Reach.init (Step.sign _ 0 1 rfl (by decide)))
            (Step.crash _))
          (Step.restart _ 0 rfl (fun _ => Nat.le_refl 0)))
        (Step.sign _ 0 2 rfl (by decide))
  · intro h
    exact absurd (h 0 2 1 (by decide) (by decide)) (by decide)

/-- **With write-ahead persistence but a stale restart** (restoring a backup or
    promoting a standby whose counter lags durable storage), index 0 is reused. -/
theorem stale_reuses : ∃ s : Sys Nat, Reach true false s ∧ ¬ NoReuse s.log := by
  refine ⟨⟨1, some 1, [(0, 2), (0, 1)]⟩, ?_, ?_⟩
  · exact
      Reach.step
        (Reach.step
          (Reach.step
            (Reach.step
              (Reach.step Reach.init (Step.persist _ 1 (Nat.zero_le 1)))
              (Step.sign _ 0 1 rfl (by decide)))
            (Step.crash _))
          (Step.restart _ 0 rfl (by decide)))
        (Step.sign _ 0 2 rfl (by decide))
  · intro h
    exact absurd (h 0 2 1 (by decide) (by decide)) (by decide)

/-- The safe discipline is not vacuous: it reaches a state with a signature. -/
theorem safe_can_sign : ∃ s : Sys Nat, Reach true true s ∧ s.log ≠ [] := by
  refine ⟨⟨1, some 1, [(0, 7)]⟩, ?_, by decide⟩
  exact
    Reach.step
      (Reach.step Reach.init (Step.persist _ 1 (Nat.zero_le 1)))
      (Step.sign _ 0 7 rfl (by decide))


/-- **Fixed-message keys never leak.** If every key index admits exactly one
    possible message (Ax's 0-bit messages: skip, skip-fallback and finalization
    votes, skip approvals), then no log can reuse a key, whatever happens. -/
theorem fixed_message_no_reuse {α : Type} (msgOf : Nat → α) (log : List (Nat × α))
    (h : ∀ p ∈ log, p.2 = msgOf p.1) : NoReuse log := by
  intro i a b ha hb
  have h1 : a = msgOf i := h (i, a) ha
  have h2 : b = msgOf i := h (i, b) hb
  rw [h1, h2]

/-! # Part 2 — several replicas active at once (split-brain)

  A hot standby that takes over while the primary is still alive gives two
  replicas signing concurrently. Each signature is now guarded by a protection
  record: before signing message `m` with one-time index `i`, a replica commits
  `(i, m)` to its record, refusing if `i` is already recorded with a different
  message (re-signing the same message is allowed and harmless).

  The index `i` is chosen by the caller, so the model covers both counter-indexed
  keys (classic XMSS: `i` is the next free counter) and slot-indexed keys
  (`i` is the consensus slot).

  * `shared_no_reuse`     If every replica consults ONE linearizable record,
                          no index is ever reused, for any number of replicas,
                          any interleaving, crashes, restarts and promotions.
  * `split_brain_reuses`  If each replica keeps its OWN record (a per-machine
                          protection database), two live replicas reuse an index.
-/

set_option linter.unusedVariables false

namespace Shared

/-- `store` is the single shared protection record; `log` is every signature
    emitted by any replica. Replicas hold no index state of their own. -/
structure Sys (α : Type) where
  store : List (Nat × α)
  log   : List (Nat × α)

inductive Step {α : Type} : Sys α → Sys α → Prop
  /-- Replica `r` atomically records `(i, m)`, unless `i` is held by another message. -/
  | commit (s : Sys α) (r i : Nat) (m : α)
      (hc : ∀ m', (i, m') ∈ s.store → m' = m) :
      Step s { s with store := (i, m) :: s.store }
  /-- Replica `r` emits a signature only for a recorded pair. -/
  | sign (s : Sys α) (r i : Nat) (m : α) (hr : (i, m) ∈ s.store) :
      Step s { s with log := (i, m) :: s.log }
  /-- Crashes, restarts and promotions touch no shared state. -/
  | crash (s : Sys α) (r : Nat) : Step s s
  | restart (s : Sys α) (r : Nat) : Step s s

def init {α : Type} : Sys α := ⟨[], []⟩

inductive Reach {α : Type} : Sys α → Prop
  | init : Reach init
  | step {s t : Sys α} : Reach s → Step s t → Reach t

abbrev Inv {α : Type} (s : Sys α) : Prop :=
  (∀ p ∈ s.log, p ∈ s.store) ∧ NoReuse s.store

theorem step_inv {α : Type} {s t : Sys α} (hi : Inv s) (h : Step s t) : Inv t := by
  obtain ⟨h1, h2⟩ := hi
  cases h with
  | commit r i m hc =>
    refine ⟨fun p hp => List.mem_cons_of_mem _ (h1 p hp), ?_⟩
    intro j a b ha hb
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · obtain ⟨_, e1⟩ := Prod.mk.inj ha
      obtain ⟨_, e2⟩ := Prod.mk.inj hb
      rw [e1, e2]
    · obtain ⟨e1, e2⟩ := Prod.mk.inj ha
      rw [e1] at hb
      rw [e2, hc b hb]
    · obtain ⟨e1, e2⟩ := Prod.mk.inj hb
      rw [e1] at ha
      rw [e2, hc a ha]
    · exact h2 j a b ha hb
  | sign r i m hr =>
    refine ⟨?_, h2⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hr
    · exact h1 p hp'
  | crash r => exact ⟨h1, h2⟩
  | restart r => exact ⟨h1, h2⟩

theorem reach_inv {α : Type} {s : Sys α} (h : Reach s) : Inv s := by
  induction h with
  | init =>
    exact ⟨fun p hp => (by simp [init] at hp), fun i a b ha _ => (by simp [init] at ha)⟩
  | @step s t _ hst ih => exact step_inv ih hst

/-- **Split-brain safety.** With one shared, linearizable protection record, no
    index is ever used for two different messages, however many replicas run
    concurrently and however they crash, restart or are promoted. -/
theorem shared_no_reuse {α : Type} {s : Sys α} (h : Reach s) : NoReuse s.log := by
  obtain ⟨h1, h2⟩ := reach_inv h
  exact fun i a b ha hb => h2 i a b (h1 _ ha) (h1 _ hb)

/-- Not vacuous: two replicas can both sign, and may both sign the same message. -/
theorem shared_can_sign : ∃ s : Sys Nat, Reach s ∧ s.log = [(0, 7), (0, 7)] :=
  ⟨_, Reach.step
        (Reach.step
          (Reach.step Reach.init
            (Step.commit _ 1 0 7 (by intro m' h; simp [init] at h)))
          (Step.sign _ 1 0 7 (by decide)))
        (Step.sign _ 2 0 7 (by decide)),
   rfl⟩

end Shared

namespace Local

/-- Each replica `r` keeps its own protection record `store r`. -/
structure Sys (α : Type) where
  store : Nat → List (Nat × α)
  log   : List (Nat × α)

inductive Step {α : Type} : Sys α → Sys α → Prop
  | commit (s : Sys α) (r i : Nat) (m : α)
      (hc : ∀ m', (i, m') ∈ s.store r → m' = m) :
      Step s { s with store := fun q => if q = r then (i, m) :: s.store q else s.store q }
  | sign (s : Sys α) (r i : Nat) (m : α) (hr : (i, m) ∈ s.store r) :
      Step s { s with log := (i, m) :: s.log }

def init {α : Type} : Sys α := ⟨fun _ => [], []⟩

inductive Reach {α : Type} : Sys α → Prop
  | init : Reach init
  | step {s t : Sys α} : Reach s → Step s t → Reach t

/-- **Split-brain with per-replica records.** Two live replicas, each consulting
    only its own record, both sign index 0 for different messages. -/
theorem split_brain_reuses : ∃ s : Sys Nat, Reach s ∧ ¬ NoReuse s.log := by
  refine ⟨_, Reach.step
      (Reach.step
        (Reach.step
          (Reach.step Reach.init
            (Step.commit _ 1 0 1 (by intro m' h; simp [init] at h)))
          (Step.sign _ 1 0 1 (by decide)))
        (Step.commit _ 2 0 2 (by intro m' h; simp [init] at h)))
      (Step.sign _ 2 0 2 (by decide)), ?_⟩
  intro h
  exact absurd (h 0 2 1 (by decide) (by decide)) (by decide)

end Local

end Euclid.OTS

#print axioms Euclid.OTS.no_reuse
#print axioms Euclid.OTS.naive_reuses
#print axioms Euclid.OTS.stale_reuses
#print axioms Euclid.OTS.safe_can_sign
#print axioms Euclid.OTS.fixed_message_no_reuse
#print axioms Euclid.OTS.Shared.shared_no_reuse
#print axioms Euclid.OTS.Shared.shared_can_sign
#print axioms Euclid.OTS.Local.split_brain_reuses
